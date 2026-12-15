module T = Spectec_term

let render = Maude_term.to_string
let term m = render (Encode_version.module_ m)
let empty = T.seq []

(* The store of the selected Wasm version (Wasm_version.current), with no
   host resources. *)
let empty_store () =
  Wast_host_encode.store
    {Wast_plan.providers = []; globals = []; memories = []; tables = [];
     funcs = []}

let variable = T.atom
let pair left right = T.app "_;_" [left; right]

let export_instance name address =
  T.app "rec.exportinst" [name; address]

let function_address address = T.app "externaddr.func" [address]

let instantiate_term store module_ imports =
  T.app "instantiate" [store; module_; imports]

let invoke store address arguments =
  T.app "invoke" [store; address; arguments]

let step config = T.app "Step" [config]

type runtime_terms = {
  function_export : string;
  instantiate : string;
  step : string;
  initialized : string;
  finished : string;
  invocation : string;
}

(* The translated $invoke checks the argument count, and in Wasm 3.0 their
 * types (Val_ok); the runtime reports an invocation it leaves undefined. *)
let check_export m export =
  match Result.map fst (Frontend.function_type m export) with
  | Ok _ -> ()
  | Error error ->
      let message =
        match error with
        | Frontend.Missing_export -> "requested function export does not exist"
        | Frontend.Non_function_export ->
            "requested export is not a function"
        | Frontend.Unresolved_function_type ->
            "validated function export retained an unresolved type index"
      in
      Ingress_error.raise Ingress_error.Unsupported m.source message

let invocation m export args =
  check_export m export;
  let export = Encode.name export |> render in
  let args = args |> List.map Encode.num_value |> T.seq |> render in
  term m, export, args

let typecheck ~semantics m =
  let check =
    T.app "typecheck" [Encode_version.module_ m; T.atom "syn.module"] |> render
  in
  Printf.sprintf
    {|load %s

mod WASM2MAUDE-INPUT is
  protecting WASM-BUILTINS .
endm

red in WASM2MAUDE-INPUT :
  %s .
|}
    semantics check

let instantiate ~semantics m =
  if Frontend.import_count m <> 0 then
    Ingress_error.raise Ingress_error.Unsupported m.source
      "module instantiation needs an explicit host-import address mapping"
  else
    let request =
      instantiate_term (empty_store ()) (Encode_version.module_ m) empty
      |> render
    in
    Printf.sprintf
      {|load %s

mod WASM2MAUDE-INPUT is
  protecting WASM-BUILTINS .
endm

rew [1] in WASM2MAUDE-INPUT :
  %s .
|}
      semantics request

let runtime_terms name =
  let z = variable "Z" in
  let export_name = variable "NAME" in
  let address = variable "ADDR" in
  (* EXPORTS is hint(maude_map): sized-map of index |=> exportinst. *)
  let function_export =
    T.app "sized-map"
      [variable "MAP-SIZE";
       T.app "_`,_"
         [T.app "_|=>_"
            [variable "MAP-INDEX"; export_instance export_name (function_address address)];
          variable "MAP"]]
    |> render
  in
  let instantiate =
    instantiate_term (variable (name "emptyStore"))
      (variable (name "inputModule")) empty
    |> render
  in
  let step = step (variable "C") |> render in
  let initialized = pair z empty |> render in
  let finished = pair z (variable "RESULT") |> render in
  let store = T.app "spectec-store" [z] in
  let module_ = T.app "spectec-moduleinst" [z] in
  let address =
    T.app (name "findFunc")
      [T.app "_._" [module_; variable "'EXPORTS"]; variable (name "inputName")]
  in
  let invocation = invoke store address (variable "ARGS") |> render in
  { function_export;
    instantiate;
    step;
    initialized;
    finished;
    invocation }

(* The export names of a valid module are distinct, so at most one entry of
   the EXPORTS map matches and the equation is confluent. *)
let export_lookup name runtime =
  Printf.sprintf "  eq %s(%s, NAME) = ADDR .\n" (name "findFunc") runtime.function_export

(* A fresh instance for each call. The enclosing model supplies well-typed
   arguments and owns persistent state, the environment, and properties. *)
let harness ~module_name ~prefix ~export (m : Frontend.module_) =
  let identifier text =
    let letter = function 'a'..'z' | 'A'..'Z' -> true | _ -> false in
    String.length text > 0 && letter text.[0]
    && String.for_all
         (fun c -> letter c || (c >= '0' && c <= '9') || c = '-') text
  in
  if not (identifier module_name && identifier prefix) then
    Ingress_error.raise Ingress_error.Unsupported m.source
      "harness module name and prefix must start with a letter and contain only letters, digits, or hyphens";
  if Frontend.import_count m <> 0 then
    Ingress_error.raise Ingress_error.Unsupported m.source
      "a harness with imports needs an explicit host-address mapping";
  (match Result.map fst (Frontend.function_type m export) with
   | Ok _ -> ()
   | Error _ ->
       Ingress_error.raise Ingress_error.Unsupported m.source
         "harness invocation requires a function export with a resolved type");
  let name suffix = prefix ^ String.capitalize_ascii suffix in
  let runtime = runtime_terms name in
  let buffer = Buffer.create 4096 in
  let emit fmt = Printf.bprintf buffer fmt in
  let state = name "RunState" in
  emit "--- Generated by wasm2maude harness. Load main.maude before this file.\n";
  emit "--- Each call uses a fresh instance; the caller supplies well-typed arguments.\n";
  emit "mod %s is\n  protecting WASM-BUILTINS .\n\n" module_name;
  emit "  sort %s .\n" state;
  emit "  op %s : ValList -> %s [ctor] .\n" (name "call") state;
  emit "  op %s : KState ValList -> %s [ctor frozen (1)] .\n"
    (name "init") state;
  emit "  op %s : KState -> %s [ctor frozen (1)] .\n"
    (name "exec") state;
  emit "  op %s : ValList -> %s [ctor] .\n\n" (name "result") state;
  emit "  op %s : -> SpectecTerminal .\n" (name "inputModule");
  emit "  op %s : -> SpectecTerminals .\n" (name "inputName");
  emit "  op %s : -> SpectecTerminal .\n" (name "emptyStore");
  emit "  op %s : SpectecTerminals SpectecTerminals ~> Nat .\n" (name "findFunc");
  emit "\n";
  emit "  vars C Z : SpectecTerminal .\n  var K : KCont .\n  var HS : HoleStack .\n";
  emit "  var NAME : SpectecTerminals .\n";
  emit "  vars ARGS RESULT : ValList .\n  vars ADDR MAP-SIZE MAP-INDEX : Nat .\n";
  emit "  var MAP : TerminalMap .\n\n";
  emit "  eq %s = %s .\n" (name "inputModule") (term m);
  emit "  eq %s = %s .\n" (name "inputName") (render (Encode.name export));
  emit "  eq %s = %s .\n\n" (name "emptyStore") (render (empty_store ()));
  emit "%s\n" (export_lookup name runtime);
  (* One rewrite of init or exec is one source step. A state < C | HS > is
     the configuration C that the next step executes and the open
     sequence-context holes HS; the condition Step(C) => K runs one step of
     C with the heating, the inner rule, and the cooling of hint(k_heatcool)
     rules, and the holes it leaves open move onto HS. *)
  emit "  crl [%s] : %s(ARGS) => %s(< C | nil >, ARGS)\n    if %s => C .\n"
    (name "instantiate") (name "call") (name "init") runtime.instantiate;
  emit "  crl [%s] : %s(< C | HS >, ARGS) => %s(< K | HS >, ARGS)\n    if %s => K .\n"
    (name "init-step") (name "init") (name "init") runtime.step;
  emit "  rl [%s] : %s(< %s | nil >, ARGS) => %s(< %s | nil >) .\n"
    (name "invoke") (name "init") runtime.initialized (name "exec") runtime.invocation;
  emit "  crl [%s] : %s(< C | HS >) => %s(< K | HS >)\n    if %s => K .\n"
    (name "step") (name "exec") (name "exec") runtime.step;
  emit "  rl [%s] : %s(< %s | nil >) => %s(RESULT) .\nendm\n"
    (name "finished") (name "exec") runtime.finished (name "result");
  Buffer.contents buffer

let runtime_path path =
  if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path
  else path

let run ?(runtime = "wasm2maude/run-runtime.maude")
    ~semantics ~export ~args ~steps:limit m =
  if Frontend.import_count m <> 0 then
    Ingress_error.raise Ingress_error.Unsupported m.source
      "running a module with imports needs an explicit host-address mapping"
  else
    let input, export, args = invocation m export args in
    Printf.sprintf
      {|load %s
load %s

mod WASM2MAUDE-RUN is
  including WASM-RUN-DRIVER .

  eq emptyStore = %s .
  eq inputModule = %s .
  eq inputName = %s .
  eq inputArgs = %s .
endm

rew [%d] in WASM2MAUDE-RUN : boot .
|}
      semantics (runtime_path runtime) (render (empty_store ())) input export args
      limit

let modelcheck ?(runtime = "wasm2maude/modelcheck-runtime.maude")
    ~semantics ~export ~args ~expected ~rejected ~steps:limit m =
  if Frontend.import_count m <> 0 then
    Ingress_error.raise Ingress_error.Unsupported m.source
      "model checking a module with imports needs an explicit host-address mapping"
  else
    let input, export, args = invocation m export args in
    let expected_type = Wasm.Value.type_of_num expected in
    let rejected_type = Wasm.Value.type_of_num rejected in
    if expected_type <> rejected_type then
      Ingress_error.raise Ingress_error.Unsupported m.source
        "expected and rejected model-checking results must have the same type";
    let expected = Encode.num_instr expected |> render in
    let rejected = Encode.num_instr rejected |> render in
    Printf.sprintf
      {|load %s
load %s

mod WASM2MAUDE-MODELCHECK is
  including WASM-MODELCHECK-DRIVER .
  var RESULT : ValList .

  eq emptyStore = %s .
  eq inputModule = %s .
  eq inputName = %s .
  eq inputArgs = %s .
  eq expected = %s .
  eq rejected = %s .
endm

rew [%d] in WASM2MAUDE-MODELCHECK : boot .

search [1, %d] in WASM2MAUDE-MODELCHECK :
  boot =>* finished(RESULT)
  such that RESULT == expected .

search [1, %d] in WASM2MAUDE-MODELCHECK :
  boot =>* finished(RESULT)
  such that RESULT == rejected .

red in WASM2MAUDE-MODELCHECK :
  modelCheck(boot, <> returned(expected)) .
red in WASM2MAUDE-MODELCHECK :
  modelCheck(boot, [] ~ returned(rejected)) .
red in WASM2MAUDE-MODELCHECK :
  modelCheck(boot, <> returned(rejected)) .
|}
      semantics (runtime_path runtime) (render (empty_store ())) input export args
      expected rejected
      limit limit limit
