(* Only the Wasm drivers know the concrete state and instruction sorts.
   An explicit runtime supplies the complete driver, including Step calls. *)
let load path =
  let path = if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path else path in
  "load " ^ path

let focus_declarations () =
  let instr = if Wasm_version.legacy () then "Admininstr" else "Instr" in
  Printf.sprintf "  var VS : ValList .\n  var H : %sNonValue .\n  var RS : %sList .\n"
    instr instr

let invocation ~runtime mode =
  match runtime with
  | Some path -> load path
  | None when not (Stored.split_step ()) ->
      load ("wasm2maude/" ^ mode ^ "-runtime.maude")
  | None ->
      let name = String.uppercase_ascii mode in
      Printf.sprintf {|%s

mod WASM-%s-DRIVER is
  including WASM-%s-BASE .
  var Z : SpectecTerminal .
  var K : KCont .
  var HS : HoleStack .
%s  crl [init-step] : init(< Z ; (VS (H RS)) | HS >) => init(< K | HS >)
    if Step(Z, VS, H, RS) => K .
  crl [step] : exec(< Z ; (VS (H RS)) | HS >) => exec(< K | HS >)
    if Step(Z, VS, H, RS) => K .
endm|}
        (load ("wasm2maude/" ^ mode ^ "-common.maude")) name name (focus_declarations ())

(* Keep the WAST allocation limit when the table operation occurs inside
   a larger instruction sequence. Preserve both surrounding lists. *)
let table_limit = {|
  var WSHV : val .
  var WSHAT : SpectecTerminal .
  vars WSHA WSHN : Nat .
  ceq Step(Z, VS (WSHV CONST(WSHAT, # WSHN)), TABLE.GROW(WSHA), RS) =
    Z ; (VS (CONST(WSHAT, # inv-signed-(spectec-size(WSHAT), -_(1 : nat <:> int))) RS))
    if tableFits(Z, WSHA, WSHN) = false .
|}

let wast ~runtime =
  let version = !Wasm_version.current in
  let file part = load ("wasm2maude/wast-" ^ part ^ "-" ^ Wasm_version.number version ^ ".maude") in
  match runtime with
  | Some path -> load path
  | None when not (Stored.split_step ()) -> file "runtime"
  | None ->
      Printf.sprintf {|%s

mod WASM-WAST-DRIVER is
  including WASM-WAST-BASE .
  var Z : SpectecTerminal .
  var K : KCont .
  var HS : HoleStack .
%s  crl [step] : run(< Z ; (VS (H RS)) | HS >) => run(< K | HS >)
    if Step(Z, VS, H, RS) => K .
%sendm|}
        (file "common") (focus_declarations ())
        (if version = Wasm_version.V1 then "" else table_limit)
