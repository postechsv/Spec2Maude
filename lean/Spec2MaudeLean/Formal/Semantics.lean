import Spec2MaudeLean.Formal.Subst

/-!
# Reduction and typing (`upstream/il-semantics/5-reduction.spectec`, `6-typing.spectec`)

Reduction uses typing (`Ok_subst`, `Sub_typ`) and typing uses reduction (`Expand_typ`,
`Eq_typ`), so all judgments are one inductive predicate `Holds Fresh : J → Prop`, indexed
by the judgment form `J`. Every upstream rule is one constructor, named
`<relation>_<rule>`, in upstream order. Rules that upstream comments out (`;; rule ...`,
the generic evaluation contexts) are not included; their expanded forms are.

Encoding conventions:
* `~> eps` (failure) is `none`; `~> X` is `some X`. For list results `X*?`, `(eps)` is
  `some []` and `eps` is `none`.
* a metavariable `val` is an `Exp` with an `IsVal` premise; `num` is `.num n`.
* `x*[n]` / `x*[[n] = y]` are `xs[n]? = some x` / `xs.set n y`.
* `(P)*` is `AllL`/`All2`/`All3` with explicit length premises; `-- otherwise` is the
  negation of the earlier rule's condition.
* typing judgments over `E` use `E.store` where upstream applies a store judgment to `E`.

Deviations from the upstream text are marked `DEV Dn` (fixes of evident typos) or
`GAP Gn` (a missing rule added, or a garbled rule left out) and listed in `MAP.md` §9.
-/

namespace Formal

abbrev ArgMatch := Arg × Arg
abbrev ExpMatch := Exp × Exp

/-- `(a = e - $trueqpr)*` from atoms and expressions. -/
def fieldsT (as : List Atom) (es : List Exp) : List ExpField :=
  List.zipWith (fun a e => .mk a e (some trueqpr)) as es

inductive J where
  /- 5-reduction -/
  | reduceTyp (S : Store) (t : Typ) (r : Option Typ)
  | stepTyp (S : Store) (t : Typ) (r : Option Typ)
  | eqTyp (S : Store) (t₁ t₂ : Typ)
  | expandTyp (S : Store) (t : Typ) (dt : DefTyp)
  | stepIter (S : Store) (it : Iter) (r : Option Iter)
  | stepExppull (S : Store) (ep : ExpPull) (r : Option ExpPull)
  | stepExppush (S : Store) (eq : ExpPush) (r : Option ExpPush)
  | reduceExp (S : Store) (e : Exp) (r : Option Exp)
  | stepExp (S : Store) (e : Exp) (r : Option Exp)
  | stepExpfield (S : Store) (ef : ExpField) (r : Option ExpField)
  | eqExp (S : Store) (e₁ e₂ : Exp)
  | stepPath (S : Store) (p : Path) (r : Option Path)
  | stepArgmatch (S : Store) (qs : List Param) (ams : List ArgMatch) (s : Subst)
      (qs' : List Param) (r : Option (List ArgMatch))
  | stepExpmatch (S : Store) (qs : List Param) (ems : List ExpMatch) (s : Subst)
      (qs' : List Param) (r : Option (List ExpMatch))
  | stepArgmatchPlain (S : Store) (ams : List ArgMatch) (r : Option (List ArgMatch))
  | stepExpmatchPlain (S : Store) (ems : List ExpMatch) (r : Option (List ExpMatch))
  | reduceArg (S : Store) (a : Arg) (r : Option Arg)
  | stepArg (S : Store) (a : Arg) (r : Option Arg)
  | eqArg (S : Store) (a₁ a₂ : Arg)
  | reduceParam (S : Store) (p : Param) (r : Option Param)
  | stepParam (S : Store) (p : Param) (r : Option Param)
  | reducePrems (S : Store) (prs : List Prem) (r : Option (List Prem))
  | stepPrems (S : Store) (prs : List Prem) (s : Subst) (r : Option (List Prem))
  | eqPrems (S : Store) (prs₁ prs₂ : List Prem)
  | stepQuantprems (S : Store) (qp : QuantPrems) (r : Option QuantPrems)
  | stepInst (S : Store) (i : Inst) (r : Option Inst)
  | stepClause (S : Store) (c : Clause) (r : Option Clause)
  /- 6-typing -/
  | catableTyp (E : Env) (t : Typ)
  | subNumtyp (nt₁ nt₂ : NumTyp)
  | subTyp (E : Env) (t₁ t₂ : Typ)
  | subParam (E : Env) (p₁ p₂ : Param) (s : Subst)
  | subParams (E : Env) (ps₁ ps₂ : List Param) (s : Subst)
  | okTyp (E : Env) (t : Typ)
  | okDeftyp (E : Env) (dt : DefTyp)
  | okTypfield (E : Env) (tf : TypField)
  | okTypcase (E : Env) (tc : TypCase)
  | okIter (E : Env) (it it' : Iter) (E' : Env)
  | okNumunop (op : NumUnop) (nt nt' : NumTyp)
  | okNumbinop (op : NumBinop) (nt₁ nt₂ nt : NumTyp)
  | okExp (E : Env) (e : Exp) (t : Typ)
  | okPath (E : Env) (p : Path) (t t' : Typ)
  | okSym (E : Env) (g : Sym) (t : Typ)
  | okQuantprems (E : Env) (qp : QuantPrems)
  | okPrems (E : Env) (prs : List Prem) (E' : Env)
  | okPrem (E : Env) (pr : Prem) (E' : Env)
  | okParam (E : Env) (p : Param)
  | okParams (E : Env) (ps : List Param)
  | okArg (E : Env) (a : Arg) (p : Param) (s : Subst)
  | okArgs (E : Env) (as : List Arg) (ps : List Param) (s : Subst)
  | okDec (E : Env) (d : Dec) (E' : Env)
  | okDecs (E : Env) (ds : List Dec) (E' : Env)
  | okInst (E : Env) (i : Inst) (ps : List Param)
  | okRule (E : Env) (r : Rul) (t : Typ)
  | okClause (E : Env) (c : Clause) (ps : List Param) (t : Typ)
  | okProd (E : Env) (p : Prod) (t : Typ)
  | okScript (ds : List Dec)
  /- 4-subst (needs typing) -/
  | okSubst (E : Env) (s : Subst) (qs : List Param)

/-- `NAT`, `BOOL`, ... as types. -/
abbrev natT : Typ := .op (.num .nat)
abbrev boolT : Typ := .op .bool

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

inductive Holds (Fresh : Id → Prop) : J → Prop where
  -- ### Types
  | expandTyp_plain (h : Holds Fresh (.reduceTyp S t (some t'))) :
      Holds Fresh (.expandTyp S t (.alias_ t'))
  | expandTyp_def (h : Holds Fresh (.reduceTyp S t (some (.match_ x [] (.mk [] [] dt :: insts))))) :
      Holds Fresh (.expandTyp S t dt)
  | eqTyp (h₁ : Holds Fresh (.reduceTyp S t₁ (some t'))) (h₂ : Holds Fresh (.reduceTyp S t₂ (some t'))) :
      Holds Fresh (.eqTyp S t₁ t₂)
  | reduceTyp_refl : Holds Fresh (.reduceTyp S t (some t))
  | reduceTyp_step (h₁ : Holds Fresh (.stepTyp S t (some t'))) (h₂ : Holds Fresh (.reduceTyp S t' r)) :
      Holds Fresh (.reduceTyp S t r)
  | stepTyp_VAR_apply (h : lookupTyp S x = some ⟨ps, insts⟩) :
      Holds Fresh (.stepTyp S (.var x as) (some (.match_ x as insts)))
  | stepTyp_MATCH_alias :
      Holds Fresh (.stepTyp S (.match_ x [] (.mk [] [] (.alias_ t) :: insts)) (some t))
  | stepTyp_MATCH_match (hl : as.length = as'.length)
      (h₁ : Holds Fresh (.stepArgmatch S qs (as.zip as') s qs' (some ams)))
      (h₂ : SubstR Fresh (.deftyp s dt dt')) :
      Holds Fresh (.stepTyp S (.match_ x as (.mk qs as' dt :: insts))
        (some (.match_ x (ams.map (·.1))
          [.mk qs' (ams.map (·.2)) dt', .mk [] (ams.map (·.1)) (.alias_ (.match_ x as insts))])))
  | stepTyp_MATCH_match_fail (hl : as.length = as'.length)
      (h : Holds Fresh (.stepArgmatch S qs (as.zip as') s [] none)) :
      Holds Fresh (.stepTyp S (.match_ x as (.mk qs as' dt :: insts)) (some (.match_ x as insts)))
  | stepTyp_VAR_ctx {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a (some a'))) :
      Holds Fresh (.stepTyp S (.var x as) (some (.var x (as.set n a'))))
  | stepTyp_VAR_ctx_fail {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a none)) :
      Holds Fresh (.stepTyp S (.var x as) none)
  | stepTyp_MATCH_ctx1 {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a (some a'))) :
      Holds Fresh (.stepTyp S (.match_ x as insts) (some (.match_ x (as.set n a') insts)))
  | stepTyp_MATCH_ctx_fail1 {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a none)) :
      Holds Fresh (.stepTyp S (.match_ x as insts) none)
  | stepTyp_MATCH_ctx2 {n : ℕ} (hn : insts[n]? = some i) (h : Holds Fresh (.stepInst S i (some i'))) :
      Holds Fresh (.stepTyp S (.match_ x as insts) (some (.match_ x as (insts.set n i'))))
  | stepTyp_MATCH_ctx_fail2 {n : ℕ} (hn : insts[n]? = some i) (h : Holds Fresh (.stepInst S i none)) :
      Holds Fresh (.stepTyp S (.match_ x as insts) none)
  | stepTyp_TUP_ctx {n : ℕ} (hn : tbs[n]? = some (.mk y t)) (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepTyp S (.tup tbs) (some (.tup (tbs.set n (.mk y t')))))
  | stepTyp_TUP_ctx_fail {n : ℕ} (hn : tbs[n]? = some (.mk y t)) (h : Holds Fresh (.stepTyp S t none)) :
      Holds Fresh (.stepTyp S (.tup tbs) none)
  | stepTyp_ITER_ctx (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepTyp S (.iter t it) (some (.iter t' it)))
  | stepTyp_ITER_ctx_fail (h : Holds Fresh (.stepTyp S t none)) :
      Holds Fresh (.stepTyp S (.iter t it) none)

  -- ### Iterators
  | stepIter_SUP_ctx (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepIter S (.sup x e) (some (.sup x e')))
  | stepIter_SUP_ctx_fail (h : Holds Fresh (.stepExp S e none)) :
      Holds Fresh (.stepIter S (.sup x e) none)
  | stepExppull_ctx1 (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepExppull S (.mk x t e) (some (.mk x t' e)))
  | stepExppull_ctx_fail1 (h : Holds Fresh (.stepTyp S t none)) :
      Holds Fresh (.stepExppull S (.mk x t e) none)
  | stepExppull_ctx2 (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExppull S (.mk x t e) (some (.mk x t e')))
  | stepExppull_ctx_fail2 (h : Holds Fresh (.stepExp S e none)) :
      Holds Fresh (.stepExppull S (.mk x t e) none)
  | stepExppush_ctx1 (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExppush S (.mk e x t) (some (.mk e' x t)))
  | stepExppush_ctx_fail1 (h : Holds Fresh (.stepExp S e none)) :
      Holds Fresh (.stepExppush S (.mk e x t) none)
  | stepExppush_ctx2 (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepExppush S (.mk e x t) (some (.mk e x t')))
  | stepExppush_ctx_fail2 (h : Holds Fresh (.stepTyp S t none)) :
      Holds Fresh (.stepExppush S (.mk e x t) none)

  -- ### Expressions
  | eqExp (h₁ : Holds Fresh (.reduceExp S e₁ (some e'))) (h₂ : Holds Fresh (.reduceExp S e₂ (some e'))) :
      Holds Fresh (.eqExp S e₁ e₂)
  | reduceExp_refl : Holds Fresh (.reduceExp S e (some e))
  | reduceExp_step (h₁ : Holds Fresh (.stepExp S e (some e'))) (h₂ : Holds Fresh (.reduceExp S e' r)) :
      Holds Fresh (.reduceExp S e r)
  | stepExp_UN_BOOL : Holds Fresh (.stepExp S (.un (.bool op) (.bool b)) (some (.bool (boolun op b))))
  | stepExp_UN_NUM (h : numun op n = some n') :
      Holds Fresh (.stepExp S (.un (.num op) (.num n)) (some (.num n')))
  | stepExp_BIN_BOOL :
      Holds Fresh (.stepExp S (.bin (.bool op) (.bool b₁) (.bool b₂)) (some (.bool (boolbin op b₁ b₂))))
  | stepExp_BIN_NUM (h : numbin op n₁ n₂ = some n) :
      Holds Fresh (.stepExp S (.bin (.num op) (.num n₁) (.num n₂)) (some (.num n)))
  | stepExp_CMP_EQ_true (hv₁ : IsVal v₁) (hv₂ : IsVal v₂) (h : v₁ = v₂) :
      Holds Fresh (.stepExp S (.cmp (.poly .eq) v₁ v₂) (some (.bool true)))
  | stepExp_CMP_EQ_false (hv₁ : IsVal v₁) (hv₂ : IsVal v₂) (h : v₁ ≠ v₂) :
      Holds Fresh (.stepExp S (.cmp (.poly .eq) v₁ v₂) (some (.bool false)))
  | stepExp_CMP_NE_true (hv₁ : IsVal v₁) (hv₂ : IsVal v₂) (h : v₁ ≠ v₂) :
      Holds Fresh (.stepExp S (.cmp (.poly .ne) v₁ v₂) (some (.bool true)))
  | stepExp_CMP_NE_false (hv₁ : IsVal v₁) (hv₂ : IsVal v₂) (h : v₁ = v₂) :
      Holds Fresh (.stepExp S (.cmp (.poly .ne) v₁ v₂) (some (.bool false)))
  | stepExp_CMP_NUM (h : numcmp op n₁ n₂ = some b) :
      Holds Fresh (.stepExp S (.cmp (.num op) (.num n₁) (.num n₂)) (some (.bool b)))
  | stepExp_LIFT_none : Holds Fresh (.stepExp S (.lift (.opt none)) (some (.list [])))
  | stepExp_LIFT_some : Holds Fresh (.stepExp S (.lift (.opt (some e))) (some (.list [e])))
  | stepExp_SEL_tup (hv : AllL IsVal vs) {n : ℕ} (h : vs[n]? = some v) :
      Holds Fresh (.stepExp S (.sel (.tup vs) n) (some v))
  | stepExp_LEN_list (hv : AllL IsVal vs) :
      Holds Fresh (.stepExp S (.len (.list vs)) (some (.num (.nat vs.length))))
  | stepExp_MEM_true (hv₁ : IsVal v₁) (hv : AllL IsVal vs) {n : ℕ} (h : vs[n]? = some v₁) :
      Holds Fresh (.stepExp S (.mem v₁ (.list vs)) (some (.bool true)))
  | stepExp_MEM_false (hv₁ : IsVal v₁) (hv : AllL IsVal vs) (h : AllL (fun v => v₁ ≠ v) vs) :
      Holds Fresh (.stepExp S (.mem v₁ (.list vs)) (some (.bool false)))
  | stepExp_CAT_opt1 : Holds Fresh (.stepExp S (.cat (.opt eo) (.opt none)) (some (.opt eo)))
  | stepExp_CAT_opt2 : Holds Fresh (.stepExp S (.cat (.opt none) (.opt eo)) (some (.opt eo)))
  | stepExp_CAT_opt_bad : Holds Fresh (.stepExp S (.cat (.opt (some e₁)) (.opt (some e₂))) none)
  | stepExp_CAT_list : Holds Fresh (.stepExp S (.cat (.list es₁) (.list es₂)) (some (.list (es₁ ++ es₂))))
  | stepExp_CAT_str (hl₁ : as.length = es₁.length) (hl₂ : as.length = es₂.length) :
      Holds Fresh (.stepExp S (.cat (.str t (fieldsT as es₁)) (.str t (fieldsT as es₂)))
        (some (.str t (fieldsT as (List.zipWith .cat es₁ es₂)))))
  | stepExp_STR (hx : Holds Fresh (.expandTyp S t (.struct tfs)))
      (hl : efs.length = tfs.length) (hl' : efs.length = qps.length)
      (ha : All2 (fun ef tf => ef.a = tf.a ∧ ef.qp = none) efs tfs)
      (hs : All3 (fun ef tf qp => SubstR Fresh (.quantprems (tupsubst ef.e tf.tp.t) tf.tp.qp qp)) efs tfs qps) :
      Holds Fresh (.stepExp S (.str t efs)
        (some (.str t (List.zipWith (fun ef qp => .mk ef.a ef.e (some qp)) efs qps))))
  | stepExp_INJ (hx : Holds Fresh (.expandTyp S t (.variant tcs)))
      (hm : .mk op (.mk t' qp) ∈ tcs) (hs : SubstR Fresh (.quantprems (tupsubst e t') qp qp')) :
      Holds Fresh (.stepExp S (.inj t op e none) (some (.inj t op e (some qp'))))
  | stepExp_ACC_ROOT : Holds Fresh (.stepExp S (.acc e .root) (some e))
  | stepExp_ACC_THE_some (h : Holds Fresh (.stepExp S (.acc e p) (some (.opt (some e'))))) :
      Holds Fresh (.stepExp S (.acc e (.the p)) (some e'))
  | stepExp_ACC_THE_none (h : Holds Fresh (.stepExp S (.acc e p) (some (.opt none)))) :
      Holds Fresh (.stepExp S (.acc e (.the p)) none)
  | stepExp_ACC_IDX_inb (h : Holds Fresh (.stepExp S (.acc e p) (some (.list vs)))) (hv : AllL IsVal vs)
      {n : ℕ} (hn : n < vs.length) (h' : vs[n]? = some v) :
      Holds Fresh (.stepExp S (.acc e (.idx p (.num (.nat n)))) (some v))
  | stepExp_ACC_IDX_oob (h : Holds Fresh (.stepExp S (.acc e p) (some (.list es)))) (hn : n ≥ es.length) :
      Holds Fresh (.stepExp S (.acc e (.idx p (.num (.nat n)))) none)
  | stepExp_ACC_SLICE_inb (h : Holds Fresh (.stepExp S (.acc e p) (some (.list vs)))) (hv : AllL IsVal vs)
      (hn : n + m ≤ vs.length) :
      Holds Fresh (.stepExp S (.acc e (.slice p (.num (.nat n)) (.num (.nat m))))
        (some (.list ((vs.drop n).take m))))
  | stepExp_ACC_SLICE_oob (h : Holds Fresh (.stepExp S (.acc e p) (some (.list es)))) (hn : n + m > es.length) :
      Holds Fresh (.stepExp S (.acc e (.slice p (.num (.nat n)) (.num (.nat m)))) none)
  | stepExp_ACC_DOT (h : Holds Fresh (.stepExp S (.acc e p) (some (.str t fs))))
      (hq : AllL (fun f => f.qp = some trueqpr) fs) (hv : AllL (fun f => IsVal f.e) fs)
      {n : ℕ} (hn : fs[n]? = some f) (ha : f.a = a) :
      Holds Fresh (.stepExp S (.acc e (.dot p a)) (some f.e))
  | stepExp_ACC_PROJ_good (h : Holds Fresh (.stepExp S (.acc e p) (some (.inj t m e' (some trueqpr))))) :
      Holds Fresh (.stepExp S (.acc e (.proj p m)) (some e'))
  | stepExp_ACC_PROJ_bad (h : Holds Fresh (.stepExp S (.acc e p) (some (.inj t m' e' (some trueqpr)))))
      (hm : m' ≠ m) :
      Holds Fresh (.stepExp S (.acc e (.proj p m)) none)
  | stepExp_UPD_ROOT (hv : IsVal v₁) : Holds Fresh (.stepExp S (.upd v₁ .root e₂) (some e₂))
  | stepExp_UPD_THE_some (h : Holds Fresh (.stepExp S (.acc e₁ p) (some (.opt (some v'))))) (hv : IsVal v') :
      Holds Fresh (.stepExp S (.upd e₁ (.the p) e₂) (some (.upd e₁ p (.opt (some e₂)))))
  /- DEV D6: upstream's premise is `ACC e_1 p ~> eps` (failure); the case complementary to
     `UPD-THE-some` (`OPT val'`) is `OPT eps`, as in `ACC-THE-none`. -/
  | stepExp_UPD_THE_none (h : Holds Fresh (.stepExp S (.acc e₁ p) (some (.opt none)))) :
      Holds Fresh (.stepExp S (.upd e₁ (.the p) e₂) none)
  | stepExp_UPD_IDX_inb (h : Holds Fresh (.stepExp S (.acc e₁ p) (some (.list vs)))) (hv : AllL IsVal vs)
      (hn : n < vs.length) :
      Holds Fresh (.stepExp S (.upd e₁ (.idx p (.num (.nat n))) e₂) (some (.upd e₁ p (.list (vs.set n e₂)))))
  | stepExp_UPD_IDX_outb (h : Holds Fresh (.stepExp S (.acc e₁ p) (some (.list es)))) (hn : n ≥ es.length) :
      Holds Fresh (.stepExp S (.upd e₁ (.idx p (.num (.nat n))) e₂) none)
  | stepExp_UPD_SLICE_inb (h : Holds Fresh (.stepExp S (.acc e₁ p) (some (.list vs)))) (hv : AllL IsVal vs)
      (hn : n + m ≤ vs.length) :
      Holds Fresh (.stepExp S (.upd e₁ (.slice p (.num (.nat n)) (.num (.nat m))) (.list es₂))
        (some (.upd e₁ p (.list (vs.take n ++ es₂ ++ vs.drop (n + m))))))
  | stepExp_UPD_SLICE_oob (h : Holds Fresh (.stepExp S (.acc e₁ p) (some (.list es)))) (hn : n + m > es.length) :
      Holds Fresh (.stepExp S (.upd e₁ (.slice p (.num (.nat n)) (.num (.nat m))) (.list es₂)) none)
  | stepExp_UPD_DOT (h : Holds Fresh (.stepExp S (.acc e₁ p) (some (.str t fs))))
      (hq : AllL (fun f => f.qp = some trueqpr) fs) (hv : AllL (fun f => IsVal f.e) fs)
      {n : ℕ} (hn : fs[n]? = some f) (ha : f.a = a) :
      Holds Fresh (.stepExp S (.upd e₁ (.dot p a) e₂) (some (.upd e₁ p (.str t (fs.set n (.mk a e₂ none))))))
  | stepExp_UPD_PROJ_good (h : Holds Fresh (.stepExp S (.acc e₁ p) (some (.inj t m v' (some trueqpr)))))
      (hv : IsVal v') :
      Holds Fresh (.stepExp S (.upd e₁ (.proj p m) e₂) (some (.upd e₁ p (.inj t m e₂ none))))
  | stepExp_UPD_PROJ_bad (h : Holds Fresh (.stepExp S (.acc e₁ p) (some (.inj t m' e' (some trueqpr)))))
      (hm : m' ≠ m) :
      Holds Fresh (.stepExp S (.upd e₁ (.proj p m) e₂) none)
  | stepExp_EXT : Holds Fresh (.stepExp S (.ext e₁ p e₂) (some (.upd e₁ p (.cat (.acc e₁ p) e₂))))
  /- `ITER-QUEST`: `e''*? = $transpose_(exp, e'?*)`, split into its two results. -/
  | stepExp_ITER_QUEST_none (hl : eps.length = eos.length)
      (hp : All2 (fun ep eo => ep.e = .opt eo) eps eos) (ht : transposeOpt eos = some none) :
      Holds Fresh (.stepExp S (.iter e .quest eps) (some (.opt none)))
  | stepExp_ITER_QUEST_some (hl : eps.length = eos.length)
      (hp : All2 (fun ep eo => ep.e = .opt eo) eps eos) (ht : transposeOpt eos = some (some es''))
      (hs : SubstR Fresh (.exp { exp := (eps.map (·.x)).zip es'' } e e')) :
      Holds Fresh (.stepExp S (.iter e .quest eps) (some (.opt (some e'))))
  | stepExp_ITER_PLUS (hl : eps.length = ls.length) (hp : All2 (fun ep l => ep.e = .list l) eps ls)
      (h₀ : ls[0]? = some l₀) (hn : l₀.length ≥ 1) :
      Holds Fresh (.stepExp S (.iter e .plus eps) (some (.iter e .star eps)))
  | stepExp_ITER_STAR (hl : eps.length = ls.length) (hp : All2 (fun ep l => ep.e = .list l) eps ls)
      (h₀ : ls[0]? = some l₀) (hn : l₀.length = n) (hy : Fresh y) :
      Holds Fresh (.stepExp S (.iter e .star eps) (some (.iter e (.sup y (.num (.nat n))) eps)))
  | stepExp_ITER_SUP_good (hl : eps.length = ls.length) (hp : All2 (fun ep l => ep.e = .list l) eps ls)
      (ht : transposeN n ls = some cols) (hr : res.length = n)
      (hs : ∀ i (h : i < cols.length) (h' : i < res.length),
        SubstR Fresh (.exp { exp := (eps.map (·.x)).zip cols[i] ++ [(y, .num (.nat i))] } e res[i])) :
      Holds Fresh (.stepExp S (.iter e (.sup y (.num (.nat n))) eps) (some (.list res)))
  | stepExp_ITER_SUP_bad (hl : eps.length = ls.length) (hp : All2 (fun ep l => ep.e = .list l) eps ls)
      (hb : l ∈ ls) (hn : l.length ≠ n) :
      Holds Fresh (.stepExp S (.iter e (.sup y (.num (.nat n))) eps) none)
  | stepExp_CALL_apply (h : lookupFun S x = some ⟨ps, t, cls⟩) :
      Holds Fresh (.stepExp S (.call x as) (some (.match_ as cls)))
  | stepExp_CVT_NUM_good (h : numcvt nt₂ n = some n') :
      Holds Fresh (.stepExp S (.cvt (.num n) nt₁ nt₂) (some (.num n')))
  | stepExp_CVT_NUM_bad (h : numcvt nt₂ n = none) :
      Holds Fresh (.stepExp S (.cvt (.num n) nt₁ nt₂) none)
  | stepExp_SUB_refl : Holds Fresh (.stepExp S (.sub e t t) (some e))
  | stepExp_SUB_SUB : Holds Fresh (.stepExp S (.sub (.sub e' t₁' t₂') t₁ t₂) (some (.sub e' t₁' t₂)))
  | stepExp_SUB_TUP (hl₁ : es.length = tbs₁.length) (hl₂ : es.length = tbs₂.length)
      (hl₃ : es.length = ts₁.length) (hl₄ : es.length = ts₂.length)
      (h₁ : All2 (fun tb t' => SubstR Fresh (.typ { exp := (tbs₁.map (·.x)).zip es } tb.t t')) tbs₁ ts₁)
      (h₂ : All2 (fun tb t' => SubstR Fresh (.typ { exp := (tbs₂.map (·.x)).zip es } tb.t t')) tbs₂ ts₂) :
      Holds Fresh (.stepExp S (.sub (.tup es) (.tup tbs₁) (.tup tbs₂))
        (some (.tup (List.zipWith₃ (fun e a b => .sub e a b) es ts₁ ts₂))))
  | stepExp_SUB_OPT :
      Holds Fresh (.stepExp S (.sub (.opt eo) (.iter t₁ .quest) (.iter t₂ .quest))
        (some (.opt (eo.map fun e => .sub e t₁ t₂))))
  | stepExp_SUB_LIST :
      Holds Fresh (.stepExp S (.sub (.list es) (.iter t₁ .star) (.iter t₂ .star))
        (some (.list (es.map fun e => .sub e t₁ t₂))))
  | stepExp_SUB_STR (ht₁ : t₁ = .match_ x₁ [] [.mk [] [] (.struct tfs₁)])
      (ht₂ : t₂ = .match_ x₂ [] [.mk [] [] (.struct tfs₂)])
      (hl : es.length = tfs₂.length) (hl' : es.length = tfs₁'.length)
      (hm : All2 (fun tf₂ tf₁ => tf₁ ∈ tfs₁ ∧ tf₁.a = tf₂.a) tfs₂ tfs₁') :
      Holds Fresh (.stepExp S (.sub (.str t₁ (fieldsT ats es)) t₁ t₂)
        (some (.str t₂ (List.zipWith₃ (fun tf₂ tf₁ e => .mk tf₂.a (.sub e tf₁.tp.t tf₂.tp.t) none)
          tfs₂ tfs₁' es))))
  | stepExp_SUB_INJ (ht₁ : t₁ = .match_ x₁ [] [.mk [] [] (.variant tcs₁)])
      (ht₂ : t₂ = .match_ x₂ [] [.mk [] [] (.variant tcs₂)])
      (h₁ : .mk op (.mk t₁' qp₁) ∈ tcs₁) (h₂ : .mk op (.mk t₂' qp₂) ∈ tcs₂) :
      Holds Fresh (.stepExp S (.sub (.inj t₁ op e (some trueqpr)) t₁ t₂)
        (some (.inj t₂ op (.sub e t₁' t₂') none)))
  | stepExp_MATCH_match (hl : as.length = as'.length)
      (h₁ : Holds Fresh (.stepArgmatch S qs (as.zip as') s qs' (some ams)))
      (h₂ : SubstR Fresh (.expprems s epr epr')) :
      Holds Fresh (.stepExp S (.match_ as (.mk qs as' epr :: cls))
        (some (.match_ (ams.map (·.1))
          [.mk qs' (ams.map (·.2)) epr', .mk [] (ams.map (·.1)) (.mk (.match_ as cls) [])])))
  /- DEV D7: upstream's result is `MATCH a''* WITH clause*` with `a''*` unbound; the
     arguments are unchanged by a failed match, so `a*`. -/
  | stepExp_MATCH_match_fail (hl : as.length = as'.length)
      (h : Holds Fresh (.stepArgmatch S qs (as.zip as') s [] none)) :
      Holds Fresh (.stepExp S (.match_ as (.mk qs as' (.mk e prs) :: cls)) (some (.match_ as cls)))
  /- DEV D8: upstream substitutes the guessed `s` into the clause arguments only and leaves
     `e - pr*` with the now-unquantified variables free; `$subst_expprems(s, e - pr*)` is
     used, as in `MATCH-match`. -/
  | stepExp_MATCH_guess (h₁ : Holds Fresh (.okSubst (storeenv S) s qs))
      (hl : as'.length = as''.length) (h₂ : All2 (fun a b => SubstR Fresh (.arg s a b)) as' as'')
      (h₃ : SubstR Fresh (.expprems s (.mk e prs) epr')) :
      Holds Fresh (.stepExp S (.match_ as (.mk qs as' (.mk e prs) :: cls))
        (some (.match_ as (.mk [] as'' epr' :: cls))))
  | stepExp_MATCH_true : Holds Fresh (.stepExp S (.match_ [] (.mk [] [] (.mk e []) :: cls)) (some e))
  | stepExp_MATCH_false :
      Holds Fresh (.stepExp S (.match_ [] (.mk [] [] (.mk e (.if_ (.bool false) :: prs)) :: cls))
        (some (.match_ [] cls)))
  | stepExp_UN_ctx (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.un op e) (some (.un op e')))
  | stepExp_UN_ctx_fail (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.un op e) none)
  | stepExp_BIN_ctx1 (h : Holds Fresh (.stepExp S e₁ (some e₁'))) :
      Holds Fresh (.stepExp S (.bin op e₁ e₂) (some (.bin op e₁' e₂)))
  | stepExp_BIN_ctx_fail1 (h : Holds Fresh (.stepExp S e₁ none)) : Holds Fresh (.stepExp S (.bin op e₁ e₂) none)
  /- DEV D9: upstream's result is `BIN op e_1' e_2` (copied from ctx1); `BIN op e_1 e_2'`. -/
  | stepExp_BIN_ctx2 (h : Holds Fresh (.stepExp S e₂ (some e₂'))) :
      Holds Fresh (.stepExp S (.bin op e₁ e₂) (some (.bin op e₁ e₂')))
  | stepExp_BIN_ctx_fail2 (h : Holds Fresh (.stepExp S e₂ none)) : Holds Fresh (.stepExp S (.bin op e₁ e₂) none)
  | stepExp_CMP_ctx1 (h : Holds Fresh (.stepExp S e₁ (some e₁'))) :
      Holds Fresh (.stepExp S (.cmp op e₁ e₂) (some (.cmp op e₁' e₂)))
  | stepExp_CMP_ctx_fail1 (h : Holds Fresh (.stepExp S e₁ none)) : Holds Fresh (.stepExp S (.cmp op e₁ e₂) none)
  /- DEV D9 (same typo as `BIN-ctx2`). -/
  | stepExp_CMP_ctx2 (h : Holds Fresh (.stepExp S e₂ (some e₂'))) :
      Holds Fresh (.stepExp S (.cmp op e₁ e₂) (some (.cmp op e₁ e₂')))
  | stepExp_CMP_ctx_fail2 (h : Holds Fresh (.stepExp S e₂ none)) : Holds Fresh (.stepExp S (.cmp op e₁ e₂) none)
  | stepExp_OPT_ctx (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.opt (some e)) (some (.opt (some e'))))
  | stepExp_OPT_ctx_fail (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.opt (some e)) none)
  | stepExp_LIST_ctx {n : ℕ} (hn : es[n]? = some e) (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.list es) (some (.list (es.set n e'))))
  | stepExp_LIST_ctx_fail {n : ℕ} (hn : es[n]? = some e) (h : Holds Fresh (.stepExp S e none)) :
      Holds Fresh (.stepExp S (.list es) none)
  | stepExp_TUP_ctx {n : ℕ} (hn : es[n]? = some e) (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.tup es) (some (.tup (es.set n e'))))
  | stepExp_TUP_ctx_fail {n : ℕ} (hn : es[n]? = some e) (h : Holds Fresh (.stepExp S e none)) :
      Holds Fresh (.stepExp S (.tup es) none)
  | stepExp_STR_ctx1 (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepExp S (.str t efs) (some (.str t' efs)))
  | stepExp_STR_ctx_fail1 (h : Holds Fresh (.stepTyp S t none)) : Holds Fresh (.stepExp S (.str t efs) none)
  | stepExp_STR_ctx2 {n : ℕ} (hn : efs[n]? = some ef) (h : Holds Fresh (.stepExpfield S ef (some ef'))) :
      Holds Fresh (.stepExp S (.str t efs) (some (.str t (efs.set n ef'))))
  | stepExp_STR_ctx_fail2 {n : ℕ} (hn : efs[n]? = some ef) (h : Holds Fresh (.stepExpfield S ef none)) :
      Holds Fresh (.stepExp S (.str t efs) none)
  | stepExp_INJ_ctx1 (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepExp S (.inj t m e qp) (some (.inj t' m e qp)))
  | stepExp_INJ_ctx_fail1 (h : Holds Fresh (.stepTyp S t none)) : Holds Fresh (.stepExp S (.inj t m e qp) none)
  | stepExp_INJ_ctx2 (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.inj t m e qp) (some (.inj t m e' qp)))
  | stepExp_INJ_ctx_fail2 (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.inj t m e qp) none)
  | stepExp_INJ_ctx3 (h : Holds Fresh (.stepQuantprems S qp (some qp'))) :
      Holds Fresh (.stepExp S (.inj t m e (some qp)) (some (.inj t m e (some qp'))))
  | stepExp_INJ_ctx_fail3 (h : Holds Fresh (.stepQuantprems S qp none)) :
      Holds Fresh (.stepExp S (.inj t m e (some qp)) none)
  | stepExp_LIFT_ctx (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.lift e) (some (.lift e')))
  | stepExp_LIFT_ctx_fail (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.lift e) none)
  | stepExp_LEN_ctx (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.len e) (some (.len e')))
  | stepExp_LEN_ctx_fail (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.len e) none)
  | stepExp_MEM_ctx1 (h : Holds Fresh (.stepExp S e₁ (some e₁'))) :
      Holds Fresh (.stepExp S (.mem e₁ e₂) (some (.mem e₁' e₂)))
  | stepExp_MEM_ctx_fail1 (h : Holds Fresh (.stepExp S e₁ none)) : Holds Fresh (.stepExp S (.mem e₁ e₂) none)
  | stepExp_MEM_ctx2 (h : Holds Fresh (.stepExp S e₂ (some e₂'))) :
      Holds Fresh (.stepExp S (.mem e₁ e₂) (some (.mem e₁ e₂')))
  | stepExp_MEM_ctx_fail2 (h : Holds Fresh (.stepExp S e₂ none)) : Holds Fresh (.stepExp S (.mem e₁ e₂) none)
  | stepExp_CAT_ctx1 (h : Holds Fresh (.stepExp S e₁ (some e₁'))) :
      Holds Fresh (.stepExp S (.cat e₁ e₂) (some (.cat e₁' e₂)))
  | stepExp_CAT_ctx_fail1 (h : Holds Fresh (.stepExp S e₁ none)) : Holds Fresh (.stepExp S (.cat e₁ e₂) none)
  | stepExp_CAT_ctx2 (h : Holds Fresh (.stepExp S e₂ (some e₂'))) :
      Holds Fresh (.stepExp S (.cat e₁ e₂) (some (.cat e₁ e₂')))
  | stepExp_CAT_ctx_fail2 (h : Holds Fresh (.stepExp S e₂ none)) : Holds Fresh (.stepExp S (.cat e₁ e₂) none)
  | stepExp_SEL_ctx (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.sel e n) (some (.sel e' n)))
  | stepExp_SEL_ctx_fail (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.sel e n) none)
  | stepExp_ACC_ctx1 (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.acc e p) (some (.acc e' p)))
  | stepExp_ACC_ctx_fail1 (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.acc e p) none)
  | stepExp_ACC_ctx2 (h : Holds Fresh (.stepPath S p (some p'))) :
      Holds Fresh (.stepExp S (.acc e p) (some (.acc e p')))
  | stepExp_ACC_ctx_fail2 (h : Holds Fresh (.stepPath S p none)) : Holds Fresh (.stepExp S (.acc e p) none)
  | stepExp_UPD_ctx1 (h : Holds Fresh (.stepExp S e₁ (some e₁'))) :
      Holds Fresh (.stepExp S (.upd e₁ p e₂) (some (.upd e₁' p e₂)))
  | stepExp_UPD_ctx_fail1 (h : Holds Fresh (.stepExp S e₁ none)) : Holds Fresh (.stepExp S (.upd e₁ p e₂) none)
  | stepExp_UPD_ctx2 (h : Holds Fresh (.stepPath S p (some p'))) :
      Holds Fresh (.stepExp S (.upd e₁ p e₂) (some (.upd e₁ p' e₂)))
  | stepExp_UPD_ctx_fail2 (h : Holds Fresh (.stepPath S p none)) : Holds Fresh (.stepExp S (.upd e₁ p e₂) none)
  | stepExp_UPD_ctx3 (h : Holds Fresh (.stepExp S e₂ (some e₂'))) :
      Holds Fresh (.stepExp S (.upd e₁ p e₂) (some (.upd e₁ p e₂')))
  | stepExp_UPD_ctx_fail3 (h : Holds Fresh (.stepExp S e₂ none)) : Holds Fresh (.stepExp S (.upd e₁ p e₂) none)
  | stepExp_ITER_ctx1 (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.iter e it eps) (some (.iter e' it eps)))
  | stepExp_ITER_ctx_fail1 (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.iter e it eps) none)
  | stepExp_ITER_ctx2 (h : Holds Fresh (.stepIter S it (some it'))) :
      Holds Fresh (.stepExp S (.iter e it eps) (some (.iter e it' eps)))
  | stepExp_ITER_ctx_fail2 (h : Holds Fresh (.stepIter S it none)) : Holds Fresh (.stepExp S (.iter e it eps) none)
  | stepExp_ITER_ctx3 {n : ℕ} (hn : eps[n]? = some ep) (h : Holds Fresh (.stepExppull S ep (some ep'))) :
      Holds Fresh (.stepExp S (.iter e it eps) (some (.iter e it (eps.set n ep'))))
  | stepExp_ITER_ctx_fail3 {n : ℕ} (hn : eps[n]? = some ep) (h : Holds Fresh (.stepExppull S ep none)) :
      Holds Fresh (.stepExp S (.iter e it eps) none)
  | stepExp_CALL_ctx {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a (some a'))) :
      Holds Fresh (.stepExp S (.call x as) (some (.call x (as.set n a'))))
  | stepExp_CALL_ctx_fail {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a none)) :
      Holds Fresh (.stepExp S (.call x as) none)
  | stepExp_CVT_ctx (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.cvt e nt₁ nt₂) (some (.cvt e' nt₁ nt₂)))
  | stepExp_CVT_ctx_fail (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.cvt e nt₁ nt₂) none)
  | stepExp_SUB_ctx1 (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExp S (.sub e t₁ t₂) (some (.sub e' t₁ t₂)))
  | stepExp_SUB_ctx_fail1 (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepExp S (.sub e t₁ t₂) none)
  | stepExp_SUB_ctx2 (h : Holds Fresh (.stepTyp S t₁ (some t₁'))) :
      Holds Fresh (.stepExp S (.sub e t₁ t₂) (some (.sub e t₁' t₂)))
  | stepExp_SUB_ctx_fail2 (h : Holds Fresh (.stepTyp S t₁ none)) : Holds Fresh (.stepExp S (.sub e t₁ t₂) none)
  | stepExp_SUB_ctx3 (h : Holds Fresh (.stepTyp S t₂ (some t₂'))) :
      Holds Fresh (.stepExp S (.sub e t₁ t₂) (some (.sub e t₁ t₂')))
  | stepExp_SUB_ctx_fail3 (h : Holds Fresh (.stepTyp S t₂ none)) : Holds Fresh (.stepExp S (.sub e t₁ t₂) none)
  | stepExp_MATCH_ctx1 {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a (some a'))) :
      Holds Fresh (.stepExp S (.match_ as cls) (some (.match_ (as.set n a') cls)))
  | stepExp_MATCH_ctx_fail1 {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a none)) :
      Holds Fresh (.stepExp S (.match_ as cls) none)
  | stepExp_MATCH_ctx2 {n : ℕ} (hn : cls[n]? = some c) (h : Holds Fresh (.stepClause S c (some c'))) :
      Holds Fresh (.stepExp S (.match_ as cls) (some (.match_ as (cls.set n c'))))
  | stepExp_MATCH_ctx_fail2 {n : ℕ} (hn : cls[n]? = some c) (h : Holds Fresh (.stepClause S c none)) :
      Holds Fresh (.stepExp S (.match_ as cls) none)
  | stepExpfield_ctx1 (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepExpfield S (.mk a e qp) (some (.mk a e' qp)))
  | stepExpfield_ctx_fail1 (h : Holds Fresh (.stepExp S e none)) :
      Holds Fresh (.stepExpfield S (.mk a e qp) none)
  | stepExpfield_ctx2 (h : Holds Fresh (.stepQuantprems S qp (some qp'))) :
      Holds Fresh (.stepExpfield S (.mk a e (some qp)) (some (.mk a e (some qp'))))
  | stepExpfield_ctx_fail2 (h : Holds Fresh (.stepQuantprems S qp none)) :
      Holds Fresh (.stepExpfield S (.mk a e (some qp)) none)

  -- ### Paths
  | stepPath_THE_ctx (h : Holds Fresh (.stepPath S p (some p'))) :
      Holds Fresh (.stepPath S (.the p) (some (.the p')))
  | stepPath_THE_ctx_fail (h : Holds Fresh (.stepPath S p none)) : Holds Fresh (.stepPath S (.the p) none)
  | stepPath_IDX_ctx1 (h : Holds Fresh (.stepPath S p (some p'))) :
      Holds Fresh (.stepPath S (.idx p e) (some (.idx p' e)))
  | stepPath_IDX_ctx_fail1 (h : Holds Fresh (.stepPath S p none)) : Holds Fresh (.stepPath S (.idx p e) none)
  | stepPath_IDX_ctx2 (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepPath S (.idx p e) (some (.idx p e')))
  | stepPath_IDX_ctx_fail2 (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepPath S (.idx p e) none)
  | stepPath_SLICE_ctx1 (h : Holds Fresh (.stepPath S p (some p'))) :
      Holds Fresh (.stepPath S (.slice p e₁ e₂) (some (.slice p' e₁ e₂)))
  | stepPath_SLICE_ctx_fail1 (h : Holds Fresh (.stepPath S p none)) :
      Holds Fresh (.stepPath S (.slice p e₁ e₂) none)
  | stepPath_SLICE_ctx2 (h : Holds Fresh (.stepExp S e₁ (some e₁'))) :
      Holds Fresh (.stepPath S (.slice p e₁ e₂) (some (.slice p e₁' e₂)))
  | stepPath_SLICE_ctx_fail2 (h : Holds Fresh (.stepExp S e₁ none)) :
      Holds Fresh (.stepPath S (.slice p e₁ e₂) none)
  | stepPath_SLICE_ctx3 (h : Holds Fresh (.stepExp S e₂ (some e₂'))) :
      Holds Fresh (.stepPath S (.slice p e₁ e₂) (some (.slice p e₁ e₂')))
  | stepPath_SLICE_ctx_fail3 (h : Holds Fresh (.stepExp S e₂ none)) :
      Holds Fresh (.stepPath S (.slice p e₁ e₂) none)
  | stepPath_DOT_ctx (h : Holds Fresh (.stepPath S p (some p'))) :
      Holds Fresh (.stepPath S (.dot p a) (some (.dot p' a)))
  | stepPath_DOT_ctx_fail (h : Holds Fresh (.stepPath S p none)) : Holds Fresh (.stepPath S (.dot p a) none)
  | stepPath_PROJ_ctx (h : Holds Fresh (.stepPath S p (some p'))) :
      Holds Fresh (.stepPath S (.proj p m) (some (.proj p' m)))
  | stepPath_PROJ_ctx_fail (h : Holds Fresh (.stepPath S p none)) : Holds Fresh (.stepPath S (.proj p m) none)

  -- ### Matches
  | stepArgmatch_plain (h : Holds Fresh (.stepArgmatchPlain S ams (some ams'))) :
      Holds Fresh (.stepArgmatch S qs ams {} qs (some ams'))
  /- GAP G1: no upstream rule turns a failed plain match into a failed `Step_argmatch`, so a
     clause whose pattern does not match could never be skipped. -/
  | stepArgmatch_plain_fail (h : Holds Fresh (.stepArgmatchPlain S ams none)) :
      Holds Fresh (.stepArgmatch S qs ams {} [] none)
  | stepArgmatch_ctx (h : Holds Fresh (.stepArgmatch S qs [am] s qs' (some ams')))
      (hl : qs₂.length = qs₂'.length) (h₁ : All2 (fun a b => SubstR Fresh (.param s a b)) qs₂ qs₂')
      (hl' : ams₂.length = ams₂'.length)
      (h₂ : All2 (fun a b => SubstR Fresh (.arg s a.1 b.1)) ams₂ ams₂')
      (h₃ : All2 (fun a b => SubstR Fresh (.arg s a.2 b.2)) ams₂ ams₂') :
      Holds Fresh (.stepArgmatch S (qs₁ ++ qs ++ qs₂) (ams₁ ++ am :: ams₂) s
        (qs₁ ++ qs' ++ qs₂') (some (ams₁ ++ ams' ++ ams₂')))
  | stepArgmatch_ctx_fail (h : Holds Fresh (.stepArgmatch S qs [am] s [] none)) :
      Holds Fresh (.stepArgmatch S (qs₁ ++ qs ++ qs₂) (ams₁ ++ am :: ams₂) s [] none)
  | stepArgmatch_TYP :
      Holds Fresh (.stepArgmatch S [.typ x] [(.typ t, .typ (.var x []))] { typ := [(x, t)] } [] (some []))
  | stepArgmatch_EXP :
      Holds Fresh (.stepArgmatch S [.exp x t] [(.exp e, .exp (.var x))] { exp := [(x, e)] } [] (some []))
  | stepArgmatch_FUN :
      Holds Fresh (.stepArgmatch S [.fun_ x ps t] [(.fun_ y, .fun_ x)] { fun_ := [(x, y)] } [] (some []))
  | stepArgmatch_GRAM :
      Holds Fresh (.stepArgmatch S [.gram x ps t] [(.gram g, .gram (.var x []))] { gram := [(x, g)] } [] (some []))
  | stepArgmatch_EXP_exp (h : Holds Fresh (.stepExpmatch S qs [(e, e')] s qs' (some ems))) :
      Holds Fresh (.stepArgmatch S qs [(.exp e, .exp e')] s qs' (some (ems.map fun m => (.exp m.1, .exp m.2))))
  | stepArgmatch_EXP_fail (h : Holds Fresh (.stepExpmatch S qs [(e, e')] s [] none)) :
      Holds Fresh (.stepArgmatch S qs [(.exp e, .exp e')] s [] none)
  | stepArgmatchPlain_ctx1 (h : Holds Fresh (.stepArg S a (some a''))) :
      Holds Fresh (.stepArgmatchPlain S [(a, a')] (some [(a'', a')]))
  | stepArgmatchPlain_ctx_fail1 (h : Holds Fresh (.stepArg S a none)) :
      Holds Fresh (.stepArgmatchPlain S [(a, a')] none)
  | stepArgmatchPlain_ctx2 (h : Holds Fresh (.stepArg S a' (some a''))) :
      Holds Fresh (.stepArgmatchPlain S [(a, a')] (some [(a, a'')]))
  | stepArgmatchPlain_ctx_fail2 (h : Holds Fresh (.stepArg S a' none)) :
      Holds Fresh (.stepArgmatchPlain S [(a, a')] none)
  | stepExpmatch_plain (h : Holds Fresh (.stepExpmatchPlain S ems (some ems'))) :
      Holds Fresh (.stepExpmatch S qs ems {} qs (some ems'))
  /- GAP G1 (same as for `Step_argmatch`). -/
  | stepExpmatch_plain_fail (h : Holds Fresh (.stepExpmatchPlain S ems none)) :
      Holds Fresh (.stepExpmatch S qs ems {} [] none)
  | stepExpmatch_ctx (h : Holds Fresh (.stepExpmatch S qs [emᵢ] s qs' (some ems')))
      (hl : qs₂.length = qs₂'.length) (h₁ : All2 (fun a b => SubstR Fresh (.param s a b)) qs₂ qs₂')
      (hl' : ems₂.length = ems₂'.length)
      (h₂ : All2 (fun a b => SubstR Fresh (.exp s a.1 b.1)) ems₂ ems₂')
      (h₃ : All2 (fun a b => SubstR Fresh (.exp s a.2 b.2)) ems₂ ems₂') :
      Holds Fresh (.stepExpmatch S (qs₁ ++ qs ++ qs₂) (ems₁ ++ emᵢ :: ems₂) s
        (qs₁ ++ qs' ++ qs₂') (some (ems₁ ++ ems' ++ ems₂')))
  | stepExpmatch_ctx_fail (h : Holds Fresh (.stepExpmatch S qs [emᵢ] s [] none)) :
      Holds Fresh (.stepExpmatch S (qs₁ ++ qs ++ qs₂) (ems₁ ++ emᵢ :: ems₂) s [] none)
  /- `ITER-QUEST`, split by whether the value is `OPT (e)` or `OPT eps`. -/
  | stepExpmatch_ITER_QUEST_some (hl : xs'.length = eps.length) (hf : AllL Fresh xs')
      (hs : SubstR Fresh (.exp { exp := (eps.map (·.x)).zip (xs'.map .var) } e' e'')) :
      Holds Fresh (.stepExpmatch S qs [(.opt (some e), .iter e' .quest eps)] {}
        (List.zipWith (fun x' ep => .exp x' ep.t) xs' eps ++ qs)
        (some ((e, e'') :: List.zipWith (fun x' ep => (.opt (some (.var x')), ep.e)) xs' eps)))
  | stepExpmatch_ITER_QUEST_none :
      Holds Fresh (.stepExpmatch S qs [(.opt none, .iter e' .quest eps)] {}
        qs (some (eps.map fun ep => (.opt none, ep.e))))
  | stepExpmatch_ITER_SUP (hn : es.length = n) (hl : xss'.length = n)
      (hk : AllL (fun xs' => xs'.length = eps.length) xss') (hf : AllL (AllL Fresh) xss')
      (hr : es''.length = n)
      (hs : ∀ i (h : i < xss'.length) (h' : i < es''.length),
        SubstR Fresh (.exp { exp := [(y, .num (.nat i))] ++ (eps.map (·.x)).zip (xss'[i].map .var) } e' es''[i])) :
      Holds Fresh (.stepExpmatch S qs [(.list es, .iter e' (.sup y eₙ) eps)] {}
        (concat (xss'.map fun xs' => List.zipWith (fun x' ep => .exp x' ep.t) xs' eps) ++ qs)
        (some (es.zip es'' ++ [(.num (.nat n), eₙ)] ++
          eps.mapIdx fun j ep => (.list (xss'.map fun xs' => .var (xs'.getD j "")), ep.e))))
  | stepExpmatchPlain_ctx1 (h : Holds Fresh (.stepExp S e (some e''))) :
      Holds Fresh (.stepExpmatchPlain S [(e, e')] (some [(e'', e')]))
  | stepExpmatchPlain_ctx_fail1 (h : Holds Fresh (.stepExp S e none)) :
      Holds Fresh (.stepExpmatchPlain S [(e, e')] none)
  /- DEV D10: upstream's result is `e' / e''`; `e / e''` (the value side is unchanged). -/
  | stepExpmatchPlain_ctx2 (h : Holds Fresh (.stepExp S e' (some e''))) :
      Holds Fresh (.stepExpmatchPlain S [(e, e')] (some [(e, e'')]))
  | stepExpmatchPlain_ctx_fail2 (h : Holds Fresh (.stepExp S e' none)) :
      Holds Fresh (.stepExpmatchPlain S [(e, e')] none)
  /- DEV D11: upstream writes `val / val ~> eps`, which by the encoding of every other rule
     is a failed match; a value matches itself, so `(eps)`. -/
  | stepExpmatchPlain_eq (hv : IsVal v) : Holds Fresh (.stepExpmatchPlain S [(v, v)] (some []))
  /- GAP G2: no upstream rule fails a match of two different values (e.g. `NAT 2 / NAT 0`). -/
  | stepExpmatchPlain_neq (hv₁ : IsVal v₁) (hv₂ : IsVal v₂) (h : v₁ ≠ v₂) :
      Holds Fresh (.stepExpmatchPlain S [(v₁, v₂)] none)
  | stepExpmatchPlain_UN_PLUS_good (h : ¬ isneg n) :
      Holds Fresh (.stepExpmatchPlain S [(.num n, .un (.num .plus) e)] (some [(.num n, e)]))
  | stepExpmatchPlain_UN_PLUS_bad (h : isneg n) :
      Holds Fresh (.stepExpmatchPlain S [(.num n, .un (.num .plus) e)] none)
  | stepExpmatchPlain_UN_MINUS_good (h : isneg n) (h' : numun .minus n = some n') :
      Holds Fresh (.stepExpmatchPlain S [(.num n, .un (.num .minus) e)] (some [(.num n', e)]))
  | stepExpmatchPlain_UN_MINUS_bad (h : ¬ isneg n) :
      Holds Fresh (.stepExpmatchPlain S [(.num n, .un (.num .minus) e)] none)
  | stepExpmatchPlain_CVT_good (h : numcvt nt₁ n = some n') :
      Holds Fresh (.stepExpmatchPlain S [(.num n, .cvt e nt₁ nt₂)] (some [(.num n', e)]))
  | stepExpmatchPlain_CVT_bad (h : numcvt nt₁ n = none) :
      Holds Fresh (.stepExpmatchPlain S [(.num n, .cvt e nt₁ nt₂)] none)
  | stepExpmatchPlain_TUP (hl : es.length = es'.length) :
      Holds Fresh (.stepExpmatchPlain S [(.tup es, .tup es')] (some (es.zip es')))
  | stepExpmatchPlain_INJ_good (h : op = op') :
      Holds Fresh (.stepExpmatchPlain S [(.inj t op e (some trueqpr), .inj t' op' e' qp)] (some [(e, e')]))
  | stepExpmatchPlain_INJ_bad (h : op ≠ op') :
      Holds Fresh (.stepExpmatchPlain S [(.inj t op e (some trueqpr), .inj t' op' e' qp)] none)
  | stepExpmatchPlain_OPT_good_none : Holds Fresh (.stepExpmatchPlain S [(.opt none, .opt none)] (some []))
  | stepExpmatchPlain_OPT_good_some :
      Holds Fresh (.stepExpmatchPlain S [(.opt (some e), .opt (some e'))] (some [(e, e')]))
  | stepExpmatchPlain_OPT_bad (h : eo.isSome ≠ eo'.isSome) :
      Holds Fresh (.stepExpmatchPlain S [(.opt eo, .opt eo')] none)
  | stepExpmatchPlain_LIST_good (hl : es.length = es'.length) :
      Holds Fresh (.stepExpmatchPlain S [(.list es, .list es')] (some (es.zip es')))
  | stepExpmatchPlain_LIST_bad (hl : es.length ≠ es'.length) :
      Holds Fresh (.stepExpmatchPlain S [(.list es, .list es')] none)
  | stepExpmatchPlain_LIFT_good (hl : es.length ≤ 1) :
      Holds Fresh (.stepExpmatchPlain S [(.list es, .lift e')] (some [(.opt es.head?, e')]))
  | stepExpmatchPlain_LIFT_bad (hl : es.length > 1) :
      Holds Fresh (.stepExpmatchPlain S [(.list es, .lift e')] none)
  | stepExpmatchPlain_CAT_left_good (hl : es₁.length = es₁'.length) :
      Holds Fresh (.stepExpmatchPlain S [(.list (es₁ ++ es₂), .cat (.list es₁') e₂')]
        (some [(.list es₁, .list es₁'), (.list es₂, e₂')]))
  | stepExpmatchPlain_CAT_left_bad (hl : es.length < es₁'.length) :
      Holds Fresh (.stepExpmatchPlain S [(.list es, .cat (.list es₁') e₂')] none)
  | stepExpmatchPlain_CAT_right_good (hl : es₂.length = es₂'.length) :
      Holds Fresh (.stepExpmatchPlain S [(.list (es₁ ++ es₂), .cat e₁' (.list es₂'))]
        (some [(.list es₁, e₁'), (.list es₂, .list es₂')]))
  | stepExpmatchPlain_CAT_right_bad (hl : es.length < es₂'.length) :
      Holds Fresh (.stepExpmatchPlain S [(.list es, .cat e₁' (.list es₂'))] none)
  | stepExpmatchPlain_STR (hl : efs'.length = es.length)
      (hm : All2 (fun ef' e => ExpField.mk ef'.a e (some trueqpr) ∈ efs) efs' es) :
      Holds Fresh (.stepExpmatchPlain S [(.str t efs, .str t' efs')] (some (es.zip (efs'.map (·.e)))))
  | stepExpmatchPlain_ITER_PLUS_good (hl : es.length ≥ 1) :
      Holds Fresh (.stepExpmatchPlain S [(.list es, .iter e' .plus eps)] (some [(.list es, .iter e' .star eps)]))
  | stepExpmatchPlain_ITER_PLUS_bad :
      Holds Fresh (.stepExpmatchPlain S [(.list [], .iter e' .plus eps)] none)
  | stepExpmatchPlain_ITER_STAR (hn : es.length = n) (hy : Fresh y) :
      Holds Fresh (.stepExpmatchPlain S [(.list es, .iter e' .star eps)]
        (some [(.list es, .iter e' (.sup y (.num (.nat n))) eps)]))
  | stepExpmatchPlain_SUB_SUB (h : Holds Fresh (.subTyp (storeenv S) t₁ t₁')) :
      Holds Fresh (.stepExpmatchPlain S [(.sub e t₁ t₂, .sub e' t₁' t₂')] (some [(.sub e t₁ t₁', e')]))
  /- GAP G3: upstream `Step_expmatch_plain/SUB-TUP` is not transcribed: its right-hand side
     uses the pattern `e'` inside the iteration `^n` and `SEL e i` with an iterated `e`,
     and no reading is evident. -/

  -- ### Arguments and parameters
  | eqArg (h₁ : Holds Fresh (.reduceArg S a₁ (some a'))) (h₂ : Holds Fresh (.reduceArg S a₂ (some a'))) :
      Holds Fresh (.eqArg S a₁ a₂)
  | reduceArg_refl : Holds Fresh (.reduceArg S a (some a))
  | reduceArg_step (h₁ : Holds Fresh (.stepArg S a (some a'))) (h₂ : Holds Fresh (.reduceArg S a' r)) :
      Holds Fresh (.reduceArg S a r)
  | stepArg_EXP_ctx (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepArg S (.exp e) (some (.exp e')))
  | stepArg_EXP_ctx_fail (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepArg S (.exp e) none)
  | stepArg_TYP_ctx (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepArg S (.typ t) (some (.typ t')))
  | stepArg_TYP_ctx_fail (h : Holds Fresh (.stepTyp S t none)) : Holds Fresh (.stepArg S (.typ t) none)
  | reduceParam_refl : Holds Fresh (.reduceParam S p (some p))
  | reduceParam_step (h₁ : Holds Fresh (.stepParam S p (some p'))) (h₂ : Holds Fresh (.reduceParam S p' r)) :
      Holds Fresh (.reduceParam S p r)
  | stepParam_EXP_ctx (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepParam S (.exp x t) (some (.exp x t')))
  | stepParam_EXP_ctx_fail (h : Holds Fresh (.stepTyp S t none)) : Holds Fresh (.stepParam S (.exp x t) none)
  /- DEV D12: upstream's result has the unbound `t'`; the type is unchanged, so `t`. -/
  | stepParam_FUN_ctx1 {n : ℕ} (hn : ps[n]? = some p) (h : Holds Fresh (.stepParam S p (some p'))) :
      Holds Fresh (.stepParam S (.fun_ x ps t) (some (.fun_ x (ps.set n p') t)))
  | stepParam_FUN_ctx_fail1 {n : ℕ} (hn : ps[n]? = some p) (h : Holds Fresh (.stepParam S p none)) :
      Holds Fresh (.stepParam S (.fun_ x ps t) none)
  | stepParam_FUN_ctx2 (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepParam S (.fun_ x ps t) (some (.fun_ x ps t')))
  | stepParam_FUN_ctx_fail2 (h : Holds Fresh (.stepTyp S t none)) : Holds Fresh (.stepParam S (.fun_ x ps t) none)
  /- DEV D12 (same as `FUN-ctx1`). -/
  | stepParam_GRAM_ctx1 {n : ℕ} (hn : ps[n]? = some p) (h : Holds Fresh (.stepParam S p (some p'))) :
      Holds Fresh (.stepParam S (.gram x ps t) (some (.gram x (ps.set n p') t)))
  -- upstream names the parameter-failure rule `GRAM-ctx-fail2` and the type-failure rule
  -- `FGRAM-ctx-fail2`; the names are kept.
  | stepParam_GRAM_ctx_fail2 {n : ℕ} (hn : ps[n]? = some p) (h : Holds Fresh (.stepParam S p none)) :
      Holds Fresh (.stepParam S (.gram x ps t) none)
  | stepParam_GRAM_ctx2 (h : Holds Fresh (.stepTyp S t (some t'))) :
      Holds Fresh (.stepParam S (.gram x ps t) (some (.gram x ps t')))
  | stepParam_FGRAM_ctx_fail2 (h : Holds Fresh (.stepTyp S t none)) : Holds Fresh (.stepParam S (.gram x ps t) none)

  -- ### Premises
  | eqPrems (h₁ : Holds Fresh (.reducePrems S prs₁ (some prs'))) (h₂ : Holds Fresh (.reducePrems S prs₂ (some prs'))) :
      Holds Fresh (.eqPrems S prs₁ prs₂)
  | reducePrems_refl : Holds Fresh (.reducePrems S prs (some prs))
  | reducePrems_step (h₁ : Holds Fresh (.stepPrems S prs s (some prs'))) (h₂ : Holds Fresh (.reducePrems S prs' r)) :
      Holds Fresh (.reducePrems S prs r)
  | stepPrems_ctx (h : Holds Fresh (.stepPrems S [pr] s (some prs')))
      (hr : SubstR Fresh (.refreshPrems prs₂ prs₂' s'))
      (hl : prs₂'.length = prs₂''.length) (hs : All2 (fun a b => SubstR Fresh (.prem s a b)) prs₂' prs₂'') :
      Holds Fresh (.stepPrems S (prs₁ ++ pr :: prs₂) (s ++ s') (some (prs₁ ++ prs' ++ prs₂'')))
  | stepPrems_ctx_fail (h : Holds Fresh (.stepPrems S [pr] s none)) :
      Holds Fresh (.stepPrems S (prs₁ ++ pr :: prs₂) s none)
  /- DEV D13: upstream guesses `s` for the rule's quantifiers but substitutes it only into the
     conclusion `e'`, leaving the premises `pr'*` with free quantified variables;
     `$subst_prem(s, pr')*` is used. -/
  | stepPrems_REL (hd : lookupRel S x = some ⟨ps, t, ruls⟩)
      (ha : SubstR Fresh (.argsForParams as ps s₀))
      (hl : ruls.length = ruls'.length) (hrs : All2 (fun a b => SubstR Fresh (.rule s₀ a b)) ruls ruls')
      (hm : Rul.mk qs (.mk e' prs) ∈ ruls')
      (hok : Holds Fresh (.okSubst (storeenv S) s qs))
      (hr : SubstR Fresh (.refreshPrems prs prs' s'))
      (hl' : prs'.length = prs''.length) (hp : All2 (fun a b => SubstR Fresh (.prem s a b)) prs' prs'')
      (he : SubstR Fresh (.exp (s ++ s') e' e'')) :
      Holds Fresh (.stepPrems S [.rel x as e] {} (some (prs'' ++ [.if_ (.cmp (.poly .eq) e'' e)])))
  | stepPrems_IF_true : Holds Fresh (.stepPrems S [.if_ (.bool true)] {} (some []))
  | stepPrems_ELSE : Holds Fresh (.stepPrems S [.else_] {} (some [.if_ (.bool true)]))
  | stepPrems_LET_good (hl : xs.length = ts.length) :
      Holds Fresh (.stepPrems S [.let_ (List.zipWith .exp xs ts) e₁ e₂]
        { exp := xs.map fun x =>
            (x, .match_ [.exp e₂] [.mk (List.zipWith .exp xs ts) [.exp e₁] (.mk (.var x) [])]) }
        (some []))
  | stepPrems_LET_bad (hl : xs.length = ts.length) :
      Holds Fresh (.stepPrems S [.let_ (List.zipWith .exp xs ts) e₁ e₂]
        { exp := xs.map fun x => (x, .match_ [.exp e₂] []) } none)
  | stepPrems_NOT_true : Holds Fresh (.stepPrems S [.not (.if_ (.bool true))] {} (some [.if_ (.bool false)]))
  | stepPrems_NOT_false : Holds Fresh (.stepPrems S [.not (.if_ (.bool false))] {} (some [.if_ (.bool true)]))
  /- `ITER-QUEST-good`, split by whether all pulled options are `OPT (e)` or all `OPT eps`. -/
  | stepPrems_ITER_QUEST_good_some (hl : eps.length = es₁.length)
      (hp : All2 (fun ep e => ep.e = .opt (some e)) eps es₁) (hne : eps ≠ [])
      (hr : SubstR Fresh (.refreshPrem pr pr' s'))
      (hs : SubstR Fresh (.prem { exp := (eps.map (·.x)).zip es₁ } pr' pr''))
      (hl' : eqs.length = es₂.length) (he : All2 (fun eq e => SubstR Fresh (.exp s' eq.e e)) eqs es₂) :
      Holds Fresh (.stepPrems S [.iter pr .quest eps eqs]
        { exp := List.zipWith (fun eq e => (eq.x, .opt (some e))) eqs es₂ } (some [pr'']))
  | stepPrems_ITER_QUEST_good_none (hp : AllL (fun ep => ep.e = .opt none) eps) (hne : eps ≠ []) :
      Holds Fresh (.stepPrems S [.iter pr .quest eps eqs]
        { exp := eqs.map fun eq => (eq.x, .opt none) } (some []))
  | stepPrems_ITER_QUEST_bad (hl : eps.length = eos.length)
      (hp : All2 (fun ep eo => ep.e = .opt eo) eps eos) (h₀ : eos[0]? = some eo₀)
      {i : ℕ} (hi : eos[i]? = some eoᵢ) (hd : eoᵢ.isSome ≠ eo₀.isSome) :
      Holds Fresh (.stepPrems S [.iter pr .quest eps eqs] {} none)
  | stepPrems_ITER_PLUS (hl : eps.length = ls.length) (hp : All2 (fun ep l => ep.e = .list l) eps ls)
      (h₀ : ls[0]? = some l₀) (hn : l₀.length ≥ 1) :
      Holds Fresh (.stepPrems S [.iter pr .plus eps eqs] {} (some [.iter pr .star eps eqs]))
  | stepPrems_ITER_STAR (hl : eps.length = ls.length) (hp : All2 (fun ep l => ep.e = .list l) eps ls)
      (h₀ : ls[0]? = some l₀) (hy : Fresh y) :
      Holds Fresh (.stepPrems S [.iter pr .star eps eqs] {}
        (some [.iter pr (.sup y (.num (.nat l₀.length))) eps eqs]))
  /- DEV D14: upstream's pushes are `(e_2 -> x_2 : t_1)*`, reusing the pulls' `t_1*`; the
     push types are unconstrained here (as in `ITER-QUEST-good`). -/
  | stepPrems_ITER_SUP_good {prs' prs'' : List Prem} {ss' : List Subst} {e2s : List (List Exp)}
      (hl : eps.length = ls.length) (hp : All2 (fun ep l => ep.e = .list l) eps ls)
      (ht : transposeN n ls = some cols)
      (hn₁ : prs'.length = n) (hn₂ : ss'.length = n) (hn₃ : prs''.length = n) (hn₄ : e2s.length = eqs.length)
      (hr : ∀ i (h : i < prs'.length) (h' : i < ss'.length), SubstR Fresh (.refreshPrem pr prs'[i] ss'[i]))
      (hs : ∀ i (h : i < cols.length) (h' : i < prs'.length) (h'' : i < prs''.length),
        SubstR Fresh (.prem { exp := (eps.map (·.x)).zip cols[i] ++ [(y, .num (.nat i))] } prs'[i] prs''[i]))
      (hk : AllL (fun es => es.length = n) e2s)
      (he : ∀ j i (h : j < eqs.length) (h' : j < e2s.length) (hi : i < ss'.length) (hi' : i < e2s[j].length),
        SubstR Fresh (.exp ss'[i] eqs[j].e e2s[j][i])) :
      Holds Fresh (.stepPrems S [.iter pr (.sup y (.num (.nat n))) eps eqs]
        { exp := List.zipWith (fun eq es => (eq.x, .list es)) eqs e2s } (some prs''))
  | stepPrems_ITER_SUP_bad (hl : eps.length = ls.length) (hp : All2 (fun ep l => ep.e = .list l) eps ls)
      (hb : l ∈ ls) (hn : l.length ≠ n) :
      Holds Fresh (.stepPrems S [.iter pr (.sup y (.num (.nat n))) eps eqs] {} none)
  | stepPrems_IF_ctx (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepPrems S [.if_ e] {} (some [.if_ e']))
  | stepPrems_IF_ctx_fail (h : Holds Fresh (.stepExp S e none)) : Holds Fresh (.stepPrems S [.if_ e] {} none)
  | stepPrems_LET_ctx1 {n : ℕ} (hn : qs[n]? = some q) (h : Holds Fresh (.stepParam S q (some q'))) :
      Holds Fresh (.stepPrems S [.let_ qs e₁ e₂] {} (some [.let_ (qs.set n q') e₁ e₂]))
  | stepPrems_LET_ctx_fail1 {n : ℕ} (hn : qs[n]? = some q) (h : Holds Fresh (.stepParam S q none)) :
      Holds Fresh (.stepPrems S [.let_ qs e₁ e₂] {} none)
  | stepPrems_LET_ctx2 (h : Holds Fresh (.stepExp S e₁ (some e₁'))) :
      Holds Fresh (.stepPrems S [.let_ qs e₁ e₂] {} (some [.let_ qs e₁' e₂]))
  /- DEV D15: upstream's premise steps `e_2` (copied from ctx3); `e_1`. -/
  | stepPrems_LET_ctx_fail2 (h : Holds Fresh (.stepExp S e₁ none)) :
      Holds Fresh (.stepPrems S [.let_ qs e₁ e₂] {} none)
  | stepPrems_LET_ctx3 (h : Holds Fresh (.stepExp S e₂ (some e₂'))) :
      Holds Fresh (.stepPrems S [.let_ qs e₁ e₂] {} (some [.let_ qs e₁ e₂']))
  | stepPrems_LET_ctx_fail3 (h : Holds Fresh (.stepExp S e₂ none)) :
      Holds Fresh (.stepPrems S [.let_ qs e₁ e₂] {} none)
  | stepPrems_NOT_ctx (h : Holds Fresh (.stepPrems S [pr] s (some [pr']))) :
      Holds Fresh (.stepPrems S [.not pr] {} (some [.not pr']))
  | stepPrems_NOT_ctx_fail (h : Holds Fresh (.stepPrems S [pr] s none)) :
      Holds Fresh (.stepPrems S [.not pr] {} none)
  | stepPrems_ITER_ctx1 (h : Holds Fresh (.stepPrems S [pr] s (some [pr'])))
      (hl : eqs.length = eqs'.length) (hs : All2 (fun a b => SubstR Fresh (.exppush s a b)) eqs eqs') :
      Holds Fresh (.stepPrems S [.iter pr it eps eqs] {} (some [.iter pr' it eps eqs']))
  | stepPrems_ITER_ctx_fail1 (h : Holds Fresh (.stepPrems S [pr] s none)) :
      Holds Fresh (.stepPrems S [.iter pr it eps eqs] {} none)
  | stepPrems_ITER_ctx2 (h : Holds Fresh (.stepIter S it (some it'))) :
      Holds Fresh (.stepPrems S [.iter pr it eps eqs] {} (some [.iter pr it' eps eqs]))
  | stepPrems_ITER_ctx_fail2 (h : Holds Fresh (.stepIter S it none)) :
      Holds Fresh (.stepPrems S [.iter pr it eps eqs] {} none)
  | stepPrems_ITER_ctx3 {n : ℕ} (hn : eps[n]? = some ep) (h : Holds Fresh (.stepExppull S ep (some ep'))) :
      Holds Fresh (.stepPrems S [.iter pr it eps eqs] {} (some [.iter pr it (eps.set n ep') eqs]))
  | stepPrems_ITER_ctx_fail3 {n : ℕ} (hn : eps[n]? = some ep) (h : Holds Fresh (.stepExppull S ep none)) :
      Holds Fresh (.stepPrems S [.iter pr it eps eqs] {} none)
  | stepPrems_ITER_ctx4 {n : ℕ} (hn : eqs[n]? = some eq) (h : Holds Fresh (.stepExppush S eq (some eq'))) :
      Holds Fresh (.stepPrems S [.iter pr it eps eqs] {} (some [.iter pr it eps (eqs.set n eq')]))
  | stepPrems_ITER_ctx_fail4 {n : ℕ} (hn : eqs[n]? = some eq) (h : Holds Fresh (.stepExppush S eq none)) :
      Holds Fresh (.stepPrems S [.iter pr it eps eqs] {} none)
  | stepQuantprems_guess (h₁ : Holds Fresh (.okSubst (storeenv S) s qs))
      (h₂ : SubstR Fresh (.refreshPrems prs prs' s'))
      (hl : prs'.length = prs''.length) (h₃ : All2 (fun a b => SubstR Fresh (.prem s a b)) prs' prs'') :
      Holds Fresh (.stepQuantprems S (.mk qs prs) (some (.mk [] prs'')))
  | stepQuantprems_ctx (h : Holds Fresh (.stepPrems S prs s (some prs'))) :
      Holds Fresh (.stepQuantprems S (.mk qs prs) (some (.mk qs prs')))
  | stepQuantprems_ctx_fail (h : Holds Fresh (.stepPrems S prs s none)) :
      Holds Fresh (.stepQuantprems S (.mk qs prs) none)

  -- ### Definitions
  | stepInst_INST_ctx1 {n : ℕ} (hn : qs[n]? = some q) (h : Holds Fresh (.stepParam S q (some q'))) :
      Holds Fresh (.stepInst S (.mk qs as dt) (some (.mk (qs.set n q') as dt)))
  | stepInst_INST_ctx_fail1 {n : ℕ} (hn : qs[n]? = some q) (h : Holds Fresh (.stepParam S q none)) :
      Holds Fresh (.stepInst S (.mk qs as dt) none)
  | stepInst_INST_ctx2 {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a (some a'))) :
      Holds Fresh (.stepInst S (.mk qs as dt) (some (.mk qs (as.set n a') dt)))
  | stepInst_INST_ctx_fail2 {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a none)) :
      Holds Fresh (.stepInst S (.mk qs as dt) none)
  | stepClause_CLAUSE_ctx1 {n : ℕ} (hn : qs[n]? = some q) (h : Holds Fresh (.stepParam S q (some q'))) :
      Holds Fresh (.stepClause S (.mk qs as epr) (some (.mk (qs.set n q') as epr)))
  | stepClause_CLAUSE_ctx_fail1 {n : ℕ} (hn : qs[n]? = some q) (h : Holds Fresh (.stepParam S q none)) :
      Holds Fresh (.stepClause S (.mk qs as epr) none)
  | stepClause_CLAUSE_ctx2 {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a (some a'))) :
      Holds Fresh (.stepClause S (.mk qs as epr) (some (.mk qs (as.set n a') epr)))
  | stepClause_CLAUSE_ctx_fail2 {n : ℕ} (hn : as[n]? = some a) (h : Holds Fresh (.stepArg S a none)) :
      Holds Fresh (.stepClause S (.mk qs as epr) none)
  | stepClause_CLAUSE_ctx3 (h : Holds Fresh (.stepExp S e (some e'))) :
      Holds Fresh (.stepClause S (.mk qs as (.mk e prs)) (some (.mk qs as (.mk e' prs))))
  | stepClause_CLAUSE_ctx_fail3 (h : Holds Fresh (.stepExp S e none)) :
      Holds Fresh (.stepClause S (.mk qs as (.mk e prs)) none)
  | stepClause_CLAUSE_ctx4 (h₁ : Holds Fresh (.stepPrems S prs s (some prs'))) (h₂ : SubstR Fresh (.exp s e e')) :
      Holds Fresh (.stepClause S (.mk qs as (.mk e prs)) (some (.mk qs as (.mk e' prs'))))
  | stepClause_CLAUSE_ctx_fail4 (h : Holds Fresh (.stepPrems S prs s none)) :
      Holds Fresh (.stepClause S (.mk qs as (.mk e prs)) none)

  -- ### 6-typing: classification and subtyping
  | catableTyp_ITER (h : Holds Fresh (.expandTyp E.store t (.alias_ (.iter t' it)))) :
      Holds Fresh (.catableTyp E t)
  | catableTyp_STRUCT (h : Holds Fresh (.expandTyp E.store t (.struct tfs)))
      (hc : AllL (fun tf => Holds Fresh (.catableTyp E tf.tp.t)) tfs) :
      Holds Fresh (.catableTyp E t)
  | subNumtyp_nat : Holds Fresh (.subNumtyp .nat .int)
  | subNumtyp_int : Holds Fresh (.subNumtyp .int .rat)
  | subNumtyp_rat : Holds Fresh (.subNumtyp .rat .real)
  | subNumtyp_refl : Holds Fresh (.subNumtyp nt nt)
  | subNumtyp_trans (h₁ : Holds Fresh (.subNumtyp nt₁ nt')) (h₂ : Holds Fresh (.subNumtyp nt' nt₂)) :
      Holds Fresh (.subNumtyp nt₁ nt₂)
  | subTyp_tup (h₁ : Holds Fresh (.subTyp E t₁ t₂))
      (hs : SubstR Fresh (.typ { exp := [(x₂, .var x₁)] } (.tup tbs₂) t₂'))
      (h₂ : Holds Fresh (.subTyp (E ++ { exp := [(x₁, t₁)] }) (.tup tbs₁) t₂')) :
      Holds Fresh (.subTyp E (.tup (.mk x₁ t₁ :: tbs₁)) (.tup (.mk x₂ t₂ :: tbs₂)))
  | subTyp_struct (h₁ : Holds Fresh (.expandTyp E.store t₁ (.struct tfs₁)))
      (h₂ : Holds Fresh (.expandTyp E.store t₂ (.struct tfs₂)))
      (hl : tfs₂.length = sel.length)
      (hm : All2 (fun tf₂ tf₁ => tf₁ ∈ tfs₁ ∧ tf₁.a = tf₂.a ∧ tf₁.tp.qp = tf₂.tp.qp) tfs₂ sel)
      (hs : All2 (fun tf₂ tf₁ => Holds Fresh (.subTyp E tf₁.tp.t tf₂.tp.t)) tfs₂ sel) :
      Holds Fresh (.subTyp E t₁ t₂)
  | subTyp_variant (h₁ : Holds Fresh (.expandTyp E.store t₁ (.variant tcs₁)))
      (h₂ : Holds Fresh (.expandTyp E.store t₂ (.variant tcs₂)))
      (hl : tcs₁.length = sel.length)
      (hm : All2 (fun tc₁ tc₂ => tc₂ ∈ tcs₂ ∧ tc₂.m = tc₁.m ∧ tc₂.tp.qp = tc₁.tp.qp) tcs₁ sel)
      (hs : All2 (fun tc₁ tc₂ => Holds Fresh (.subTyp E tc₁.tp.t tc₂.tp.t)) tcs₁ sel) :
      Holds Fresh (.subTyp E t₁ t₂)
  | subTyp_iter (h : Holds Fresh (.subTyp E t₁ t₂)) : Holds Fresh (.subTyp E (.iter t₁ it) (.iter t₂ it))
  | subTyp_refl : Holds Fresh (.subTyp E t t)
  | subTyp_trans (h₁ : Holds Fresh (.subTyp E t₁ t')) (h₂ : Holds Fresh (.subTyp E t' t₂)) :
      Holds Fresh (.subTyp E t₁ t₂)
  | subParam_exp (h : Holds Fresh (.subTyp E t₁ t₂)) :
      Holds Fresh (.subParam E (.exp x₁ t₁) (.exp x₂ t₂) { exp := [(x₂, .var x₁)] })
  | subParam_typ : Holds Fresh (.subParam E (.typ x₁) (.typ x₂) { typ := [(x₂, .var x₁ [])] })
  | subParam_fun (h₁ : Holds Fresh (.subParams E ps₂ ps₁ s)) (hs : SubstR Fresh (.typ s t₁ t₁'))
      (h₂ : Holds Fresh (.subTyp (E ++ paramenv ps₂) t₁' t₂)) :
      Holds Fresh (.subParam E (.fun_ x₁ ps₁ t₁) (.fun_ x₂ ps₂ t₂) { fun_ := [(x₂, x₁)] })
  | subParam_gram (h₁ : Holds Fresh (.subParams E ps₂ ps₁ s)) (hs : SubstR Fresh (.typ s t₁ t₁'))
      (h₂ : Holds Fresh (.subTyp (E ++ paramenv ps₂) t₁' t₂)) :
      Holds Fresh (.subParam E (.gram x₁ ps₁ t₁) (.gram x₂ ps₂ t₂) { gram := [(x₂, .var x₁ [])] })
  | subParams_eps : Holds Fresh (.subParams E [] [] {})
  | subParams_cons (h₁ : Holds Fresh (.subParam E p₁ p₂ s))
      (hl : ps₂.length = ps₂'.length) (hs : All2 (fun a b => SubstR Fresh (.param s a b)) ps₂ ps₂')
      (h₂ : Holds Fresh (.subParams E ps₁ ps₂' s')) :
      Holds Fresh (.subParams E (p₁ :: ps₁) (p₂ :: ps₂) (s ++ s'))

  -- ### 6-typing: types
  | okTyp_optyp : Holds Fresh (.okTyp E (.op ot))
  | okTyp_VAR (hd : lookupTyp E.store x = some ⟨ps, insts⟩) (h : Holds Fresh (.okArgs E as ps s)) :
      Holds Fresh (.okTyp E (.var x as))
  | okTyp_TUP_empty : Holds Fresh (.okTyp E (.tup []))
  | okTyp_TUP_cons (h₁ : Holds Fresh (.okTyp E t₁)) (h₂ : Holds Fresh (.okTyp (E ++ { exp := [(x₁, t₁)] }) (.tup tbs))) :
      Holds Fresh (.okTyp E (.tup (.mk x₁ t₁ :: tbs)))
  | okTyp_ITER (h : Holds Fresh (.okTyp E t)) (hi : it ∈ [Iter.quest, Iter.star]) :
      Holds Fresh (.okTyp E (.iter t it))
  | okTyp_MATCH (hd : lookupTyp E.store x = some ⟨ps, insts'⟩) (h₁ : Holds Fresh (.okArgs E as ps s))
      (h₂ : AllL (fun i => Holds Fresh (.okInst E i ps)) insts) :
      Holds Fresh (.okTyp E (.match_ x as insts))
  | okDeftyp_ALIAS (h : Holds Fresh (.okTyp E t)) : Holds Fresh (.okDeftyp E (.alias_ t))
  | okDeftyp_STRUCT (h : AllL (fun tf => Holds Fresh (.okTypfield E tf)) tfs) (hd : disjoint (tfs.map (·.a))) :
      Holds Fresh (.okDeftyp E (.struct tfs))
  | okDeftyp_VARIANT (h : AllL (fun tc => Holds Fresh (.okTypcase E tc)) tcs) (hd : disjoint (tcs.map (·.m))) :
      Holds Fresh (.okDeftyp E (.variant tcs))
  | okTypfield (h₁ : Holds Fresh (.okTyp E t)) (h₂ : Holds Fresh (.okParams (E ++ tupenv t) qs))
      (h₃ : Holds Fresh (.okPrems (E ++ tupenv t ++ paramenv qs) prs E')) :
      Holds Fresh (.okTypfield E (.mk a (.mk t (.mk qs prs))))
  | okTypcase (h₁ : Holds Fresh (.okTyp E t)) (h₂ : Holds Fresh (.okParams (E ++ tupenv t) qs))
      (h₃ : Holds Fresh (.okPrems (E ++ tupenv t ++ paramenv qs) prs E')) :
      Holds Fresh (.okTypcase E (.mk m (.mk t (.mk qs prs))))
  | okIter_QUEST : Holds Fresh (.okIter E .quest .quest {})
  | okIter_STAR : Holds Fresh (.okIter E .star .star {})
  | okIter_PLUS : Holds Fresh (.okIter E .plus .star {})
  | okIter_SUP (h : Holds Fresh (.okExp E e natT)) :
      Holds Fresh (.okIter E (.sup x e) .star { exp := [(x, natT)] })
  | okNumunop_sign (h : Holds Fresh (.subNumtyp .int nt)) : Holds Fresh (.okNumunop op nt nt)
  | okNumbinop_ADD : Holds Fresh (.okNumbinop .add nt nt nt)
  | okNumbinop_SUB (h : Holds Fresh (.subNumtyp .int nt')) : Holds Fresh (.okNumbinop .sub nt nt nt')
  | okNumbinop_MUL : Holds Fresh (.okNumbinop .mul nt nt nt)
  | okNumbinop_DIV (h : Holds Fresh (.subNumtyp .rat nt')) : Holds Fresh (.okNumbinop .div nt nt nt')
  | okNumbinop_MOD (h : Holds Fresh (.subNumtyp nt .int)) : Holds Fresh (.okNumbinop .mod nt nt nt)
  | okNumbinop_POW_NAT : Holds Fresh (.okNumbinop .pow nt .nat nt)
  | okNumbinop_POW_INT (h : Holds Fresh (.subNumtyp nt .rat)) : Holds Fresh (.okNumbinop .pow nt .int nt)

  -- ### 6-typing: expressions
  | okExp_BOOL : Holds Fresh (.okExp E (.bool b) boolT)
  | okExp_NAT : Holds Fresh (.okExp E (.num (.nat n)) (.op (.num .nat)))
  | okExp_INT : Holds Fresh (.okExp E (.num (.int i)) (.op (.num .int)))
  | okExp_RAT : Holds Fresh (.okExp E (.num (.rat q)) (.op (.num .rat)))
  | okExp_REAL : Holds Fresh (.okExp E (.num (.real r)) (.op (.num .real)))
  | okExp_TEXT : Holds Fresh (.okExp E (.text s) (.op .text))
  | okExp_VAR (h : lookupExp E x = some t) : Holds Fresh (.okExp E (.var x) t)
  | okExp_UN_BOOL (h : Holds Fresh (.okExp E e boolT)) : Holds Fresh (.okExp E (.un (.bool op) e) boolT)
  | okExp_UN_NUM (h₁ : Holds Fresh (.okExp E e (.op (.num nt)))) (h₂ : Holds Fresh (.okNumunop op nt nt')) :
      Holds Fresh (.okExp E (.un (.num op) e) (.op (.num nt')))
  | okExp_BIN_BOOL (h₁ : Holds Fresh (.okExp E e₁ boolT)) (h₂ : Holds Fresh (.okExp E e₂ boolT)) :
      Holds Fresh (.okExp E (.bin (.bool op) e₁ e₂) boolT)
  | okExp_BIN_NUM (h₁ : Holds Fresh (.okExp E e₁ (.op (.num nt₁)))) (h₂ : Holds Fresh (.okExp E e₂ (.op (.num nt₂))))
      (h₃ : Holds Fresh (.okNumbinop op nt₁ nt₂ nt)) :
      Holds Fresh (.okExp E (.bin (.num op) e₁ e₂) (.op (.num nt)))
  | okExp_CMP_POLY (h₁ : Holds Fresh (.okExp E e₁ t)) (h₂ : Holds Fresh (.okExp E e₂ t)) :
      Holds Fresh (.okExp E (.cmp (.poly op) e₁ e₂) boolT)
  | okExp_CMP_NUM (h₁ : Holds Fresh (.okExp E e₁ (.op (.num nt)))) (h₂ : Holds Fresh (.okExp E e₂ (.op (.num nt)))) :
      Holds Fresh (.okExp E (.cmp (.num op) e₁ e₂) boolT)
  | okExp_TUP_eps : Holds Fresh (.okExp E (.tup []) (.tup []))
  | okExp_TUP_cons (h₁ : Holds Fresh (.okExp E e₁ t₁))
      (hs : SubstR Fresh (.typ { exp := [(x₁, e₁)] } (.tup tbs) t'))
      (h₂ : Holds Fresh (.okExp E (.tup es) t')) :
      Holds Fresh (.okExp E (.tup (e₁ :: es)) (.tup (.mk x₁ t₁ :: tbs)))
  | okExp_OPT (h₁ : ∀ e, eo = some e → Holds Fresh (.okExp E e t)) (h₂ : Holds Fresh (.okTyp E t)) :
      Holds Fresh (.okExp E (.opt eo) (.iter t .quest))
  | okExp_LIST (h₁ : AllL (fun e => Holds Fresh (.okExp E e t)) es) (h₂ : Holds Fresh (.okTyp E t)) :
      Holds Fresh (.okExp E (.list es) (.iter t .star))
  | okExp_LIFT (h : Holds Fresh (.okExp E e (.iter t .quest))) : Holds Fresh (.okExp E (.lift e) (.iter t .star))
  | okExp_INJ (h₁ : Holds Fresh (.okTyp E t)) (h₂ : Holds Fresh (.expandTyp E.store t (.variant tcs)))
      (hm : .mk op (.mk t' qp') ∈ tcs) (h₃ : Holds Fresh (.okExp E e t'))
      (h₄ : ∀ q, qp = some q → Holds Fresh (.okQuantprems E q)) :
      Holds Fresh (.okExp E (.inj t op e qp) t)
  | okExp_STR (h₁ : Holds Fresh (.okTyp E t)) (h₂ : Holds Fresh (.expandTyp E.store t (.struct tfs)))
      (hl : efs.length = tfs.length) (ha : All2 (fun ef tf => ef.a = tf.a) efs tfs)
      (he : All2 (fun ef tf => Holds Fresh (.okExp E ef.e tf.tp.t)) efs tfs)
      (hq : AllL (fun ef => ∀ q, ef.qp = some q → Holds Fresh (.okQuantprems E q)) efs) :
      Holds Fresh (.okExp E (.str t efs) t)
  | okExp_SEL (h₁ : Holds Fresh (.okExp E e (.tup tbs))) {n : ℕ} (hn : tbs[n]? = some (.mk xₙ tₙ))
      (hs : SubstR Fresh (.typ { exp := (tbs.take n).mapIdx fun i tb => (tb.x, .sel e i) } tₙ t')) :
      Holds Fresh (.okExp E (.sel e n) t')
  | okExp_LEN (h : Holds Fresh (.okExp E e (.iter t .star))) : Holds Fresh (.okExp E (.len e) natT)
  | okExp_MEM (h₁ : Holds Fresh (.okExp E e₁ t₁)) (h₂ : Holds Fresh (.okExp E e₂ (.iter t₁ .star))) :
      Holds Fresh (.okExp E (.mem e₁ e₂) boolT)
  | okExp_CAT (h₁ : Holds Fresh (.okExp E e₁ t)) (h₂ : Holds Fresh (.okExp E e₂ t))
      (h₃ : Holds Fresh (.catableTyp E t)) :
      Holds Fresh (.okExp E (.cat e₁ e₂) t)
  | okExp_ACC (h₁ : Holds Fresh (.okExp E e t)) (h₂ : Holds Fresh (.okPath E p t t')) :
      Holds Fresh (.okExp E (.acc e p) t')
  | okExp_UPD (h₁ : Holds Fresh (.okExp E e₁ t₁)) (h₂ : Holds Fresh (.okExp E e₂ t₂))
      (h₃ : Holds Fresh (.okPath E p t₁ t₂)) :
      Holds Fresh (.okExp E (.upd e₁ p e₂) t₁)
  | okExp_EXT (h₁ : Holds Fresh (.okExp E e₁ t₁)) (h₂ : Holds Fresh (.okExp E e₂ (.iter t₂ .star)))
      (h₃ : Holds Fresh (.okPath E p t₁ (.iter t₂ .star))) :
      Holds Fresh (.okExp E (.ext e₁ p e₂) t₁)
  | okExp_CALL (hd : lookupFun E.store x = some ⟨ps, t, cls⟩) (h : Holds Fresh (.okArgs E as ps s))
      (hs : SubstR Fresh (.typ s t t')) :
      Holds Fresh (.okExp E (.call x as) t')
  | okExp_ITER (h₁ : Holds Fresh (.okIter E it it' E'))
      (h₂ : AllL (fun ep => Holds Fresh (.okTyp E ep.t)) eps)
      (h₃ : AllL (fun ep => Holds Fresh (.okExp E ep.e (.iter ep.t it'))) eps)
      (h₄ : Holds Fresh (.okExp (E ++ { exp := eps.map fun ep => (ep.x, ep.t) } ++ E') e t))
      (h₅ : Holds Fresh (.okTyp E t)) :
      Holds Fresh (.okExp E (.iter e it eps) (.iter t it'))
  | okExp_CVT (h : Holds Fresh (.okExp E e (.op (.num nt₁)))) :
      Holds Fresh (.okExp E (.cvt e nt₁ nt₂) (.op (.num nt₂)))
  /- DEV D16: upstream's conclusion of `Ok_exp/SUB` is `CVT e t_1 t_2` (copied); `SUB`. -/
  | okExp_SUB (h₁ : Holds Fresh (.okExp E e t₁)) (h₂ : Holds Fresh (.subTyp E t₁ t₂)) :
      Holds Fresh (.okExp E (.sub e t₁ t₂) t₂)
  | okExp_MATCH (h₁ : Holds Fresh (.okArgs E as ps s)) (h₂ : Holds Fresh (.okParams E ps))
      (h₃ : AllL (fun c => Holds Fresh (.okClause (E ++ paramenv ps) c ps t)) cls) :
      Holds Fresh (.okExp E (.match_ as cls) t)
  | okExp_conv (h₁ : Holds Fresh (.okExp E e t')) (h₂ : Holds Fresh (.eqTyp E.store t t')) :
      Holds Fresh (.okExp E e t)
  | okPath_ROOT (h : Holds Fresh (.okTyp E t)) : Holds Fresh (.okPath E .root t t)
  | okPath_THE (h : Holds Fresh (.okPath E p t (.iter t' .quest))) : Holds Fresh (.okPath E (.the p) t t')
  | okPath_IDX (h₁ : Holds Fresh (.okPath E p t (.iter t' .star))) (h₂ : Holds Fresh (.okExp E e natT)) :
      Holds Fresh (.okPath E (.idx p e) t t')
  | okPath_SLICE (h₁ : Holds Fresh (.okPath E p t (.iter t' .star))) (h₂ : Holds Fresh (.okExp E e₁ natT))
      (h₃ : Holds Fresh (.okExp E e₂ natT)) :
      Holds Fresh (.okPath E (.slice p e₁ e₂) t t')
  | okPath_DOT (h₁ : Holds Fresh (.okPath E p t (.var x as)))
      (h₂ : Holds Fresh (.expandTyp E.store (.var x as) (.struct tfs))) (hm : .mk a (.mk t' qp) ∈ tfs) :
      Holds Fresh (.okPath E (.dot p a) t t')
  | okPath_PROJ (h₁ : Holds Fresh (.okPath E p t (.var x as)))
      (h₂ : Holds Fresh (.expandTyp E.store (.var x as) (.variant tcs))) (hm : .mk m (.mk t' qp) ∈ tcs) :
      Holds Fresh (.okPath E (.proj p m) t t')
  | okPath_conv (h₁ : Holds Fresh (.okPath E p t'' t')) (h₂ : Holds Fresh (.eqTyp E.store t t'')) :
      Holds Fresh (.okPath E p t t')
  | okSym_VAR (hd : lookupGram E.store x = some ⟨ps, t, prods⟩) (h : Holds Fresh (.okArgs E as ps s))
      (hs : SubstR Fresh (.typ s t t')) :
      Holds Fresh (.okSym E (.var x as) t')
  | okSym_NUM : Holds Fresh (.okSym E (.num n) natT)
  | okSym_TEXT : Holds Fresh (.okSym E (.text s) (.op .text))
  | okSym_SEQ (hl : gs.length = ts.length) (h : All2 (fun g t => Holds Fresh (.okSym E g t)) gs ts) :
      Holds Fresh (.okSym E (.seq gs) (.tup []))
  | okSym_ALT (hl : gs.length = ts.length) (h : All2 (fun g t => Holds Fresh (.okSym E g t)) gs ts) :
      Holds Fresh (.okSym E (.alt gs) (.tup []))
  | okSym_RANGE (h₁ : Holds Fresh (.okSym E g₁ natT)) (h₂ : Holds Fresh (.okSym E g₂ natT)) :
      Holds Fresh (.okSym E (.range g₁ g₂) natT)
  | okSym_ITER (h₁ : Holds Fresh (.okIter E it it' E'))
      (h₂ : AllL (fun ep => Holds Fresh (.okTyp E ep.t)) eps)
      (h₃ : AllL (fun ep => Holds Fresh (.okExp E ep.e (.iter ep.t it'))) eps)
      (h₄ : Holds Fresh (.okSym (E ++ { exp := eps.map fun ep => (ep.x, ep.t) } ++ E') g t))
      (h₅ : Holds Fresh (.okTyp E t)) :
      Holds Fresh (.okSym E (.iter g it eps) (.iter t it'))
  | okSym_ATTR (h₁ : Holds Fresh (.okSym E g t)) (h₂ : Holds Fresh (.okExp E e t)) :
      Holds Fresh (.okSym E (.attr e g) t)
  | okSym_conv (h₁ : Holds Fresh (.okSym E g t')) (h₂ : Holds Fresh (.eqTyp E.store t t')) :
      Holds Fresh (.okSym E g t)

  -- ### 6-typing: premises, parameters, arguments
  | okQuantprems (h₁ : Holds Fresh (.okParams E qs)) (h₂ : Holds Fresh (.okPrems (E ++ paramenv qs) prs E')) :
      Holds Fresh (.okQuantprems E (.mk qs prs))
  | okPrems_eps : Holds Fresh (.okPrems E [] {})
  | okPrems_cons (h₁ : Holds Fresh (.okPrem E pr₁ E₁)) (h₂ : Holds Fresh (.okPrems (E ++ E₁) prs E')) :
      Holds Fresh (.okPrems E (pr₁ :: prs) (E₁ ++ E'))
  | okPrem_REL (hd : lookupRel E.store x = some ⟨ps, t, ruls⟩) (h₁ : Holds Fresh (.okArgs E as ps s))
      (hs : SubstR Fresh (.typ s t t')) (h₂ : Holds Fresh (.okExp E e t')) :
      Holds Fresh (.okPrem E (.rel x as e) {})
  | okPrem_IF (h : Holds Fresh (.okExp E e boolT)) : Holds Fresh (.okPrem E (.if_ e) {})
  | okPrem_ELSE : Holds Fresh (.okPrem E .else_ {})
  | okPrem_NOT (h : Holds Fresh (.okPrem E pr {})) : Holds Fresh (.okPrem E (.not pr) {})
  | okPrem_LET (h₁ : Holds Fresh (.okExp (E ++ paramenv qs) e₁ t)) (h₂ : Holds Fresh (.okExp E e₂ t)) :
      Holds Fresh (.okPrem E (.let_ qs e₁ e₂) (paramenv qs))
  /- DEV D17: upstream names both the iterator's environment and the body premise's output
     `E'`, forcing them equal; the body output is `E''` here, and the pushed expressions
     (which mention variables the body binds) are typed in `E ++ E' ++ E''`. -/
  | okPrem_ITER (h₁ : Holds Fresh (.okIter E it it' E'))
      (h₂ : AllL (fun ep => Holds Fresh (.okTyp E ep.t)) eps)
      (h₃ : AllL (fun ep => Holds Fresh (.okExp E ep.e (.iter ep.t it'))) eps)
      (h₄ : Holds Fresh (.okPrem (E ++ { exp := eps.map fun ep => (ep.x, ep.t) } ++ E') pr E''))
      (h₅ : AllL (fun eq => Holds Fresh (.okTyp E eq.t)) eqs)
      (hl : eqs.length = ts₂'.length)
      (h₆ : All2 (fun eq t₂' => Holds Fresh (.eqTyp E.store eq.t (.iter t₂' it'))) eqs ts₂')
      (h₇ : All2 (fun eq t₂' => Holds Fresh (.okExp (E ++ E' ++ E'') eq.e t₂')) eqs ts₂') :
      Holds Fresh (.okPrem E (.iter pr it eps eqs) { exp := eqs.map fun eq => (eq.x, eq.t) })
  | okParam_TYP : Holds Fresh (.okParam E (.typ x))
  | okParam_EXP (h : Holds Fresh (.okTyp E t)) : Holds Fresh (.okParam E (.exp x t))
  | okParam_FUN (h₁ : Holds Fresh (.okParams E ps)) (h₂ : Holds Fresh (.okTyp (E ++ paramenv ps) t)) :
      Holds Fresh (.okParam E (.fun_ x ps t))
  | okParam_GRAM (h₁ : Holds Fresh (.okParams E ps)) (h₂ : Holds Fresh (.okTyp (E ++ paramenv ps) t)) :
      Holds Fresh (.okParam E (.gram x ps t))
  | okParams_empty : Holds Fresh (.okParams E [])
  | okParams_cons (h₁ : Holds Fresh (.okParam E p₁)) (h₂ : Holds Fresh (.okParams (E ++ paramenv1 p₁) ps)) :
      Holds Fresh (.okParams E (p₁ :: ps))
  | okArg_TYP (h : Holds Fresh (.okTyp E t)) : Holds Fresh (.okArg E (.typ t) (.typ x) { typ := [(x, t)] })
  | okArg_EXP (h : Holds Fresh (.okExp E e t)) : Holds Fresh (.okArg E (.exp e) (.exp x t) { exp := [(x, e)] })
  | okArg_FUN (hd : lookupFun E.store y = some ⟨ps', t', cls⟩) (h₁ : Holds Fresh (.subParams E ps ps' s))
      (hs : SubstR Fresh (.typ s t' t'')) (h₂ : Holds Fresh (.subTyp E t'' t)) :
      Holds Fresh (.okArg E (.fun_ y) (.fun_ x ps t) { fun_ := [(x, y)] })
  | okArg_GRAM_ground (h : Holds Fresh (.okSym E g t)) :
      Holds Fresh (.okArg E (.gram g) (.gram x [] t) { gram := [(x, g)] })
  | okArg_GRAM_higher (hd : lookupGram E.store y = some ⟨ps', t', prods⟩) (h₁ : Holds Fresh (.subParams E ps ps' s))
      (hs : SubstR Fresh (.typ s t' t'')) (h₂ : Holds Fresh (.subTyp E t'' t)) :
      Holds Fresh (.okArg E (.gram (.var y [])) (.gram x ps t) { gram := [(x, .var y [])] })
  | okArgs_empty : Holds Fresh (.okArgs E [] [] {})
  /- DEV D18: upstream substitutes `s` (this rule's own output for the remaining arguments)
     into the remaining parameters; the first argument's `s_1` is meant. -/
  | okArgs_cons (h₁ : Holds Fresh (.okArg E a₁ p₁ s₁))
      (hl : ps.length = ps'.length) (hs : All2 (fun a b => SubstR Fresh (.param s₁ a b)) ps ps')
      (h₂ : Holds Fresh (.okArgs E as ps' s)) :
      Holds Fresh (.okArgs E (a₁ :: as) (p₁ :: ps) (s₁ ++ s))

  -- ### 6-typing: declarations
  | okDec_TYP (h₁ : Holds Fresh (.okParams E ps)) (h₂ : AllL (fun i => Holds Fresh (.okInst E i ps)) insts) :
      Holds Fresh (.okDec E (.typ x ps insts) (E ++ { store := { typ := [(x, ⟨ps, insts⟩)] } }))
  | okDec_REL (h₁ : Holds Fresh (.okParams E ps))
      (h₂ : AllL (fun r => Holds Fresh (.okRule (E ++ paramenv ps) r t)) ruls) :
      Holds Fresh (.okDec E (.rel x ps t ruls) (E ++ { store := { rel := [(x, ⟨ps, t, ruls⟩)] } }))
  | okDec_FUN (h₁ : Holds Fresh (.okParams E ps))
      (h₂ : AllL (fun c => Holds Fresh (.okClause (E ++ paramenv ps) c ps t)) cls) :
      Holds Fresh (.okDec E (.fun_ x ps t cls) (E ++ { store := { fun_ := [(x, ⟨ps, t, cls⟩)] } }))
  | okDec_GRAM (h₁ : Holds Fresh (.okParams E ps))
      (h₂ : AllL (fun p => Holds Fresh (.okProd (E ++ paramenv ps) p t)) prods) :
      Holds Fresh (.okDec E (.gram x ps t prods) (E ++ { store := { gram := [(x, ⟨ps, t, prods⟩)] } }))
  | okDec_REC (h : Holds Fresh (.okDecs (E ++ E') ds E')) : Holds Fresh (.okDec E (.rec_ ds) E')
  | okDecs_empty : Holds Fresh (.okDecs E [] {})
  | okDecs_cons (h₁ : Holds Fresh (.okDec E d₁ E₁)) (h₂ : Holds Fresh (.okDecs (E ++ E₁) ds E')) :
      Holds Fresh (.okDecs E (d₁ :: ds) (E₁ ++ E'))
  | okInst (h₁ : Holds Fresh (.okParams E qs)) (h₂ : Holds Fresh (.okArgs (E ++ paramenv qs) as ps s))
      (h₃ : Holds Fresh (.okDeftyp (E ++ paramenv qs) dt)) :
      Holds Fresh (.okInst E (.mk qs as dt) ps)
  | okRule (h₁ : Holds Fresh (.okParams E qs)) (h₂ : Holds Fresh (.okExp (E ++ paramenv qs) e t))
      (h₃ : Holds Fresh (.okPrems (E ++ paramenv qs) prs E')) :
      Holds Fresh (.okRule E (.mk qs (.mk e prs)) t)
  | okClause (h₁ : Holds Fresh (.okParams E qs)) (h₂ : Holds Fresh (.okArgs (E ++ paramenv qs) as ps s))
      (h₃ : Holds Fresh (.okPrems (E ++ paramenv qs) prs E'))
      (h₄ : Holds Fresh (.okExp (E ++ paramenv qs ++ E') e t)) :
      Holds Fresh (.okClause E (.mk qs as (.mk e prs)) ps t)
  | okProd (h₁ : Holds Fresh (.okParams E qs)) (h₂ : Holds Fresh (.okSym (E ++ paramenv qs) g t'))
      (h₃ : Holds Fresh (.okPrems (E ++ paramenv qs) prs E'))
      (h₄ : Holds Fresh (.okExp (E ++ paramenv qs ++ E') e t)) :
      Holds Fresh (.okProd E (.mk qs g (.mk e prs)) t)
  | okScript (h : Holds Fresh (.okDecs {} ds E)) : Holds Fresh (.okScript ds)

  -- ### `Ok_subst` (end of 4-subst)
  | okSubst (hl₁ : qs.length = as'.length) (hl₂ : qs.length = ps'.length) (hl₃ : qs.length = ss.length)
      (ha : All2 (fun q a' => SubstR Fresh (.arg s (paramarg q) a')) qs as')
      (hp : All2 (fun q p' => SubstR Fresh (.param s q p')) qs ps')
      (hk : All3 (fun a' p' s' => Holds Fresh (.okArg E a' p' s')) as' ps' ss) :
      Holds Fresh (.okSubst E s qs)

end

/-! ## Readable names for the judgments used later -/

section
variable (Fresh : Id → Prop)

/-- `S |- e ~> e'?`. -/
def StepExp (S : Store) (e : Exp) (r : Option Exp) : Prop := Holds Fresh (.stepExp S e r)
/-- `S |- e ~>* e'?`. -/
def ReduceExp (S : Store) (e : Exp) (r : Option Exp) : Prop := Holds Fresh (.reduceExp S e r)
/-- `S |- pr* ~>* pr'*?`. -/
def ReducePrems (S : Store) (prs : List Prem) (r : Option (List Prem)) : Prop :=
  Holds Fresh (.reducePrems S prs r)

/-- A relation instance holds: `S |- REL x a* : e ~>* (eps)` (`MAP.md` §2). -/
def RelHolds (S : Store) (x : Id) (as : List Arg) (e : Exp) : Prop :=
  ReducePrems Fresh S [.rel x as e] (some [])

/-- A function call evaluates to a value: `S |- CALL x a* ~>* v`. -/
def CallEval (S : Store) (x : Id) (as : List Arg) (v : Exp) : Prop :=
  ReduceExp Fresh S (.call x as) (some v) ∧ IsVal v

end

end Formal
