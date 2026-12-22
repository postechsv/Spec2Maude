import Spec2MaudeLean.Formal.Prelim

/-!
# Substitution (`upstream/il-semantics/4-subst.spectec`)

Upstream `$refresh_*` choose a name with `Fresh_id: x' FRESH` (`hint(builtin)`, no rules), so
they are relations, not functions; `$subst_*` call them, so they are relations too. Every
upstream clause is one constructor of `SubstR`, in upstream order. Where upstream relies on
clause order (`-- otherwise`, overlapping patterns), the later constructor carries the
negation of the earlier clause's condition. `Fresh` is a parameter: upstream leaves it
abstract (`Assumptions` will fix what is assumed about it).

A few helper judgments (`expfield`, `typfield`, `typcase`) only spell out an iterated
upstream pattern such as `(a = $subst_exp(s, e) - ...)*` element by element.
`Ok_subst` (end of `4-subst`) needs typing and is in `Semantics.lean`.
-/

namespace Formal

/-- `subst = {EXP (id, exp)*, TYP (id, typ)*, FUN (id, id)*, GRAM (id, sym)*}`. -/
structure Subst where
  exp : List (Id × Exp) := []
  typ : List (Id × Typ) := []
  fun_ : List (Id × Id) := []
  gram : List (Id × Sym) := []

instance : Append Subst := ⟨fun a b => ⟨a.exp ++ b.exp, a.typ ++ b.typ, a.fun_ ++ b.fun_, a.gram ++ b.gram⟩⟩

def composesubsts (ss : List Subst) : Subst := ss.foldr (· ++ ·) {}

/-- `dom = {EXP id*, TYP id*, FUN id*, GRAM id*}`. -/
structure Dom where
  exp : List Id := []
  typ : List Id := []
  fun_ : List Id := []
  gram : List Id := []

instance : Append Dom := ⟨fun a b => ⟨a.exp ++ b.exp, a.typ ++ b.typ, a.fun_ ++ b.fun_, a.gram ++ b.gram⟩⟩

def domSubst (s : Subst) : Dom := ⟨s.exp.map (·.1), s.typ.map (·.1), s.fun_.map (·.1), s.gram.map (·.1)⟩

def boundParam : Param → Dom
  | .exp x _ => { exp := [x] }
  | .typ x => { typ := [x] }
  | .fun_ x _ _ => { fun_ := [x] }
  | .gram x _ _ => { gram := [x] }

def boundParams (ps : List Param) : Dom := ps.foldr (fun p d => boundParam p ++ d) {}

/-- Upstream `(P x)?` over two options of the same shape (shape equality separate). -/
def OptR (R : α → β → Prop) (o : Option α) (o' : Option β) : Prop :=
  ∀ a b, o = some a → o' = some b → R a b

/-! ## Refreshing single binders (no recursion) -/

section
variable (Fresh : Id → Prop)

def RefreshExpid (x x' : Id) (s : Subst) : Prop := Fresh x' ∧ s = { exp := [(x, .var x')] }
def RefreshTypid (x x' : Id) (s : Subst) : Prop := Fresh x' ∧ s = { typ := [(x, .var x' [])] }
def RefreshFunid (x x' : Id) (s : Subst) : Prop := Fresh x' ∧ s = { fun_ := [(x, x')] }
def RefreshGramid (x x' : Id) (s : Subst) : Prop := Fresh x' ∧ s = { gram := [(x, .var x' [])] }

def RefreshParam : Param → Param → Subst → Prop
  | .exp x t, p', s => ∃ x', RefreshExpid Fresh x x' s ∧ p' = .exp x' t
  | .typ x, p', s => ∃ x', RefreshTypid Fresh x x' s ∧ p' = .typ x'
  | .fun_ x ps t, p', s => ∃ x', RefreshFunid Fresh x x' s ∧ p' = .fun_ x' ps t
  | .gram x ps t, p', s => ∃ x', RefreshGramid Fresh x x' s ∧ p' = .gram x' ps t

def RefreshTypbind : TypBind → TypBind → Subst → Prop
  | .mk x t, tb', s => ∃ x', RefreshExpid Fresh x x' s ∧ tb' = .mk x' t

def RefreshExppull : ExpPull → ExpPull → Subst → Prop
  | .mk x t e, ep', s => ∃ x', RefreshExpid Fresh x x' s ∧ ep' = .mk x' t e

def RefreshExppush : ExpPush → ExpPush → Subst → Prop
  | .mk e x t, eq', s => ∃ x', RefreshExpid Fresh x x' s ∧ eq' = .mk e x' t

/-- `$refresh_exppulls(ep*) = (ep'*, $composesubsts(s*))`. -/
def RefreshExppulls (eps eps' : List ExpPull) (s : Subst) : Prop :=
  ∃ ss : List Subst, eps'.length = eps.length ∧ ss.length = eps.length ∧
    (∀ i (h : i < eps.length) (h' : i < eps'.length) (h'' : i < ss.length),
      RefreshExppull Fresh eps[i] eps'[i] ss[i]) ∧ s = composesubsts ss

/-- `$refresh_exppushs(eq*) = (eq'*, $composesubsts(s*))`. -/
def RefreshExppushs (eqs eqs' : List ExpPush) (s : Subst) : Prop :=
  ∃ ss : List Subst, eqs'.length = eqs.length ∧ ss.length = eqs.length ∧
    (∀ i (h : i < eqs.length) (h' : i < eqs'.length) (h'' : i < ss.length),
      RefreshExppush Fresh eqs[i] eqs'[i] ss[i]) ∧ s = composesubsts ss

def RefreshIter : Iter → Iter → Subst → Prop
  | .quest, it', s => it' = .quest ∧ s = {}
  | .star, it', s => it' = .star ∧ s = {}
  | .plus, it', s => it' = .plus ∧ s = {}
  | .sup x e, it', s => ∃ x', RefreshExpid Fresh x x' s ∧ it' = .sup x' e

/-- The variables bound by an iteration. -/
def iterVars : Iter → List ExpPull → List Id
  | .sup y _, eps => y :: eps.map (·.x)
  | _, eps => eps.map (·.x)

/-- `$subst_fun(s, x)`: `y` if `(x, y) <- s.FUN`, otherwise `x`. -/
def SubstFun (s : Subst) (x y : Id) : Prop :=
  (x, y) ∈ s.fun_ ∨ ((∀ y', (x, y') ∉ s.fun_) ∧ y = x)

end

/-- The name a parameter binds. -/
def Param.name : Param → Id
  | .typ x | .exp x _ | .fun_ x _ _ | .gram x _ _ => x

/-! ## Recursive refreshing and substitution -/

inductive SJ where
  | refreshParams (ps ps' : List Param) (s : Subst)
  | refreshTyp (t t' : Typ) (s : Subst)
  | refreshTypbinds (tbs tbs' : List TypBind) (s : Subst)
  | refreshPrem (pr pr' : Prem) (s : Subst)
  | refreshPrems (prs prs' : List Prem) (s : Subst)
  | typ (s : Subst) (t t' : Typ)
  | deftyp (s : Subst) (dt dt' : DefTyp)
  | typfield (s : Subst) (tf tf' : TypField)
  | typcase (s : Subst) (tc tc' : TypCase)
  | typbind (s : Subst) (tb tb' : TypBind)
  | iter (s : Subst) (it it' : Iter)
  | exppull (s : Subst) (ep ep' : ExpPull)
  | exppush (s : Subst) (eq eq' : ExpPush)
  | exp (s : Subst) (e e' : Exp)
  | expfield (s : Subst) (ef ef' : ExpField)
  | path (s : Subst) (p p' : Path)
  | sym (s : Subst) (g g' : Sym)
  | arg (s : Subst) (a a' : Arg)
  | param (s : Subst) (p p' : Param)
  | prem (s : Subst) (pr pr' : Prem)
  | quantprems (s : Subst) (qp qp' : QuantPrems)
  | typprems (s : Subst) (tp tp' : TypPrems)
  | expprems (s : Subst) (epr epr' : ExpPrems)
  | inst (s : Subst) (i i' : Inst)
  | rule (s : Subst) (r r' : Rul)
  | clause (s : Subst) (c c' : Clause)
  | prod (s : Subst) (p p' : Prod)
  | argsForParams (as : List Arg) (ps : List Param) (s : Subst)

/-- `$arg_for_param(arg, param)` (partial). -/
def argForParam : Arg → Param → Option Subst
  | .typ t, .typ x => some { typ := [(x, t)] }
  | .exp e, .exp x _ => some { exp := [(x, e)] }
  | .fun_ y, .fun_ x _ _ => some { fun_ := [(x, y)] }
  | .gram g, .gram x _ _ => some { gram := [(x, g)] }
  | _, _ => none

/-- `$tupsubst(e, t)`. -/
def tupsubst (e : Exp) : Typ → Subst
  | .tup tbs => { exp := tbs.mapIdx fun i tb => match tb with | .mk x _ => (x, .sel e i) }
  | _ => {}

/-- `$paramarg(param)`. -/
def paramarg : Param → Arg
  | .typ x => .typ (.var x [])
  | .exp x _ => .exp (.var x)
  | .fun_ x _ _ => .fun_ x
  | .gram x _ _ => .gram (.var x [])

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

inductive SubstR (Fresh : Id → Prop) : SJ → Prop where
  /- `$refresh_params(p*) = $refresh_list(param, $refresh_param, $subst_param, p*)` -/
  | refreshParams_nil : SubstR Fresh (.refreshParams [] [] {})
  /- GAP G7: upstream's `Fresh_id` gives each refreshed name separately, with nothing that
     keeps two of them apart, so two quantifiers of a clause could be renamed to the same
     name; a second refreshing of such a clause can then rename the occurrences of that name
     differently in the patterns and the body (wrong results). The refreshed names of one
     parameter list are pairwise different (`hd`), as fresh names are meant to be. -/
  | refreshParams_cons
      (h₁ : RefreshParam Fresh p₁ p₁' s₁) (hd : p₁'.name ∉ ps'.map Param.name)
      (hl : ps.length = qs.length) (h₂ : All2 (fun p q => SubstR Fresh (.param s₁ p q)) ps qs)
      (h₃ : SubstR Fresh (.refreshParams qs ps' s)) :
      SubstR Fresh (.refreshParams (p₁ :: ps) (p₁' :: ps') (s₁ ++ s))
  /- `$refresh_typ` -/
  | refreshTyp_VAR : SubstR Fresh (.refreshTyp (.var x as) (.var x as) {})
  | refreshTyp_optyp : SubstR Fresh (.refreshTyp (.op ot) (.op ot) {})
  | refreshTyp_TUP (h : SubstR Fresh (.refreshTypbinds tbs tbs' s')) :
      SubstR Fresh (.refreshTyp (.tup tbs) (.tup tbs') s')
  | refreshTyp_ITER : SubstR Fresh (.refreshTyp (.iter t it) (.iter t it) {})
  | refreshTyp_MATCH : SubstR Fresh (.refreshTyp (.match_ x as insts) (.match_ x as insts) {})
  /- `$refresh_typbinds(tb*) = $refresh_list(typbind, $refresh_typbind, $subst_typbind, tb*)` -/
  | refreshTypbinds_nil : SubstR Fresh (.refreshTypbinds [] [] {})
  | refreshTypbinds_cons
      (h₁ : RefreshTypbind Fresh tb₁ tb₁' s₁)
      (hl : tbs.length = ubs.length) (h₂ : All2 (fun a b => SubstR Fresh (.typbind s₁ a b)) tbs ubs)
      (h₃ : SubstR Fresh (.refreshTypbinds ubs tbs' s)) :
      SubstR Fresh (.refreshTypbinds (tb₁ :: tbs) (tb₁' :: tbs') (s₁ ++ s))
  /- `$refresh_prem` (upstream has no clause for `NOT`) -/
  | refreshPrem_REL : SubstR Fresh (.refreshPrem (.rel x as e) (.rel x as e) {})
  | refreshPrem_IF : SubstR Fresh (.refreshPrem (.if_ e) (.if_ e) {})
  | refreshPrem_ELSE : SubstR Fresh (.refreshPrem .else_ .else_ {})
  | refreshPrem_LET (h₁ : SubstR Fresh (.refreshParams qs qs' s))
      (h₂ : SubstR Fresh (.exp s e₁ e₁')) :
      SubstR Fresh (.refreshPrem (.let_ qs e₁ e₂) (.let_ qs' e₁' e₂) s)
  | refreshPrem_ITER (h : RefreshExppushs Fresh eqs eqs' s) :
      SubstR Fresh (.refreshPrem (.iter pr it eps eqs) (.iter pr it eps eqs') s)
  /- `$refresh_prems(pr*) = $refresh_list(prem, $refresh_prem, $subst_prem, pr*)` -/
  | refreshPrems_nil : SubstR Fresh (.refreshPrems [] [] {})
  | refreshPrems_cons
      (h₁ : SubstR Fresh (.refreshPrem pr₁ pr₁' s₁))
      (hl : prs.length = qrs.length) (h₂ : All2 (fun a b => SubstR Fresh (.prem s₁ a b)) prs qrs)
      (h₃ : SubstR Fresh (.refreshPrems qrs prs' s)) :
      SubstR Fresh (.refreshPrems (pr₁ :: prs) (pr₁' :: prs') (s₁ ++ s))

  /- `$subst_typ` -/
  | typ_VAR_subst (h₁ : (x, t) ∈ s.typ) : SubstR Fresh (.typ s (.var x []) t)
  | typ_VAR (hn : ¬ ((∃ t, (x, t) ∈ s.typ) ∧ as = []))
      (hl : as.length = as'.length) (h : All2 (fun a b => SubstR Fresh (.arg s a b)) as as') :
      SubstR Fresh (.typ s (.var x as) (.var x as'))
  | typ_optyp : SubstR Fresh (.typ s (.op ot) (.op ot))
  | typ_TUP (hl : tbs.length = tbs'.length) (h : All2 (fun a b => SubstR Fresh (.typbind s a b)) tbs tbs') :
      SubstR Fresh (.typ s (.tup tbs) (.tup tbs'))
  | typ_ITER (h₁ : RefreshIter Fresh it it' s')
      (h₂ : SubstR Fresh (.typ (s ++ s') t t')) (h₃ : SubstR Fresh (.iter s it' it'')) :
      SubstR Fresh (.typ s (.iter t it) (.iter t' it''))
  | typ_MATCH (hl : as.length = as'.length) (h₁ : All2 (fun a b => SubstR Fresh (.arg s a b)) as as')
      (hl' : insts.length = insts'.length) (h₂ : All2 (fun a b => SubstR Fresh (.inst s a b)) insts insts') :
      SubstR Fresh (.typ s (.match_ x as insts) (.match_ x as' insts'))
  /- `$subst_deftyp` -/
  | deftyp_ALIAS (h : SubstR Fresh (.typ s t t')) : SubstR Fresh (.deftyp s (.alias_ t) (.alias_ t'))
  | deftyp_STRUCT (hl : tfs.length = tfs'.length) (h : All2 (fun a b => SubstR Fresh (.typfield s a b)) tfs tfs') :
      SubstR Fresh (.deftyp s (.struct tfs) (.struct tfs'))
  | deftyp_VARIANT (hl : tcs.length = tcs'.length) (h : All2 (fun a b => SubstR Fresh (.typcase s a b)) tcs tcs') :
      SubstR Fresh (.deftyp s (.variant tcs) (.variant tcs'))
  | typfield (h : SubstR Fresh (.typprems s tp tp')) : SubstR Fresh (.typfield s (.mk a tp) (.mk a tp'))
  | typcase (h : SubstR Fresh (.typprems s tp tp')) : SubstR Fresh (.typcase s (.mk m tp) (.mk m tp'))
  /- `$subst_typbind(s, x : t) = x : $subst_typ(s, t)`
     DEV D3: upstream writes `x'` (unbound) on the right-hand side. -/
  | typbind (h : SubstR Fresh (.typ s t t')) : SubstR Fresh (.typbind s (.mk x t) (.mk x t'))
  /- `$subst_iter` -/
  | iter_QUEST : SubstR Fresh (.iter s .quest .quest)
  | iter_STAR : SubstR Fresh (.iter s .star .star)
  | iter_PLUS : SubstR Fresh (.iter s .plus .plus)
  | iter_SUP (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.iter s (.sup x e) (.sup x e'))
  | exppull (h₁ : SubstR Fresh (.typ s t t')) (h₂ : SubstR Fresh (.exp s e e')) :
      SubstR Fresh (.exppull s (.mk x t e) (.mk x t' e'))
  | exppush (h₁ : SubstR Fresh (.exp s e e')) (h₂ : SubstR Fresh (.typ s t t')) :
      SubstR Fresh (.exppush s (.mk e x t) (.mk e' x t'))
  /- `$subst_exp` -/
  | exp_VAR_subst (h : (x, e) ∈ s.exp) : SubstR Fresh (.exp s (.var x) e)
  | exp_VAR (h : ∀ e, (x, e) ∉ s.exp) : SubstR Fresh (.exp s (.var x) (.var x))
  | exp_num : SubstR Fresh (.exp s (.num n) (.num n))
  | exp_BOOL : SubstR Fresh (.exp s (.bool b) (.bool b))
  | exp_TEXT : SubstR Fresh (.exp s (.text t) (.text t))
  | exp_UN (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.exp s (.un op e) (.un op e'))
  | exp_BIN (h₁ : SubstR Fresh (.exp s e₁ e₁')) (h₂ : SubstR Fresh (.exp s e₂ e₂')) :
      SubstR Fresh (.exp s (.bin op e₁ e₂) (.bin op e₁' e₂'))
  | exp_CMP (h₁ : SubstR Fresh (.exp s e₁ e₁')) (h₂ : SubstR Fresh (.exp s e₂ e₂')) :
      SubstR Fresh (.exp s (.cmp op e₁ e₂) (.cmp op e₁' e₂'))
  | exp_TUP (hl : es.length = es'.length) (h : All2 (fun a b => SubstR Fresh (.exp s a b)) es es') :
      SubstR Fresh (.exp s (.tup es) (.tup es'))
  | exp_INJ (h₁ : SubstR Fresh (.typ s t t')) (h₂ : SubstR Fresh (.exp s e e'))
      (ho : qp.isSome = qp'.isSome) (h₃ : OptR (fun a b => SubstR Fresh (.quantprems s a b)) qp qp') :
      SubstR Fresh (.exp s (.inj t m e qp) (.inj t' m e' qp'))
  | exp_OPT (ho : eo.isSome = eo'.isSome) (h : OptR (fun a b => SubstR Fresh (.exp s a b)) eo eo') :
      SubstR Fresh (.exp s (.opt eo) (.opt eo'))
  | exp_LIST (hl : es.length = es'.length) (h : All2 (fun a b => SubstR Fresh (.exp s a b)) es es') :
      SubstR Fresh (.exp s (.list es) (.list es'))
  | exp_LIFT (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.exp s (.lift e) (.lift e'))
  | exp_STR (h₁ : SubstR Fresh (.typ s t t'))
      (hl : efs.length = efs'.length) (h₂ : All2 (fun a b => SubstR Fresh (.expfield s a b)) efs efs') :
      SubstR Fresh (.exp s (.str t efs) (.str t' efs'))
  | expfield (h₁ : SubstR Fresh (.exp s e e'))
      (ho : qp.isSome = qp'.isSome) (h₂ : OptR (fun a b => SubstR Fresh (.quantprems s a b)) qp qp') :
      SubstR Fresh (.expfield s (.mk a e qp) (.mk a e' qp'))
  | exp_SEL (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.exp s (.sel e n) (.sel e' n))
  | exp_LEN (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.exp s (.len e) (.len e'))
  | exp_MEM (h₁ : SubstR Fresh (.exp s e₁ e₁')) (h₂ : SubstR Fresh (.exp s e₂ e₂')) :
      SubstR Fresh (.exp s (.mem e₁ e₂) (.mem e₁' e₂'))
  | exp_CAT (h₁ : SubstR Fresh (.exp s e₁ e₁')) (h₂ : SubstR Fresh (.exp s e₂ e₂')) :
      SubstR Fresh (.exp s (.cat e₁ e₂) (.cat e₁' e₂'))
  | exp_ACC (h₁ : SubstR Fresh (.exp s e₁ e₁')) (h₂ : SubstR Fresh (.path s p p')) :
      SubstR Fresh (.exp s (.acc e₁ p) (.acc e₁' p'))
  | exp_UPD (h₁ : SubstR Fresh (.exp s e₁ e₁')) (h₂ : SubstR Fresh (.path s p p'))
      (h₃ : SubstR Fresh (.exp s e₂ e₂')) :
      SubstR Fresh (.exp s (.upd e₁ p e₂) (.upd e₁' p' e₂'))
  | exp_EXT (h₁ : SubstR Fresh (.exp s e₁ e₁')) (h₂ : SubstR Fresh (.path s p p'))
      (h₃ : SubstR Fresh (.exp s e₂ e₂')) :
      SubstR Fresh (.exp s (.ext e₁ p e₂) (.ext e₁' p' e₂'))
  | exp_CALL (h₁ : SubstFun s x y)
      (hl : as.length = as'.length) (h₂ : All2 (fun a b => SubstR Fresh (.arg s a b)) as as') :
      SubstR Fresh (.exp s (.call x as) (.call y as'))
  /- GAP G8: the refreshed names of one iteration are pairwise different (`hd`; upstream picks
     each separately, as in GAP G7) and from the names that `s` puts into the body (`hc`: no
     capture). Also for grammar symbols and premises. -/
  | exp_ITER (h₁ : RefreshIter Fresh it it' s') (h₂ : RefreshExppulls Fresh eps eps' s'')
      (hd : (iterVars it' eps').Nodup) (hc : ∀ x ∈ iterVars it' eps', ∀ z, (z, Exp.var x) ∉ s.exp)
      (h₃ : SubstR Fresh (.exp (s ++ s' ++ s'') e e')) (h₄ : SubstR Fresh (.iter s it' it''))
      (hl : eps'.length = eps''.length) (h₅ : All2 (fun a b => SubstR Fresh (.exppull s a b)) eps' eps'') :
      SubstR Fresh (.exp s (.iter e it eps) (.iter e' it'' eps''))
  | exp_CVT (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.exp s (.cvt e nt₁ nt₂) (.cvt e' nt₁ nt₂))
  | exp_SUB (h₁ : SubstR Fresh (.exp s e e')) (h₂ : SubstR Fresh (.typ s t₁ t₁'))
      (h₃ : SubstR Fresh (.typ s t₂ t₂')) :
      SubstR Fresh (.exp s (.sub e t₁ t₂) (.sub e' t₁' t₂'))
  | exp_MATCH (hl : as.length = as'.length) (h₁ : All2 (fun a b => SubstR Fresh (.arg s a b)) as as')
      (hl' : cls.length = cls'.length) (h₂ : All2 (fun a b => SubstR Fresh (.clause s a b)) cls cls') :
      SubstR Fresh (.exp s (.match_ as cls) (.match_ as' cls'))
  /- `$subst_path` -/
  | path_ROOT : SubstR Fresh (.path s .root .root)
  | path_THE (h : SubstR Fresh (.path s p p')) : SubstR Fresh (.path s (.the p) (.the p'))
  | path_IDX (h₁ : SubstR Fresh (.path s p p')) (h₂ : SubstR Fresh (.exp s e e')) :
      SubstR Fresh (.path s (.idx p e) (.idx p' e'))
  | path_SLICE (h₁ : SubstR Fresh (.path s p p')) (h₂ : SubstR Fresh (.exp s e₁ e₁'))
      (h₃ : SubstR Fresh (.exp s e₂ e₂')) :
      SubstR Fresh (.path s (.slice p e₁ e₂) (.slice p' e₁' e₂'))
  | path_DOT (h : SubstR Fresh (.path s p p')) : SubstR Fresh (.path s (.dot p a) (.dot p' a))
  | path_PROJ (h : SubstR Fresh (.path s p p')) : SubstR Fresh (.path s (.proj p m) (.proj p' m))
  /- `$subst_sym` (three ordered clauses for `VAR`) -/
  | sym_VAR_subst (h : (x, g) ∈ s.gram) : SubstR Fresh (.sym s (.var x []) g)
  | sym_VAR_rename (hn : ¬ (as = [] ∧ ∃ g, (x, g) ∈ s.gram)) (h₁ : (x, .var y []) ∈ s.gram)
      (hl : as.length = as'.length) (h₂ : All2 (fun a b => SubstR Fresh (.arg s a b)) as as') :
      SubstR Fresh (.sym s (.var x as) (.var y as'))
  | sym_VAR (hn : ¬ (as = [] ∧ ∃ g, (x, g) ∈ s.gram)) (hn' : ∀ y, (x, .var y []) ∉ s.gram)
      (hl : as.length = as'.length) (h₂ : All2 (fun a b => SubstR Fresh (.arg s a b)) as as') :
      SubstR Fresh (.sym s (.var x as) (.var x as'))
  | sym_NUM : SubstR Fresh (.sym s (.num n) (.num n))
  | sym_TEXT : SubstR Fresh (.sym s (.text t) (.text t))
  | sym_SEQ (hl : gs.length = gs'.length) (h : All2 (fun a b => SubstR Fresh (.sym s a b)) gs gs') :
      SubstR Fresh (.sym s (.seq gs) (.seq gs'))
  | sym_ALT (hl : gs.length = gs'.length) (h : All2 (fun a b => SubstR Fresh (.sym s a b)) gs gs') :
      SubstR Fresh (.sym s (.alt gs) (.alt gs'))
  | sym_RANGE (h₁ : SubstR Fresh (.sym s g₁ g₁')) (h₂ : SubstR Fresh (.sym s g₂ g₂')) :
      SubstR Fresh (.sym s (.range g₁ g₂) (.range g₁' g₂'))
  | sym_ATTR (h₁ : SubstR Fresh (.exp s e e')) (h₂ : SubstR Fresh (.sym s g g')) :
      SubstR Fresh (.sym s (.attr e g) (.attr e' g'))
  | sym_ITER (h₁ : RefreshIter Fresh it it' s') (h₂ : RefreshExppulls Fresh eps eps' s'')
      (hd : (iterVars it' eps').Nodup) (hc : ∀ x ∈ iterVars it' eps', ∀ z, (z, Exp.var x) ∉ s.exp)
      (h₃ : SubstR Fresh (.sym (s ++ s' ++ s'') g g')) (h₄ : SubstR Fresh (.iter s it' it''))
      (hl : eps'.length = eps''.length) (h₅ : All2 (fun a b => SubstR Fresh (.exppull s a b)) eps' eps'') :
      SubstR Fresh (.sym s (.iter g it eps) (.iter g' it'' eps''))
  /- `$subst_arg` -/
  | arg_TYP (h : SubstR Fresh (.typ s t t')) : SubstR Fresh (.arg s (.typ t) (.typ t'))
  | arg_EXP (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.arg s (.exp e) (.exp e'))
  | arg_FUN (h : SubstFun s x y) : SubstR Fresh (.arg s (.fun_ x) (.fun_ y))
  | arg_GRAM (h : SubstR Fresh (.sym s g g')) : SubstR Fresh (.arg s (.gram g) (.gram g'))
  /- `$subst_param` -/
  | param_TYP : SubstR Fresh (.param s (.typ x) (.typ x))
  | param_EXP (h : SubstR Fresh (.typ s t t')) : SubstR Fresh (.param s (.exp x t) (.exp x t'))
  | param_FUN (h₁ : SubstR Fresh (.refreshParams ps ps' s'))
      (hl : ps'.length = ps''.length) (h₂ : All2 (fun a b => SubstR Fresh (.param s a b)) ps' ps'')
      (h₃ : SubstR Fresh (.typ (s ++ s') t t')) :
      SubstR Fresh (.param s (.fun_ x ps t) (.fun_ x ps'' t'))
  | param_GRAM (h₁ : SubstR Fresh (.refreshParams ps ps' s'))
      (hl : ps'.length = ps''.length) (h₂ : All2 (fun a b => SubstR Fresh (.param s a b)) ps' ps'')
      (h₃ : SubstR Fresh (.typ (s ++ s') t t')) :
      SubstR Fresh (.param s (.gram x ps t) (.gram x ps'' t'))
  /- `$subst_prem` (upstream has no clause for `NOT`) -/
  | prem_REL (hl : as.length = as'.length) (h₁ : All2 (fun a b => SubstR Fresh (.arg s a b)) as as')
      (h₂ : SubstR Fresh (.exp s e e')) :
      SubstR Fresh (.prem s (.rel x as e) (.rel x as' e'))
  | prem_IF (h : SubstR Fresh (.exp s e e')) : SubstR Fresh (.prem s (.if_ e) (.if_ e'))
  | prem_ELSE : SubstR Fresh (.prem s .else_ .else_)
  | prem_LET (hl : qs.length = qs'.length) (h₁ : All2 (fun a b => SubstR Fresh (.param s a b)) qs qs')
      (h₂ : SubstR Fresh (.exp s e₁ e₁')) (h₃ : SubstR Fresh (.exp s e₂ e₂')) :
      SubstR Fresh (.prem s (.let_ qs e₁ e₂) (.let_ qs' e₁' e₂'))
  /- DEV D4: upstream substitutes into `eq'*`, which is unbound; the comment above that
     clause says `eq*` is already fresh, so `eq*` is used. -/
  | prem_ITER (h₁ : RefreshIter Fresh it it' s') (h₂ : RefreshExppulls Fresh eps eps' s'')
      (hd : (iterVars it' eps').Nodup) (hc : ∀ x ∈ iterVars it' eps', ∀ z, (z, Exp.var x) ∉ s.exp)
      (h₃ : SubstR Fresh (.refreshPrem pr pr' s'''))
      (h₄ : SubstR Fresh (.prem (s ++ s' ++ s'') pr' pr'')) (h₅ : SubstR Fresh (.iter s it' it''))
      (hl : eps'.length = eps''.length) (h₆ : All2 (fun a b => SubstR Fresh (.exppull s a b)) eps' eps'')
      (hl' : eqs.length = eqs'.length) (h₇ : All2 (fun a b => SubstR Fresh (.exppush (s ++ s''') a b)) eqs eqs') :
      SubstR Fresh (.prem s (.iter pr it eps eqs) (.iter pr'' it'' eps'' eqs'))
  /- `$subst_quantprems(s, {q*} pr*) = {$subst_param(s, q')*} $subst_prem(s ++ s', pr)*` -/
  | quantprems (h₁ : SubstR Fresh (.refreshParams qs qs' s'))
      (hl : qs'.length = qs''.length) (h₂ : All2 (fun a b => SubstR Fresh (.param s a b)) qs' qs'')
      (hl' : prs.length = prs'.length) (h₃ : All2 (fun a b => SubstR Fresh (.prem (s ++ s') a b)) prs prs') :
      SubstR Fresh (.quantprems s (.mk qs prs) (.mk qs'' prs'))
  | typprems (h₁ : SubstR Fresh (.refreshTyp t t' s')) (h₂ : SubstR Fresh (.refreshParams qs qs' s''))
      (h₃ : SubstR Fresh (.refreshPrems prs prs' s'''))
      (h₄ : SubstR Fresh (.typ s t' t''))
      (hl : qs'.length = qs''.length) (h₅ : All2 (fun a b => SubstR Fresh (.param (s ++ s') a b)) qs' qs'')
      (hl' : prs'.length = prs''.length)
      (h₆ : All2 (fun a b => SubstR Fresh (.prem (s ++ s' ++ s'') a b)) prs' prs'') :
      SubstR Fresh (.typprems s (.mk t (.mk qs prs)) (.mk t'' (.mk qs'' prs'')))
  /- DEV D5: upstream substitutes into the unrefreshed `pr*` although it refreshes them
     into `pr'*` (whose renaming `s'` it applies to `e`); `pr'*` is used. -/
  | expprems (h₁ : SubstR Fresh (.refreshPrems prs prs' s'))
      (h₂ : SubstR Fresh (.exp (s ++ s') e e'))
      (hl : prs'.length = prs''.length) (h₃ : All2 (fun a b => SubstR Fresh (.prem s a b)) prs' prs'') :
      SubstR Fresh (.expprems s (.mk e prs) (.mk e' prs''))
  /- `$subst_inst`, `$subst_rule`, `$subst_clause`, `$subst_prod` -/
  | inst (h₁ : SubstR Fresh (.refreshParams qs qs' s'))
      (hl : qs'.length = qs''.length) (h₂ : All2 (fun a b => SubstR Fresh (.param s a b)) qs' qs'')
      (hl' : as.length = as'.length) (h₃ : All2 (fun a b => SubstR Fresh (.arg (s ++ s') a b)) as as')
      (h₄ : SubstR Fresh (.deftyp (s ++ s') dt dt')) :
      SubstR Fresh (.inst s (.mk qs as dt) (.mk qs'' as' dt'))
  | rule (h₁ : SubstR Fresh (.refreshParams qs qs' s'))
      (hl : qs'.length = qs''.length) (h₂ : All2 (fun a b => SubstR Fresh (.param s a b)) qs' qs'')
      (h₃ : SubstR Fresh (.expprems (s ++ s') epr epr')) :
      SubstR Fresh (.rule s (.mk qs epr) (.mk qs'' epr'))
  | clause (h₁ : SubstR Fresh (.refreshParams qs qs' s'))
      (hl : qs'.length = qs''.length) (h₂ : All2 (fun a b => SubstR Fresh (.param s a b)) qs' qs'')
      (hl' : as.length = as'.length) (h₃ : All2 (fun a b => SubstR Fresh (.arg (s ++ s') a b)) as as')
      (h₄ : SubstR Fresh (.expprems (s ++ s') epr epr')) :
      SubstR Fresh (.clause s (.mk qs as epr) (.mk qs'' as' epr'))
  | prod (h₁ : SubstR Fresh (.refreshParams qs qs' s'))
      (hl : qs'.length = qs''.length) (h₂ : All2 (fun a b => SubstR Fresh (.param s a b)) qs' qs'')
      (h₃ : SubstR Fresh (.sym (s ++ s') g g')) (h₄ : SubstR Fresh (.expprems (s ++ s') epr epr')) :
      SubstR Fresh (.prod s (.mk qs g epr) (.mk qs'' g' epr'))
  /- `$args_for_params` -/
  | argsForParams_nil : SubstR Fresh (.argsForParams [] [] {})
  | argsForParams_cons (h₁ : argForParam a₁ p₁ = some s)
      (hl : ps.length = ps'.length) (h₂ : All2 (fun a b => SubstR Fresh (.param s a b)) ps ps')
      (h₃ : SubstR Fresh (.argsForParams as ps' s')) :
      SubstR Fresh (.argsForParams (a₁ :: as) (p₁ :: ps) (s ++ s'))

end

end Formal
