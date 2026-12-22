import Spec2MaudeLean.IL.Ast
import Spec2MaudeLean.IL.Json
import Spec2MaudeLean.IL.Inventory
import Spec2MaudeLean.IL.JsonOut
import Spec2MaudeLean.Maude.Meta
import Spec2MaudeLean.Maude.Ast
import Spec2MaudeLean.Maude.Import
import Spec2MaudeLean.Maude.Semantics
import Spec2MaudeLean.Maude.Assumptions
import Spec2MaudeLean.Maude.Examples
import Spec2MaudeLean.Maude.Invariant
import Spec2MaudeLean.Goal
import Spec2MaudeLean.Exec
import Spec2MaudeLean.ExecCheck
import Spec2MaudeLean.RelRules
import Spec2MaudeLean.RelRulesCheck
import Spec2MaudeLean.RelIL
import Spec2MaudeLean.RelEv
import Spec2MaudeLean.SubstEx
import Spec2MaudeLean.View
import Spec2MaudeLean.RelClosed
import Spec2MaudeLean.IlDen
import Spec2MaudeLean.RuleWt
import Spec2MaudeLean.RuleTr
import Spec2MaudeLean.RuleCo
import Spec2MaudeLean.RuleIns
import Spec2MaudeLean.RuleGu
import Spec2MaudeLean.RulePg
import Spec2MaudeLean.RuleEx
import Spec2MaudeLean.RuleEm
import Spec2MaudeLean.RuleTh
import Spec2MaudeLean.RuleSo
import Spec2MaudeLean.RuleNa
import Spec2MaudeLean.RuleIe
import Spec2MaudeLean.RuleCd
import Spec2MaudeLean.RulePu
import Spec2MaudeLean.RuleBi
import Spec2MaudeLean.RuleEq
import Spec2MaudeLean.RuleCk
import Spec2MaudeLean.RuleCb
import Spec2MaudeLean.RuleCr
import Spec2MaudeLean.Maude.Obs
import Spec2MaudeLean.Encode
import Spec2MaudeLean.DefIL
import Spec2MaudeLean.DefMaude
import Spec2MaudeLean.DefVar
import Spec2MaudeLean.Check
import Spec2MaudeLean.Formal.Syntax
import Spec2MaudeLean.Formal.Prelim
import Spec2MaudeLean.Formal.Subst
import Spec2MaudeLean.Formal.Semantics
import Spec2MaudeLean.Formal.FromIL
import Spec2MaudeLean.Formal.Examples

/-!
# Spec2MaudeLean

Translation validation of Spec2Maude output against the SpecTec IL.
See `PLAN.md` for the step order and scope.
-/
