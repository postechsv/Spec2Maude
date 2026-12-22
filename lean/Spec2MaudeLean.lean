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
