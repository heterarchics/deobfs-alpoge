module
public import Auxiliary.sum_type_bijection
public import Auxiliary.sorting_network
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace sorting_network_permutation_bounds
open Finset cone_color_count
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def perm_from_product_equiv {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) :
    Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma perm_from_product_equiv_apply {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    perm_from_product_equiv ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by
  simp [perm_from_product_equiv]

def select_from_pair {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H :=
  cond b (port p.1) p.2

end
end sorting_network_permutation_bounds
