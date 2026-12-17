import Proofs.valuation_wronskian_bound_2
import Proofs.transcendence_basis_replacement
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
open GT

theorem swap_sum_components (sub : derivation_approximation_framework.subgroup_from_local_data) (add : derivation_approximation_framework.transitivity_of_finitely_generated_property) : derivation_approximation_framework.bounded_height_difference := by
  classical
  intro k L _ _ _ _ ι _ W h
  let _ := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, transcendence_basis_derivation_property k (s.sup W : IntermediateField k L) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨(intermediate_field_fg_equiv _).2 IntermediateField.fg_bot, 0, Fin.elim0, Fin.elim0, 1, 1, fg_top_has_transcendence_basis, Subsingleton.elim _ _, one_pos,
        one_ne_zero, fun O _ _ => ⟨1, Fin.elim0, by simp⟩, fun i => i.elim0⟩
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      obtain ⟨_, _, j, f, a⟩ := hensel_derivative_val_one_factorization (W i) (s.sup W) ((intermediate_field_fg_equiv _).1 (h i).1) ((intermediate_field_fg_equiv _).1 ih.1)
      exact add k (W i) _ (h i) (sub k (W i) _ _ j ih f a)
  rw [← Finset.sup_univ_eq_iSup]
  exact key _

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
