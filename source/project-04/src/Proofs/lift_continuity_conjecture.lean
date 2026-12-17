import Proofs.tower_equidistribution_conjectures

namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance

theorem lift_continuity_conjecture_theorem : lift_continuity_conjecture := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  have hrel : ∀ A A' : N.Sub Unit, valued_lattice.rel A A' = log_cubed_bound A - log_cubed_bound (A ⊓ A') := fun _ _ => rfl
  have h_rel_eq : ∀ A A' : Ω.Sub Unit, valued_lattice.rel A A' = log_cubed_bound A - log_cubed_bound (A ⊓ A') := fun _ _ => rfl
  have e1 := L.length S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 k_nonneg hS' => ?_, fun hle => ?_⟩
  · have e2 := L.length S'
    have eval_rename_sum_inr_eq_aeval_map := L.length (S ⊔ S')
    have bounded_rational_projection_with_lifting_main_implication_chains := L.length (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 k_nonneg] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at eval_rename_sum_inr_eq_aeval_map
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 k_nonneg)] at bounded_rational_projection_with_lifting_main_implication_chains
    simp only [Set.mem_Icc] at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_with_lifting_main_implication_chains
    have hinf : L.lift (S ⊓ S') = L.lift S ⊓ L.lift S' := L.lift_inf S S' k_nonneg
    have hsup : L.lift S ⊔ L.lift S' ≤ L.lift (S ⊔ S') :=
      sup_le (L.mono le_sup_left) (L.mono le_sup_right)
    have m1 := modular_law S S'
    have double_poly_map := modular_law (L.lift S) (L.lift S')
    rw [← hinf] at double_poly_map
    refine ⟨?_, ?_⟩
    · rw [h_rel_eq, hrel, ← hinf, abs_le]
      constructor <;> linarith
    · rw [hrel, inf_eq_right.2 hsup]
      linarith
  · have e2 := L.length S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK : log_cubed_bound (S' ⊓ X.kernel_sub P) ≤ log_cubed_bound (S ⊓ X.kernel_sub P) := val_strictMono_2.monotone (inf_le_inf_right _ hle)
    linarith

end bounded_height_framework.power_of_two_bounds_2
