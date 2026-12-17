import Proofs.field_jacobian_criterion_3

namespace bounded_height_framework.field_jacobian_criterion_main

theorem nonarchimedean_determinant_bound_field_jacobian_criterion_main_2 : nonarchimedean_determinant_bound_field_jacobian_criterion_main_3 := by
  intro L _ v s N b boolean_component_weight hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := boolean_component_weight.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  have bounded_dep_constant : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, bounded_dep_constant, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end bounded_height_framework.field_jacobian_criterion_main
