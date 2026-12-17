module
public import Proofs.artin_schreier_lifting

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

theorem nonvanishing_linear_combination_exists_descent_data_frobenius_lifting : nonvanishing_linear_combination_descent_data_frobenius_lifting := by
  classical
  intro k Λ D _ _ _ _ S _ _ v boolean_component_weight
  have kernel_nonzero : ∀ j, LinearMap.ker (Fintype.linearCombination k (v j)) ≠ ⊤ := by
    intro j htop
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (boolean_component_weight j)
    have hmem : Pi.single l (1 : k) ∈ LinearMap.ker (Fintype.linearCombination k (v j)) :=
      htop ▸ Submodule.mem_top
    exact hl (by simpa [Fintype.linearCombination_apply_single] using hmem)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ kernel_nonzero
  exact ⟨c, fun j => by simpa [Fintype.linearCombination_apply] using hc j⟩

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
