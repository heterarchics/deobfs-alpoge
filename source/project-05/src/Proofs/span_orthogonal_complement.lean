import Mathlib.Algebra.Module.StablyFree.Basic
import Proofs.compatible_morphism_props
import Proofs.system_data_valid_solution

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Matrix Submodule

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem span_orthogonal_complement_char {w : ι → F} :
    w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h =>
    by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

end

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

theorem compatibility_condition_algebraic_height_bounds_5.isogeny_from_kernel_and_action {K : intermediate_field_Q_galois_scheme_definitions} {x : system_data_type} {A B : proper_integral_group_obj K}
    (h : compatibility_condition_algebraic_height_bounds_5 x A) (k : compatibility_condition_algebraic_height_bounds_5 x B) :
    isomorphic_modules_with_compatible_map A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact chart_equivalence_implies_module_isomorphism c c' (fun y => (h y).trans (k y).symm) z z'

end matrix_quadratic_forms

end
