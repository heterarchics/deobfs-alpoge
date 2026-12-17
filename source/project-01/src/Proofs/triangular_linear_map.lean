import Proofs.witt_frobenius_approximation_2

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework_2.algebraic_number_theory_minkowski

namespace triangular_linear_map

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem single_coeff_zero_eq [DecidableEq ι] (a l : G.dimension_parameters dep) :
    ((Pi.single a (1 : witt_vector_over_Zp p) : G.dimension_parameters dep → witt_vector_over_Zp p) l).coeff 0 = (Pi.single a (1 : probabilistic_independence_bounds.alg_closure p) : G.dimension_parameters dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]

def shear_map (c : ι → probabilistic_independence_bounds.alg_closure p) : (G.dimension_parameters dep → probabilistic_independence_bounds.alg_closure p) →ₗ[probabilistic_independence_bounds.alg_closure p] (G.dimension_parameters dep → probabilistic_independence_bounds.alg_closure p) where
  toFun x α := x α + if α.2 then c α.1.fst_2 * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring

theorem triangular_linear_map_injective (c : ι → probabilistic_independence_bounds.alg_closure p) : LinearMap.ker (shear_map (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [shear_map] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [shear_map, hf] using congrFun h (β, true)

end triangular_linear_map

open triangular_linear_map in
theorem matrix_of_single_is_valid_matrix : triangular_linear_map := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.adjugate_matrix_from_b dep y fun α : G.dimension_parameters dep => Pi.single α (1 : witt_vector_over_Zp p)) α l).coeff 0) =
      shear_map (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (probabilistic_independence_bounds.alg_closure p) (G.dimension_parameters dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.adjugate_matrix_from_b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, single_coeff_zero_eq] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [shear_map, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (probabilistic_independence_bounds.alg_closure p) (G.dimension_parameters dep)).linearIndependent.map'
    (shear_map (dep := dep) fun i => (y i).coeff 0) (triangular_linear_map_injective _)
  rw [← key] at h
  exact h

end bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
