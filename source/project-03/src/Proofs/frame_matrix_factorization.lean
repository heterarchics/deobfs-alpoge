module
public import Proofs.matrix_inverse_height
public import Proofs.uniform_height_bound_3
import all Proofs.uniform_height_bound_3

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain diophantine_approximation_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem Frame.frame_size_bound_with_matrix_factorization {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {J : ℝ} {η : Frame F K} {k m n D : ℕ} {u : Fin m → K} (hm : m ≤ G^[i] b)
    (hn : η.intermediate_bound ≤ n) (hu : LinearIndependent F u) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ a, η.frame_condition_D D (η.triv k (u a)))
    (pred_trace : ∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ j,
      (make_size_from_height_scaled F J).size ((η.trace_polynomial (∏ a, η.triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
      (∀ a r, (make_size_from_height_scaled F J).size (M a r) ≤ G^[i + 5] b) ∧
      ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k u (γ r) (I r) (∑ e, x e • u e) := by
  have hreg : ∀ a, η.is_integral_over_adjoin (η.triv k (u a)) := fun a => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure a).1
  let A : Matrix (Frame.frame_index_type_Frame m n D) (Fin m) F :=
    Matrix.of fun p a => η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k u p.1.1 p.1.2 (u a)
  have hind : LinearIndependent F A.col :=
    Frame.frame_linear_independence_preservation hn homogeneous_poly_eval_bound_galois_valuation_analytic_structure hu fun a => Submodule.subset_span ⟨a, rfl⟩
  have hA : ∀ p a, (make_size_from_height_scaled F J).size (A p a) ≤ G^[i] b := by
    intro p a
    have h := pred_trace (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [product_power_single_increment] at h
  obtain ⟨I, M, h_in_z_a, hM⟩ := matrix_inverse_height_bound hG hm hind hA
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.frame_map_linear_in_sum hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [h_in_z_a, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
