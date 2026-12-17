module
public import Proofs.frame_coefficient_extraction
public import Proofs.height_inverse_bound

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain diophantine_approximation_height_bounds
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem product_power_single_increment {R : Type*} [CommMonoid R] {m : ℕ} (u : Fin m → R) (γ : Fin m → ℕ)
    (a : Fin m) : ∏ c, u c ^ ((γ + Pi.single a 1 : Fin m → ℕ) c) = u a * ∏ c, u c ^ γ c := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm (∏ c, u c ^ γ c)]
  simp [Pi.single_apply, pow_ite]

theorem uniform_height_bound_matrix (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (η : Frame F K) (k n D : ℕ) (b : Fin m → K)
      (H : ℝ), 0 ≤ H → η.intermediate_bound ≤ n → LinearIndependent F b → (∀ a, η.frame_condition_D D (η.triv k (b a))) →
      (∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ i, ht ((η.trace_polynomial (∏ a, η.triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
        (∀ a r, ht (M a r) ≤ C * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k b (γ r) (i r) (∑ e, x e • b e) := by
  obtain ⟨C, hC, index_membership⟩ := uniform_height_bound_for_inverses m
  refine ⟨C, hC, ?_⟩
  intro F K _ _ _ _ η k n D b H hH hn hb homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_approx_bound_11
  have hreg : ∀ a, η.is_integral_over_adjoin (η.triv k (b a)) := fun a => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure a).1
  let A : Matrix (Frame.frame_index_type_Frame m n D) (Fin m) F :=
    Matrix.of fun p a => η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k b p.1.1 p.1.2 (b a)
  have hind : LinearIndependent F A.col :=
    Frame.frame_linear_independence_preservation hn homogeneous_poly_eval_bound_galois_valuation_analytic_structure hb fun a => Submodule.subset_span ⟨a, rfl⟩
  have h_height_bound_36 : ∀ p a, ht (A p a) ≤ H := by
    intro p a
    have h := h_approx_bound_11 (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [product_power_single_increment] at h
  obtain ⟨I, M, h_in_z_a, hM⟩ := index_membership F (Frame.frame_index_type_Frame m n D) A H hH hind h_height_bound_36
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.frame_map_linear_in_sum hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [h_in_z_a, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
