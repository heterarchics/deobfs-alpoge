module
public import Proofs.witt_vector_jacobian_substitution

@[expose] public section

namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.bounded_pole_structure
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)

private lemma aeval_X_equals_C {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem main_theorem_number_field_approximation_and_witt_vectors_2 : nonvanishing_under_weight_bound := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : local_chart_data_theta_series_lie_algebra K (m + 1) ι →ₐ[K] poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => embed_index_gaussian_theta_transformations m (e.symm i)) (q.coeff b') *
        (∏ i, X (embed_index_gaussian_theta_transformations m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b')) *
        ∏ v ∈ b'.support, X (successor_index_embedding m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b')) * monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => embed_index_gaussian_theta_transformations m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert aeval_X_equals_C (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (embed_index_gaussian_theta_transformations m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [embed_index_gaussian_theta_transformations]
    have h3 :
        Φ (∏ v ∈ b'.support, X (successor_index_embedding m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [successor_index_embedding]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (frobenius_lift_polynomial p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b) := by
    unfold frobenius_lift_polynomial
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ kernel_nonzero
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h kernel_nonzero, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, poly_radius_coeff_zero] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm

end bounded_height_framework_2.V.four_distinct_indices
