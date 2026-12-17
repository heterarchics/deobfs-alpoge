module
public import Proofs.valuation_subring_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open diophantine_approximation_height_bounds

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.adjoin_subalgebra b)}

private lemma integral_one_kahler_differential_scheme_theory : P.not_in_prime_condition b q 1 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simp⟩

private lemma integral_mul_kahler_differential_scheme_theory {y y' : P.K} (h : P.not_in_prime_condition b q y) (h' : P.not_in_prime_condition b q y') :
    P.not_in_prime_condition b q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_val_le_one_2⟩ := h'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have hmem := (P.adjoin_subalgebra b).mul_mem hsy h_val_le_one_2
  convert hmem using 1
  push_cast
  ring

private lemma integral_finprod {ι : Type} [Fintype ι] {y : ι → P.K}
    (h : ∀ i, P.not_in_prime_condition b q (y i)) : P.not_in_prime_condition b q (∏ i, y i) :=
  Finset.prod_induction _ _ (fun _ _ => integral_mul_kahler_differential_scheme_theory) integral_one_kahler_differential_scheme_theory fun i _ => h i

private lemma integral_decomposition_kahler_differential_scheme_theory {z : P.K} (hz : P.not_in_prime_condition b q z) :
    ∃ u, P.unit_condition b q u ∧ P.not_in_prime_condition b q u ∧ ∀ j, P.shift_deriv j z = P.shift_deriv j u := by
  obtain ⟨s, hs, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hz
  set a : P.adjoin_subalgebra b := ⟨s * z, log_height_upper_bound_height_bounds_and_monotonicity⟩ with a_norm_sq
  have ha : (a : P.K) = s * z := rfl
  by_cases haq : a ∈ q.asIdeal
  · have map_4 : a + s ∉ q.asIdeal := fun h => hs (by simpa using q.asIdeal.sub_mem h haq)
    have transcendence_basis_implies_intermediate_field_generation : (s : P.K) * (z + 1) = ((a + s : P.adjoin_subalgebra b) : P.K) := by
      rw [Subalgebra.coe_add, ha]
      ring
    have kernel_nonzero : z + 1 ≠ 0 := by
      intro h0
      have h1 : (a + s : P.adjoin_subalgebra b) = 0 := Subtype.ext (by rw [← transcendence_basis_implies_intermediate_field_generation, h0, mul_zero]; rfl)
      exact map_4 (h1 ▸ q.asIdeal.zero_mem)
    have hreg : P.not_in_prime_condition b q (z + 1) := ⟨s, hs, transcendence_basis_implies_intermediate_field_generation ▸ (a + s).2⟩
    have hinv : P.not_in_prime_condition b q (z + 1)⁻¹ := by
      refine ⟨a + s, map_4, ?_⟩
      rw [← transcendence_basis_implies_intermediate_field_generation, mul_inv_cancel_right₀ kernel_nonzero]
      exact s.2
    refine ⟨z + 1, ⟨kernel_nonzero, fun _ => ⟨0, ?_, ?_⟩⟩, hreg, fun j => ?_⟩
    · rwa [pow_zero, one_mul]
    · rwa [pow_zero, one_mul]
    · rw [map_add, Derivation.map_one_eq_zero, add_zero]
  · have kernel_nonzero : z ≠ 0 := by
      rintro rfl
      exact haq (by
        have h0 : a = 0 := Subtype.ext (by rw [ha, mul_zero]; rfl)
        exact h0 ▸ q.asIdeal.zero_mem)
    have hinv : P.not_in_prime_condition b q z⁻¹ := by
      refine ⟨a, haq, ?_⟩
      rw [ha, mul_inv_cancel_right₀ kernel_nonzero]
      exact s.2
    refine ⟨z, ⟨kernel_nonzero, fun _ => ⟨0, ?_, ?_⟩⟩, ⟨s, hs, log_height_upper_bound_height_bounds_and_monotonicity⟩, fun _ => rfl⟩
    · rw [pow_zero, one_mul]
      exact ⟨s, hs, log_height_upper_bound_height_bounds_and_monotonicity⟩
    · rwa [pow_zero, one_mul]

private lemma vandermonde_det_formula (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    (Matrix.of fun i j => P.shift_deriv j (u i)).det = (∏ i, u i) * P.determinant_ratio u := by
  rw [Pair.determinant_ratio, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.diagonal_mul, mul_div_cancel₀ _ (hu i)]

theorem main_result_pair_membership_holds : property_v_pair_membership := by
  intro P m f hf b q
  obtain ⟨t, c, z, hc, hz, hfz⟩ := hf b q
  choose u hu hreg homogeneous_poly_deriv_at_zero using fun a e i => integral_decomposition_kahler_differential_scheme_theory (hz a e i)
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u,
    fun a => integral_mul_kahler_differential_scheme_theory (hc a) (integral_finprod fun e => integral_finprod fun i => hreg a e i),
    hu, ?_⟩
  rw [pow_zero, div_one, hfz]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [homogeneous_poly_deriv_at_zero]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun e _ =>
    vandermonde_det_formula (u a e) fun i => (hu a e i).1

end bounded_height_framework.V.extended_scheme_height_properties
