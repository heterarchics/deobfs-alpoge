module
public import Proofs.frame_integral_closure

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

theorem factorial_scaled_power_membership {u : K} (hu : η.is_integral_over_adjoin u) {n : ℕ} (hn : η.intermediate_bound ≤ n)
    (h : ∀ j, j < η.intermediate_bound → coeffs_bounded_by_valuation l (((n.factorial : F)⁻¹) • η.trace_polynomial (u ^ (j + 1)))) :
    u ∈ η.padic_integral_closure l := by
  have hP := char_poly_monic_Frame (η := η) u
  have total_coeff_degree := natDegree_eq_2 (η := η) u
  have key : ∀ j, j ≤ η.intermediate_bound → aeval η.T ((η.charpoly_monomial_sum u).coeff (η.intermediate_bound - j)) ∈ η.padic_integral_closure l := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Nat.sub_zero, ← total_coeff_degree, hP.coeff_natDegree, map_one]
        exact one_mem _
      obtain ⟨m, hm⟩ : j ∣ n.factorial := Nat.dvd_factorial hj0 (hj.trans hn)
      have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => Nat.factorial_ne_zero n (by simp [hm, h0])
      have h_norm_quotient : (j : F) ≠ 0 := Nat.cast_ne_zero.2 hj0.ne'
      have h1 : C (m : F) * C ((n.factorial : F)⁻¹) * C (j : F) = 1 := by
        rw [← C_mul, ← C_mul, ← C_1, hm]
        congr 1
        push_cast
        field_simp
      have heq : (η.charpoly_monomial_sum u).coeff (η.intermediate_bound - j) = -(m : F[X]) * ∑ i ∈ Finset.range j,
          (η.charpoly_monomial_sum u).coeff (η.intermediate_bound - i) * ((n.factorial : F)⁻¹ • η.trace_polynomial (u ^ (j - i))) := by
        simp_rw [mul_smul_comm, ← Finset.smul_sum, hu.char_poly_partial_sum_identity hj, smul_eq_C_mul,
          ← C_eq_natCast]
        linear_combination (-(η.charpoly_monomial_sum u).coeff (η.intermediate_bound - j)) * h1
      rw [heq, map_mul, map_neg, map_natCast, map_sum]
      refine mul_mem (neg_mem (natCast_mem _ _)) (sum_mem fun i hi => ?_)
      have hi := Finset.mem_range.1 hi
      rw [map_mul]
      refine mul_mem (ih i hi (by omega)) (aeval_of_integral_poly_in_integral_extension ?_)
      have := h (j - i - 1) (by omega)
      rwa [show j - i - 1 + 1 = j - i by omega] at this
  refine mem_integral_extension_iff.2 ⟨η.charpoly_monomial_sum u, hP, fun k => ?_, hu.char_poly_annihilates⟩
  rcases le_or_gt k η.intermediate_bound with hk | hk
  · have := key (η.intermediate_bound - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk] at this
    exact aeval_in_integral_extension_implies_integral_coeff this
  · rw [coeff_eq_zero_of_natDegree_lt (total_coeff_degree ▸ hk)]
    intro i
    simp

theorem frame_valuation_membership_criterion {u : K} (hu : u ∈ η.padic_integral_closure l) {c : F} (hc0 : c ≠ 0) (hc : l.valuation F c ≤ 1)
    {n : ℕ} (hn : η.intermediate_bound ≤ n)
    (h : ∀ j, j < η.intermediate_bound → coeffs_bounded_by_valuation l (((n.factorial : F) * c ^ n)⁻¹ • η.trace_polynomial (u ^ (j + 1)))) :
    c⁻¹ • u ∈ η.padic_integral_closure l := by
  have hu' := integral_extension_element_satisfies_bounded_holomorphic hu
  refine factorial_scaled_power_membership (IsIntegral.smul c⁻¹ hu') hn fun j hj => ?_
  rw [_root_.smul_pow, poly_map_smul (hu'.pow _)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
  have hf : ((j + 1 + k).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have heq : ((j + 1 + k).factorial : F)⁻¹ • (c⁻¹ ^ (j + 1) • η.trace_polynomial (u ^ (j + 1))) =
      c ^ k • ((((j + 1 + k).factorial : F) * c ^ (j + 1 + k))⁻¹ • η.trace_polynomial (u ^ (j + 1))) := by
    rw [smul_smul, smul_smul]
    congr 1
    rw [pow_add c (j + 1) k, inv_pow]
    field_simp
  rw [heq]
  refine aeval_in_integral_extension_implies_integral_coeff (η := η) ?_
  rw [map_smul]
  exact integral_extension_smul_closed (by rw [map_pow]; exact pow_le_one' hc _) (aeval_of_integral_poly_in_integral_extension (h j hj))

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
