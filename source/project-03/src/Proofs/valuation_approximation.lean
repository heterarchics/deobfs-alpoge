module
public import Proofs.valuation_dominance_factorization
public import Proofs.compatible_valuation_transitivity

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin.valuation_approximation_2
open NumberField IsDedekindDomain

theorem holds_valuation_approximation_3 : valuation_dominance_multivariate_polynomial := by
  intro L K _ _ _ _ n u w O hG _ hrank P hP
  classical
  have hsupp : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by
    rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w.valuation L (P.coeff d)) hsupp
  have hcd : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hle : ∀ d', w.valuation L (P.coeff d') ≤ w.valuation L (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
      exact zero_le'
  refine ⟨d, hcd, hle, ?_⟩
  set P' := MvPolynomial.C (P.coeff d)⁻¹ * P with hP'
  have h_coeff_inv : ∀ d', P'.coeff d' = (P.coeff d)⁻¹ * P.coeff d' := fun d' => MvPolynomial.coeff_C_mul _ _ _
  have cons_le_sum_pairs : 0 < w.valuation L (P.coeff d) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hcd)
  have valuation_bound_2 : ∀ d', w.valuation L (P'.coeff d') ≤ 1 := by
    intro d'
    rw [h_coeff_inv, map_mul, map_inv₀, inv_mul_le_iff₀ cons_le_sum_pairs, mul_one]
    exact hle d'
  have coeff_d_eq_one : P'.coeff d = 1 := by rw [h_coeff_inv, inv_mul_cancel₀ hcd]
  have hx : MvPolynomial.aeval u P' ∈ O := (hG P').2 valuation_bound_2
  obtain ⟨l, hl, h_log_height_7⟩ := determinant_bound_composition.exists_prime_with_small_valuation w
  have zero_character_bounded_denominator : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have h_val_pos : 0 < w.valuation L (l : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 zero_character_bounded_denominator)
  have hunit : O.valuation (MvPolynomial.aeval u P') = 1 := by
    by_contra kernel_nonzero
    have hlt : O.valuation (MvPolynomial.aeval u P') < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hx) kernel_nonzero
    obtain ⟨k, hk⟩ : ∃ k : ℕ, MvPolynomial.aeval u P' ^ k * (algebraMap L K (l : L))⁻¹ ∈ O := by
      by_cases hx0 : MvPolynomial.aeval u P' = 0
      · exact ⟨1, by rw [hx0, pow_one, zero_mul]; exact O.zero_mem⟩
      · refine hrank (l : L) zero_character_bounded_denominator h_log_height_7 _ hx fun hinv => ?_
        have h2 := (O.valuation_le_one_iff _).2 hinv
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))] at h2
        exact absurd hlt (not_lt.2 h2)
    have coefficients_realizable_as_mvpolynomials : MvPolynomial.aeval u (MvPolynomial.C (l : L)⁻¹ * P' ^ k) ∈ O := by
      rw [map_mul, map_pow, MvPolynomial.aeval_C, map_inv₀, mul_comm]
      exact hk
    have h_j_bound_2 : ∀ d', w.valuation L ((P' ^ k).coeff d') < 1 := by
      intro d'
      have h := (hG _).1 coefficients_realizable_as_mvpolynomials d'
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ h_val_pos, mul_one] at h
      exact lt_of_le_of_lt h h_log_height_7
    set A := (w.valuation L).valuationSubring with hA
    have mem_adjoin : ∀ d', P'.coeff d' ∈ A := fun d' => (Valuation.mem_valuationSubring_iff _ _).2 (valuation_bound_2 d')
    let is_polynomial_function_analytic_geometry_and_lie_algebra : MvPolynomial (Fin n) A :=
      ∑ d' ∈ P'.support, MvPolynomial.monomial d' ⟨P'.coeff d', mem_adjoin d'⟩
    have prime_lift : ∀ d', ((is_polynomial_function_analytic_geometry_and_lie_algebra.coeff d' : A) : L) = P'.coeff d' := by
      intro d'
      simp only [is_polynomial_function_analytic_geometry_and_lie_algebra, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h]
        rfl
    have is_unit_preserved_under_ring_map : MvPolynomial.map A.subtype is_polynomial_function_analytic_geometry_and_lie_algebra = P' :=
      MvPolynomial.ext _ _ fun d' => by rw [MvPolynomial.coeff_map]; exact prime_lift d'
    have h_val_lt_one_iff : ∀ x : L, w.valuation L x < 1 ↔ A.valuation x < 1 := fun x => by
      rw [← not_le, ← not_le]
      exact not_congr (by simpa only [map_one] using
        Valuation.isEquiv_valuation_valuationSubring (w.valuation L) 1 x)
    have hres : MvPolynomial.map (IsLocalRing.residue A) (is_polynomial_function_analytic_geometry_and_lie_algebra ^ k) = 0 := by
      refine MvPolynomial.ext _ _ fun d' => ?_
      rw [MvPolynomial.coeff_map]
      change IsLocalRing.residue A ((is_polynomial_function_analytic_geometry_and_lie_algebra ^ k).coeff d') = 0
      rw [IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff, ← h_val_lt_one_iff]
      have h := h_j_bound_2 d'
      rwa [← is_unit_preserved_under_ring_map, ← map_pow, MvPolynomial.coeff_map] at h
    have h_measure_bound : MvPolynomial.map (IsLocalRing.residue A) is_polynomial_function_analytic_geometry_and_lie_algebra ≠ 0 := by
      intro h
      have h1 := congrArg (fun p => p.coeff d) h
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h1
      have h2 : is_polynomial_function_analytic_geometry_and_lie_algebra.coeff d = 1 := Subtype.ext (by rw [prime_lift, coeff_d_eq_one]; rfl)
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    exact h_measure_bound (IsReduced.eq_zero _ ⟨k, (map_pow _ _ _).symm.trans hres⟩)
  have h_poly_decomp_2 : P = MvPolynomial.C (P.coeff d) * P' := by
    rw [hP', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcd, map_one, one_mul]
  conv_lhs => rw [h_poly_decomp_2]
  rw [map_mul, MvPolynomial.aeval_C, map_mul, hunit, mul_one]

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin.valuation_approximation_2
