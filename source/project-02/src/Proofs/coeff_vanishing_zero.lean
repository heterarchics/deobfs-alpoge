import Proofs.hensel_dvr_implications
import Proofs.homogenize_trivariate_poly
import Proofs.homogeneous_division_reindex
import Proofs.homogeneous_decomposition_split
import Proofs.hahn_series_aeval
import Proofs.homogeneous_poly_vanishing_2

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.coeff_vanishing_zero

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.homogenization_and_approximation

variable {D : Type} [CommRing D] [IsDomain D]

theorem coeff_vanishing_implies_zero (hB : hensel_laurent_derivatives) (hK : kernel_intersection_bound) {δ : ℕ} {G : quotient_etale_pderiv_vanishing D} {X : Fin 3 → D⸨X⸩}
    (hP : normalized_hensel_setup δ G X) {E : ℕ → quotient_etale_pderiv_vanishing D} (hE : good_sequence_def_homogenization_and_approximation δ X E) :
    ∀ y ∈ special_subalgebra X, (∀ n ≤ 0, y.coeff n = 0) → y = 0 := by
  intro y hy hy0
  obtain ⟨hG, hS, h1, h_log_height_nonneg_4, hX1, ρ, hρ⟩ := hP
  have hc := hρ.2.1
  have c0 : (X 0).coeff 0 = 0 := by simpa using (hc 0).1
  have c1 : (X 1).coeff 0 = 1 := by simpa using (hc 1).1
  have c2 : (X 2).coeff 0 = 0 := by simpa using (hc 2).1
  have hreg : is_integral_over_adjoin X y := (((hB δ D G hG).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, e1⟩, ⟨N', H', h_apply_27, e2⟩⟩ :=
    (smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_decomposition_membership.iff_two_sided c0 c1 c2 y).mp hreg
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases hn.lt_or_eq with h | h
    · exact (hc 2).2 n h
    · rw [h]; exact c2
  obtain ⟨total_coeff_degree, hu, hw, ht⟩ := hE (N + N')
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) total_coeff_degree
  have hyR : y ∈ (aeval X : quotient_etale_pderiv_vanishing D →ₐ[D] D⸨X⸩).range := by
    refine smooth_approximation_tools_2.hahn_series_homogeneous.aeval_range_basic_properties.range_membership_criterion h_log_height_nonneg_4 hX1 hz (N := N) (M := N + N' + 1) (by omega)
      ⟨E (N + N'), rfl⟩ hu hw ht (fun n hn => hy0 n hn.le) ⟨H, e1.symm⟩ ?_
    refine ⟨H' * MvPolynomial.X 2 ^ (N + 1), ?_⟩
    show aeval X (H' * MvPolynomial.X 2 ^ (N + 1)) = _
    rw [map_mul, map_pow, aeval_X, ← e2, mul_assoc, ← pow_add]
    congr 2
    omega
  obtain ⟨K, h_witness_41⟩ := hyR
  have h_nf_bounds : aeval X K = y := h_witness_41
  have h_product_nonneg_2 := homogenize_is_homogeneous_root_height_bounds_3_2 (F := K) (D := K.totalDegree) le_rfl
  obtain ⟨Q, K0, hK0, h_k0_def, h_intersection_eq⟩ := smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_division_reindexing.matrix_poly_decomposition hδ hG h1 h_product_nonneg_2
  obtain ⟨Q', H0, h_alg_indep_apply, h_matrix_decomp, kernel_ball_eq⟩ := smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_division_reindexing.matrix_poly_decomposition hδ hG h1 hH
  have hGX : aeval X G = 0 := hρ.1
  have vK : aeval X K0 = y := by
    have := congrArg (aeval X) h_intersection_eq
    rw [aeval_homogenize_preserved hX1, map_add, map_mul, hGX, zero_mul, zero_add] at this
    rw [← this, h_nf_bounds]
  have h_in_transcendence_framework : aeval X H0 = aeval X H := by
    have := congrArg (aeval X) kernel_ball_eq
    rw [map_add, map_mul, hGX, zero_mul, zero_add] at this
    exact this.symm
  set norm_quotient_bound := K.totalDegree
  set F : quotient_etale_pderiv_vanishing D := MvPolynomial.X 0 ^ N * K0 - MvPolynomial.X 1 ^ norm_quotient_bound * H0 with h_theta_zero_linear
  have h_f_prop : F.IsHomogeneous (N + norm_quotient_bound) := by
    refine ((isHomogeneous_X_pow 0 N).mul hK0).sub ?_
    rw [add_comm]
    exact (isHomogeneous_X_pow 1 norm_quotient_bound).mul h_alg_indep_apply
  have h_exists_f_3 : degreeOf 2 F < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le 2 _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact h_k0_def
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact h_matrix_decomp
  have hF0 : aeval X F = 0 := by
    rw [h_theta_zero_linear, map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, vK, h_in_transcendence_framework, ← e1, hX1, one_pow,
      one_mul, mul_comm, sub_self]
  have h_normalized_ratio := smooth_approximation_tools_2.hahn_series_homogeneous.homogeneous_poly_vanishing_2.homogeneous_poly_vanishing hK ⟨hG, hS, h1, h_log_height_nonneg_4, hX1, ρ, hρ⟩ h_f_prop h_exists_f_3 hF0
  have q_exists : MvPolynomial.X 0 ^ N * K0 = MvPolynomial.X 1 ^ norm_quotient_bound * H0 := sub_eq_zero.mp h_normalized_ratio
  have hsupp : ∀ m ∈ K0.support, m = Finsupp.single 1 norm_quotient_bound := by
    intro m hm
    have kernel_nonzero : (MvPolynomial.X 0 ^ N * K0).coeff (Finsupp.single 0 N + m) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hm
    rw [q_exists, X_pow_eq_monomial, coeff_monomial_mul'] at kernel_nonzero
    split_ifs at kernel_nonzero with hle
    · have hdm : m 0 + m 1 + m 2 = norm_quotient_bound := by
        have := hK0 (mem_support_iff.mp hm)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
      have padic_val_bound := Finsupp.le_def.mp hle 1
      simp at padic_val_bound
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl kernel_nonzero
  have h_k0_monomial : K0 = monomial (Finsupp.single 1 norm_quotient_bound) (K0.coeff (Finsupp.single 1 norm_quotient_bound)) := by
    ext m
    rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra kernel_nonzero
      exact h (hsupp m (mem_support_iff.mpr kernel_nonzero)).symm
  have hyc : y = algebraMap D D⸨X⸩ (K0.coeff (Finsupp.single 1 norm_quotient_bound)) := by
    rw [← vK]
    conv_lhs => rw [h_k0_monomial]
    rw [aeval_monomial, Finsupp.prod_single_index (by simp), hX1, one_pow, mul_one]
  have hc0 : K0.coeff (Finsupp.single 1 norm_quotient_bound) = 0 := by
    have := hy0 0 le_rfl
    rw [hyc, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
    simpa using this
  rw [hyc, hc0, map_zero]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.coeff_vanishing_zero
