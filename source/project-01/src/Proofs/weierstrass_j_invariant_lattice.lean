import Mathlib
import Proofs.weierstrass_p_lattice_equality
import Proofs.eisenstein_series_lattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.J.weierstrass_p_lattice_equality

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

theorem zeta4_zeta6_cubic_relation_weierstrass_p_lattice_equality : (60 * (2 * riemannZeta 4)) ^ 3 = 27 * (140 * (2 * riemannZeta 6)) ^ 2 ∧
    140 * (2 * riemannZeta 6) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_four, elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.riemann_zeta_six_eq_pi6_over_945]
    ring
  · rw [elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.riemann_zeta_six_eq_pi6_over_945]
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ) (by norm_num)))

theorem discriminant_nonzero_and_j_invariant_for_tau (τ : ℍ) (h : 0 < ((τ : ℂ) / 1).im) :
    (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ h).g₂ ^ 3 - 27 * (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ h).g₃ ^ 2 ≠ 0 ∧
      abc_analytic_foundation.P.j_invariant_from_period_pair (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ h) = abc_analytic_foundation.j_invariant_abc_analytic_foundation τ := by
  obtain ⟨hα, hβ⟩ := zeta4_zeta6_cubic_relation_weierstrass_p_lattice_equality
  set α : ℂ := 60 * (2 * riemannZeta 4) with h_alpha_def
  set β : ℂ := 140 * (2 * riemannZeta 6) with h_degree_bound_39
  have hG := elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_lattice_relation_theorem (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ h) τ rfl rfl
  have hA : (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ h).g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, h_alpha_def]
    ring
  have hB : (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ h).g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, h_degree_bound_39]
    ring
  have reduction_coordinate_height_dichotomy : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  have hd : (α * E₄ τ) ^ 3 - 27 * (β * E₆ τ) ^ 2 = 27 * 1728 * β ^ 2 * discriminant τ := by
    linear_combination E₄ τ ^ 3 * hα - 27 * β ^ 2 * reduction_coordinate_height_dichotomy
  have moller_character_formula : 27 * 1728 * β ^ 2 * discriminant τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) hΔ
  refine ⟨by rw [hA, hB, hd]; exact moller_character_formula, ?_⟩
  rw [abc_analytic_foundation.P.j_invariant_from_period_pair, hA, hB, hd, abc_analytic_foundation.j_invariant_abc_analytic_foundation, div_eq_div_iff moller_character_formula hΔ]
  linear_combination 1728 * E₄ τ ^ 3 * discriminant τ * hα

theorem parameter_bounds_from (L L' : PeriodPair) (s : ℂ) (hs : s ≠ 0) (h1 : L'.ω₁ = s * L.ω₁)
    (h2 : L'.ω₂ = s * L.ω₂) :
    L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ∧
      abc_analytic_foundation.P.j_invariant_from_period_pair L' = abc_analytic_foundation.P.j_invariant_from_period_pair L := by
  obtain ⟨e2, phi_preserves_sum_condition⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.g_invariants_scaling_theorem L L' s hs h1 h2
  have hu : s⁻¹ ^ 12 ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
  refine ⟨by rw [e2, phi_preserves_sum_condition]; ring, ?_⟩
  rw [abc_analytic_foundation.P.j_invariant_from_period_pair, abc_analytic_foundation.P.j_invariant_from_period_pair, e2, phi_preserves_sum_condition,
    show 1728 * (s⁻¹ ^ 4 * L.g₂) ^ 3 = s⁻¹ ^ 12 * (1728 * L.g₂ ^ 3) by ring,
    show (s⁻¹ ^ 4 * L.g₂) ^ 3 - 27 * (s⁻¹ ^ 6 * L.g₃) ^ 2 =
      s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring,
    mul_div_mul_left _ _ hu]

theorem period_pair_discriminant_nonzero_and_j_eq_modular (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧ abc_analytic_foundation.P.j_invariant_from_period_pair L = abc_analytic_foundation.upper_half_part (L.ω₂ / L.ω₁) := by
  have h1 := elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.omega1_nonzero_eisenstein_series_modular_parametrization L
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, h⟩
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  obtain ⟨hd, hj⟩ := discriminant_nonzero_and_j_invariant_for_tau τ hτ
  obtain ⟨sd, sj⟩ := parameter_bounds_from (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ hτ) L L.ω₁ h1
    (show L.ω₁ = L.ω₁ * 1 by ring) (show L.ω₂ = L.ω₁ * (L.ω₂ / L.ω₁) by field_simp)
  refine ⟨by rw [sd]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h1)) hd, ?_⟩
  rw [sj, hj]
  exact (abc_analytic_foundation.j_invariant_coeq τ).symm

theorem g_eq_of_range_eq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  refine ⟨?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.period_pair_G_eq_of_lattice_eq_eisenstein_series_modular_parametrization L L' h]
  · rw [PeriodPair.g₃, PeriodPair.g₃, elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.period_pair_G_eq_of_lattice_eq_eisenstein_series_modular_parametrization L L' h]

theorem period_pair_discriminant_nonzero (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨L', hL, hpos⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.period_pair_normalized_exists L
  obtain ⟨e2, phi_preserves_sum_condition⟩ := g_eq_of_range_eq L L' hL.symm
  rw [e2, phi_preserves_sum_condition]
  exact (period_pair_discriminant_nonzero_and_j_eq_modular L' hpos).1

theorem j_invariant_from_lattice_formula (L : PeriodPair) (l : ℂ) (h : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) :
    abc_analytic_foundation.P.j_invariant_from_period_pair L = (elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ := by
  rw [← elliptic_torsion_conjecture.weierstrass_period_bounds.U.period_pair_determines_lattice L l h]
  have hc : (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l)).c₄ = 12 * L.g₂ := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization]
    ring
  have hD : (elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l)).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization]
    ring
  rw [hc, hD, abc_analytic_foundation.P.j_invariant_from_period_pair]
  ring

theorem equal_j_implies_lattice_scaling (L L' : PeriodPair) (hj : abc_analytic_foundation.P.j_invariant_from_period_pair L = abc_analytic_foundation.P.j_invariant_from_period_pair L') :
    ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ) := by
  obtain ⟨L1, complexification_tensor_lift_2, hpos⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.period_pair_normalized_exists L
  obtain ⟨e2, phi_preserves_sum_condition⟩ := g_eq_of_range_eq L L1 complexification_tensor_lift_2.symm
  have hA := period_pair_discriminant_nonzero L1
  have ha := period_pair_discriminant_nonzero L'
  have hr : L1.g₂ ^ 3 * L'.g₃ ^ 2 = L'.g₂ ^ 3 * L1.g₃ ^ 2 := by
    have h0 := hj
    rw [abc_analytic_foundation.P.j_invariant_from_period_pair, abc_analytic_foundation.P.j_invariant_from_period_pair, e2, phi_preserves_sum_condition, div_eq_div_iff hA ha] at h0
    linear_combination (-1 / 46656 : ℂ) * h0
  obtain ⟨s, hs, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.cubic_scaling_existence _ _ _ _
    (fun h => hA (sub_eq_zero.mpr h)) (fun h => ha (sub_eq_zero.mpr h)) hr
  have hp : 0 < ((s * L1.ω₂) / (s * L1.ω₁)).im := by
    rw [mul_div_mul_left _ _ hs]
    exact hpos
  obtain ⟨f2, pair_three_eq_not⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.g_invariants_scaling_theorem L1 (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane _ _ hp) s hs rfl rfl
  have h_det_bound : (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane _ _ hp).lattice = L'.lattice :=
    abc_analytic_foundation.J.period_pair_determined_by_invariants_instance _ L' (by rw [f2, pfaffian_as_determinant_of_submatrix]) (by rw [pair_three_eq_not, h_unit_valuation_2])
  refine ⟨s, hs, ?_⟩
  rw [← h_det_bound, ← complexification_tensor_lift_2]
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane _ _ hp).lattice =
      L1.lattice.map (LinearMap.mulLeft ℤ s) := by
    rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
    rfl
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Submodule.map_coe]
  rfl

theorem period_pair_integer_independence (τ : ℍ) {a b : ℤ} (h : (a : ℂ) * (τ : ℂ) + b = 0) : a = 0 ∧ b = 0 := by
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hasFDeriv_im_of_hasDerivAt
  have ha : a = 0 := by
    rcases mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (ne_of_gt τ.im_pos)
  refine ⟨ha, ?_⟩
  rw [ha] at h
  simpa using h

theorem j_invariant_fundamental_domain_result : abc_analytic_foundation.P.j_invariant_fundamental_domain := by
  intro τ τ' hj
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  have hτ' : 0 < ((τ' : ℂ) / 1).im := by
    rw [div_one]
    exact τ'.im_pos
  obtain ⟨s, hs, hL⟩ := equal_j_implies_lattice_scaling (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ hτ)
    (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ' hτ') (by rw [(discriminant_nonzero_and_j_invariant_for_tau τ hτ).2, (discriminant_nonzero_and_j_invariant_for_tau τ' hτ').2, hj])
  have m1 : (1 : ℂ) ∈ (fun z => s * z) '' ((elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₁_mem_lattice _
  have rho_inv_mul_eq_one : (τ' : ℂ) ∈ (fun z => s * z) '' ((elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₂_mem_lattice _
  have implication_chain_14 : s ∈ ((elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨1, PeriodPair.ω₁_mem_lattice _, mul_one s⟩
  have galois_division_valuation : s * (τ : ℂ) ∈ ((elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨τ, PeriodPair.ω₂_mem_lattice _, rfl⟩
  obtain ⟨x1, hx1, e1⟩ := m1
  obtain ⟨C0prime_lower_bound, hx2, e2⟩ := rho_inv_mul_eq_one
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hx1
  obtain ⟨r, t, monic_root_height_bound⟩ := PeriodPair.mem_lattice.mp hx2
  obtain ⟨h_mem_lattice_2, n1, h3⟩ := PeriodPair.mem_lattice.mp implication_chain_14
  obtain ⟨h_mem_lattice_4, real_combined_power_bound, h4⟩ := PeriodPair.mem_lattice.mp galois_division_valuation
  change (p : ℂ) * 1 + q * τ = x1 at hpq
  change (r : ℂ) * 1 + t * τ = C0prime_lower_bound at monic_root_height_bound
  change (h_mem_lattice_2 : ℂ) * 1 + n1 * τ' = s at h3
  change (h_mem_lattice_4 : ℂ) * 1 + real_combined_power_bound * τ' = s * τ at h4
  have weighted_finsupp_sum_def : s * ((p : ℂ) + q * τ) = 1 := by rw [← e1, ← hpq, mul_one]
  have E2 : s * ((r : ℂ) + t * τ) = τ' := by rw [← e2, ← monic_root_height_bound, mul_one]
  have choice_I2_lower_bound := period_pair_integer_independence τ' (a := r * n1 + t * real_combined_power_bound - 1) (b := r * h_mem_lattice_2 + t * h_mem_lattice_4) (by
    push_cast
    linear_combination (r : ℂ) * h3 + (t : ℂ) * h4 + E2)
  have choice_alpha_exponential_bound := period_pair_integer_independence τ' (a := p * n1 + q * real_combined_power_bound) (b := p * h_mem_lattice_2 + q * h_mem_lattice_4 - 1) (by
    push_cast
    linear_combination (p : ℂ) * h3 + (q : ℂ) * h4 + weighted_finsupp_sum_def)
  have det_bound_divisibility : (t * p - r * q) * (real_combined_power_bound * h_mem_lattice_2 - h_mem_lattice_4 * n1) = 1 := by
    have ha : r * n1 + t * real_combined_power_bound = 1 := by linarith [choice_I2_lower_bound.1]
    have hb : r * h_mem_lattice_2 + t * h_mem_lattice_4 = 0 := choice_I2_lower_bound.2
    have hc : p * n1 + q * real_combined_power_bound = 0 := choice_alpha_exponential_bound.1
    have hd : p * h_mem_lattice_2 + q * h_mem_lattice_4 = 1 := by linarith [choice_alpha_exponential_bound.2]
    linear_combination (p * h_mem_lattice_2 + q * h_mem_lattice_4) * ha + hd - (r * h_mem_lattice_2 + t * h_mem_lattice_4) * hc
  have pm_intertwining_2 : t * p - r * q = 1 ∨ t * p - r * q = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one det_bound_divisibility
  have key : (τ' : ℂ) * ((p : ℂ) + q * τ) = r + t * τ := by
    linear_combination ((r : ℂ) + t * τ) * weighted_finsupp_sum_def - ((p : ℂ) + q * τ) * E2
  have re_congr := congrArg Complex.re key
  have killing_form_extension := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im] at re_congr killing_form_extension
  have hsq : τ'.im * (((p : ℝ) + q * τ.re) ^ 2 + (q * τ.im) ^ 2) = ((t : ℝ) * p - r * q) * τ.im := by
    linear_combination ((p : ℝ) + q * τ.re) * killing_form_extension - (q : ℝ) * τ.im * re_congr
  have h_bezout_identity : t * p - r * q = 1 := by
    rcases pm_intertwining_2 with h | h
    · exact h
    · exfalso
      have hr : ((t : ℝ) * p - r * q) = -1 := by exact_mod_cast h
      rw [hr] at hsq
      have := τ.im_pos
      have := τ'.im_pos
      nlinarith [sq_nonneg ((p : ℝ) + q * τ.re), sq_nonneg ((q : ℝ) * τ.im)]
  have hw : (p : ℂ) + q * τ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at weighted_finsupp_sum_def
    exact zero_ne_one weighted_finsupp_sum_def
  let γ : SL(2, ℤ) := ⟨!![t, r; q, p], by rw [Matrix.det_fin_two_of]; exact h_bezout_identity⟩
  refine ⟨γ, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast]
  rw [eq_div_iff (by rw [add_comm]; exact hw)]
  linear_combination key

theorem j_invariant_lattice_correspondence_result_weierstrass_p_lattice_equality : abc_analytic_foundation.P.j_invariant_lattice_correspondence :=
  ⟨fun L h => (period_pair_discriminant_nonzero_and_j_eq_modular L h).2, j_invariant_from_lattice_formula, equal_j_implies_lattice_scaling⟩

end

end abc_analytic_foundation.J.weierstrass_p_lattice_equality

namespace abc_analytic_foundation.J

theorem j_invariant_lattice_correspondence_alt : abc_analytic_foundation.P.j_invariant_lattice_correspondence := weierstrass_p_lattice_equality.j_invariant_lattice_correspondence_result_weierstrass_p_lattice_equality

theorem j_invariant_fundamental_domain_alt : abc_analytic_foundation.P.j_invariant_fundamental_domain := weierstrass_p_lattice_equality.j_invariant_fundamental_domain_result

theorem j_invariant_lattice_correspondence_result_hecke_relation_j_invariant : abc_analytic_foundation.P.strip_domain_existence := ⟨period_pair_determined_by_invariants_instance, j_invariant_lattice_correspondence_alt, j_invariant_fundamental_domain_alt⟩

end abc_analytic_foundation.J
