import Mathlib
import Proofs.cm_elliptic_torsion
import Proofs.weierstrass_p_lattice_equality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.elliptic_curve_lattice_period

open WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U

noncomputable section

theorem isomorphism_additive_surjective_kernel_lattice (l : ℂ) (L : PeriodPair) (h : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) :
    (∀ a b : ℂ, period_pair_point L l (a + b) = period_pair_point L l a + period_pair_point L l b) ∧
      (∀ z : ℂ, period_pair_point L l z = 0 ↔ z ∈ L.lattice) ∧ Function.Surjective (period_pair_point L l) :=
  elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.weierstrass_sigma_additive_surjective l L h

theorem map_int_scalar_mul (l : ℂ) (L : PeriodPair) (h : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) (k : ℤ)
    (z : ℂ) : period_pair_point L l ((k : ℂ) * z) = k • period_pair_point L l z := by
  have := map_zsmul (elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure.wp_add_monoid_hom l L (isomorphism_additive_surjective_kernel_lattice l L h).1) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem map_nat_scalar_mul (l : ℂ) (L : PeriodPair) (h : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) (n : ℕ)
    (z : ℂ) : period_pair_point L l ((n : ℂ) * z) = n • period_pair_point L l z := by
  have := map_int_scalar_mul l L h n z
  rwa [Int.cast_natCast, natCast_zsmul] at this

theorem map_congr_point_eq {l m : ℂ} (h : m = l) (L : PeriodPair) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (elliptic_torsion_conjecture.augmented_label m).toAffine.Point) h) (period_pair_point L m z) = period_pair_point L l z := by
  subst h
  rfl

theorem ring_hom_commutes_map (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (L : PeriodPair)
    (P : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point) (w'' : ℂ) (hP : eval_map_C_id σ l P = period_pair_point L (σ l) w'') :
    ring_hom_fixed_point_map σ l h P = period_pair_point L l w'' := by
  unfold ring_hom_fixed_point_map
  rw [hP]
  exact map_congr_point_eq h L w''

theorem nonzero_int_multiple_gives_nat_multiple (L : PeriodPair) (w : ℂ) (m : ℤ) (hm : m ≠ 0)
    (hmw : (m : ℂ) * w ∈ L.lattice) : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h] at hmw
    simpa using hmw
  · rw [h] at hmw
    have := neg_mem hmw
    simpa using this

theorem beta_multiple_gives_nat_multiple (L : PeriodPair) (β : ℂ) (beta_ne_zero : β ≠ 0)
    (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (w : ℂ) (hw : β * w ∈ L.lattice) :
    ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h_lattice_closed_2 _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (h_lattice_closed_2 _ L.ω₂_mem_lattice)
  have h1 : L.ω₁ ≠ 0 := elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.omega1_nonzero_eisenstein_series_modular_parametrization L
  have h2 : L.ω₂ ≠ 0 := by
    have := L.indep.ne_zero 1
    simpa using this
  have hq : β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    have e : (β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ)) * (L.ω₁ * L.ω₂) = 0 := by
      push_cast
      linear_combination (-(c : ℂ) * L.ω₁) * hab + (-(β - (a : ℂ)) * L.ω₁) * hcd
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd e (mul_ne_zero h1 h2)
  have hn : ((a * d - b * c : ℤ) : ℂ) * w ∈ L.lattice := by
    have hm1 : ((a + d : ℤ) : ℂ) * (β * w) ∈ L.lattice := by
      have := Submodule.smul_mem L.lattice (a + d) hw
      rwa [zsmul_eq_mul] at this
    have exponential_inverse_for_level_two : β * (β * w) ∈ L.lattice := h_lattice_closed_2 _ hw
    have := sub_mem hm1 exponential_inverse_for_level_two
    have e : ((a * d - b * c : ℤ) : ℂ) * w = ((a + d : ℤ) : ℂ) * (β * w) - β * (β * w) := by
      linear_combination w * hq
    rw [e]
    exact this
  by_cases quadratic_form_real_part_nonnegativity : a * d - b * c = 0
  · have hb : β = ((a + d : ℤ) : ℂ) := by
      have : β * (β - ((a + d : ℤ) : ℂ)) = 0 := by
        rw [quadratic_form_real_part_nonnegativity] at hq
        push_cast at hq ⊢
        linear_combination hq
      rcases mul_eq_zero.mp this with e | e
      · exact absurd e beta_ne_zero
      · exact sub_eq_zero.mp e
    refine nonzero_int_multiple_gives_nat_multiple L w (a + d) ?_ (by rw [← hb]; exact hw)
    intro h0
    apply beta_ne_zero
    rw [hb, h0]
    simp
  · exact nonzero_int_multiple_gives_nat_multiple L w _ quadratic_form_real_part_nonnegativity hn

def scaled_period_pair_elliptic_curve_lattice_period (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    refine LinearIndependent.pair_iff.mp L.indep a b ?_
    rw [Complex.real_smul, Complex.real_smul] at hab ⊢
    have e : s * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = 0 := by
      rw [← hab]
      ring
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hs
    · exact e

theorem scaled_lattice_membership_elliptic_curve_lattice_period (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    z ∈ (scaled_period_pair_elliptic_curve_lattice_period L s hs).lattice ↔ s⁻¹ * z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    rw [← e]
    simp only [scaled_period_pair_elliptic_curve_lattice_period]
    field_simp
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    simp only [scaled_period_pair_elliptic_curve_lattice_period]
    have : z = s * (s⁻¹ * z) := by field_simp
    rw [this, ← e]
    ring

theorem g2_g3_formulas_in_terms_of_l (l : ℂ) (L : PeriodPair) (h : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) :
    L.g₂ = 4 * (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l ^ 2 / 3 - l) ∧
      L.g₃ = 4 * (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l ^ 3 / 27 - L.g₂ * elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l / 12) := by
  have e := elliptic_torsion_conjecture.weierstrass_period_bounds.U.period_pair_determines_lattice L l h
  have bounded_rational_projection_from_linear_map := congrArg WeierstrassCurve.a₄ e
  have nonzero_weight_existence_main_implication_chains_2 := congrArg WeierstrassCurve.a₆ e
  simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization, elliptic_torsion_conjecture.augmented_label] at bounded_rational_projection_from_linear_map nonzero_weight_existence_main_implication_chains_2
  constructor
  · linear_combination (-4) * bounded_rational_projection_from_linear_map
  · linear_combination (-4) * nonzero_weight_existence_main_implication_chains_2

theorem ring_hom_fixes_g2_g3 (σ : ℂ →+* ℂ) (l : ℂ) (hσ : σ l = l) (L : PeriodPair)
    (h : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l) : σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
  obtain ⟨h2, h3⟩ := g2_g3_formulas_in_terms_of_l l L h
  have ha : σ (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l := by
    simp [elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one, hσ]
  have e2 : σ L.g₂ = L.g₂ := by
    rw [h2]
    simp [map_div₀, ha, hσ, map_ofNat]
  refine ⟨e2, ?_⟩
  rw [h3]
  simp [map_div₀, ha, e2, map_ofNat]

theorem g_eq_of_range_eq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  unfold PeriodPair.g₂ PeriodPair.g₃
  rw [elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.period_pair_G_eq_of_lattice_eq_eisenstein_series_modular_parametrization L L' h 4, elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.period_pair_G_eq_of_lattice_eq_eisenstein_series_modular_parametrization L L' h 6]
  exact ⟨rfl, rfl⟩

theorem galois_lattice_scalar_compat_under_hypothesis (hG : galois_equivariance_g2_g3) : galois_lattice_scalar_compat := by
  intro F l β hl h_bound_40 beta_ne_zero L shifted_poly_eq h_lattice_closed_2 w hw σ hF
  have h_sigma_fix_2 : σ l = l := hF l hl
  have sigma_fixes_beta : σ β = β := hF β h_bound_40
  have hbw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  obtain ⟨N, hN, h_beta_nat_multiple⟩ := beta_multiple_gives_nat_multiple L β beta_ne_zero h_lattice_closed_2 w hbw
  obtain ⟨L', hL'⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2.lattice_extension_by_element L w N hN h_beta_nat_multiple
  have shifted_poly_eq_f : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (σ l)) = elliptic_torsion_conjecture.f (σ l) := by rw [h_sigma_fix_2]; exact shifted_poly_eq
  obtain ⟨-, existence_of_differentiable_determinant_function, -⟩ := isomorphism_additive_surjective_kernel_lattice l L shifted_poly_eq
  obtain ⟨-, additive_surjective_kernel_lattice, h_kernel_lattice⟩ := isomorphism_additive_surjective_kernel_lattice (σ l) L shifted_poly_eq_f
  obtain ⟨w'', hw''⟩ := h_kernel_lattice (eval_map_C_id σ l (period_pair_point L l w))
  have h_lattice_mem : (N : ℂ) * w'' ∈ L.lattice := by
    rw [← additive_surjective_kernel_lattice, map_nat_scalar_mul (σ l) L shifted_poly_eq_f N w'', hw'', ← map_nsmul, ← map_nat_scalar_mul l L shifted_poly_eq N w,
      (existence_of_differentiable_determinant_function _).2 h_beta_nat_multiple, map_zero]
  obtain ⟨L'', h_lattice_ext⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2.lattice_extension_by_element L w'' N hN h_lattice_mem
  obtain ⟨e2, phi_preserves_sum_condition⟩ := hG σ l L L shifted_poly_eq shifted_poly_eq_f w N hN h_beta_nat_multiple L' hL' w'' hw'' L'' h_lattice_ext
  have hb' : β⁻¹ ≠ 0 := inv_ne_zero beta_ne_zero
  have h_good_structure_bound : L'.lattice = (scaled_period_pair_elliptic_curve_lattice_period L β⁻¹ hb').lattice := by
    ext z
    rw [hL' z, scaled_lattice_membership_elliptic_curve_lattice_period, inv_inv, ← hw z]
  obtain ⟨f2, pair_three_eq_not⟩ := g_eq_of_range_eq L' _ h_good_structure_bound
  obtain ⟨s2, main_theorem_chain_2_main_implication_chains⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.g_invariants_scaling_theorem L (scaled_period_pair_elliptic_curve_lattice_period L β⁻¹ hb') β⁻¹ hb' rfl rfl
  obtain ⟨t2, bound_on_bind_one_pow_height_bound_parameters⟩ := ring_hom_fixes_g2_g3 σ l h_sigma_fix_2 L shifted_poly_eq
  have h_det_bound : L''.lattice = L'.lattice := by
    refine abc_analytic_foundation.J.period_pair_determined_by_invariants_instance L'' L' ?_ ?_
    · rw [e2, f2, s2, map_mul, map_pow, map_inv₀, map_inv₀, sigma_fixes_beta, t2]
    · rw [phi_preserves_sum_condition, pair_three_eq_not, main_theorem_chain_2_main_implication_chains, map_mul, map_pow, map_inv₀, map_inv₀, sigma_fixes_beta, bound_on_bind_one_pow_height_bound_parameters]
  have mem_lattice_2 : w'' ∈ L'.lattice := by
    rw [← h_det_bound]
    exact (h_lattice_ext w'').2 ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := (hL' w'').1 mem_lattice_2
  rw [ring_hom_commutes_map σ l (hF l hl) L (period_pair_point L l w) w'' hw''.symm]
  obtain ⟨height_sum_bound_root_of_unity_height, -, -⟩ := isomorphism_additive_surjective_kernel_lattice l L shifted_poly_eq
  have e : w'' = (k : ℂ) * w + (w'' - (k : ℂ) * w) := by ring
  rw [e, height_sum_bound_root_of_unity_height, map_int_scalar_mul l L shifted_poly_eq, (existence_of_differentiable_determinant_function _).2 hk, add_zero]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩

end

end abc_analytic_foundation.G.elliptic_curve_lattice_period

namespace abc_analytic_foundation.G

theorem galois_lattice_scalar_compat_under_hG (hG : galois_equivariance_g2_g3) : galois_lattice_scalar_compat := elliptic_curve_lattice_period.galois_lattice_scalar_compat_under_hypothesis hG

end abc_analytic_foundation.G
