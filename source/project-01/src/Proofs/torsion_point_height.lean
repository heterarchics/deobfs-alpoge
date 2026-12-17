import Mathlib
import Proofs.weierstrass_function_bounds
import Proofs.weierstrass_curve_parametrization_2
import Proofs.period_pair_lattice_bounds
import Proofs.height_field_extension_3
import Proofs.periodic_function_bound
import Proofs.weierstrass_p_analytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds

def torsion_point_height_bound_torsion_height_bounds : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (augmented_label l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖witt_index_inr_inr_inr_inl T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

lemma det_ne_zero_2 {l : ℂ} (Λ : lattice_relation_data l) : Λ.M.det ≠ 0 := by
  intro hd
  rw [Matrix.det_fin_two] at hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ)) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.omega1_relation, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₁ * this
  have e2 : ((-(Λ.M 1 0 : ℝ)) : ℂ) * Λ.L1.ω₁ + ((Λ.M 0 0 : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.omega1_relation, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₂ * this
  have choice_I2_lower_bound := LinearIndependent.pair_iff.mp Λ.L1.indep (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ))
    (by simpa [Complex.real_smul] using e1)
  have choice_alpha_exponential_bound := LinearIndependent.pair_iff.mp Λ.L1.indep (-(Λ.M 1 0 : ℝ)) (Λ.M 0 0 : ℝ)
    (by simpa [Complex.real_smul] using e2)
  have h_val_bound_12 : Λ.M 0 0 = 0 := by exact_mod_cast choice_alpha_exponential_bound.2
  have height_zero_one_bound : Λ.M 0 1 = 0 := by have := choice_I2_lower_bound.2; simp at this; exact_mod_cast this
  have hω := period_pair_first_nonzero Λ.L1
  apply hω
  rw [Λ.omega1_relation, h_val_bound_12, height_zero_one_bound]
  simp

lemma ratio_pos_x {l : ℂ} (Λ : lattice_relation_data l) : 0 < Λ.N := Int.natAbs_pos.mpr (det_ne_zero_2 Λ)

lemma N_equals_abs_det {l : ℂ} (Λ : lattice_relation_data l) : (Λ.N : ℝ) = |(Λ.M.det : ℝ)| := by
  rw [lattice_relation_data.N, Nat.cast_natAbs, Int.cast_abs]

lemma norm_omega1_le_N_times_norm_omega1_L2 {l : ℂ} (Λ : lattice_relation_data l) : ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖ := by
  have hmem : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ∈ Λ.L1.lattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨Λ.M 1 1, -Λ.M 0 1, ?_⟩
    rw [Λ.omega1_relation, Λ.hM1, Matrix.det_fin_two]
    push_cast
    ring
  have kernel_nonzero : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast det_ne_zero_2 Λ) (period_pair_first_nonzero Λ.L2)
  have := (exponential_sum_gap_holds Λ.L1 Λ.nondegenerate_kernel_trivial).2 _ hmem kernel_nonzero
  rw [norm_mul, Complex.norm_intCast, ← N_equals_abs_det] at this
  exact this

lemma omega1_div_k_not_in_lattice (L : PeriodPair) (k : ℕ) (hk : 2 ≤ k) : L.ω₁ / k ∉ L.lattice := by
  intro h
  have h' : ((1 / k : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
    convert h using 1; push_cast; ring
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
  have hk' : ((1 / k : ℚ)).den = k := by
    rw [one_div, Rat.inv_natCast_den]; simp; omega
  omega

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds

lemma affine_nonsingular_outside_lattice (threshold_bound_indexing_construction : U.derivation_integrality) {l : ℂ} (Λ : lattice_relation_data l) (z : ℂ) (hz : z ∉ Λ.L1.lattice) :
    (augmented_label l).toAffine.Nonsingular (U.shifted_weierstrass_p_weierstrass_curve_parametrization Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l) z) (U.half_deriv_weierstrass_p_weierstrass_curve_parametrization Λ.L1 z) := by
  have kernel_nonzero : U.weierstrass_parametrization_point Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l) (U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l)) z ≠ 0 :=
    fun h => hz (((threshold_bound_indexing_construction Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l)).2.1 z).mp h)
  rw [← U.period_pair_determines_lattice Λ.L1 l Λ.def_legendre_transform]
  unfold U.weierstrass_parametrization_point at kernel_nonzero
  split_ifs at kernel_nonzero with h
  · exact h.2
  · exact absurd rfl kernel_nonzero

lemma l_ne_zero_one (threshold_bound_indexing_construction : U.derivation_integrality) (h_weierstrass_surj : U.weierstrass_p_surjective_weierstrass_curve_parametrization) {l : ℂ} (Λ : lattice_relation_data l) : l ≠ 0 ∧ l ≠ 1 := by
  constructor
  · intro hl
    obtain ⟨z, hz, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := h_weierstrass_surj Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l / 3)
    have h := affine_nonsingular_outside_lattice threshold_bound_indexing_construction Λ z hz
    have hx : U.shifted_weierstrass_p_weierstrass_curve_parametrization Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l) z = 0 := by simp [U.shifted_weierstrass_p_weierstrass_curve_parametrization, evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.half_deriv_weierstrass_p_weierstrass_curve_parametrization Λ.L1 z ^ 2 = 0 := by linear_combination he
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro hl
    obtain ⟨z, hz, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := h_weierstrass_surj Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l / 3 + 1)
    have h := affine_nonsingular_outside_lattice threshold_bound_indexing_construction Λ z hz
    have hx : U.shifted_weierstrass_p_weierstrass_curve_parametrization Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l) z = 1 := by simp [U.shifted_weierstrass_p_weierstrass_curve_parametrization, evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.half_deriv_weierstrass_p_weierstrass_curve_parametrization Λ.L1 z ^ 2 = 0 := by linear_combination he
    have hy0 := pow_eq_zero_iff two_ne_zero |>.mp this
    rcases hy with hy | hy
    · norm_num at hy
    · exact hy hy0

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds

lemma omega1_div_10_min_distance (L : PeriodPair) (hL : hermite_reduction_conditions L) :
    ∀ w ∈ L.lattice, ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
  intro w hw
  by_cases h0 : w = 0
  · simp [h0]
  · have hs := (exponential_sum_gap_holds L hL).2 w hw h0
    have h1 : ‖w‖ - ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le w _
    have h2 : ‖L.ω₁ / 10‖ = ‖L.ω₁‖ / 10 := by simp
    rw [h2] at h1 ⊢
    linarith [norm_nonneg L.ω₁]

lemma inverse_norm_omega1_sq_bound (valuation_bound_4 : torsion_point_height_bound_torsion_height_bounds) (threshold_bound_indexing_construction : U.derivation_integrality) (h_weierstrass_surj : U.weierstrass_p_surjective_weierstrass_curve_parametrization) {l : ℂ} (Λ : lattice_relation_data l) :
    ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ := by
  obtain ⟨h_last_bound_2, l_ne_one⟩ := l_ne_zero_one threshold_bound_indexing_construction h_weierstrass_surj Λ
  set L := Λ.L1 with hessian_def
  set z : ℂ := L.ω₁ / ((10 : ℕ) : ℂ) with hz
  have z_not_in_lattice : z ∉ L.lattice := omega1_div_k_not_in_lattice L 10 (by norm_num)
  set P := U.weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l)) z with hP
  have existence_of_differentiable_determinant_function := (threshold_bound_indexing_construction L (a_le_t_minus_invR_times_J_t_eq_one l)).2.1
  have hP0 : P ≠ 0 := fun h => z_not_in_lattice ((existence_of_differentiable_determinant_function z).mp h)
  have eval_sum_result : (10 : ℕ) • P = 0 := by
    let φ : ℂ →+ (U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l)).toAffine.Point :=
      AddMonoidHom.mk' (U.weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l))) (threshold_bound_indexing_construction L (a_le_t_minus_invR_times_J_t_eq_one l)).1
    have e : (10 : ℕ) • P = φ ((10 : ℕ) • z) := by rw [map_nsmul]; rfl
    rw [e]
    have int_mv_polynomial_eval : (10 : ℕ) • z = L.ω₁ := by
      rw [nsmul_eq_mul, hz]; field_simp
    rw [int_mv_polynomial_eval]
    exact (existence_of_differentiable_determinant_function L.ω₁).mpr L.ω₁_mem_lattice
  have hxP : witt_index_inr_inr_inr_inl P = U.shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z := by
    have h_pow_ne_zero_4 := hP0
    simp only [hP, U.weierstrass_parametrization_point] at h_pow_ne_zero_4 ⊢
    split_ifs at h_pow_ne_zero_4 ⊢ with h
    · rfl
    · exact absurd rfl h_pow_ne_zero_4
  have h_torsion_bound_2 : ∀ (T : (U.weierstrass_curve_from_period_pair_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l)).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖witt_index_inr_inr_inr_inl T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ := by
    rw [U.period_pair_determines_lattice L l Λ.def_legendre_transform]; exact valuation_bound_4 l h_last_bound_2 l_ne_one
  have hx := h_torsion_bound_2 P 10 (by norm_num) eval_sum_result hP0
  rw [hxP] at hx
  have h_z_le_10 : z = L.ω₁ / 10 := by rw [hz]; norm_num
  have hA := (weierstrass_p_approximation_result L Λ.nondegenerate_kernel_trivial z (by rw [h_z_le_10]; exact div_ne_zero (period_pair_first_nonzero L) (by norm_num))
    (by rw [h_z_le_10]; exact omega1_div_10_min_distance L Λ.nondegenerate_kernel_trivial)).2.2
  have ha : ‖z / L.ω₁‖ = 1 / 10 := by
    have e : L.ω₁ / 10 / L.ω₁ = 1 / 10 := by field_simp [period_pair_first_nonzero L]
    rw [h_z_le_10, e]; norm_num
  rw [ha] at hA
  have hmax : max (1 / 10 : ℝ) ((1 / 10) ^ 2) = 1 / 10 := by norm_num
  rw [hmax] at hA
  have h_orthogonal_nilpotent : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (period_pair_first_nonzero L)
  set q := ‖L.ω₁‖⁻¹ ^ 2 with hq
  have hinv : ‖1 / z ^ 2‖ = 100 * q := by
    rw [h_z_le_10, hq, norm_div, norm_one, norm_pow, norm_div]
    simp only [Complex.norm_ofNat]
    field_simp
    norm_num
  have hwp : PeriodPair.weierstrassP L z = U.shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z + a_le_t_minus_invR_times_J_t_eq_one l / 3 := by
    simp [U.shifted_weierstrass_p_weierstrass_curve_parametrization]
  have main_implication_one_holds_number_theoretic_transfer : ‖a_le_t_minus_invR_times_J_t_eq_one l / 3‖ ≤ (1 + ‖l‖) / 3 := by
    rw [norm_div, Complex.norm_ofNat, a_le_t_minus_invR_times_J_t_eq_one, norm_neg]
    gcongr
    exact (norm_add_le _ _).trans (by simp)
  have triangular_map : ‖1 / z ^ 2‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖PeriodPair.weierstrassP L z‖ := by
    have := norm_sub_le (PeriodPair.weierstrassP L z) (PeriodPair.weierstrassP L z - 1 / z ^ 2)
    rw [sub_sub_cancel] at this
    linarith
  have weierstrass_p_norm_bound : ‖PeriodPair.weierstrassP L z‖ ≤ ‖U.shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z‖ + ‖a_le_t_minus_invR_times_J_t_eq_one l / 3‖ := by
    rw [hwp]; exact norm_add_le _ _
  have hm1 : 1 ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  rw [hinv] at triangular_map
  have zero_character_bounded_denominator : 0 ≤ q := by positivity
  norm_num at hx
  nlinarith

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

theorem torsion_height_bounds.omega_one_lower_bound_weierstrass_period_bounds_2 (valuation_bound_4 : torsion_point_height_bound_torsion_height_bounds) (threshold_bound_indexing_construction : U.derivation_integrality) (h_weierstrass_surj : U.weierstrass_p_surjective_weierstrass_curve_parametrization) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.omega_one_lower_bound_weierstrass_function_properties := fun _ Λ =>
  ⟨inverse_norm_omega1_sq_bound valuation_bound_4 threshold_bound_indexing_construction h_weierstrass_surj Λ, norm_omega1_le_N_times_norm_omega1_L2 Λ⟩

end elliptic_torsion_conjecture.weierstrass_period_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds NumberField

lemma max_one_le_exp_posLog (t : ℝ) : max 1 t ≤ Real.exp t.posLog := by
  rcases le_or_gt t 1 with h | h
  · rw [max_eq_left h]; exact Real.one_le_exp Real.posLog_nonneg
  · rw [max_eq_right h.le]
    have h1 : Real.log t ≤ t.posLog := by simp [Real.posLog_def]
    calc t = Real.exp (Real.log t) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp t.posLog := Real.exp_le_exp.mpr h1

lemma max_one_emb_le_exp_logHeight {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (x : K) :
    max 1 ‖ι x‖ ≤ Real.exp (Height.logHeight₁ x) := by
  refine (max_one_le_exp_posLog _).trans (Real.exp_le_exp.mpr ?_)
  rw [NumberField.logHeight₁_eq]
  set v := InfinitePlace.mk ι
  have ratio_le_sum_cross : v x = ‖ι x‖ := InfinitePlace.apply ι x
  have h1 : (v.mult : ℝ) * (v x).posLog ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w x).posLog :=
    Finset.single_le_sum (f := fun w : InfinitePlace K => (w.mult : ℝ) * (w x).posLog)
      (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have h2 : 0 ≤ ∑ᶠ w : FinitePlace K, (w x).posLog := finsum_nonneg fun _ => Real.posLog_nonneg
  have h3 : (v x).posLog ≤ (v.mult : ℝ) * (v x).posLog :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  rw [← ratio_le_sum_cross]
  linarith

lemma sq_le_exp_implies_le_exp (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ Real.exp (2 * t)) : a ≤ Real.exp t := by
  have e : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e] at h
  exact (pow_le_pow_iff_left₀ ha (Real.exp_pos t).le two_ne_zero).mp h

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

theorem torsion_height_bounds.omega_exponential_bound_from_hypotheses (valuation_bound_4 : torsion_point_height_bound_torsion_height_bounds) (threshold_bound_indexing_construction : U.derivation_integrality) (h_weierstrass_surj : U.weierstrass_p_surjective_weierstrass_curve_parametrization) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.omega_exponential_bound := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  obtain ⟨hl, _, _, hd, h_lower_bound_l⟩ := H
  have finrank_pos_5 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have moller_column_decomposition : (1 : ℝ) ≤ Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := elliptic_torsion_conjecture.G.log_height_one_eq_degree_times K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast ratio_pos_x Λ
  have h_minkowski_approx : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have height_bound_with_discriminant_height_and_lattice_definitions : b_base_value l1 Λ.N = 3 * weighted_sum_sieve_parameters_and_approximation l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast h_lower_bound_l
  have hm : max 1 ‖l‖ ≤ Real.exp (ℓ / 3000) := by
    rw [← hl]
    refine (max_one_emb_le_exp_logHeight ι l1).trans (Real.exp_le_exp.mpr ?_)
    rw [hb]
    have hg0 : 0 ≤ weighted_sum_sieve_parameters_and_approximation l1 := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith
  have h_factorial_bound : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    have reduction_coordinate_height_dichotomy : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by
      have hg0 : 0 ≤ weighted_sum_sieve_parameters_and_approximation l1 := by
        by_contra hc; push Not at hc; nlinarith
      nlinarith
    calc (Λ.N : ℝ) ≤ 6 * Λ.N := by linarith
      _ = Real.exp (Real.log (6 * (Λ.N : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (ℓ / 26000) := Real.exp_le_exp.mpr reduction_coordinate_height_dichotomy
  have hA := inverse_norm_omega1_sq_bound valuation_bound_4 threshold_bound_indexing_construction h_weierstrass_surj Λ
  have h_orthogonal_nilpotent : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (period_pair_first_nonzero Λ.L1)
  have omega1_norm_pos : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (period_pair_first_nonzero Λ.L2)
  have h21 : (21 : ℝ) ≤ Real.exp (ℓ / 100) := by
    have := Real.add_one_le_exp (ℓ / 100); linarith
  have integral_valued_implies_bounded_denominator : ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 100) * Real.exp (ℓ / 3000) :=
    hA.trans (mul_le_mul h21 hm (by positivity) (by positivity))
  have hN := norm_omega1_le_N_times_norm_omega1_L2 Λ
  have hinv : ‖Λ.L2.ω₁‖⁻¹ ≤ Λ.N * ‖Λ.L1.ω₁‖⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ omega1_norm_pos, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ h_orthogonal_nilpotent]
    linarith
  refine ⟨sq_le_exp_implies_le_exp _ _ (by positivity) ?_, sq_le_exp_implies_le_exp _ _ (by positivity) ?_⟩
  · refine integral_valued_implies_bounded_denominator.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · have hs : ‖Λ.L2.ω₁‖⁻¹ ^ 2 ≤ (Λ.N : ℝ) ^ 2 * ‖Λ.L1.ω₁‖⁻¹ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
    have hN2 : (Λ.N : ℝ) ^ 2 ≤ Real.exp (ℓ / 26000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_factorial_bound 2
    refine hs.trans ((mul_le_mul hN2 integral_valued_implies_bounded_denominator (by positivity) (by positivity)).trans ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

end elliptic_torsion_conjecture.weierstrass_period_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds NumberField

lemma exists_closest_lattice_point (L : PeriodPair) (z : ℂ) :
    ∃ kronecker_delta_index ∈ L.lattice, ∀ w ∈ L.lattice, ‖z - kronecker_delta_index‖ ≤ ‖z - w‖ := by
  obtain ⟨y, hy, hd⟩ := L.isClosed_lattice.exists_infDist_eq_dist
    ⟨0, L.lattice.zero_mem⟩ z
  refine ⟨y, hy, fun w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
  exact Metric.infDist_le_dist_of_mem hw

lemma weierstrassP_bound_x (L : PeriodPair) (hL : hermite_reduction_conditions L) (z : ℂ)
    (hR : ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖z - w‖) :
    ‖PeriodPair.weierstrassP L z‖ ≤ (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 := by
  obtain ⟨kronecker_delta_index, hw0, exists_orthogonal_nilpotent_element⟩ := exists_closest_lattice_point L z
  have h_orthogonal_nilpotent : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (period_pair_first_nonzero L)
  set z' := z - kronecker_delta_index
  have hper : PeriodPair.weierstrassP L z = PeriodPair.weierstrassP L z' :=
    (L.weierstrassP_sub_coe z ⟨kronecker_delta_index, hw0⟩).symm
  have h_omega1_norm_le : ‖L.ω₁‖ ≤ ‖z'‖ := hR kronecker_delta_index hw0
  have hz' : z' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h_orthogonal_nilpotent h_omega1_norm_le)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ w ∈ L.lattice, ‖z'‖ ≤ ‖z' - w‖ := by
    intro w hw
    have := exists_orthogonal_nilpotent_element (kronecker_delta_index + w) (L.lattice.add_mem hw0 hw)
    rw [show z - (kronecker_delta_index + w) = z' - w by simp [z']; ring] at this
    exact this
  obtain ⟨_, ha, hwp⟩ := weierstrass_p_approximation_result L hL z' hz' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hT : 1 ≤ ‖L.ω₂ / L.ω₁‖ := hL.2.2
  set a := ‖z' / L.ω₁‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hmax : max a (a ^ 2) ≤ ‖L.ω₂ / L.ω₁‖ ^ 2 := by
    apply max_le
    · nlinarith
    · exact pow_le_pow_left₀ ha0 ha 2
  have hinv : ‖1 / z' ^ 2‖ ≤ ‖L.ω₁‖⁻¹ ^ 2 := by
    rw [norm_div, norm_one, norm_pow, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h_orthogonal_nilpotent h_omega1_norm_le) 2
  have hq : 0 ≤ ‖L.ω₁‖⁻¹ ^ 2 := by positivity
  have triangular_map : ‖PeriodPair.weierstrassP L z'‖ ≤
      ‖PeriodPair.weierstrassP L z' - 1 / z' ^ 2‖ + ‖1 / z' ^ 2‖ := by
    have := norm_add_le (PeriodPair.weierstrassP L z' - 1 / z' ^ 2) (1 / z' ^ 2)
    rwa [sub_add_cancel] at this
  rw [hper]
  have h_max_bound_2 : 252 * max a (a ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 ≤
      252 * ‖L.ω₂ / L.ω₁‖ ^ 2 * ‖L.ω₁‖⁻¹ ^ 2 := by gcongr
  nlinarith

lemma half_minus_int_ge_half (n : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - n| := by
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith

lemma omega2_half_plus_t_omega1_min_dist (L : PeriodPair) (t : ℂ)
    (ht : |t.im| ≤ (L.ω₂ / L.ω₁).im / 4) (hy : 0 ≤ (L.ω₂ / L.ω₁).im) :
    ∀ w ∈ L.lattice, ‖L.ω₁‖ * ((L.ω₂ / L.ω₁).im / 4) ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ := by
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  have hω := period_pair_first_nonzero L
  set τ := L.ω₂ / L.ω₁
  have e : L.ω₂ / 2 + t * L.ω₁ - (m * L.ω₁ + n * L.ω₂) =
      L.ω₁ * (t - m + (1 / 2 - n) * τ) := by
    simp only [τ]; field_simp; ring
  rw [e, norm_mul]
  gcongr
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have hasFDeriv_im_of_hasDerivAt : (t - m + (1 / 2 - n) * τ).im = t.im + ((1 / 2 : ℝ) - n) * τ.im := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [hasFDeriv_im_of_hasDerivAt]
  have h1 := half_minus_int_ge_half n
  have h2 : (1 / 2 : ℝ) * τ.im ≤ |((1 / 2 : ℝ) - n) * τ.im| := by
    rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul_of_nonneg_right h1 hy
  have h3 := abs_sub_abs_le_abs_sub (((1 / 2 : ℝ) - n) * τ.im) (-t.im)
  rw [abs_neg, sub_neg_eq_add, add_comm] at h3
  linarith

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds NumberField

lemma weierstrassP_half_period_difference_bound (L : PeriodPair) (hL : hermite_reduction_conditions L) (hy : 4 ≤ (L.ω₂ / L.ω₁).im) :
    ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)‖ *
      Real.sinh (Real.pi * ((L.ω₂ / L.ω₁).im / 4)) ≤
      12 * (2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := by
  set y := (L.ω₂ / L.ω₁).im
  set M := 2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)
  set φ : ℂ → ℂ := fun t =>
    PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)
  have h_orthogonal_nilpotent : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (period_pair_first_nonzero L)
  have hy0 : 0 ≤ y := by linarith
  have h_integrable_10 : ∀ t : ℂ, |t.im| ≤ y / 4 → ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ :=
    fun t ht w hw => le_trans (by nlinarith) (omega2_half_plus_t_omega1_min_dist L t ht hy0 w hw)
  have hnot : ∀ t : ℂ, |t.im| ≤ y / 4 → L.ω₂ / 2 + t * L.ω₁ ∉ L.lattice := by
    intro t ht hmem
    have := h_integrable_10 t ht _ hmem
    rw [sub_self, norm_zero] at this
    linarith
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ t : ℂ, |t.im| ≤ y / 4 →
      ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁)‖ ≤
        (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 :=
    fun t ht => weierstrassP_bound_x L hL _ (h_integrable_10 t ht)
  have h0 : |(0 : ℂ).im| ≤ y / 4 := by simp; linarith
  have hdiff : DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ y / 4} := by
    intro t ht
    have hz := hnot t ht
    have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) (L.ω₂ / 2 + t * L.ω₁) :=
      (L.differentiableOn_weierstrassP _ hz).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have hc : DifferentiableAt ℂ (fun t : ℂ => L.ω₂ / 2 + t * L.ω₁) t := by fun_prop
    exact ((hd.comp t hc).sub (differentiableAt_const _)).differentiableWithinAt
  have hper : ∀ t : ℂ, |t.im| ≤ y / 4 → φ (t + 1) = φ t := by
    intro t _
    simp only [φ]
    have := L.weierstrassP_add_coe (L.ω₂ / 2 + t * L.ω₁) ⟨L.ω₁, L.ω₁_mem_lattice⟩
    rw [show L.ω₂ / 2 + (t + 1) * L.ω₁ = L.ω₂ / 2 + t * L.ω₁ + L.ω₁ by ring]
    rw [this]
  have hM : ∀ t : ℂ, |t.im| ≤ y / 4 → ‖φ t‖ ≤ M := by
    intro t ht
    simp only [φ, M]
    have h1 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure t ht
    have h2 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure 0 h0
    rw [zero_mul, add_zero] at h2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have h_intro_var_43 : ∀ j : ℕ, j < 1 → ‖φ ((j : ℂ) / ((1 : ℕ) : ℂ))‖ ≤ 0 := by
    intro j hj
    have : j = 0 := by omega
    subst this
    simp [φ]
  have log_bound := elliptic_torsion_conjecture.weierstrass_period_bounds.periodic_function_bound_second_instance φ (y / 4) M 0 1 odd_one (by norm_num; linarith) le_rfl
    (by simpa using hdiff) (by simpa using hper) (by simpa using hM) h_intro_var_43 (1 / 2)
    (by simp)
  have hs : 0 < Real.sinh (Real.pi * (y / 4)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  simp only [Nat.cast_one, mul_one, mul_zero, zero_mul, add_zero, zero_add] at log_bound
  rw [le_div_iff₀ hs] at log_bound
  exact log_bound

lemma weierstrass_p_half_shift_root (L : PeriodPair) (c h : ℂ) (h2 : 2 * h ∈ L.lattice) (hh : h ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L h = 0 ∧
      Polynomial.eval (PeriodPair.weierstrassP L h - c / 3) (shifted_weierstrass_polynomial L c) = 0 := by
  have hd : PeriodPair.derivWeierstrassP L h = 0 := by
    have e1 := L.derivWeierstrassP_neg h
    have e2 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
    rw [show h - 2 * h = -h by ring] at e2
    rw [e2] at e1
    linear_combination e1 / 2
  refine ⟨hd, ?_⟩
  have hsq := L.derivWeierstrassP_sq h hh
  rw [hd] at hsq
  simp only [shifted_weierstrass_polynomial, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * hsq

lemma root_of_split_cubic_is_one_of_roots (ρ : Fin 3 → ℂ) (x : ℂ)
    (h : Polynomial.eval x (∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) = 0) :
    ∃ i, x = ρ i := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, hi⟩

lemma distinct_roots_from_half_period_difference (L : PeriodPair) (c : ℂ) (h_p_injective : U.weierstrass_p_injective_mod_lattice_weierstrass_curve_parametrization) (ρ : Fin 3 → ℂ)
    (shifted_poly_eq : shifted_weierstrass_polynomial L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) :
    ∃ i j, PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) -
      PeriodPair.weierstrassP L (L.ω₂ / 2) = ρ j - ρ i ∧ ρ j ≠ ρ i := by
  have hn2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hn3 : L.ω₂ / 2 + 1 / 2 * L.ω₁ ∉ L.lattice := by
    intro h
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert h using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this
  have exponential_inverse_for_level_two : 2 * (L.ω₂ / 2) ∈ L.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
  have m_ge_three : 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) ∈ L.lattice := by
    rw [show 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) = L.ω₁ + L.ω₂ by ring]
    exact L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  obtain ⟨d2, r2⟩ := weierstrass_p_half_shift_root L c _ exponential_inverse_for_level_two hn2
  obtain ⟨d3, real_inequality_convexity⟩ := weierstrass_p_half_shift_root L c _ m_ge_three hn3
  rw [shifted_poly_eq] at r2 real_inequality_convexity
  obtain ⟨i, hi⟩ := root_of_split_cubic_is_one_of_roots ρ _ r2
  obtain ⟨j, hj⟩ := root_of_split_cubic_is_one_of_roots ρ _ real_inequality_convexity
  refine ⟨i, j, ?_, ?_⟩
  · rw [← hi, ← hj]; ring
  · intro hij
    have heq : PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) =
        PeriodPair.weierstrassP L (L.ω₂ / 2) := by
      have := hj.trans (hij.trans hi.symm)
      linear_combination this
    have := h_p_injective L _ _ hn3 hn2 heq (d3.trans d2.symm)
    rw [add_sub_cancel_left] at this
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert this using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this

lemma lower_bound_embedding_norm_by_height {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (δ : K) (hδ : δ ≠ 0) :
    Real.exp (-Height.logHeight₁ δ) ≤ ‖ι δ‖ := by
  have h := max_one_emb_le_exp_logHeight ι δ⁻¹
  rw [Height.logHeight₁_inv, map_inv₀, norm_inv] at h
  have hpos : 0 < ‖ι δ‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hδ)
  have h2 : ‖ι δ‖⁻¹ ≤ Real.exp (Height.logHeight₁ δ) := (le_max_right _ _).trans h
  rw [Real.exp_neg]
  rw [inv_le_comm₀ hpos (Real.exp_pos _)] at h2
  exact h2

lemma sigma_tendsto_at_top (y ℓ : ℝ) (hℓ : 46000 ≤ ℓ) (hy : ℓ - 1 ≤ y) :
    6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) < Real.sinh (Real.pi * (y / 4)) := by
  have hpi := Real.pi_gt_three
  have hy0 : 45999 ≤ y := by linarith
  set E := Real.exp (ℓ / 40)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith)
  have hF := Real.pow_div_factorial_le_exp (7 / 10 * y) (by linarith) 4
  norm_num [Nat.factorial] at hF
  have hx : ℓ / 40 + 7 / 10 * y ≤ Real.pi * (y / 4) := by nlinarith
  have exp_nilpotent_intertiner : E * Real.exp (7 / 10 * y) ≤ Real.exp (Real.pi * (y / 4)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hx
  have hneg : Real.exp (-(Real.pi * (y / 4))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ Real.pi * (y / 4) := by positivity
    linarith)
  rw [Real.sinh_eq]
  set P := (7 / 10 * y) ^ 4 / 24
  have hP : 12200 * (1 + y ^ 2) + 2 ≤ P := by
    simp only [P]
    have hy2 : 45999 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy0 2
    nlinarith
  have h_conjugation : E * P ≤ E * Real.exp (7 / 10 * y) :=
    mul_le_mul_of_nonneg_left (by simpa [P] using hF) (by linarith)
  have implies_euclidean_plane := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ E)
  nlinarith

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds NumberField

lemma ratio_of_periods_bounded_by_log_height (L : PeriodPair) (hL : hermite_reduction_conditions L) (h_p_injective : U.weierstrass_p_injective_mod_lattice_weierstrass_curve_parametrization) (c : ℂ) {K1 : Type} [Field K1]
    [NumberField K1] (ι : K1 →+* ℂ) (R : Fin 3 → K1) (B ℓ : ℝ)
    (hB : ∀ i, Height.logHeight₁ (R i) ≤ B)
    (shifted_poly_eq : shifted_weierstrass_polynomial L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (R i))))
    (hℓ : 46000 ≤ ℓ) (hq : ‖L.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100))
    (hB' : 2 * B + (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 400) :
    ‖L.ω₂ / L.ω₁‖ ≤ ℓ := by
  by_contra hc
  push Not at hc
  obtain ⟨hy0, hasFDeriv_re_of_hasDerivAt, hT⟩ := hL
  set τ := L.ω₂ / L.ω₁ with hτ
  set y := τ.im
  have hn2 : ‖τ‖ ^ 2 = τ.re ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have has_deriv_re : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp hasFDeriv_re_of_hasDerivAt).1 (abs_le.mp hasFDeriv_re_of_hasDerivAt).2
    linarith
  have path_extension_with_constraints : ℓ ^ 2 < ‖τ‖ ^ 2 := pow_lt_pow_left₀ hc (by linarith) two_ne_zero
  have opaque_theorem_in_namespace_Y : ℓ - 1 ≤ y := by
    have h : (ℓ - 1) ^ 2 ≤ y ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by linarith) hy0.le two_ne_zero).mp h
  have h_y_in_ball : 4 ≤ y := by linarith
  have hS := weierstrassP_half_period_difference_bound L ⟨hy0, hasFDeriv_re_of_hasDerivAt, hT⟩ h_y_in_ball
  obtain ⟨i, j, hd, kernel_nonzero⟩ := distinct_roots_from_half_period_difference L c h_p_injective (fun k => ι (R k)) shifted_poly_eq
  rw [hd] at hS
  have hδ : R j - R i ≠ 0 := by
    intro h; apply kernel_nonzero; rw [sub_eq_zero.mp h]
  have h_degree_bound_17 : ι (R j) - ι (R i) = ι (R j - R i) := by rw [map_sub]
  have ideal_restriction_norm_bound := lower_bound_embedding_norm_by_height ι _ hδ
  have h_approx_bound_13 : Height.logHeight₁ (R j - R i) ≤ ℓ / 400 := by
    have := Height.logHeight₁_sub_le (R j) (R i)
    rw [NumberField.totalWeight_eq_finrank] at this
    linarith [hB i, hB j]
  have low_bound_apply : Real.exp (-(ℓ / 400)) ≤ ‖ι (R j) - ι (R i)‖ := by
    rw [h_degree_bound_17]; exact (Real.exp_le_exp.mpr (by linarith)).trans ideal_restriction_norm_bound
  set s := Real.sinh (Real.pi * (y / 4))
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have norm_inv_two_rat_le_one : ‖L.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 50) := by
    have e : Real.exp (ℓ / 50) = Real.exp (ℓ / 100) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) hq 2
  have hτ2 : ‖τ‖ ^ 2 ≤ 1 / 4 + y ^ 2 := by linarith
  have h1 : Real.exp (-(ℓ / 400)) * s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by
    calc Real.exp (-(ℓ / 400)) * s ≤ ‖ι (R j) - ι (R i)‖ * s :=
          mul_le_mul_of_nonneg_right low_bound_apply hs.le
      _ ≤ 12 * (2 * ((1 + 252 * ‖τ‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := hS
      _ ≤ 12 * (2 * ((1 + 252 * (1 / 4 + y ^ 2)) * Real.exp (ℓ / 50))) := by gcongr
      _ = 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by ring
  have h2 : s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) * Real.exp (ℓ / 400) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ℓ / 400)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  have h3 : Real.exp (ℓ / 50) * Real.exp (ℓ / 400) ≤ Real.exp (ℓ / 40) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : s ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
    have hE := Real.exp_pos (ℓ / 40)
    calc s ≤ 24 * (64 + 252 * y ^ 2) * (Real.exp (ℓ / 50) * Real.exp (ℓ / 400)) := by linarith
      _ ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 40) := by gcongr
      _ ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
        have : 24 * (64 + 252 * y ^ 2) ≤ 6100 * (1 + y ^ 2) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hE.le
  have := sigma_tendsto_at_top y ℓ hℓ opaque_theorem_in_namespace_Y
  linarith

lemma coefficient_height_bound_by_resultant {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (k : Fin 9) :
    Height.logHeight₁ (discrete_gaussian_lattice l1 r k) ≤ Height.logHeight (discrete_gaussian_lattice l1 r) := by
  rw [Height.logHeight₁_eq_logHeight]
  have h := Height.logHeight_comp_le (![k, 0] : Fin 2 → Fin 9) (discrete_gaussian_lattice l1 r)
  convert h using 2
  funext j
  fin_cases j <;> rfl

lemma root_height_bound_by_resultant {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (i : Fin 3) :
    Height.logHeight₁ (r i) ≤ Height.logHeight (discrete_gaussian_lattice l1 r) := by
  fin_cases i
  · exact coefficient_height_bound_by_resultant l1 r 6
  · exact coefficient_height_bound_by_resultant l1 r 7
  · exact coefficient_height_bound_by_resultant l1 r 8

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds NumberField

theorem torsion_height_bounds.period_ratio_bound_from_hypotheses (valuation_bound_4 : torsion_point_height_bound_torsion_height_bounds) (threshold_bound_indexing_construction : U.derivation_integrality) (h_weierstrass_surj : U.weierstrass_p_surjective_weierstrass_curve_parametrization) (h_p_injective : U.weierstrass_p_injective_mod_lattice_weierstrass_curve_parametrization) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.period_ratio_bound_weierstrass_function_properties := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have he := torsion_height_bounds.omega_exponential_bound_from_hypotheses valuation_bound_4 threshold_bound_indexing_construction h_weierstrass_surj l Λ ℓ K1 ι l1 r H
  obtain ⟨hl, hg, hh, hd, h_lower_bound_l⟩ := H
  have finrank_pos_5 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := elliptic_torsion_conjecture.G.log_height_one_eq_degree_times K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hg0 : 0 ≤ weighted_sum_sieve_parameters_and_approximation l1 := by
    by_contra hc; push Not at hc; nlinarith
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast ratio_pos_x Λ
  have h_minkowski_approx : 1 ≤ Real.log (6 * (Λ.N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : b_base_value l1 Λ.N = 3 * weighted_sum_sieve_parameters_and_approximation l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast h_lower_bound_l
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have moller_column_decomposition : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 26000 := by
    have : 26 * (Module.finrank ℚ K1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) * b_base_value l1 Λ.N := by
      rw [height_bound_with_discriminant_height_and_lattice_definitions]; nlinarith
    have h' : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ Module.finrank ℚ K1 :=
      mul_le_of_le_one_right finrank_pos_5.le h_log_two_nonneg
    nlinarith
  constructor
  ·
    refine ratio_of_periods_bounded_by_log_height Λ.L1 Λ.nondegenerate_kernel_trivial h_p_injective (a_le_t_minus_invR_times_J_t_eq_one l) ι ![0, 1, l1] (Height.logHeight₁ l1) ℓ ?_ ?_ hℓ he.1 ?_
    · intro i
      fin_cases i <;> simp [Height.logHeight₁_zero, Height.logHeight₁_one, hlh]
    · rw [Λ.def_legendre_transform]
      simp [Fin.prod_univ_three, f, hl, mul_assoc]
    · rw [hb]
      have : (Module.finrank ℚ K1 : ℝ) * weighted_sum_sieve_parameters_and_approximation l1 ≤ (Module.finrank ℚ K1 : ℝ) * b_base_value l1 Λ.N / 3 := by
        rw [height_bound_with_discriminant_height_and_lattice_definitions]; nlinarith
      nlinarith
  ·
    have norm_inv_two_complex_le_one : shifted_weierstrass_polynomial Λ.L2 (a_le_t_minus_invR_times_J_t_eq_one l) = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) := by
      rw [← hg]; simp [lattice_relation_data.fourier_coefficient, lattice_relation_data.main_existence_theorem_homogeneous_approximation_4]
    refine ratio_of_periods_bounded_by_log_height Λ.L2 Λ.transition_matrix_injective h_p_injective (a_le_t_minus_invR_times_J_t_eq_one l) ι r (Height.logHeight (discrete_gaussian_lattice l1 r)) ℓ (root_height_bound_by_resultant l1 r) norm_inv_two_complex_le_one
      hℓ he.2 ?_
    have ratio_le_sum_cross : Height.logHeight (discrete_gaussian_lattice l1 r) ≤ (Module.finrank ℚ K1 : ℝ) * b_base_value l1 Λ.N := by
      rw [div_le_iff₀ finrank_pos_5] at hh; linarith
    nlinarith

theorem torsion_height_bounds.matrix_entry_bound_from_period_ratio (hf : elliptic_torsion_conjecture.weierstrass_period_bounds.A.period_ratio_bound_weierstrass_function_properties) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.matrix_entry_bound_weierstrass_function_properties := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have hτ := (hf l Λ ℓ K1 ι l1 r H).1
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h_lower_bound_l
  have hN := norm_omega1_le_N_times_norm_omega1_L2 Λ
  have valuation_bound_submodule : (0 : ℝ) ≤ Λ.N := Nat.cast_nonneg _
  have omega1_norm_pos : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (period_pair_first_nonzero Λ.L2)
  have h_orthogonal_nilpotent : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (period_pair_first_nonzero Λ.L1)
  have hA := (exponential_sum_gap_holds Λ.L2 Λ.transition_matrix_injective).1
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    linarith
  have omega2_eq : ‖Λ.L1.ω₂‖ ≤ ℓ * (Λ.N * ‖Λ.L2.ω₁‖) := by
    have e : Λ.L1.ω₂ = Λ.L1.ω₁ * (Λ.L1.ω₂ / Λ.L1.ω₁) := by field_simp [period_pair_first_nonzero Λ.L1]
    rw [e, norm_mul]
    nlinarith [norm_nonneg (Λ.L1.ω₂ / Λ.L1.ω₁)]
  have row : ∀ (a b : ℤ) (bounded_by_m : ℝ), ‖(a : ℂ) * Λ.L2.ω₁ + (b : ℂ) * Λ.L2.ω₂‖ ≤ bounded_by_m * ‖Λ.L2.ω₁‖ →
      bounded_by_m ≤ Λ.N * ℓ → |(a : ℝ)| ≤ 2 * Λ.N * ℓ ∧ |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
    intro a b bounded_by_m h hB
    have h1 := (hA a b).trans h
    have h2 : Real.sqrt 3 / 2 * max |(a : ℝ)| |(b : ℝ)| ≤ bounded_by_m :=
      le_of_mul_le_mul_right h1 omega1_norm_pos
    have h3 : max |(a : ℝ)| |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
      have hm : 0 ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_left (abs_nonneg _)
      nlinarith
    exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩
  have poly_f := row (Λ.M 0 0) (Λ.M 0 1) Λ.N (by rw [← Λ.omega1_relation]; exact hN) (by nlinarith)
  have r1 := row (Λ.M 1 0) (Λ.M 1 1) (ℓ * Λ.N) (by rw [← Λ.hM1]; linarith)
    (by rw [mul_comm])
  intro i j
  fin_cases i <;> fin_cases j
  · exact poly_f.1
  · exact poly_f.2
  · exact r1.1
  · exact r1.2

end elliptic_torsion_conjecture.weierstrass_period_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_height_bounds

theorem omega_one_lower_bound_from_torsion_height (valuation_bound_4 : torsion_point_height_bound_torsion_height_bounds) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.omega_one_lower_bound_weierstrass_function_properties := omega_one_lower_bound_weierstrass_period_bounds_2 valuation_bound_4 matrix_inverse_and_det_derivative_formula_holds weierstrass_sigma_theorem_4

theorem omega_exponential_bound_from_torsion_height (valuation_bound_4 : torsion_point_height_bound_torsion_height_bounds) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.omega_exponential_bound := omega_exponential_bound_from_hypotheses valuation_bound_4 matrix_inverse_and_det_derivative_formula_holds weierstrass_sigma_theorem_4

theorem period_ratio_bound_from_torsion_height (valuation_bound_4 : torsion_point_height_bound_torsion_height_bounds) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.period_ratio_bound_weierstrass_function_properties := period_ratio_bound_from_hypotheses valuation_bound_4 matrix_inverse_and_det_derivative_formula_holds weierstrass_sigma_theorem_4 weierstrass_sigma_theorem_1

theorem matrix_entry_bound_from_torsion_height (valuation_bound_4 : torsion_point_height_bound_torsion_height_bounds) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.matrix_entry_bound_weierstrass_function_properties := matrix_entry_bound_from_period_ratio (period_ratio_bound_from_torsion_height valuation_bound_4)

end elliptic_torsion_conjecture.weierstrass_period_bounds
