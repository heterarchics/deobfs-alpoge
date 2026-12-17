module

public import Proofs.extremal_frame_decomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {G P Q R Y : full_equivalence_data a}
theorem nnreal_rat_dense {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast x.2.trans h₁.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [show (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) from
      map_nnratCast NNReal.toRealHom _, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]
  refine ⟨q.toNNRat, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, e] <;> assumption
def comparison_bound (P R : full_equivalence_data a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : full_equivalence_data a) (c : ℝ≥0), Le G (c • R) → all_four_evals_vanish P G → θ * f_zero_distance P G ≤ σ * f_zero_distance R G
theorem comparison_bound.mono {θ σ θ' σ' : ℝ≥0} (h : comparison_bound P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') :
    comparison_bound P R θ' σ' := by
  intro G c hG hPG
  nlinarith [h G c hG hPG, hPG.nonneg_bounded_linear_combination_extremality, (le_scaled_implies_relation hG).symm.nonneg_bounded_linear_combination_extremality,
    NNReal.coe_le_coe.2 hθ, NNReal.coe_le_coe.2 hσ]
def truncation_cone_approximation (P R : full_equivalence_data a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : full_equivalence_data a,
    structured_height_bound ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ good_pair_structure_bounded_linear_combination_extremality Y Q ∧ all_four_evals_vanish P Q ∧ all_four_evals_vanish R Q
variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1)
include hM
theorem comparison_bound_from_le (hR : R.is_extremal_condition) (hP : P.is_extremal_condition) (h : all_four_evals_vanish P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : comparison_bound P R θ σ := by
  intro G c hG hPG
  have h_smul_collinear := (le_scaled_implies_relation hG).symm
  have ha := lower_bound_on_pairing_collinear_betweenness_and_frame_decomposition hM hR hP h hG
  have hT := dist_triangle_inequality_collinear_betweenness_and_frame_decomposition (A := (θ * 2) • P) (B := (2 : ℝ≥0) • R) (C := (θ * ((p : ℝ≥0) + 1)) • R)
    (h.smul _ _) (R.reflexive_bounded_linear_combination_extremality.smul _ _) (h.smul _ _) G
  have e : cross_ratio_def (θ • (2 : ℝ≥0) • P) ((2 : ℝ≥0) • R) G = 2 * cross_ratio_def (θ • P) R G := by
    rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, mul_comm, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, dist_smul_left]; norm_num
  rw [← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3 θ, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3 θ, dist_smul_left, e, symmetry_bounded_linear_combination_extremality (θ • P),
    volume_difference_formula hle (le_smul_left hPG θ) h_smul_collinear, inner_smul_left_inner_product_convergence,
    full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3 θ, scaled_volume_formula h_smul_collinear] at hT
  have h_theta_bound_8 : (θ : ℝ) ≤ σ := h₁
  have h2 : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
  have hmul := mul_le_mul_of_nonneg_left ha θ.2
  push_cast at hT hmul
  rcases le_total (2 : ℝ) (θ * (p + 1)) with hk | hk
  · rw [abs_of_nonpos (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h_theta_bound_8 h_smul_collinear.nonneg_bounded_linear_combination_extremality, hPG.nonneg_bounded_linear_combination_extremality]
  · rw [abs_of_nonneg (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h2 h_smul_collinear.nonneg_bounded_linear_combination_extremality, hPG.nonneg_bounded_linear_combination_extremality]
theorem weight_difference_inequality_collinear_betweenness_and_frame_decomposition {ε θ σ t : ℝ≥0} (h : all_four_evals_vanish P R) (hle : Le (θ • P) R) (hd : comparison_bound P R θ σ)
    (hY : structured_height_bound ((ε * θ) • P) (t • R) Y) (hQ : good_pair_structure_bounded_linear_combination_extremality Y Q) (hPQ : all_four_evals_vanish P Q) (rational_submodule_ext : all_four_evals_vanish R Q) :
    θ * (f_zero_distance Q P - f_zero_distance Y P) ≤ σ * (f_zero_distance Q R - f_zero_distance Y R) := by
  have h_evals_vanish := approximate_bound_transfer hY (triangle_smul_additivity R ε t) (by rw [← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3]; exact hle.smul ε)
  have evals_vanish := hY.sub_right_in (le_smul_left P.reflexive_bounded_linear_combination_extremality _) (le_smul_left h.symm _)
  have le_smul_collinear := le_scaled_implies_relation h_evals_vanish
  obtain ⟨⟨G, hG⟩, h_commute_9⟩ := good_pair_structure_bounded_linear_combination_extremality.le hM hQ
  have all_evals_vanish_3 := hG.sub_left_in le_smul_collinear rational_submodule_ext.symm
  have all_evals_vanish := hG.sub_left_in evals_vanish hPQ.symm
  have h_continuous_on_3 : Le G (((p : ℝ≥0) * (ε + t)) • R) := by
    rw [← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3]
    exact ((between_le_x hG.symm).trans h_commute_9 (collinear_smul_right hG.1.symm _)).trans (h_evals_vanish.smul _)
      (collinear_smul_right (collinear_smul_right all_evals_vanish_3 _) _)
  have hD := hd G _ h_continuous_on_3 all_evals_vanish.symm
  rw [hG.f_zero_distance evals_vanish all_evals_vanish, hG.f_zero_distance le_smul_collinear all_evals_vanish_3, inner_product_symmetry_inner_product_convergence G P, inner_product_symmetry_inner_product_convergence G R]
  simpa using hD
theorem quadratic_weight_bound {ε θ σ t : ℝ≥0} (hR : R.is_extremal_condition) (h : all_four_evals_vanish P R) (hle : Le (θ • P) R)
    (hd : comparison_bound P R θ σ) (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : structured_height_bound ((ε * θ) • P) (t • R) Y)
    (hQ : good_pair_structure_bounded_linear_combination_extremality Y Q) (hPQ : all_four_evals_vanish P Q) (rational_submodule_ext : all_four_evals_vanish R Q) :
    2 * (p - 1) * cross_ratio_def (θ • P) (σ • R) R ≤ (p - 1) * (σ * f_zero_distance R R - θ * f_zero_distance P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * f_zero_distance R R - 2 * σ * θ * f_zero_distance P R + θ ^ 2 * f_zero_distance P P)) := by
  have le_smul_left_applied := le_smul_left h (ε * θ)
  have bound_applied := le_smul_left R.reflexive_bounded_linear_combination_extremality t
  have hPP' := le_smul_left P.reflexive_bounded_linear_combination_extremality (ε * θ)
  have h_decomp_lt := le_smul_left h.symm t
  have h_evals_vanish := hY.sub_right_in le_smul_left_applied bound_applied
  have evals_vanish := hY.sub_right_in hPP' h_decomp_lt
  have iR := hY.f_zero_distance le_smul_left_applied bound_applied
  have fintype_instance := hY.f_zero_distance hPP' h_decomp_lt
  have log_scaled_ceil_bound := hY.f_zero_distance (le_smul_left hPQ _) (le_smul_left rational_submodule_ext _)
  have iY := hY.f_zero_distance (le_smul_left evals_vanish.symm _) (le_smul_left h_evals_vanish.symm _)
  simp only [inner_smul_left_inner_product_convergence] at iR fintype_instance log_scaled_ceil_bound iY
  rw [inner_product_symmetry_inner_product_convergence R P] at fintype_instance
  rw [inner_product_symmetry_inner_product_convergence P Q, inner_product_symmetry_inner_product_convergence R Q] at log_scaled_ceil_bound
  rw [inner_product_symmetry_inner_product_convergence P Y, fintype_instance, inner_product_symmetry_inner_product_convergence R Y, iR] at iY
  have hD := weight_difference_inequality_collinear_betweenness_and_frame_decomposition hM h hle hd hY hQ hPQ rational_submodule_ext
  have hb := square_bound_via_pairing hR h_evals_vanish
  rw [mul_pow, dist_squared_halved h_evals_vanish, hQ.eq, distance_squared_formula_bounded_linear_combination_extremality_3 hQ.compat] at hb
  have hRS : R.S ^ 2 ≤ val_power_bound R Q ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (size_le_distance_to_special hM R hQ.lift_to_non_T_sigma) 2
  rw [distance_squared_formula_bounded_linear_combination_extremality_3 rational_submodule_ext, inner_product_symmetry_inner_product_convergence R Q] at hRS
  simp only [← tendsto_inner_diag] at hb hRS
  have h_card_bound_40 : structured_height_bound ((ε * σ) • R) (t • R) R := by
    simpa only [ht, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using triangle_smul_additivity R (ε * σ) t
  have hN : cross_ratio_def Y R R = ε * cross_ratio_def (θ • P) (σ • R) R := by
    rw [equivariance_bounded_linear_combination_extremality hY h_card_bound_40 (h.smul _ _), ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, dist_smul_left]
  rw [hN] at hb
  have ht' : (t : ℝ) = 1 - ε * σ := by rw [← NNReal.coe_one, ← ht]; push_cast; ring
  push_cast at iR fintype_instance log_scaled_ceil_bound iY hD hb
  rw [ht'] at iR fintype_instance log_scaled_ceil_bound iY
  rw [iR, fintype_instance] at hD
  rw [iR, log_scaled_ceil_bound, iY] at hb
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (p + 1) * ε)
  nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (p + 1) * ε), hb, hRS]
theorem rational_le_transfer {θ σ : ℚ≥0} (hR : R.is_extremal_condition) (h : all_four_evals_vanish P R) (sat : truncation_cone_approximation P R)
    (hle : Le ((θ : ℝ≥0) • P) R) (hd : comparison_bound P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  set C : ℝ := (2 + (p + 1) / 2) * ((σ : ℝ≥0) ^ 2 * f_zero_distance R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * f_zero_distance P R +
    (θ : ℝ≥0) ^ 2 * f_zero_distance P P)
  have key : ∀ ε : ℚ≥0, 0 < ε → ε * σ ≤ 1 → 2 * (p - 1) * cross_ratio_def ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * f_zero_distance R R - (θ : ℝ≥0) * f_zero_distance P R) + (ε : ℝ≥0) * C := by
    intro ε hε h_eps_le_sigma
    obtain ⟨Y, Q, hY, hQ, hPQ, rational_submodule_ext⟩ := sat (ε * θ) (1 - ε * σ)
    rw [NNRat.cast_mul] at hY
    refine quadratic_weight_bound hM hR h hle hd (by exact_mod_cast hε) ?_ hY hQ hPQ rational_submodule_ext
    rw [← NNRat.cast_mul, ← NNRat.cast_add, add_tsub_cancel_of_le h_eps_le_sigma, NNRat.cast_one]
  have hp : (1 : ℝ) ≤ p - 1 := by
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le]
  have hlim : 2 * (p - 1) * cross_ratio_def ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * f_zero_distance R R - (θ : ℝ≥0) * f_zero_distance P R) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (σ : ℝ) (|C| / δ))
    have nonunit_preservation : (σ : ℝ) < n := (le_max_left _ _).trans_lt hn
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := (σ.cast_nonneg).trans_lt nonunit_preservation
    have hk := key (1 / n) (one_div_pos.2 (by exact_mod_cast quadratic_form_real_part_nonnegativity)) (by
      rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast quadratic_form_real_part_nonnegativity), mul_one]; exact_mod_cast nonunit_preservation.le)
    have hc_le_n : (((1 / n : ℚ≥0) : ℝ≥0) : ℝ) * C ≤ |C| / n := by
      push_cast; rw [one_div_mul_eq_div]; gcongr; exact le_abs_self C
    have h3 : |C| / n < δ := by
      rw [div_lt_iff₀ quadratic_form_real_part_nonnegativity]; linarith [(div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)]
    linarith
  refine leq_from_midpoint_bound hle (h.smul _ _) (le_smul_left R.reflexive_bounded_linear_combination_extremality _) ?_
  rw [symmetry_bounded_linear_combination_extremality, inner_smul_left_inner_product_convergence, inner_smul_left_inner_product_convergence]
  nlinarith
theorem strict_le_extension (hR : R.is_extremal_condition) (hP : P.is_extremal_condition) (h : all_four_evals_vanish P R) (sat : truncation_cone_approximation P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (h_theta_4 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h2 : 2 - p * θ < 1 := by
    rcases le_total ((p : ℝ≥0) * θ) 2 with h' | h'
    · rw [tsub_lt_iff_right h', show (2 : ℝ≥0) = 1 + 1 by norm_num]; exact add_lt_add_right hθ 1
    · rw [tsub_eq_zero_of_le h']; exact zero_lt_one
  obtain ⟨σ, h_growth_3, h_sigma_12⟩ := nnreal_rat_dense (max_lt h_theta_4 h2)
  have h_siegel_exists : 0 < θ := pos_of_ne_zero fun h0 => by simp [h0] at hθ
  obtain ⟨τ, hτ₁, hτ₂⟩ := nnreal_rat_dense (mul_lt_of_lt_one_left h_siegel_exists h_sigma_12 : (σ : ℝ≥0) * θ < θ)
  have h_theta_bound_8 : θ ≤ σ := (le_max_left _ _).trans h_growth_3.le
  have hd := (comparison_bound_from_le hM hR hP h hle h_theta_bound_8
    (tsub_le_iff_right.1 ((le_max_right _ _).trans h_growth_3.le))).mono hτ₂.le le_rfl
  have h_tau_fixes_map := rational_le_transfer hM hR h sat ((smul_le_mono P hτ₂.le).trans hle (le_smul_left h _)) hd
  have h_sigma_exists_2 : (σ : ℝ≥0) ≠ 0 := (h_siegel_exists.trans_le h_theta_bound_8).ne'
  refine ⟨(σ : ℝ≥0)⁻¹ * τ, ?_, ?_⟩
  · rwa [gt_iff_lt, lt_inv_mul_iff₀ (pos_iff_ne_zero.2 h_sigma_exists_2)]
  · simpa only [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3, smul_inv_smul_cancel_collinear_betweenness_and_frame_decomposition h_sigma_exists_2] using h_tau_fixes_map.smul (σ : ℝ≥0)⁻¹
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem le_limit_closed (h : all_four_evals_vanish P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R :=
  Le.approx_limit_filtration_pair_tov_chain_3 hle (fun _ _ => P.reflexive_bounded_linear_combination_extremality.smul _ _) (fun _ _ => le_smul_left h _)
    (fun _ _ => R.reflexive_bounded_linear_combination_extremality)
    ⟨(normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.tendsto (θ, P.f 0)).comp (hu.prodMk_nhds tendsto_const_nhds),
      (normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.tendsto (θ, P.h 0)).comp (hu.prodMk_nhds tendsto_const_nhds)⟩
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem le_unit_scale (hR : R.is_extremal_condition) (hP : P.is_extremal_condition) (h : all_four_evals_vanish P R) (sat : truncation_cone_approximation P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using smul_le_mono P h1 : Le P (θ • P)).trans hle h
  set S : Set ℝ≥0 := {x | θ ≤ x ∧ x ≤ 1 ∧ Le (x • P) R}
  have hS : IsClosed S := IsSeqClosed.isClosed fun {u x} hu hx =>
    ⟨ge_of_tendsto' hx fun n => (hu n).1, le_of_tendsto' hx fun n => (hu n).2.1,
      le_limit_closed h hx fun n => (hu n).2.2⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
  obtain ⟨hT₁, hT₂, hT₃⟩ := hS.csSup_mem ⟨θ, le_rfl, h1.le, hle⟩ hbdd
  rcases hT₂.lt_or_eq with hT | hT
  · obtain ⟨θ', h_theta_4, hle'⟩ := strict_le_extension hM hR hP h sat (hθ.trans_le (by gcongr)) hT hT₃
    exact absurd (le_csSup hbdd ⟨le_min (hT₁.trans h_theta_4.le) h1.le, min_le_right _ _,
      (smul_le_mono P (min_le_left _ _)).trans hle' (le_smul_left h _)⟩) (lt_min h_theta_4 hT).not_ge
  · simpa only [hT, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using hT₃

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
