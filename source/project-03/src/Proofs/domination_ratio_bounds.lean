module

public import Proofs.good_element_frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {G P Q R Y : full_equivalence_data a}

theorem exists_rat_between_nonneg {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀ : 0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def domination_ratio (P R : full_equivalence_data a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : full_equivalence_data a) (c : ℝ≥0), Le G (c • R) → all_four_evals_vanish P G → θ * f_zero_distance P G ≤ σ * f_zero_distance R G

theorem domination_ratio.mono {θ σ θ' σ' : ℝ≥0} (h : domination_ratio P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') : domination_ratio P R θ' σ' :=
  fun G c hG hP => calc
    (θ' : ℝ) * f_zero_distance P G ≤ θ * f_zero_distance P G := mul_le_mul_of_nonneg_right hθ hP.distance_nonneg_bounded_linear_combination_extremality
    _ ≤ σ * f_zero_distance R G := h G c hG hP
    _ ≤ σ' * f_zero_distance R G := mul_le_mul_of_nonneg_right hσ (le_smul_collinear hG).symm.distance_nonneg_bounded_linear_combination_extremality

def truncation_cone_approximation (P R : full_equivalence_data a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : full_equivalence_data a, good_tuple_structure_growth_sequence_moments ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ good_pair_structure_bounded_linear_combination_extremality Y Q ∧ all_four_evals_vanish P Q ∧ all_four_evals_vanish R Q

variable [IsAlgClosed K] (hM : M.top_val = 1)
include hM

theorem domination_ratio_from_le (hR : R.is_extremal_condition) (hP : P.is_extremal_condition) (h : all_four_evals_vanish P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : domination_ratio P R θ σ := fun G c hG hPG => by
  have h_smul_collinear := (le_smul_collinear hG).symm
  have hr := h_smul_collinear.distance_nonneg_bounded_linear_combination_extremality
  have h_degree_bound_10 := degree_lower_bound_collinear_betweenness_and_frame_decomposition hM hR hP h hG
  have distance_triangle_ineq := distance_triangle_inequality_collinear_betweenness_and_frame_decomposition (h.smul (θ * 2) 2) (R.equiv_relation_reflexive.smul 2 (θ * ((p : ℝ≥0) + 1)))
    (h.smul (θ * 2) (θ * ((p : ℝ≥0) + 1))) G
  rw [scaled_collinear_distance h_smul_collinear, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, distance_smul_both, full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, mul_comm θ 2,
    ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, distance_smul_both, cross_ratio_symm (θ • P), between_distance_formula hle (le_smul_left hPG _) h_smul_collinear,
    inner_product_smul_left_inner_product_convergence] at distance_triangle_ineq
  push_cast at distance_triangle_ineq
  have habs : |(2 : ℝ) - θ * (p + 1)| ≤ 2 * σ - 2 + θ * (p - 1) := by
    have h₁' : (θ : ℝ) ≤ σ := h₁
    have h₂' : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left h_degree_bound_10 θ.2
  change (θ : ℝ) * _ ≤ (θ : ℝ) * _ at h₄
  linarith

theorem domination_weight_inequality {ε θ σ t : ℝ≥0} (h : all_four_evals_vanish P R) (hle : Le (θ • P) R) (hd : domination_ratio P R θ σ)
    (hY : good_tuple_structure_growth_sequence_moments ((ε * θ) • P) (t • R) Y) (hQ : good_pair_structure_bounded_linear_combination_extremality Y Q) (hPQ : all_four_evals_vanish P Q) (rational_submodule_ext : all_four_evals_vanish R Q) :
    θ * (f_zero_distance Q P - f_zero_distance Y P) ≤ σ * (f_zero_distance Q R - f_zero_distance Y R) := by
  have evals_vanish : all_four_evals_vanish Y P := hY.Le_implies_mem (le_smul_left P.equiv_relation_reflexive _) (le_smul_left h.symm _)
  have h_evals_vanish : all_four_evals_vanish Y R := hY.Le_implies_mem (le_smul_left h _) (le_smul_left R.equiv_relation_reflexive _)
  obtain ⟨⟨G, hG⟩, h_commute_3⟩ := hQ.le hM
  have all_evals_vanish : all_four_evals_vanish G P := hG.triangle_mem_left_third evals_vanish hPQ.symm
  have all_evals_vanish_4 : all_four_evals_vanish G R := hG.triangle_mem_left_third h_evals_vanish rational_submodule_ext.symm
  have h₁ : Le Y ((ε + t) • R) := add_le_pow_two_succ hY (triangle_smul_add R ε t) (by simpa only [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2] using hle.smul ε)
  have h₂ : Le G ((p : ℝ≥0) • Y) := (between_le_x hG.symm).trans h_commute_3 (le_smul_right hG.1.symm _)
  have h₃ : Le G (((p : ℝ≥0) * (ε + t)) • R) :=
    h₂.trans (by simpa only [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2] using h₁.smul p) (le_smul_right all_evals_vanish_4 _)
  have h₄ := hd G _ h₃ all_evals_vanish.symm
  rw [hG.f_zero_distance evals_vanish all_evals_vanish, hG.f_zero_distance h_evals_vanish all_evals_vanish_4, inner_product_symmetry_inner_product_convergence G, inner_product_symmetry_inner_product_convergence G]
  simpa only [add_sub_cancel_left] using h₄

theorem main_quadratic_bound_collinear_betweenness_and_frame_decomposition {ε θ σ t : ℝ≥0} (hR : R.is_extremal_condition) (h : all_four_evals_vanish P R) (hle : Le (θ • P) R) (hd : domination_ratio P R θ σ)
    (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : good_tuple_structure_growth_sequence_moments ((ε * θ) • P) (t • R) Y) (hQ : good_pair_structure_bounded_linear_combination_extremality Y Q) (hPQ : all_four_evals_vanish P Q)
    (rational_submodule_ext : all_four_evals_vanish R Q) : 2 * (p - 1) * cross_ratio_def (θ • P) (σ • R) R ≤ (p - 1) * (σ * f_zero_distance R R - θ * f_zero_distance P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * f_zero_distance R R - 2 * σ * θ * f_zero_distance P R + θ ^ 2 * f_zero_distance P P)) := by
  have evals_vanish : all_four_evals_vanish Y P := hY.Le_implies_mem (le_smul_left P.equiv_relation_reflexive _) (le_smul_left h.symm _)
  have h_evals_vanish : all_four_evals_vanish Y R := hY.Le_implies_mem (le_smul_left h _) (le_smul_left R.equiv_relation_reflexive _)
  have ht' : (t : ℝ) = 1 - ε * σ := by
    have : (ε : ℝ) * σ + t = 1 := by exact_mod_cast ht
    linarith
  have e : ∀ Z, all_four_evals_vanish P Z → all_four_evals_vanish R Z → f_zero_distance Y Z = ε * θ * f_zero_distance P Z + (1 - ε * σ) * f_zero_distance R Z := fun Z hP hR => by
    rw [hY.f_zero_distance (le_smul_left hP _) (le_smul_left hR _), inner_product_smul_left_inner_product_convergence, inner_product_smul_left_inner_product_convergence, ht', NNReal.coe_mul]
  have hN : cross_ratio_def Y R R = ε * cross_ratio_def (θ • P) (σ • R) R := by
    have hsum := triangle_smul_add R (ε * σ) t
    rw [ht, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] at hsum
    rw [cross_ratio_equiv_invariant hY hsum (h.smul _ _), ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, distance_smul_both]
  have h₁ := domination_weight_inequality hM h hle hd hY hQ hPQ rational_submodule_ext
  have h₂ := square_distance_inequality hR h_evals_vanish
  have h₃ : R.S ^ 2 ≤ distance_p1X_2L R Q ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (S_le_distance hM R hQ.lift_to_non_T_sigma) 2
  rw [hQ.eq, distance_squared_formula_bounded_linear_combination_extremality_2 hQ.compat, mul_pow, squared_distance_halved_at_midpoint h_evals_vanish, hN, ← bilinear_form_self_eq_sq] at h₂
  rw [distance_squared_formula_bounded_linear_combination_extremality_2 rational_submodule_ext, ← bilinear_form_self_eq_sq] at h₃
  rw [e Y evals_vanish.symm h_evals_vanish.symm, inner_product_symmetry_inner_product_convergence P Y, inner_product_symmetry_inner_product_convergence R Y, e Q hPQ rational_submodule_ext] at h₂
  rw [inner_product_symmetry_inner_product_convergence Q, inner_product_symmetry_inner_product_convergence Q] at h₁
  rw [e P P.equiv_relation_reflexive h.symm, e R h R.equiv_relation_reflexive, inner_product_symmetry_inner_product_convergence R P] at h₁ h₂
  have hk : (0 : ℝ) < (p + 1) * ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith

theorem scaling_preservation_collinear_betweenness_and_frame_decomposition {θ σ : ℚ≥0} (hR : R.is_extremal_condition) (h : all_four_evals_vanish P R) (sat : truncation_cone_approximation P R) (hle : Le ((θ : ℝ≥0) • P) R)
    (hd : domination_ratio P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  refine betweenness_triangle_inequality hle (h.smul _ _) (le_smul_left R.equiv_relation_reflexive _) ?_
  have hp : (0 : ℝ) < p - 1 := by linarith [p_ge_two (p := p)]
  rw [cross_ratio_symm, inner_product_smul_left_inner_product_convergence, inner_product_smul_left_inner_product_convergence, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D : ℝ := (2 + (p + 1) / 2) * (((σ : ℝ≥0) : ℝ) ^ 2 * f_zero_distance R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * f_zero_distance P R +
    ((θ : ℝ≥0) : ℝ) ^ 2 * f_zero_distance P P) with hD
  have hlim : Tendsto (fun n : ℕ => (p - 1) * ((σ : ℝ≥0) * f_zero_distance R R - (θ : ℝ≥0) * f_zero_distance P R) + 1 / ((n : ℝ) + 1) * D)
      atTop (𝓝 ((p - 1) * ((σ : ℝ≥0) * f_zero_distance R R - (θ : ℝ≥0) * f_zero_distance P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε : 1 / ((n : ℚ≥0) + 1) * σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, rational_submodule_ext⟩ := sat (1 / ((n : ℚ≥0) + 1) * θ) (1 - 1 / ((n : ℚ≥0) + 1) * σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := main_quadratic_bound_collinear_betweenness_and_frame_decomposition hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ rational_submodule_ext
  rw [← hD] at h₁
  have h₂ : (((1 / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by simp
  rw [h₂] at h₁
  linarith

theorem strict_scaling_increase (hR : R.is_extremal_condition) (hP : P.is_extremal_condition) (h : all_four_evals_vanish P R) (sat : truncation_cone_approximation P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (h_theta_4 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : 2 - p * θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have : (1 : ℝ) < p * θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_rat_between_nonneg (max_lt h_theta_4 h2)
  rw [max_lt_iff] at hσ
  have h_sigma_exists_2 : (σ : ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := exists_rat_between_nonneg (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd : domination_ratio P R τ σ :=
    (domination_ratio_from_le hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (scaling_preservation_collinear_betweenness_and_frame_decomposition hM hR h sat ((le_smul_mono P hτ'.le).trans hle (le_smul_left h _)) hd).smul (σ : ℝ≥0)⁻¹
  rw [smul_inv_smul_cancel_collinear_betweenness_and_frame_decomposition h_sigma_exists_2, full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 h_sigma_exists_2)).2 hτ, h₁⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem le_closed_under_limits (h : all_four_evals_vanish P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R := by
  have hc : ∀ z : M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (normed_smul_metric_space.continuous_nnreal_smul.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact Le.le_of_seq_limit (Y := fun _ => R) hle (fun _ _ => P.equiv_relation_reflexive.smul _ _) (fun _ _ => le_smul_left h _)
    (fun _ _ => R.equiv_relation_reflexive) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem unit_scaling_implies_le (hR : R.is_extremal_condition) (hP : P.is_extremal_condition) (h : all_four_evals_vanish P R) (sat : truncation_cone_approximation P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  have down : ∀ {s t : ℝ≥0}, s ≤ t → Le (t • P) R → Le (s • P) R := fun hst ht =>
    (le_smul_mono P hst).trans ht (le_smul_left h _)
  set A : Set ℝ≥0 := {t | t ≤ 1 ∧ Le (t • P) R}
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem : ∀ {t : ℝ≥0}, Le (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, h_u_leq_abs_a⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hsup : Le (sSup A • P) R := le_closed_under_limits h hu fun n => (h_u_leq_abs_a n).2
  by_cases h1 : 1 ≤ sSup A
  · simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using down h1 hsup
  rw [not_le] at h1
  have theta_le_ssup : θ ≤ sSup A := (min_le_iff.1 (le_csSup homogeneous_poly_eval_bound_galois_valuation_analytic_structure (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', h_theta_4, hle'⟩ := strict_scaling_increase hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup homogeneous_poly_eval_bound_galois_valuation_analytic_structure (hmem hle')) (lt_min h_theta_4 h1).not_ge

end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
