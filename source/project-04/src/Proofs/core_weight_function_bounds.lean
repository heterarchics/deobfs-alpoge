import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.Core.core_weight_function
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {N : ℕ} {Y : Type} [TopologicalSpace Y]

private def ratio_def (R : structure_with_polynomial_data Y N) (ξ : complex_vector_main_multivariable_approximation N) (e : Y → ℂ) (w : Y) : ℝ :=
  (squared_norm_sum_main_multivariable_approximation (R.p w - ξ) + ‖1 - e w‖ ^ 2) / (1 + squared_norm_sum_main_multivariable_approximation (R.p w) + ‖1 - e w‖ ^ 2)

private lemma cone_squared_norm_nonnegativity (u : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation u := Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_squared_upper_bound_norm_integral_bounds_2 (u : complex_vector_main_multivariable_approximation N) : ‖u‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation u := by
  have h : ‖u‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine (Real.le_sqrt (norm_nonneg _) (cone_squared_norm_nonnegativity u)).2 ?_
    exact Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (cone_squared_norm_nonnegativity u)).1 h

private lemma norm_sq_upper_bound_core_weight_function (u : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation u ≤ N * ‖u‖ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin N, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = N * ‖u‖ ^ 2 := by simp

private lemma subadditivity_inequality_core_weight_function (v ξ : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation v ≤ 2 * squared_norm_sum_main_multivariable_approximation (v - ξ) + 2 * squared_norm_sum_main_multivariable_approximation ξ := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖v i‖ ≤ ‖(v - ξ) i‖ + ‖ξ i‖ := by
    simpa [Pi.sub_apply] using norm_le_norm_sub_add (v i) (ξ i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖(v - ξ) i‖ - ‖ξ i‖)]

private lemma squared_norm_continuous_on_complex_vectors : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation; fun_prop

omit [TopologicalSpace Y] in
private lemma denominator_positivity_core_weight_function (R : structure_with_polynomial_data Y N) (e : Y → ℂ) (w : Y) : 0 < 1 + squared_norm_sum_main_multivariable_approximation (R.p w) + ‖1 - e w‖ ^ 2 := by
  have := cone_squared_norm_nonnegativity (R.p w); positivity

omit [TopologicalSpace Y] in
private lemma ratio_nonneg (R : structure_with_polynomial_data Y N) (ξ : complex_vector_main_multivariable_approximation N) (e : Y → ℂ) (w : Y) : 0 ≤ ratio_def R ξ e w := by
  unfold ratio_def; have := cone_squared_norm_nonnegativity (R.p w - ξ); have := denominator_positivity_core_weight_function R e w; positivity

private lemma fraction_inequality_bound_core_weight_function {m a t P : ℝ} (hm : m ≤ 1) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : m * (1 + P) ≤ a) :
    m ≤ (a + t) / (1 + P + t) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma core_weight_continuous (hS : covering_basic_properties) {R : structure_with_polynomial_data Y N} (hR : R.valid_branch_chart) (ξ : complex_vector_main_multivariable_approximation N) {e : Y → ℂ}
    (he : R.holomorphic_on_chart e) : ContinuousOn (ratio_def R ξ e) R.Ω := by
  obtain ⟨hp, -, -, -, -, non_splitting_chain, -, -⟩ := hS N Y R hR
  have valued_unique_under_divisibility := non_splitting_chain e he
  have h1 : ContinuousOn (fun w => ‖1 - e w‖ ^ 2) R.Ω := ((continuousOn_const.sub valued_unique_under_divisibility).norm).pow 2
  refine ContinuousOn.div ((squared_norm_continuous_on_complex_vectors.comp_continuousOn (hp.sub continuousOn_const)).add h1)
    ((continuousOn_const.add (squared_norm_continuous_on_complex_vectors.comp_continuousOn hp)).add h1) fun w _ => (denominator_positivity_core_weight_function R e w).ne'

private lemma core_weight_lower_bound_or_local (hS : covering_basic_properties) {R : structure_with_polynomial_data Y N} (hR : R.valid_branch_chart) {ξ : complex_vector_main_multivariable_approximation N}
    {e : Y → ℂ} (hξ : MvPolynomial.eval ξ R.Δ ≠ 0) (he : R.holomorphic_on_chart e) (height_zero_one_bound : ∀ w ∈ R.fiber_of_p ξ, e w = 0 ∨ e w = 1)
    (V : Y → Set Y) (hV : ∀ w ∈ R.fiber_of_p ξ, e w = 1 → V w ∈ 𝓝[R.Ω] w) :
    ∃ c > 0, ∀ w ∈ R.Ω, c ≤ ratio_def R ξ e w ∨ ∃ w₀ ∈ R.fiber_of_p ξ, e w₀ = 1 ∧ w ∈ V w₀ := by
  obtain ⟨-, -, h_lintegral_tsum, -, -, -, -, -⟩ := hS N Y R hR
  have hopen : IsOpen {ζ : complex_vector_main_multivariable_approximation N | MvPolynomial.eval ζ R.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
  obtain ⟨σ, hσ, hbij⟩ := h_lintegral_tsum (ball ξ ρ) isOpen_ball (convex_ball ξ ρ) fun ζ hζ => hball hζ
  have h_ball_exists : ξ ∈ ball ξ ρ := mem_ball_self hρ
  have aeval_height_bound_height_valuation_bounds : ∀ k, ∀ᶠ ζ in 𝓝 ξ,
      (e (σ k ξ) = 1 → σ k ζ ∈ V (σ k ξ)) ∧ (e (σ k ξ) = 0 → ‖e (σ k ζ)‖ < 1 / 2) := by
    intro k
    have hmem : σ k ξ ∈ R.fiber_of_p ξ := (hbij ξ h_ball_exists).mapsTo (mem_univ k)
    obtain ⟨-, hcont, hmaps⟩ := hσ k
    have hca : ContinuousAt (σ k) ξ := hcont.continuousAt (isOpen_ball.mem_nhds h_ball_exists)
    refine Filter.Eventually.and ?_ ?_
    · by_cases h1 : e (σ k ξ) = 1
      · have ht : Tendsto (σ k) (𝓝 ξ) (𝓝[R.Ω] (σ k ξ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hca, ?_⟩
          filter_upwards [isOpen_ball.mem_nhds h_ball_exists] with ζ hζ using (hmaps ζ hζ).1
        filter_upwards [ht (hV _ hmem h1)] with ζ hζ using fun _ => hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h1
    · by_cases h0 : e (σ k ξ) = 0
      · have hd : ContinuousAt (e ∘ σ k) ξ :=
          (he _ _ (hσ k)).continuousOn.continuousAt (isOpen_ball.mem_nhds h_ball_exists)
        have ht : Tendsto (e ∘ σ k) (𝓝 ξ) (𝓝 0) := by
          have := hd.tendsto; rwa [Function.comp_apply, h0] at this
        filter_upwards [ht (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with ζ hζ
        intro _; simpa using hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h0
  obtain ⟨δ, hδ, delta_bound_2⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 aeval_height_bound_height_valuation_bounds)
  set δ' := min (min δ ρ) 1 with h_delta_prime_bound
  have delta_prime_pos : 0 < δ' := lt_min (lt_min hδ hρ) one_pos
  set s := squared_norm_sum_main_multivariable_approximation ξ
  have hs : 0 ≤ s := cone_squared_norm_nonnegativity ξ
  set d := δ' ^ 2
  have hd : 0 < d := by positivity
  set M : ℝ := 1 + 2 * N + 2 * s
  have hM : 0 < M := by positivity
  set m₁ : ℝ := 1 / (2 + (1 + 2 * s) / d)
  set m₂ : ℝ := 1 / (4 * M + 1)
  have hm₁ : 0 < m₁ := by positivity
  have hm₂ : 0 < m₂ := by positivity
  refine ⟨min (min 1 m₁) m₂, lt_min (lt_min one_pos hm₁) hm₂, fun w hw => ?_⟩
  have hc1 : min (min 1 m₁) m₂ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have height_of_finite_family_nonneg : 0 ≤ ‖1 - e w‖ ^ 2 := by positivity
  have hP0 : 0 ≤ squared_norm_sum_main_multivariable_approximation (R.p w) := cone_squared_norm_nonnegativity _
  have ha0 : 0 ≤ squared_norm_sum_main_multivariable_approximation (R.p w - ξ) := cone_squared_norm_nonnegativity _
  have hP2 := subadditivity_inequality_core_weight_function (R.p w) ξ
  by_cases h_integrable_12 : δ' ≤ ‖R.p w - ξ‖
  · left
    refine fraction_inequality_bound_core_weight_function hc1 height_of_finite_family_nonneg hP0 ?_
    have block_sign_matrix : d ≤ squared_norm_sum_main_multivariable_approximation (R.p w - ξ) :=
      (pow_le_pow_left₀ delta_prime_pos.le h_integrable_12 2).trans (norm_squared_upper_bound_norm_integral_bounds_2 _)
    have h1 : 1 ≤ squared_norm_sum_main_multivariable_approximation (R.p w - ξ) / d := (one_le_div hd).2 block_sign_matrix
    have v_le_bound_expr : m₁ * (1 + 2 * squared_norm_sum_main_multivariable_approximation (R.p w - ξ) + 2 * s) ≤ squared_norm_sum_main_multivariable_approximation (R.p w - ξ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : squared_norm_sum_main_multivariable_approximation (R.p w - ξ) * ((1 + 2 * s) / d) = (1 + 2 * s) * (squared_norm_sum_main_multivariable_approximation (R.p w - ξ) / d) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 2 * s)]
    calc min (min 1 m₁) m₂ * (1 + squared_norm_sum_main_multivariable_approximation (R.p w)) ≤ m₁ * (1 + 2 * squared_norm_sum_main_multivariable_approximation (R.p w - ξ) + 2 * s) := by
          apply mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (by linarith) (by positivity) hm₁.le
      _ ≤ _ := v_le_bound_expr
  · rw [not_le] at h_integrable_12
    have house_eval_eq_one : R.p w ∈ ball ξ δ := by
      rw [mem_ball, dist_eq_norm]; exact h_integrable_12.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h_w_bound : R.p w ∈ ball ξ ρ := by
      rw [mem_ball, dist_eq_norm]; exact h_integrable_12.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hwf : w ∈ R.fiber_of_p (R.p w) := ⟨hw, Set.mem_singleton _⟩
    obtain ⟨k, -, hk⟩ := (hbij _ h_w_bound).surjOn hwf
    have hk' : σ k (R.p w) = w := hk
    have hmem : σ k ξ ∈ R.fiber_of_p ξ := (hbij ξ h_ball_exists).mapsTo (mem_univ k)
    obtain ⟨hA, hB⟩ := delta_bound_2 (by rwa [mem_ball] at house_eval_eq_one) k
    rcases height_zero_one_bound _ hmem with h0 | h1
    · left
      have h_j_bound_5 : ‖e w‖ < 1 / 2 := by rw [← hk']; exact hB h0
      have independent_on_Z : 1 / 2 ≤ ‖1 - e w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (e w); simp at this; linarith
      have ht : 1 / 4 ≤ ‖1 - e w‖ ^ 2 := by nlinarith
      have box_extension_bound : ‖R.p w - ξ‖ ≤ 1 := h_integrable_12.le.trans (min_le_right _ _)
      have haN : squared_norm_sum_main_multivariable_approximation (R.p w - ξ) ≤ N := by
        have := norm_sq_upper_bound_core_weight_function (R.p w - ξ)
        have : ‖R.p w - ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (R.p w - ξ)]
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have eq_inv_right : 1 + squared_norm_sum_main_multivariable_approximation (R.p w) ≤ M := by simp only [M]; linarith
      unfold ratio_def
      rw [le_div_iff₀ (denominator_positivity_core_weight_function R e w)]
      have preservation : min (min 1 m₁) m₂ ≤ m₂ := min_le_right _ _
      have h_m2_mul_eq_one : m₂ * (4 * M + 1) = 1 := by simp only [m₂]; field_simp
      have m2_le_one : m₂ ≤ 1 := by
        rw [show m₂ = 1 / (4 * M + 1) from rfl, div_le_one (by positivity)]; linarith
      calc min (min 1 m₁) m₂ * (1 + squared_norm_sum_main_multivariable_approximation (R.p w) + ‖1 - e w‖ ^ 2)
          ≤ m₂ * (M + ‖1 - e w‖ ^ 2) := by
            apply mul_le_mul preservation (by linarith) (by positivity) hm₂.le
        _ ≤ squared_norm_sum_main_multivariable_approximation (R.p w - ξ) + ‖1 - e w‖ ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 m2_le_one)]
    · right
      exact ⟨σ k ξ, hmem, h1, hk' ▸ hA h1⟩

private lemma local_bound_at_vanishing_point (hS : covering_basic_properties) {r : ℕ} {R : structure_with_polynomial_data Y N} (hR : R.valid_branch_chart)
    (ξ : Fin r → complex_vector_main_multivariable_approximation N) (e : Fin r → Y → ℂ) (he : ∀ j, R.holomorphic_on_chart (e j))
    (hdisj : ∀ j k w, w ∈ R.fiber_of_p (ξ j) → e j w = 1 → w ∈ R.fiber_of_p (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} (μ : ℕ) {j : Fin r} {w₀ : Y}
    (hw₀ : w₀ ∈ R.fiber_of_p (ξ j)) (h1 : e j w₀ = 1) (fatou_component : R.vanishes_at_least_order f w₀ μ) :
    ∃ K : ℝ, ∀ᶠ w in 𝓝[R.Ω] w₀, ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, ratio_def R (ξ k) (e k) w ^ μ) := by
  classical
  obtain ⟨hp, -, -, -, -, non_splitting_chain, -, -⟩ := hS N Y R hR
  have h_w_in_omega : w₀ ∈ R.Ω := hw₀.1
  have p_w_zero_eq : R.p w₀ = ξ j := hw₀.2
  obtain ⟨type_c, h_proportionality⟩ := fatou_component
  have pos_power_term : ∀ k, k ≠ j → 0 < ratio_def R (ξ k) (e k) w₀ := by
    intro k hk
    unfold ratio_def
    refine div_pos ?_ (denominator_positivity_core_weight_function R (e k) w₀)
    rcases (add_nonneg (cone_squared_norm_nonnegativity (R.p w₀ - ξ k)) (sq_nonneg ‖1 - e k w₀‖)).lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : squared_norm_sum_main_multivariable_approximation (R.p w₀ - ξ k) = 0 := by
        have := cone_squared_norm_nonnegativity (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have ht : ‖1 - e k w₀‖ ^ 2 = 0 := by
        have := cone_squared_norm_nonnegativity (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have hpk : R.p w₀ = ξ k := by
        have := norm_squared_upper_bound_norm_integral_bounds_2 (R.p w₀ - ξ k)
        rw [ha] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (R.p w₀ - ξ k)]))
      have h_div_le : e k w₀ = 1 := by
        have : ‖1 - e k w₀‖ = 0 := by simpa using ht
        exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
      exact hk (hdisj j k w₀ hw₀ h1 ⟨h_w_in_omega, hpk⟩ h_div_le).symm
  have pointwise_eq_hyp : ∀ᶠ w in 𝓝[R.Ω] w₀, ∀ k, k ≠ j → ratio_def R (ξ k) (e k) w₀ / 2 < ratio_def R (ξ k) (e k) w := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : k = j
    · exact Filter.Eventually.of_forall fun w h => absurd hk h
    · have hc := (core_weight_continuous hS hR (ξ k) (he k)).continuousWithinAt h_w_in_omega
      filter_upwards [hc.eventually_const_lt (half_lt_self (pos_power_term k hk))] with w hw using fun _ => hw
  have hden : ContinuousWithinAt (fun w => 1 + squared_norm_sum_main_multivariable_approximation (R.p w) + ‖1 - e j w‖ ^ 2) R.Ω w₀ :=
    ((continuousOn_const.add (squared_norm_continuous_on_complex_vectors.comp_continuousOn hp)).add
      (((continuousOn_const.sub (non_splitting_chain _ (he j))).norm).pow 2)).continuousWithinAt h_w_in_omega
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℝ, M = 1 + squared_norm_sum_main_multivariable_approximation (R.p w₀) + ‖1 - e j w₀‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by have := denominator_positivity_core_weight_function R (e j) w₀; rw [matrix_def_proof]; linarith
  have hnorm_bound : ∀ᶠ w in 𝓝[R.Ω] w₀, 1 + squared_norm_sum_main_multivariable_approximation (R.p w) + ‖1 - e j w‖ ^ 2 < M := by
    rw [matrix_def_proof]; exact hden.eventually_lt_const (lt_add_one _)
  have frobenius_twist_evaluation : ∀ᶠ w in 𝓝[R.Ω] w₀, L w₀ - 1 < L w :=
    (hL.continuousWithinAt h_w_in_omega).eventually_const_lt (sub_one_lt (L w₀))
  obtain ⟨E, h_e_def_2⟩ : ∃ E : ℝ, E = Real.exp (L w₀ - 1) := ⟨_, rfl⟩
  obtain ⟨B, b_def⟩ : ∃ B : ℝ, B = ∏ k ∈ Finset.univ.erase j, (ratio_def R (ξ k) (e k) w₀ / 2) ^ μ := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [b_def]; exact Finset.prod_pos fun k hk => pow_pos (half_pos (pos_power_term k (Finset.ne_of_mem_erase hk))) μ
  have hE : 0 < E := by rw [h_e_def_2]; exact Real.exp_pos _
  refine ⟨type_c ^ 2 * M ^ μ / (E * B), ?_⟩
  filter_upwards [h_proportionality, pointwise_eq_hyp, hnorm_bound, frobenius_twist_evaluation] with w hfv hw hD h_l_zero_2
  rw [p_w_zero_eq] at hfv
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = ratio_def R (ξ j) (e j) w := ⟨_, rfl⟩
  have zero_character_bounded_denominator : 0 ≤ q := hq_def ▸ ratio_nonneg R (ξ j) (e j) w
  have hf2 : ‖f w‖ ^ 2 ≤ type_c ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfv 2
    calc ‖f w‖ ^ 2 ≤ (type_c * ‖R.p w - ξ j‖ ^ μ) ^ 2 := this
      _ = type_c ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by ring
  have hnq : ‖R.p w - ξ j‖ ^ 2 ≤ M * q := by
    have hq_remaining : q * (1 + squared_norm_sum_main_multivariable_approximation (R.p w) + ‖1 - e j w‖ ^ 2) = squared_norm_sum_main_multivariable_approximation (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
      rw [hq_def, ratio_def]; field_simp [(denominator_positivity_core_weight_function R (e j) w).ne']
    calc ‖R.p w - ξ j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
          have := norm_squared_upper_bound_norm_integral_bounds_2 (R.p w - ξ j); have := sq_nonneg ‖1 - e j w‖; linarith
      _ = q * (1 + squared_norm_sum_main_multivariable_approximation (R.p w) + ‖1 - e j w‖ ^ 2) := hq_remaining.symm
      _ ≤ q * M := mul_le_mul_of_nonneg_left hD.le zero_character_bounded_denominator
      _ = M * q := mul_comm _ _
  have H_product_rule : q ^ μ * B ≤ ∏ k, ratio_def R (ξ k) (e k) w ^ μ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hq_def, b_def]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hq_def ▸ zero_character_bounded_denominator) μ)
    exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (half_pos (pos_power_term k (Finset.ne_of_mem_erase ‹_›))).le μ)
      fun k hk => pow_le_pow_left₀ (half_pos (pos_power_term k (Finset.ne_of_mem_erase hk))).le
        (hw k (Finset.ne_of_mem_erase hk)).le μ
  have exp_nilpotent_intertiner : E ≤ Real.exp (L w) := by rw [h_e_def_2]; exact Real.exp_le_exp.2 h_l_zero_2.le
  have hP : E * (q ^ μ * B) ≤ Real.exp (L w) * ∏ k, ratio_def R (ξ k) (e k) w ^ μ :=
    mul_le_mul exp_nilpotent_intertiner H_product_rule (by positivity) (Real.exp_pos _).le
  have hK : 0 ≤ type_c ^ 2 * M ^ μ / (E * B) := by positivity
  calc ‖f w‖ ^ 2 ≤ type_c ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := hf2
    _ ≤ type_c ^ 2 * (M * q) ^ μ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnq μ) (sq_nonneg _)
    _ = type_c ^ 2 * M ^ μ / (E * B) * (E * (q ^ μ * B)) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hK

theorem global_bound_with_weight_product (hS : covering_basic_properties) {N r : ℕ} {Y : Type} [TopologicalSpace Y] {R : structure_with_polynomial_data Y N}
    (hR : R.valid_branch_chart) (ξ : Fin r → complex_vector_main_multivariable_approximation N) (e : Fin r → Y → ℂ) (hξ : ∀ j, MvPolynomial.eval (ξ j) R.Δ ≠ 0)
    (he : ∀ j, R.holomorphic_on_chart (e j)) (height_zero_one_bound : ∀ j, ∀ w ∈ R.fiber_of_p (ξ j), e j w = 0 ∨ e j w = 1)
    (hdisj : ∀ j k w, w ∈ R.fiber_of_p (ξ j) → e j w = 1 → w ∈ R.fiber_of_p (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} {C₀ : ℝ}
    (hf : ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w)) (μ : ℕ)
    (fatou_component : ∀ j, ∀ w ∈ R.fiber_of_p (ξ j), e j w = 1 → R.vanishes_at_least_order f w μ) :
    ∃ C : ℝ, ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C * (Real.exp (L w) *
      ∏ j, ((squared_norm_sum_main_multivariable_approximation (R.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + squared_norm_sum_main_multivariable_approximation (R.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
  classical
  have hloc : ∀ j w₀, w₀ ∈ R.fiber_of_p (ξ j) ∧ e j w₀ = 1 → ∃ K : ℝ, ∃ V ∈ 𝓝[R.Ω] w₀, ∀ w ∈ V,
      ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, ratio_def R (ξ k) (e k) w ^ μ) := by
    rintro j w₀ ⟨hw₀, h1⟩
    obtain ⟨K, hK⟩ := local_bound_at_vanishing_point hS hR ξ e he hdisj hL μ hw₀ h1 (fatou_component j w₀ hw₀ h1)
    exact ⟨K, _, hK, fun w hw => hw⟩
  choose! K V hV hKV using hloc
  have hcov : ∀ j, ∃ c > 0, ∀ w ∈ R.Ω, c ≤ ratio_def R (ξ j) (e j) w ∨
      ∃ w₀ ∈ R.fiber_of_p (ξ j), e j w₀ = 1 ∧ w ∈ V j w₀ := fun j =>
    core_weight_lower_bound_or_local hS hR (hξ j) (he j) (height_zero_one_bound j) (V j) fun w₀ h1 h2 => hV j w₀ ⟨h1, h2⟩
  choose c hc0 hc using hcov
  have hfin : (⋃ j, K j '' R.fiber_of_p (ξ j)).Finite := Set.finite_iUnion fun j => (hR.2.2.2 (ξ j)).image _
  obtain ⟨Kmax, h_unpair_result⟩ := hfin.bddAbove
  set cc := ∏ j, c j ^ μ
  have hcc : 0 < cc := Finset.prod_pos fun j _ => pow_pos (hc0 j) μ
  refine ⟨max (max C₀ 0 / cc) (max Kmax 0), fun w hw => ?_⟩
  change ‖f w‖ ^ 2 ≤ _ * (Real.exp (L w) * ∏ j, ratio_def R (ξ j) (e j) w ^ μ)
  have h_p_nonneg : 0 ≤ Real.exp (L w) * ∏ j, ratio_def R (ξ j) (e j) w ^ μ :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => pow_nonneg (ratio_nonneg _ _ _ _) μ)
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ j, c j ≤ ratio_def R (ξ j) (e j) w
  · have H_product_rule : cc ≤ ∏ j, ratio_def R (ξ j) (e j) w ^ μ :=
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hc0 j).le μ) fun j _ => pow_le_pow_left₀ (hc0 j).le (cubic_diophantine_bound_for_helper_fn j) μ
    have exp_nilpotent_intertiner : Real.exp (L w) ≤ (Real.exp (L w) * ∏ j, ratio_def R (ξ j) (e j) w ^ μ) / cc := by
      rw [le_div_iff₀ hcc]; exact mul_le_mul_of_nonneg_left H_product_rule (Real.exp_pos _).le
    calc ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w) := hf w hw
      _ ≤ max C₀ 0 * Real.exp (L w) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C₀ 0 * ((Real.exp (L w) * ∏ j, ratio_def R (ξ j) (e j) w ^ μ) / cc) :=
          mul_le_mul_of_nonneg_left exp_nilpotent_intertiner (le_max_right _ _)
      _ = max C₀ 0 / cc * (Real.exp (L w) * ∏ j, ratio_def R (ξ j) (e j) w ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h_p_nonneg
  · rw [not_forall] at cubic_diophantine_bound_for_helper_fn
    obtain ⟨j, hj⟩ := cubic_diophantine_bound_for_helper_fn
    rcases hc j w hw with h | ⟨w₀, hw₀, h1, hwV⟩
    · exact absurd h hj
    · calc ‖f w‖ ^ 2 ≤ K j w₀ * (Real.exp (L w) * ∏ k, ratio_def R (ξ k) (e k) w ^ μ) := hKV j w₀ ⟨hw₀, h1⟩ w hwV
        _ ≤ max Kmax 0 * (Real.exp (L w) * ∏ k, ratio_def R (ξ k) (e k) w ^ μ) :=
            mul_le_mul_of_nonneg_right ((h_unpair_result (mem_iUnion.2 ⟨j, mem_image_of_mem _ hw₀⟩)).trans
              (le_max_left _ _)) h_p_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h_p_nonneg

end bounded_height_framework.height_bound_conjectures_2.Core.core_weight_function
