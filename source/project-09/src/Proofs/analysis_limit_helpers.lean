import Proofs.viscosity_solution_equiv
import Proofs.volume_ball_vitali_covering
import Proofs.mollification_convolution
import Proofs.compact_support_integration
import Proofs.mollifier_second_derivative
import Proofs.rotation_invariant_integrals

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

open bounded_height_framework.main_multivariable_approximation.real_module_rank_and_vitali_covering bounded_height_framework.main_multivariable_approximation.mollification_convolution bounded_height_framework.main_multivariable_approximation.compact_support_integration bounded_height_framework.main_multivariable_approximation.mollification_second_derivative bounded_height_framework.main_multivariable_approximation.rotation_invariant_integrals


private theorem limit_of_frequently_bounded {u : ℕ → ℝ} {L c : ℝ} (hu : Tendsto u atTop (𝓝 L))
    (h : ∃ᶠ k in atTop, u k ≤ c) : L ≤ c := by
  by_contra hc
  replace hc := not_le.1 hc
  obtain ⟨k, from_membership, transfer_prop_a⟩ := (h.and_eventually (hu.eventually (lt_mem_nhds hc))).exists
  linarith

private theorem locally_equal_functions_same_limit {n : ℕ} {f g : complex_vector_main_multivariable_approximation n → ℝ} {z : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 z] g) :
    directional_second_deriv_sum f z = directional_second_deriv_sum g z := by
  unfold directional_second_deriv_sum complex_hessian_quadratic_form_main_multivariable_approximation
  rw [h.fderiv.fderiv_eq]

private theorem ennreal_mul_le_of_le {a c : ENNReal} (h : a ≤ c) (d : ENNReal) : d * a ≤ d * c := by
  gcongr

private theorem contdiff_at {n : ℕ} {f : complex_vector_main_multivariable_approximation n → ℝ} {x : complex_vector_main_multivariable_approximation n} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ 2 f x :=
  h.of_le (by norm_num)

private theorem nonneg_of_all_nonneg {n : ℕ} {f : complex_vector_main_multivariable_approximation n → ℝ} {x : complex_vector_main_multivariable_approximation n} (h : ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation f x v) :
    0 ≤ directional_second_deriv_sum f x :=
  Finset.sum_nonneg fun _ _ => h _

private theorem dist_lt_implies_mem_ball {n : ℕ} {x y : complex_vector_main_multivariable_approximation n} {a c : ℝ} (h : dist x y < a) (hac : a ≤ c) :
    x ∈ ball y c := lt_of_lt_of_le h hac

theorem main_result_5 : weighted_homogeneous_main_theorem := by
  intro hL hG hS n y₀ r b w ρ hr hw hb hρ
  obtain ⟨hconv, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := (hS n).2 (ball y₀ r) w ρ isOpen_ball hw hρ
  obtain ⟨C₂, constant_exists_2, hC₂⟩ :=
    local_integral_bound_by_sup y₀ (r₁ := 4 * r / 5) (r₂ := 9 * r / 10) (by positivity) (by linarith)
  obtain ⟨C₃, nd_coeff_result⟩ := cont_diff_local_bound hL hG hρ
  obtain ⟨C₄, laplacian_bound, h_transfer_bound⟩ := mollified_laplacian_integral_bound hρ
  have hcb : ∀ (x : complex_vector_main_multivariable_approximation n) (c t : ℝ), dist x y₀ < c → c + t ≤ r → closedBall x t ⊆ ball y₀ r := by
    intro x c t hx hct z hz
    rw [mem_ball]
    rw [mem_closedBall] at hz
    linarith [dist_triangle z x y₀]
  set K : ENNReal := ENNReal.ofReal (3 ^ (2 * n)) * (ENNReal.ofReal b * C₂) with hK
  have h_goal : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top constant_exists_2)
  set B : Set (complex_vector_main_multivariable_approximation n) := ball y₀ (r / 2) with hB
  have b_pos_x : 0 < volume B := isOpen_ball.measure_pos _ (nonempty_ball.2 (by positivity))
  have h_volume_ne_top : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have h_volume_pos : 0 < (volume B).toReal := ENNReal.toReal_pos b_pos_x.ne' h_volume_ne_top
  set Λ : ℝ := (K.toReal + 1) / (volume B).toReal with hΛ
  have h_lambda_pos : 0 < Λ := by positivity
  have h_k_lt_vol : K < ENNReal.ofReal Λ * volume B := by
    have h1 : ENNReal.ofReal Λ * volume B = ENNReal.ofReal (K.toReal + 1) := by
      rw [← ENNReal.ofReal_toReal h_volume_ne_top, ← ENNReal.ofReal_mul h_lambda_pos.le, hΛ, div_mul_cancel₀ _ h_volume_pos.ne']
    rw [h1]
    calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal h_goal).symm
      _ < ENNReal.ofReal (K.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  set Λ₂ : ℝ := (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ).toReal with def_x
  have h_finite : C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top laplacian_bound ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  set Λ' : ℝ := max (C₃ * Λ) Λ₂ with h_lambda_nonneg
  set ε : ℕ → ℝ := fun k => r / (200 * ((k : ℝ) + 1)) with hε
  have h_eps_pos : ∀ k, 0 < ε k := fun k => by positivity
  have h_epsilon_bound_4 : ∀ k, ε k ≤ r / 200 := fun k => by
    simp only [hε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have epsilon_tendsto_zero : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => h_eps_pos k⟩
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set v : ℕ → complex_vector_main_multivariable_approximation n → ℝ := fun k => mollified_function_value ρ (ε k) w with boolean_component_weight
  have h_val_lt_one_3 : ∀ k, ∀ x : complex_vector_main_multivariable_approximation n, dist x y₀ < 9 * r / 10 →
      ContDiffAt ℝ ∞ (v k) x ∧ w x ≤ v k x ∧ ∀ u, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (v k) x u := fun k x hx =>
    aeval_homogeneous_scaling_span_integrality_transcendence (ε k) (h_eps_pos k) x (hcb x _ _ hx (by linarith [h_epsilon_bound_4 k]))
  set f : ℕ → complex_vector_main_multivariable_approximation n → ENNReal :=
    fun k => (ball y₀ (4 * r / 5)).indicator fun z => ENNReal.ofReal (directional_second_deriv_sum (v k) z) with hf
  set option_condition : ℕ → Set (complex_vector_main_multivariable_approximation n) := fun k => {y | y ∈ B ∧ ∃ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
    ENNReal.ofReal Λ * volume (ball y τ) < ∫⁻ z in ball y τ, f k z} with measure_bound_inequality
  have ht_result : ∀ k, ENNReal.ofReal Λ * volume (option_condition k) ≤ K := by
    intro k
    refine (vitali_covering_bound (f k) (option_condition k) _ _ fun y hy => hy.2).trans
      (ennreal_mul_le_of_le ?_ _)
    rw [lintegral_indicator measurableSet_ball]
    refine hC₂ b (v k) (fun x hx => contdiff_at (h_val_lt_one_3 k x hx).1) (fun x hx => ?_)
      (fun x hx => nonneg_of_all_nonneg (h_val_lt_one_3 k x hx).2.2)
    refine convolution_local_bound hρ (h_eps_pos k) fun z hz => hb z ?_
    exact ball_subset_closedBall.trans (hcb x _ _ (mem_ball.1 hx) (by linarith [h_epsilon_bound_4 k])) hz
  refine ⟨Λ', ?_⟩
  set G : Set (complex_vector_main_multivariable_approximation n) := {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100),
    mollified_function_value ρ s w y ≤ w y + Λ' * s ^ 2 ∧ ∀ z ∈ ball y (10 * s), directional_second_deriv_sum (mollified_function_value ρ s w) z ≤ Λ'}
    with h_zero
  have key : ∀ y ∈ B, y ∉ G → ∀ᶠ k in atTop, y ∈ option_condition k := by
    intro y hy h_y_property
    have hyr : dist y y₀ < r / 2 := hy
    by_contra homogeneous_form_eval_diophantine_approximation_main_2
    rw [Filter.not_eventually] at homogeneous_form_eval_diophantine_approximation_main_2
    apply h_y_property
    refine ⟨hy, fun s hs => ?_⟩
    obtain ⟨hs0, hs1⟩ := hs
    have delta_neighborhood : ∃ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) (11 * r / 100),
        ∫⁻ z in ball y τ, ENNReal.ofReal (directional_second_deriv_sum (v k) z) ≤ ENNReal.ofReal Λ * volume (ball y τ) := by
      refine homogeneous_form_eval_diophantine_approximation_main_2.mono fun k hk τ hτ => ?_
      have hsub : ball y τ ⊆ ball y₀ (4 * r / 5) :=
        ball_subset_ball' (by linarith [hτ.2, hyr.le])
      rw [← setLIntegral_congr_fun measurableSet_ball
        (fun z hz => indicator_of_mem (hsub hz) (fun z => ENNReal.ofReal (directional_second_deriv_sum (v k) z)))]
      by_contra hlt
      replace hlt := not_le.1 hlt
      exact hk ⟨hy, τ, hτ, hlt⟩
    constructor
    · have hlim : Tendsto (fun k => mollified_function_value ρ s (v k) y - v k y) atTop
          (𝓝 (mollified_function_value ρ s w y - w y)) := by
        have h1 : (fun k => mollified_function_value ρ s (v k) y) = fun k => mollified_function_value ρ (ε k) (mollified_function_value ρ s w) y :=
          funext fun k => convolution_semigroup_property hρ isOpen_ball hw.1.1 hb hs0 (h_eps_pos k)
            (hcb y _ _ hyr (by linarith [h_epsilon_bound_4 k]))
        have h2 : Tendsto (fun k => mollified_function_value ρ s (v k) y) atTop (𝓝 (mollified_function_value ρ s w y)) := by
          rw [h1]
          refine (convolution_converges_to_function hρ (δ := r / 10) (by positivity) ?_).comp epsilon_tendsto_zero
          intro x hx
          have hx' : dist x y₀ < 6 * r / 10 := by linarith [dist_triangle x y y₀, mem_ball.1 hx]
          exact (aeval_homogeneous_scaling_span_integrality_transcendence s hs0 x (hcb x _ _ hx' (by linarith))).1.continuousAt.continuousWithinAt
        exact h2.sub ((hconv y (ball_subset_ball (by linarith) hy)).comp epsilon_tendsto_zero)
      have hle := limit_of_frequently_bounded hlim (delta_neighborhood.mono fun k hk => nd_coeff_result (v k) y s Λ hs0 h_lambda_pos.le
        (fun z hz => contdiff_at (h_val_lt_one_3 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).1)
        (fun z hz => (h_val_lt_one_3 k z (by linarith [dist_triangle z y y₀, mem_ball.1 hz])).2.2)
        (fun τ hτ => hk τ ⟨hτ.1, by linarith [hτ.2]⟩))
      have h2 : C₃ * s ^ 2 * Λ ≤ Λ' * s ^ 2 := by
        have := le_max_left (C₃ * Λ) Λ₂
        nlinarith [sq_nonneg s]
      linarith
    · intro z hz
      have hzy : dist z y < 10 * s := hz
      have h_deriv_sum_eventually : ∃ᶠ k in atTop, directional_second_deriv_sum (mollified_function_value ρ s (v k)) z ≤ Λ₂ := by
        refine delta_neighborhood.mono fun k hk => ?_
        have hV0 : volume (ball z s) ≠ 0 := (isOpen_ball.measure_pos _ (nonempty_ball.2 hs0)).ne'
        have h_le_top : volume (ball z s) ≠ ⊤ := measure_ball_lt_top.ne
        have h1 := h_transfer_bound (v k) z s hs0
          (fun x hx => contdiff_at (h_val_lt_one_3 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).1)
          (fun x hx => nonneg_of_all_nonneg (h_val_lt_one_3 k x (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])).2.2)
        have h2 : ∫⁻ x in ball z s, ENNReal.ofReal (directional_second_deriv_sum (v k) x) ≤
            ENNReal.ofReal Λ * volume (ball y (11 * s)) :=
          (lintegral_mono_set (ball_subset_ball' (by linarith))).trans
            (hk (11 * s) ⟨by positivity, by linarith⟩)
        have h3 : volume (ball y (11 * s)) = ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s) := by
          rw [volume_ball_scaling y (by norm_num) hs0, Measure.addHaar_ball_center volume y,
            Measure.addHaar_ball_center volume z]
        rw [h3] at h2
        have h4 : ENNReal.ofReal (directional_second_deriv_sum (mollified_function_value ρ s (v k)) z) * volume (ball z s) ≤
            (C₄ * ENNReal.ofReal (11 ^ (2 * n)) * ENNReal.ofReal Λ) * volume (ball z s) := by
          calc _ ≤ _ := h1
            _ ≤ C₄ * (ENNReal.ofReal Λ * (ENNReal.ofReal (11 ^ (2 * n)) * volume (ball z s))) :=
              ennreal_mul_le_of_le h2 _
            _ = _ := by ring
        exact (ENNReal.ofReal_le_iff_le_toReal h_finite).1 ((ENNReal.mul_le_mul_iff_left hV0 h_le_top).1 h4)
      have hlim : Tendsto (fun k => directional_second_deriv_sum (mollified_function_value ρ s (v k)) z) atTop
          (𝓝 (directional_second_deriv_sum (mollified_function_value ρ s w) z)) := by
        have heq : ∀ k, directional_second_deriv_sum (mollified_function_value ρ s (v k)) z =
            mollified_function_value ρ (ε k) (directional_second_deriv_sum (mollified_function_value ρ s w)) z := by
          intro k
          rw [locally_equal_functions_same_limit (g := mollified_function_value ρ (ε k) (mollified_function_value ρ s w)) ?_,
            mollification_commutes_with_second_derivative hρ (h_eps_pos k) (fun x hx => contdiff_at (aeval_homogeneous_scaling_span_integrality_transcendence s hs0 x
              (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx, h_epsilon_bound_4 k])
                (by linarith))).1)]
          filter_upwards [ball_mem_nhds z (show 0 < r / 100 by positivity)] with x hx
          exact convolution_semigroup_property hρ isOpen_ball hw.1.1 hb hs0 (h_eps_pos k)
            (hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx])
              (by linarith [h_epsilon_bound_4 k]))
        simp_rw [heq]
        refine (convolution_converges_to_function hρ (δ := r / 100) (by positivity)
          (continuous_on_second_derivative isOpen_ball fun x hx => contdiff_at (aeval_homogeneous_scaling_span_integrality_transcendence s hs0 x ?_).1)).comp epsilon_tendsto_zero
        exact hcb x (62 * r / 100) _ (by linarith [dist_triangle x z y₀, dist_triangle z y y₀, mem_ball.1 hx]) (by linarith)
      exact (limit_of_frequently_bounded hlim h_deriv_sum_eventually).trans (le_max_right _ _)
  set A : ℕ → Set (complex_vector_main_multivariable_approximation n) := fun N => ⋂ k, ⋂ (_ : N ≤ k), option_condition k with hA
  have w_monotone : Monotone A := by
    intro N M hNM y hy
    simp only [hA, mem_iInter] at hy ⊢
    exact fun k hk => hy k (hNM.trans hk)
  have hcover : B ⊆ G ∪ ⋃ N, A N := by
    intro y hy
    by_cases h_y_property : y ∈ G
    · exact Or.inl h_y_property
    right
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key y hy h_y_property)
    exact mem_iUnion.2 ⟨N, by simp only [hA, mem_iInter]; exact fun k hk => hN k hk⟩
  have hUnion : ENNReal.ofReal Λ * volume (⋃ N, A N) ≤ K := by
    rw [w_monotone.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun N => (ennreal_mul_le_of_le (measure_mono fun y hy => ?_) _).trans (ht_result N)
    simp only [hA, mem_iInter] at hy
    exact hy N le_rfl
  intro h_min_spec
  have b_le_g_sub_u : volume B ≤ volume (⋃ N, A N) :=
    calc volume B ≤ volume (G ∪ ⋃ N, A N) := measure_mono hcover
      _ ≤ volume G + volume (⋃ N, A N) := measure_union_le _ _
      _ = volume (⋃ N, A N) := by rw [h_min_spec, zero_add]
  exact lt_irrefl _ (h_k_lt_vol.trans_le ((ennreal_mul_le_of_le b_le_g_sub_u _).trans hUnion))


end bounded_height_framework.main_multivariable_approximation
