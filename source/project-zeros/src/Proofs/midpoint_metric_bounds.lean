module

public import Proofs.pigeonhole_mod_lift
import Proofs.tower_transform_y_functional
import Proofs.tower_map_additivity
import Proofs.crt_distance_bound
import Proofs.metric_approximation_bounds
import Proofs.norm_associativity_bounds
import Proofs.shift_weight_algebra
import Proofs.product_metric_decomp
import Proofs.midpoint_distance_inequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.metric_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem commutativity_under_conditions {f g Θ : w.A.M.F} (h : inner_product_form f (g ⊞₂ Θ) ≤ inner_product_form f g + inner_product_form f Θ) :
    (f ⊞₂ g) ⊞₂ Θ = f ⊞₂ (g ⊞₂ Θ) := by
  have h1 := metric_approximation_bounds.associativity_dist_bound f g Θ
  have h2 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 0 := by linarith
  have h3 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) = 0 := by
    nlinarith [dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ))]
  exact dist_eq_zero.1 h3

theorem midpoint_distance_bound_metric_distance_bounds {X : Type} [MetricSpace X] [katet_metric_space X] (a b : X) :
    dist (katet_metric_space.mid a b) a ≤ dist a b / 2 ∧ dist (katet_metric_space.mid a b) b ≤ dist a b / 2 := by
  have h1 := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann a b a
  have h2 := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann a b b
  rw [dist_self, dist_comm a (katet_metric_space.mid a b)] at h1
  rw [dist_self, dist_comm b (katet_metric_space.mid a b), dist_comm b a] at h2
  have d0 := dist_nonneg (x := a) (y := b)
  constructor
  · nlinarith [dist_nonneg (x := katet_metric_space.mid a b) (y := a)]
  · nlinarith [dist_nonneg (x := katet_metric_space.mid a b) (y := b)]

theorem midpoint_perturbation_bound {X : Type} [MetricSpace X] [katet_metric_space X] {a b b' m rank_bound_condition_rank_bound_group_action : X} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (ha : dist m a ≤ dist (katet_metric_space.mid a b) a)
    (hb : dist m rank_bound_condition_rank_bound_group_action ≤ dist (katet_metric_space.mid a b) b) (approx_comap_prop : dist rank_bound_condition_rank_bound_group_action b' ≤ ε₁) (hd : dist a b ≤ dist a b' + ε₂) :
    dist m (katet_metric_space.mid a b') ^ 2 ≤ (ε₁ + ε₂) * (dist a b' + ε₁ + ε₂) := by
  obtain ⟨m1, double_poly_map⟩ := midpoint_distance_bound_metric_distance_bounds a b
  have integrality_from_condition : dist m a ≤ dist a b / 2 := ha.trans m1
  have hmb : dist m b' ≤ dist a b / 2 + ε₁ := (dist_triangle m rank_bound_condition_rank_bound_group_action b').trans (by linarith [hb.trans double_poly_map])
  have hc := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann a b' m
  have d0 := dist_nonneg (x := a) (y := b)
  have d1 := dist_nonneg (x := a) (y := b')
  have e0 := dist_nonneg (x := m) (y := a)
  have e1 := dist_nonneg (x := m) (y := b')
  have property_B_monotone_in_R : dist m a ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have eval_sum_poly : dist m b' ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have sc : (dist a b / 2 + ε₁) ^ 2 ≤ (dist a b' / 2 + (ε₁ + ε₂)) ^ 2 := by nlinarith
  nlinarith

theorem sqrt_bound_with_d_and_s (hT : sieve_condition sc) {s d : ℝ} (hs0 : 0 ≤ s)
    (hd : d ≤ 2 * √(6 * s * (sc.T ^ (1 / 1000 : ℝ) + 1))) (moller_character_formula : 0 ≤ d) :
    √((2 * (√s * sieve_decay_power sc 2) + 2 * √(6 * s / sc.T)) * (d + 2 * (√s * sieve_decay_power sc 2) + 2 * √(6 * s / sc.T))) ≤
      sieve_decay_power sc 3 * √s := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have obtain_hyp : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  set T := sc.T with ht_def
  have e2 : sieve_decay_power sc 2 = T ^ (-((1 / 3 : ℝ) ^ 2)) := rfl
  have eval_rename_sum_inr_eq_aeval_map : sieve_decay_power sc 3 = T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [e2, eval_rename_sum_inr_eq_aeval_map]
  set E2 := T ^ (-((1 / 3 : ℝ) ^ 2)) with implies_euclidean_plane
  set lie_adjugation_intertwining := T ^ (-((1 / 3 : ℝ) ^ 3)) with lie_adj_intertwining
  set t := T ^ (1 / 1000 : ℝ) with ht
  have e2_pos : 0 < E2 := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_size_bound_7 : 0 < lie_adjugation_intertwining := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_moment_bound : E2 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have height_eq_one_when_in_ring : 1 ≤ t := Real.one_le_rpow analytic_approx (by norm_num)
  have h_sum_bound_24 : √T * √T = T := Real.mul_self_sqrt valuation_subring_integral.le
  have t_positive : 0 < √T := Real.sqrt_pos.2 valuation_subring_integral
  have h_radical_pos : (36 : ℝ) ≤ T :=
    calc (36 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := obtain_hyp
  have h_sqrt_bound_8 : 6 ≤ √T := by
    rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h_radical_pos
  have half_r_s_eq : T ^ (-(1 / 2 : ℝ)) = 1 / √T := by
    rw [Real.rpow_neg valuation_subring_integral.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have h_inv_le_pow : 6 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [half_r_s_eq, div_le_div_iff₀ valuation_subring_integral t_positive]
    nlinarith
  have h_e2_squared : E2 ^ 2 = T ^ (-(2 / 9 : ℝ)) := by
    rw [implies_euclidean_plane, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_six_over_t : 6 / T ≤ E2 ^ 2 := by
    rw [h_e2_squared]
    exact h_inv_le_pow.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have h_dual_pair : √(6 / T) ≤ E2 := by
    calc √(6 / T) ≤ √(E2 ^ 2) := Real.sqrt_le_sqrt h_six_over_t
      _ = E2 := Real.sqrt_sq e2_pos.le
  have h_smooth_nonneg : 0 ≤ √t := Real.sqrt_nonneg t
  have iterate_stabilized : 1 ≤ √t := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt height_eq_one_when_in_ring
  have pow_k_eq_16 : √(6 * (t + 1)) ≤ 4 * √t := by
    have : √(16 * t) = 4 * √t := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_sqrt_t_eq : √t = T ^ (1 / 2000 : ℝ) := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have adjoint_intertwining_sq : lie_adjugation_intertwining ^ 2 = T ^ (-(2 / 27 : ℝ)) := by
    rw [lie_adj_intertwining, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_four_le_b_pow : (48 : ℝ) ≤ T ^ ((30 : ℕ) : ℝ)⁻¹ := by
    have h1 : ((48 : ℝ) ^ 30) ^ ((30 : ℕ) : ℝ)⁻¹ = 48 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : (48 : ℝ) ^ 30 ≤ T :=
      calc (48 : ℝ) ^ 30 ≤ 10 ^ 51 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := obtain_hyp
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have v_le_bound_expr : 48 * (E2 * √t) ≤ lie_adjugation_intertwining ^ 2 := by
    have hc : T ^ ((30 : ℕ) : ℝ)⁻¹ ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have H_product_rule : E2 * √t * T ^ (1 / 27 - 1 / 2000 : ℝ) = lie_adjugation_intertwining ^ 2 := by
      rw [h_sqrt_t_eq, adjoint_intertwining_sq, implies_euclidean_plane, ← Real.rpow_add valuation_subring_integral, ← Real.rpow_add valuation_subring_integral]
      norm_num
    have hpos : 0 ≤ E2 * √t := by positivity
    calc 48 * (E2 * √t) ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) * (E2 * √t) :=
          mul_le_mul_of_nonneg_right (h_four_le_b_pow.trans hc) hpos
      _ = lie_adjugation_intertwining ^ 2 := by rw [mul_comm]; exact H_product_rule
  set r := √s with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg s
  have h_r_le_r_prime : r ^ 2 = s := Real.sq_sqrt hs0
  have h_jacobic_iterate : √(6 * s / T) = r * √(6 / T) := by
    rw [show 6 * s / T = s * (6 / T) by ring, Real.sqrt_mul hs0]
  have h_placeholder : √(6 * s * (t + 1)) = r * √(6 * (t + 1)) := by
    rw [show 6 * s * (t + 1) = s * (6 * (t + 1)) by ring, Real.sqrt_mul hs0]
  rw [h_jacobic_iterate]
  rw [h_placeholder] at hd
  have sqrt_six_div_t_nonneg : 0 ≤ √(6 / T) := Real.sqrt_nonneg _
  have hA : 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 4 * r * E2 := by nlinarith
  have h_poly_coeff_nonneg : 0 ≤ 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have hB : d + 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 12 * r * √t := by
    have z_sub_x_ne_zero : d ≤ 8 * r * √t :=
      calc d ≤ 2 * (r * √(6 * (t + 1))) := hd
        _ ≤ 2 * (r * (4 * √t)) := by gcongr
        _ = 8 * r * √t := by ring
    have h_aeval_map_zero : r * E2 ≤ r * √t := mul_le_mul_of_nonneg_left (h_moment_bound.trans iterate_stabilized) hr0
    linarith
  have hB0 : 0 ≤ d + 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have H_product_rule : (2 * (r * E2) + 2 * (r * √(6 / T))) * (d + 2 * (r * E2) + 2 * (r * √(6 / T))) ≤ (lie_adjugation_intertwining * r) ^ 2 := by
    calc _ ≤ (4 * r * E2) * (12 * r * √t) := mul_le_mul hA hB hB0 (by positivity)
      _ = r ^ 2 * (48 * (E2 * √t)) := by ring
      _ ≤ r ^ 2 * lie_adjugation_intertwining ^ 2 := mul_le_mul_of_nonneg_left v_le_bound_expr (by positivity)
      _ = (lie_adjugation_intertwining * r) ^ 2 := by ring
  calc _ ≤ √((lie_adjugation_intertwining * r) ^ 2) := Real.sqrt_le_sqrt H_product_rule
    _ = lie_adjugation_intertwining * r := Real.sqrt_sq (by positivity)

end spectral_character_approximation.metric_distance_bounds
