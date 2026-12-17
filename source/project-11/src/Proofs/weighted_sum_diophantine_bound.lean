import Proofs.real_power_inequalities
import Proofs.lattice_approximation_conjunction

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem partial_sum_nonneg_truncated_pattern_sum_bounds_2 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    0 ≤ measure_minkowski_constructions.top_val n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) hκ

private theorem weighted_sum_upper_bound_diophantine_approximation_construction {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    measure_minkowski_constructions.top_val n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  rw [measure_minkowski_constructions.top_val, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

namespace parameter_data_structure
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : parameter_data_structure d n)

private theorem kernel_bounded_by_B {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0)
    {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.weighted_sum_decaying_lambda_parameters z a ∧ K.weighted_sum_decaying_lambda_parameters z a ≤ B * (n * K.level.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.level.kappa_nonneg
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (partial_sum_nonneg_truncated_pattern_sum_bounds_2 hκ _) (hz α).1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hs : 0 ≤ ∑ j, (a (α, j) : ℝ) := Finset.sum_nonneg fun j _ => (a (α, j)).2
  calc measure_minkowski_constructions.top_val n K.level.κ (fun j => a (α, j)) * z α
      ≤ (n * K.level.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        mul_le_mul (weighted_sum_upper_bound_diophantine_approximation_construction hκ _) (hz α).2 (hz α).1 (by positivity)
    _ = B * (n * K.level.κ) * ∑ j, (a (α, j) : ℝ) := by ring

end parameter_data_structure

namespace construction_hypothesis
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {S : siegel_lemma_data_multivariate_polynomial_homogeneous d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem predicate_implies_property (h : construction_hypothesis S b C J t Q) :
    (default_construction S b J t Q).existence_of_good_representative := by
  intro σ _ _ Z z a hz hcard hsum
  have hU := h.from_parameter_inequality_bounds_2
  obtain ⟨term_udqapp, -, hlt, product_valuation_bound_relation_valuation_construction, -⟩ := h.liouville_type_bound
  obtain ⟨-, h_prop_chain⟩ := lattice_approximation.secondary_conjunction_holds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_approx_monotone, _⟩ := lattice_approximation.main_conjunction_holds_lattice_approximation
  have q_rpow_pos : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hU.Q_pow_positive
  have q_pow_ge_one : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hU.Q_pow_ge_one
  have h_q_ge_100 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hU.Q_pow_gap_exceeds_100
  have h_power_decay : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hU.div_Q_pow_anti_le hx hij
  have h_index_shift : ∀ (x : ℝ) {a i j : ℕ}, j = i + a →
      (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hU.Q_pow_mul_div_cancel x e
  have h_matrix_eq_3 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hU.Q_pow_monotone hi).trans h.t_lower_bound
  have height_eq_one_when_in_ring : 1 ≤ t := (q_pow_ge_one 0).trans (h_matrix_eq_3 0 (by norm_num))
  have h_t_pos : 0 < t := by linarith
  have hJ1 : 1 ≤ J := hU.J_ge_one
  have h_pos_2 : 0 < J := by linarith
  set L : ℝ := (S.lam : ℝ)
  have l_pos : 0 ≤ L := S.lam.2
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have h_s_q_le_eta : s ≤ (Q : ℝ) ^ 28 := hsum
  have derivation_valuation_transfer_from_hypotheses : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := calc
    (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
        mul_le_mul (by exact_mod_cast hcard) hU.Q_geq_n (Nat.cast_nonneg n) (q_rpow_pos 15).le
    _ = (Q : ℝ) ^ 16 := by ring
    _ ≤ t ^ 7 := (h_matrix_eq_3 16 (by norm_num)).trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
  have hst : s ≤ t ^ 3 :=
    h_s_q_le_eta.trans ((h_matrix_eq_3 28 (by norm_num)).trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num)))
  obtain ⟨y, evaluate_at_onepoint, h_mem_filter_3, -, hD, h_mem_3⟩ :=
    h_prop_chain S b C J t Z z 0 a h.num h.lam_ge_100 hz (Real.rpow_nonneg h_pos_2.le _) derivation_valuation_transfer_from_hypotheses hst
  have h_sum_bound_2 : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * s / t :=
      div_le_div_of_nonneg_left (by positivity) h_t_pos (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ (1 + s) / t :=
      div_le_div_of_nonneg_left (by positivity) h_t_pos (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
    have h3 : (4 * s + (1 + s)) / t ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ h_t_pos (q_rpow_pos 60)]
      calc (4 * s + (1 + s)) * (Q : ℝ) ^ 60 ≤ 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 := by
            gcongr; linarith [q_pow_ge_one 28]
        _ = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ (Q : ℝ) ^ 89 := by linarith [h_q_ge_100 (by norm_num : 88 < 89), q_rpow_pos 88]
        _ ≤ 1 * t := by rw [one_mul]; exact h_matrix_eq_3 89 (by norm_num)
    rw [add_div] at h3
    linarith
  have h_pow_bound_5 : 100 * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : 100 ≤ J ^ (1 / 6 : ℝ) := calc
      (100 : ℝ) ≤ t := by linarith
      _ ≤ t ^ (b + 30) := le_self_pow₀ height_eq_one_when_in_ring (by omega)
      _ ≤ J ^ (1 / 10 : ℝ) := product_valuation_bound_relation_valuation_construction
      _ ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add h_pos_2]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h_pos_2.le _)
  set K := default_construction S b J t Q
  have h_indexed_eq : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.sizes_nonneg _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := K.kernel_bounded_by_B z a h_indexed_eq
  set X : ℝ := L ^ 2 * J with hX
  have h_log_height_nonneg_3 : 0 ≤ X := by positivity
  have h_g_le_x : K.weighted_sum_decaying_lambda_parameters z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hU.n_kappa_le_bound
    calc K.weighted_sum_decaying_lambda_parameters z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) h_s_q_le_eta hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by ring
      _ ≤ (Q : ℝ) ^ 29 * X := by nlinarith [q_rpow_pos 29]
  have h_weighted_bound : d.D y ≤ K.weighted_sum_decaying_lambda_parameters z a + X / (Q : ℝ) ^ 60 := by
    have half_pow_sq : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.t_lower_bound)
    have e1 : 3 / √t * K.weighted_sum_decaying_lambda_parameters z a ≤ 3 * (X / (Q : ℝ) ^ 71) := calc
      3 / √t * K.weighted_sum_decaying_lambda_parameters z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (q_rpow_pos 100) half_pow_sq) h_g_le_x hg0
            (by positivity)
      _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
      _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [h_index_shift X (by norm_num : 100 = 71 + 29)]
    have e2 : X / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left h_log_height_nonneg_3 (q_rpow_pos 71)
        ((h_matrix_eq_3 71 (by norm_num)).trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num)))
    have eval_rename_sum_inr_eq_aeval_map : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 :=
      h_power_decay h_log_height_nonneg_3 (by norm_num)
    have bounded_rational_projection_from_linear_map : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg h_log_height_nonneg_3 (q_rpow_pos 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * K.weighted_sum_decaying_lambda_parameters z a + X / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have length_le_diam : L ≤ J ^ (1 / 10 : ℝ) :=
      (le_mul_of_one_le_right l_pos (one_le_pow₀ height_eq_one_when_in_ring)).trans hlt
    have q_pow_ten_ge_two : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := calc
      2 * (Q : ℝ) ^ 29 ≤ (Q : ℝ) ^ 30 := by
          linarith [h_q_ge_100 (by norm_num : 29 < 30), q_rpow_pos 29]
      _ ≤ t ^ 29 := (h_matrix_eq_3 30 (by norm_num)).trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num))
    have h_j_bound_2 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X :=
      (div_le_self h_log_height_nonneg_3 (q_pow_ge_one 60)).trans (le_mul_of_one_le_left h_log_height_nonneg_3 (q_pow_ge_one 29))
    calc d.D y ≤ 2 * (Q : ℝ) ^ 29 * L * L * J := by rw [hX] at h_g_le_x h_j_bound_2 h_weighted_bound; nlinarith
      _ ≤ t ^ 29 * L * L * J := by gcongr
      _ = (L * t ^ 29) * L * J := by ring
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J := by gcongr
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add h_pos_2, ← Real.rpow_add_one h_pos_2.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  refine ⟨y, ⟨h_mem_filter_3, hD1⟩, ⟨⟨evaluate_at_onepoint, h_mem_filter_3.mono ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)).trans product_valuation_bound_relation_valuation_construction)
  · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul, ← Real.rpow_two]
    exact hD1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  · refine h_approx_monotone S Z _ y _ _ _ _ _ _ h_mem_3 ?_ ?_ ?_
    · rw [← Finset.sum_div, ← mul_div_assoc]
      calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) :=
            mul_le_mul_of_nonneg_left h_sum_bound_2 l_pos
        _ = L / (Q : ℝ) ^ 60 := mul_one_div L _
    · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast h_pow_bound_5
    · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · change d.D y ≤ K.weighted_sum_decaying_lambda_parameters z a + L / (Q : ℝ) ^ 60 * L * J
    calc d.D y ≤ K.weighted_sum_decaying_lambda_parameters z a + X / (Q : ℝ) ^ 60 := h_weighted_bound
      _ = K.weighted_sum_decaying_lambda_parameters z a + L / (Q : ℝ) ^ 60 * L * J := by rw [hX]; ring

end construction_hypothesis

end multivariate_polynomial_homogeneous.scale_params
