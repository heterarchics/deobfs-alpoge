module

public import Proofs.lattice_error_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve.slice_function_measurable_bounds

open spectral_character_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

private theorem eval_measurable (P : grid_function_type) (h η : ℝ) (j : ℕ) : Measurable (grid_function_type.iterative_join P h η j) := by
  unfold grid_function_type.iterative_join
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem single_function_weight_bound (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ ≤ 1 := by
  unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
  split_ifs <;> simp

private theorem dominated_integrability {φ : ℝ → ℝ≥0} (hφ : Measurable φ) {C : ℝ≥0} (hC : ∀ μ, φ μ ≤ C)
    (a b : ℝ) : MeasureTheory.IntegrableOn (fun μ => (φ μ : ℝ)) (Set.Ioc a b) := by
  refine MeasureTheory.Integrable.mono' (g := fun _ => (C : ℝ))
    (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (measurable_coe_nnreal_real.comp hφ).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun μ => ?_)
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC μ

private theorem measurable_slice_composition {D : ℕ} {Θ : ℝ} {a : ℕ → ℝ → ℝ≥0} {j : ℕ} (ha : Measurable (a j)) (α : ℕ) :
    Measurable (slice D Θ a α j) := by
  show Measurable fun μ => min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))
  exact measurable_const.min
    (((measurable_const.mul (measurable_coe_nnreal_real.comp ha)).div_const Θ).sub_const _).real_toNNReal

private theorem slice_le_one {D : ℕ} {Θ : ℝ} (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : slice D Θ a α j μ ≤ 1 :=
  min_le_left _ _

private theorem slice_decomposition_slice_function_measurable_bounds {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    combined_weight_element_with_hbar (n := n) f 1 η r 1 β i j μ = (∑ k' : Fin n, weight_function_for_triple f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * cone_evaluation_bounds.density_x r i).toNNReal * weight_function_for_triple f 1 η β j μ := by
  simp only [combined_weight_element_with_hbar, weight_function_adjusted, weight_function_sum_over_finite, weight_function_for_triple, Finset.sum_apply]

private theorem slice_measurable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) : Measurable (combined_weight_element_with_hbar (n := n) f 1 η r 1 β i j) := by
  rw [show combined_weight_element_with_hbar (n := n) f 1 η r 1 β i j = fun μ => (∑ k' : Fin n, weight_function_for_triple f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * cone_evaluation_bounds.density_x r i).toNNReal * weight_function_for_triple f 1 η β j μ from
    funext (slice_decomposition_slice_function_measurable_bounds f η r β i j)]
  refine (Finset.measurable_sum _ fun k' _ => eval_measurable _ _ _ _).add
    (Measurable.mul ?_ (eval_measurable _ _ _ _))
  exact (measurable_const.add ((measurable_const.sub ((measurable_id.const_mul 2).div_const _)).mul_const
    _)).real_toNNReal

private theorem exp_beta_le_three_half {β₀ : ℝ} (h_weakly_holomorphic : β₀ ≤ 1 / 100) : Real.exp β₀ ≤ 3 / 2 := by
  have h1 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this ⊢
    linarith
  calc Real.exp β₀ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = 3 / 2 := Real.exp_log (by norm_num)

private theorem slice_nonzero_mu_bounds {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t))
    (hη : 0 < η) (β : Fin N × Fin n × Fin M) (j : ℕ) (μ : ℝ) (h0 : weight_function_for_triple f 1 η β j μ ≠ 0) :
    0 < μ ∧ Real.log μ ≤ β₀ := by
  unfold weight_function_for_triple grid_function_type.iterative_join at h0
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at h0
    refine ⟨hμ, ?_⟩
    unfold grid_function_type.exists_J_prime_halved at h0
    by_cases hj : j < f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) - β.2.1
    · have kernel_nonzero_2 : f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) ≠ 0 := by omega
      have h2 := ((h_ball_bound_2 β.1).2 _ kernel_nonzero_2).2
      have h3 : Real.log (μ / 1) / η ≤ ⌈Real.log (μ / 1) / η⌉ :=   Int.le_ceil _
      rw [div_one] at h2 h3
      rw [div_le_iff₀ hη] at h3
      push_cast at h2
      linarith
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  · rw [if_neg hμ] at h0
    exact absurd rfl h0

private theorem slice_upper_bound_51n {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (β : Fin N × Fin n × Fin M)
    (i : Fin (eval_S n + 1)) (j : ℕ) {μ : ℝ} (hμ1 : 1 < μ) (d_pow_ineq : μ ≤ 3 / 2) :
    (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i j μ : ℝ) ≤ 51 * n := by
  rw [slice_decomposition_slice_function_measurable_bounds, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal']
  have h1 : ∑ k' : Fin n, (weight_function_for_triple f 1 η (β.1, k', β.2.2) j μ : ℝ) ≤ n := by
    calc _ ≤ ∑ card_sum_eq : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k' _ => by exact_mod_cast single_function_weight_bound _ _ _ _ _
      _ = n := by simp
  have h2 : (weight_function_for_triple f 1 η β j μ : ℝ) ≤ 1 := by exact_mod_cast single_function_weight_bound _ _ _ _ _
  have h3 : 0 ≤ (weight_function_for_triple f 1 η β j μ : ℝ) := NNReal.coe_nonneg _
  have hρ : cone_evaluation_bounds.density_x (eval_S n) i ≤ (eval_S n : ℝ) / 2 := by
    unfold cone_evaluation_bounds.density_x
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have e : 2 * μ / (3 * 1) = 2 / 3 * μ := by ring
  rw [e]
  have height_of_finite_family_nonneg : 0 ≤ 1 - 2 / 3 * μ := by linarith
  have height_eq_one_when_in_ring : 1 - 2 / 3 * μ ≤ 1 := by linarith
  have hr0 : (0 : ℝ) ≤ (eval_S n : ℝ) / 2 := by positivity
  have hc : max ((eval_S n : ℝ) / 2 + (1 - 2 / 3 * μ) * cone_evaluation_bounds.density_x (eval_S n) i) 0 ≤ eval_S n := by
    refine max_le ?_ (Nat.cast_nonneg _)
    have h4 : (1 - 2 / 3 * μ) * cone_evaluation_bounds.density_x (eval_S n) i ≤ (1 - 2 / 3 * μ) * ((eval_S n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hρ height_of_finite_family_nonneg
    nlinarith
  have h_r_le_r_prime : (eval_S n : ℝ) = 50 * n := by unfold eval_S; push_cast; ring
  have h5 := mul_le_mul hc h2 h3 (Nat.cast_nonneg _)
  linarith

theorem slice_integral_identity {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t))
    (hn : 1 ≤ n) (h_weakly_holomorphic : β₀ ≤ 1 / 100) (hη : 0 < η) (D : ℕ) (β : Fin N × Fin n × Fin M) (j : ℕ) :
    ∑ i : Fin (eval_S n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α j μ : ℝ) / 1 =
      D / (64 * n) * ((∑ i : Fin (eval_S n + 1), ((eval_S n - i : ℕ) : ℝ)) *
          (∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (weight_function_for_triple f 1 η β j μ : ℝ) / 1) +
        (eval_S n + 1) * ∑ k' : Fin n, ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (weight_function_for_triple f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < 64 * n := by linarith
  have hint : ∀ a : ℕ → ℝ → ℝ≥0, Measurable (a j) → (∀ μ, a j μ ≤ 1) →
      MeasureTheory.IntegrableOn (fun μ => (a j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro a ha hb
    simp only [div_one]
    exact dominated_integrability ha hb _ _
  have h_b_in_ideal : ∀ β' : Fin N × Fin n × Fin M,
      MeasureTheory.IntegrableOn (fun μ => (weight_function_for_triple f 1 η β' j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun β' => hint _ (eval_measurable _ _ _ _) fun μ => single_function_weight_bound _ _ _ _ _
  have h_sym_in_implies : ∀ (i : Fin (eval_S n + 1)) (α : ℕ), MeasureTheory.IntegrableOn
      (fun μ => (slice D (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α j μ : ℝ) / 1)
      (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun i α => hint _ (measurable_slice_composition (slice_measurable f η _ β i j) α) fun μ => slice_le_one _ _ _ _
  have hsupp : ∀ j' μ, weight_function_for_triple f 1 η β j' μ ≠ 0 → μ ≤ 3 * 1 := by
    intro j' μ h0
    obtain ⟨-, h1⟩ := slice_nonzero_mu_bounds f h_ball_bound_2 hη β j' μ h0
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (slice_nonzero_mu_bounds f h_ball_bound_2 hη β j' μ h0).1] at this
    linarith [exp_beta_le_three_half h_weakly_holomorphic]
  have existence_special_eigenvector : Set.EqOn
      (fun μ => ∑ i : Fin (eval_S n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α j μ : ℝ) / 1)
      (fun μ => D / (64 * n) * ((∑ i : Fin (eval_S n + 1), ((eval_S n - i : ℕ) : ℝ)) * ((weight_function_for_triple f 1 η β j μ : ℝ) / 1) +
        (eval_S n + 1) * ∑ k' : Fin n, (weight_function_for_triple f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1)) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro μ hμ
    have hμ1 : 1 < μ := hμ.1
    have d_pow_ineq : μ ≤ 3 / 2 := hμ.2.trans (by rw [one_mul]; exact exp_beta_le_three_half h_weakly_holomorphic)
    simp only [div_one]
    have hK : ∀ i : Fin (eval_S n + 1), (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i j μ : ℝ) ≤ 64 * n := fun i =>
      (slice_upper_bound_51n f η β i j hμ1 d_pow_ineq).trans (by linarith)
    rw [Finset.sum_congr rfl fun i _ => slice_sum_identity quadratic_form_real_part_nonnegativity _ j μ (hK i), ← Finset.sum_div,
      ← Finset.mul_sum]
    have hsum : (∑ i : Fin (eval_S n + 1), (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i j μ : ℝ)) =
        (∑ i : Fin (eval_S n + 1), ((eval_S n - i : ℕ) : ℝ)) * (weight_function_for_triple f 1 η β j μ : ℝ) +
          (eval_S n + 1) * ∑ k' : Fin n, (weight_function_for_triple f 1 η (β.1, k', β.2.2) j μ : ℝ) := by
      rw [← NNReal.coe_sum, sum_equality_under_support_bound f (eval_S n) one_pos β hsupp j μ, NNReal.coe_sum]
      simp only [quaternion_lie_algebra_lift, weight_function_linear, weight_function_sum_over_finite, Finset.sum_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_sum]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [weight_function_for_triple]
      push_cast
      ring
    rw [hsum]
    ring
  have e1 : ∑ i : Fin (eval_S n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α j μ : ℝ) / 1 =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), ∑ i : Fin (eval_S n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α j μ : ℝ) / 1 := by
    rw [MeasureTheory.integral_finset_sum _ fun i _ =>
      MeasureTheory.integrable_finset_sum _ fun α _ => h_sym_in_implies i α]
    exact Finset.sum_congr rfl fun i _ => (MeasureTheory.integral_finset_sum _ fun α _ => h_sym_in_implies i α).symm
  rw [e1, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc existence_special_eigenvector]
  clear e1 existence_special_eigenvector h_sym_in_implies hint hsupp
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add ((h_b_in_ideal β).const_mul _)
      ((MeasureTheory.integrable_finset_sum _ fun k' _ => h_b_in_ideal _).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finset_sum _ fun k' _ => h_b_in_ideal _]

theorem finset_triple_sum_exchange {ι : Type} (s : Finset ι) (t u : Finset ℕ) (F : ι → ℕ → ℕ → ℝ) :
    ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j :=
  calc ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ i ∈ s, ∑ j ∈ u, ∑ α ∈ t, F i α j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j := Finset.sum_comm

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve.slice_function_measurable_bounds
