module
public import Proofs.field_structure_module_gen
public import Proofs.cardinality_log_bound_2
public import Proofs.log_cardinality_bound
public import Proofs.cone_integral_sieve_approx
public import Proofs.zmod_lift_independence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_automorphism_bound :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation)
      (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → product_finite_type → vec_mod_q w.D ω),
      field_structure_predicates K reindexed_Q a Λ X pos ω W →
    ∀ (global_growth_estimate : partition_block), global_growth_estimate.Is (fun o α => W α o) → ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      norm_from_origin (global_growth_estimate.top (w.A.res p.1.P)) ≤ r_val ^ 2 ∧ norm_from_origin (res_weighted_sum w p X pos t) ≤ r_val ∧
        100 * sc.e * (3 * r_val ^ 3 + r_val ^ 2) ≤ sc.T ^ (-10 : ℤ) ∧
        Fintype.card κ * (2 * entropy_growth_bound (sc.τ / 4) sc.T) * (2 * r_val ^ 3 + r_val ^ 2) ≤ sc.T ^ (-10 : ℤ) := by
  refine ⟨1000, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ reindexed_Q _ a delta_mul_preserves_relation Λ X pos ω _ W hG global_growth_estimate h_wronskian_vanish t ht
  have h_hundred_le_2 : (100 : ℝ) ≤ r_val := K.h_lower_bound_25
  have valuation_subring_integral : (0 : ℝ) < r_val := by linarith
  have h_one_le_8 : (1 : ℝ) ≤ r_val := by linarith
  have h_t_filter_eq : sc.T = r_val ^ 30 := K.T_eq
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hκ : (Fintype.card κ : ℝ) ≤ r_val := K.card
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have he : sc.e ≤ (sc.T ^ 1000)⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := K.beta_T_bounds.1.1.1
    have h2 : sc.T ^ 1000 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have h_exp_lower_bound_2 : (100 : ℝ) ^ 26 ≤ r_val ^ 26 := pow_le_pow_left₀ (by norm_num) h_hundred_le_2 26
  have hx : 400 * r_val ^ 4 ≤ sc.T := by
    rw [h_t_filter_eq]
    have h4 : 0 ≤ r_val ^ 4 := by positivity
    have h_deep_component : (400 : ℝ) ≤ r_val ^ 26 := le_trans (by norm_num) h_exp_lower_bound_2
    calc 400 * r_val ^ 4 ≤ r_val ^ 26 * r_val ^ 4 := mul_le_mul_of_nonneg_right h_deep_component h4
      _ = r_val ^ 30 := by ring
  have h23 : r_val ^ 2 ≤ r_val ^ 3 := pow_le_pow_right₀ h_one_le_8 (by norm_num)
  have im_lower_bound_relaxation : r_val ^ 3 ≤ r_val ^ 4 := pow_le_pow_right₀ h_one_le_8 (by norm_num)
  have inv_pow_le_inv : sc.T ^ (-10 : ℤ) = (sc.T ^ 10)⁻¹ := by
    rw [zpow_neg]; norm_cast
  have t_inv_span_singleton : (sc.T ^ 1000)⁻¹ * sc.T ≤ (sc.T ^ 10)⁻¹ := by
    have h_pow_inv_mul : (sc.T ^ 1000)⁻¹ * sc.T = (sc.T ^ 999)⁻¹ := by
      rw [show sc.T ^ 1000 = sc.T ^ 999 * sc.T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ h_t_pos_2.ne',
        mul_one]
    rw [h_pow_inv_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
  have hk : Setoid.ker (fun o α => W α o) = global_growth_estimate.block_to_move := h_wronskian_vanish
  have htop : global_growth_estimate.top (w.A.res p.1.P) = kernel_quotient_path_construction (w.A.res p.1.P) (fun o α => W α o) := by
    rw [partition_block.top, kernel_quotient_path_construction, hk]
  have hH : norm_from_origin (kernel_quotient_path_construction (w.A.res p.1.P) (fun o α => W α o)) ^ 2 = H (fun o α => W α o) := norm_sq_W_eq_H h_wronskian_vanish.depends_on
  have hcard : Real.log (Fintype.card (κ → vec_mod_q w.D ω)) =
      Fintype.card κ * (Fintype.card w.D * Real.log ω) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
      Real.log_pow]
  have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one h_t_pos_2]; exact analytic_approx)
  have hτ1 : sc.τ ≤ 1 := by
    have hq : sc.e / sc.T ≤ 1 := by rw [div_le_one h_t_pos_2]; linarith
    exact sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg he0.le h_t_pos_2.le) hq)
  have h_d_bound_2 : (Fintype.card w.D : ℝ) * Real.log ω ≤ r_val ∨ Fintype.card κ = 0 := by
    rcases isEmpty_or_nonempty κ with h_kappa_2 | ⟨⟨α⟩⟩
    · exact Or.inr Fintype.card_eq_zero
    · left
      have hs := hG.side α
      have hQ := (hG.bounded_family_cond.2 (pos α)).2.2
      have omega_bound_6 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
      · rw [hd]; simp only [Nat.cast_zero, zero_mul]; exact valuation_subring_integral.le
      · have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
        have h_log_height_nonneg_2 : (0 : ℝ) ≤ reindexed_Q (pos α) := Nat.cast_nonneg _
        have h_omega_le_stabilizer : (ω : ℝ) ≤ reindexed_Q (pos α) := by
          have i_two_ge_one := mul_le_mul_of_nonneg_right moller_column_decomposition (show (0 : ℝ) ≤ ω by linarith)
          have alpha_plus_three_le_two_pow_i_two := mul_le_mul_of_nonneg_right hτ1 h_log_height_nonneg_2
          linarith
        calc (Fintype.card w.D : ℝ) * Real.log ω ≤ Fintype.card w.D * Real.log (reindexed_Q (pos α)) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_omega_le_stabilizer) (Nat.cast_nonneg _)
          _ ≤ r_val := hQ
  have h_norm_bound_44 : norm_from_origin (global_growth_estimate.top (w.A.res p.1.P)) ^ 2 ≤ r_val ^ 2 := by
    rw [htop, hH]
    refine (additive_combinatorics_sieve.entropy_upper_bound_log_card h_wronskian_vanish.depends_on).trans ?_
    rw [hcard]
    rcases h_d_bound_2 with h | h
    · calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log ω) ≤ r_val * r_val :=
            mul_le_mul hκ h (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) valuation_subring_integral.le
        _ = r_val ^ 2 := by ring
    · rw [h, Nat.cast_zero, zero_mul]; positivity
  have quadratic_form_real_part_nonnegativity := norm_nonneg_normed_cone_structure_3 (global_growth_estimate.top (w.A.res p.1.P))
  have hTop : norm_from_origin (global_growth_estimate.top (w.A.res p.1.P)) ≤ r_val := by nlinarith
  have hA2 := cardinality_log_quotient_bounds.cardinality_bound_via_log w p X hG.h_proper_analytic_15 pos hG.inj t ht
  have hR := cardinality_log_quotient_bounds.log_card_quotient_bound K
  have h_sheaf_agree : norm_from_origin (res_weighted_sum w p X pos t) ^ 2 ≤ r_val ^ 2 := by
    refine hA2.trans ?_
    calc (Fintype.card κ : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ r_val * r_val :=
          mul_le_mul hκ hR (Real.log_natCast_nonneg _) valuation_subring_integral.le
      _ = r_val ^ 2 := by ring
  have hm0 := norm_nonneg_normed_cone_structure_3 (res_weighted_sum w p X pos t)
  have hA : norm_from_origin (res_weighted_sum w p X pos t) ≤ r_val := by nlinarith
  have hf : entropy_growth_bound (sc.τ / 4) sc.T ≤ 2 * sc.e / sc.T :=
    small_parameter_bound h_sc_lower_bound he0 sc.linear_log_cubic_bound (by linarith [sc.tau_positive_2]) (by linarith [sc.tau_le_bound_2, sc.tau_positive_2])
  have hf' : entropy_growth_bound (sc.τ / 4) sc.T ≤ 2 * sc.e := hf.trans (div_le_self (by linarith) analytic_approx)
  have rational_in_zmultiples_implies_zero : 0 ≤ entropy_growth_bound (sc.τ / 4) sc.T := Real.sqrt_nonneg _
  refine ⟨hTop.trans (by nlinarith), hA, ?_, ?_⟩
  · rw [inv_pow_le_inv]
    calc 100 * sc.e * (3 * r_val ^ 3 + r_val ^ 2) ≤ sc.e * (400 * r_val ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := t_inv_span_singleton
  · rw [inv_pow_le_inv]
    have a1 : (Fintype.card κ : ℝ) * (2 * entropy_growth_bound (sc.τ / 4) sc.T) ≤ r_val * (4 * sc.e) :=
      mul_le_mul hκ (by linarith) (by linarith) valuation_subring_integral.le
    calc (Fintype.card κ : ℝ) * (2 * entropy_growth_bound (sc.τ / 4) sc.T) * (2 * r_val ^ 3 + r_val ^ 2)
        ≤ r_val * (4 * sc.e) * (3 * r_val ^ 3) :=
          mul_le_mul a1 (by linarith) (by positivity) (mul_nonneg valuation_subring_integral.le (by linarith))
      _ ≤ sc.e * (400 * r_val ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := t_inv_span_singleton

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
