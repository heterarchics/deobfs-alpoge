module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.weighted_indicator_sieve
public import Proofs.scaling_parameter_bounds
public import Proofs.sieve_weight_properties
public import Proofs.independent_family_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem existence_of_separating_interval (sc : sieve_parameter_context) (g : Parameters) (hK : Real.exp (g.K * g.η) ≤ sc.T) (hn : (sc.n : ℝ) ≤ sc.T)
    (P : Nat.Primes) (S : CoefficientData g) (hi : ℝ) (hS : S.morphism_structure hi) (hf : ∀ i, S.f i ≤ sc.n) (s : ℝ)
    (hs : s = 0 ∨ g.β / sc.T ≤ s ∧ s ≤ g.β * sc.T) :
    ∃ lo hi' : ℝ, g.β ≤ lo ∧ lo ≤ hi' ∧ hi' ≤ g.β * sc.T ^ 2 ∧ hi' / lo ≤ P * (1 - 1 / sc.T) ∧
      ∀ m μ, ((weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
        (lo ≤ μ ∧ μ ≤ hi') ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
  have hβ := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_key_result_3 : 0 < g.β * sc.T := by positivity
  have hs0 : 0 ≤ s := by
    rcases hs with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have key : ∀ m μ, ((weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
      weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
      max g.β (3 * hi / (P : ℕ)) < μ ∧ μ ≤ min hi (g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          weighted_indicator_sum_additive_combinatorics_sieve g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.scaled_indicator i
    · obtain ⟨i, h_dim_extension, h_is_integral_9⟩ := hμ
      rw [sieve_weight_properties.weight_formula_in_interval g S hi s P _ 0 h_dim_extension h_is_integral_9, sieve_weight_properties.weight_formula_in_interval g S hi s P _ 1 h_dim_extension h_is_integral_9]
        at hd ⊢
      unfold coefficient_threshold_function at hd ⊢
      by_cases hc : S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / ((P : ℕ) : ℝ) ≤ g.β * Real.exp (i * g.η)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hd ⊢
        set st := min (g.β * Real.exp (i * g.η)) (s / S.f i) with hst
        have he : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_3.le))
        have h_smooth_nonneg : 0 ≤ st := le_min (by positivity) (div_nonneg hs0 (Nat.cast_nonneg _))
        have hmf : m < S.f i := by
          by_contra hm
          have h0 : S.f i - (m + 0) = 0 := by omega
          have h1 : S.f i - (m + 1) = 0 := by omega
          rw [h0, h1] at hd
          simp at hd
        have hcast : ((S.f i - (m + 0) : ℕ) : ℝ) = ((S.f i - (m + 1) : ℕ) : ℝ) + 1 := by
          have : S.f i - (m + 0) = S.f i - (m + 1) + 1 := by omega
          rw [this]; push_cast; ring
        have hd' : g.β * sc.T * (((((S.f i - (m + 0) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ) -
            ((((S.f i - (m + 1) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ)) = st := by
          rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), hcast]
          field_simp
          ring
        rw [hd']
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_is_integral_9.1
        have d_pow_ineq : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_is_integral_9.2
        have h_st_ne_zero : st ≠ 0 := by
          intro h0
          apply hd
          rcases mul_eq_zero.1 (hd'.trans h0) with h3 | h3
          · exact absurd h3 h_key_result_3.ne'
          · exact h3
        have bound_monotone_exponent : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T := by
          have e1 := sieve_weight_properties.exponential_monotone_in_index g (show i + 1 ≤ g.K by omega)
          rw [Nat.cast_succ] at e1
          have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
          linarith
        refine ⟨max_lt (by linarith) (by linarith [hc.2.2]), le_min (d_pow_ineq.trans (hS i h_dim_extension hc.1 hc.2.1))
          (d_pow_ineq.trans bound_monotone_exponent), ?_, (min_le_left _ _).trans hμ1.le⟩
        rcases hs with h | h
        · exfalso
          apply h_st_ne_zero
          rw [hst, h, zero_div]
          exact min_eq_right (by positivity)
        · have hf1 : (1 : ℝ) ≤ S.f i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc.2.1
          have h_exists_28 : (S.f i : ℝ) ≤ sc.T := (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n).trans hn
          refine le_min ?_ ?_
          · calc g.β / sc.T ^ 2 ≤ g.β := div_le_self hβ.le (by nlinarith)
              _ ≤ _ := he
          · calc g.β / sc.T ^ 2 = g.β / sc.T / sc.T := by ring
              _ ≤ s / sc.T := div_le_div_of_nonneg_right h.1 valuation_subring_integral.le
              _ ≤ s / S.f i := div_le_div_of_nonneg_left hs0 (by linarith) h_exists_28
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hd
        simp at hd
    · push Not at hμ
      simp [sieve_weight_properties.weight_vanishes_outside_intervals g S hi s P _ _ hμ] at hd
  by_cases hc : max g.β (3 * hi / (P : ℕ)) ≤ min hi (g.β * sc.T)
  · refine ⟨max g.β (3 * hi / (P : ℕ)), min hi (g.β * sc.T), le_max_left _ _, hc, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le)
    · have hhi : 0 < hi := by
        have := (le_max_left g.β (3 * hi / (P : ℕ))).trans (hc.trans (min_le_left _ _))
        linarith
      have h3 : 0 < 3 * hi / ((P : ℕ) : ℝ) := by positivity
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      calc min hi (g.β * sc.T) / max g.β (3 * hi / (P : ℕ)) ≤ hi / (3 * hi / (P : ℕ)) :=
            div_le_div₀ hhi.le (min_le_left _ _) h3 (le_max_right _ _)
        _ = ((P : ℕ) : ℝ) / 3 := by field_simp
        _ ≤ ((P : ℕ) : ℝ) * (1 - 1 / sc.T) := by nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, h3, h4⟩ := key m μ hd
      exact ⟨⟨h1.le, h2⟩, h3, h4⟩
  · refine ⟨g.β, g.β, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · exact le_mul_of_one_le_right hβ.le (by nlinarith)
    · rw [div_self hβ.ne']
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, -, -⟩ := key m μ hd
      exact absurd (h1.le.trans h2) hc

section

attribute [-instance] entropy_decomposition_determinant.measure_minkowski_constructions.instNeZeroNatHPowValPrime_proofs

theorem main_galois_module_estimate (hS : main_separation_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), parameter_constraints_main_result_estimates c sc g →
    ∀ (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (2 * Fintype.card σ + 1 : ℝ) ≤ sc.T →
    ∀ (S : σ → CoefficientData g) (hi : σ → ℝ), (∀ α, (S α).morphism_structure (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (exponent_bound dehydrate_polynomial : σ → ℕ) [∀ α, NeZero (exponent_bound α)] [∀ α, NeZero (dehydrate_polynomial α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ dehydrate_polynomial α) → (∀ α, (dehydrate_polynomial α : ℝ) * sc.T ^ c ≤ exponent_bound α) →
      (∀ α, 4 * (P : ℝ) * dehydrate_polynomial α ≤ sc.τ * exponent_bound α) → ∑ α, (Real.log (exponent_bound α) + Real.log (dehydrate_polynomial α)) ≤ sc.T →
    ∀ (U : ∀ α, saturation_set → ZMod (exponent_bound α)) (local_index_type : ∀ α, saturation_set → ZMod (dehydrate_polynomial α)), proper_analytic_action_data (fun ω α => (U α ω, local_index_type α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → saturation_set → ℤ),
      (∀ A α, V A (.inl α) = if α ∈ A then inv_apply_2 (fun ω => U α ω - ((P * (local_index_type α ω).val : ℕ) : ZMod (exponent_bound α)))
        else inv_apply_2 (U α)) → (∀ A α, V A (.inr α) = inv_apply_2 (local_index_type α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : σ ⊕ σ → saturation_set → ZMod ((P' : ℕ) ^ sc.n), proper_analytic_action_data (fun ω k => E k ω) ∧
        ∀ k, probability_x (fun ω => E k ω ≠ real_span_lie _ (V A k) ω) ≤ sc.τ / 4) →
    ∀ x : Finset σ → w.A.M.F,
      (∀ A, w.good_reduction_element sc (fun k : σ ⊕ σ => k.elim
        (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x ∅))
        ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR P hP σ _ _ hσ S hi h_exists_bound hf s hs exponent_bound dehydrate_polynomial _ _ h_root_exists tail_in_u h_eq_num nonvanishing_log_representation U local_index_type hUY V hVl hVr hE x hx
  have hβ := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have beta_times_scale_pos : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.n_leq_T
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have h_bound_49 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  have hb : ∀ k : σ ⊕ σ, decreasing_truncated_sequence_prop sc.n ((fun k : σ ⊕ σ => k.elim
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      g.consistent_weighting ((fun k : σ ⊕ σ => k.elim
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      ∀ m μ, (fun k : σ ⊕ σ => k.elim
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k m μ ≤ 1 := by
    rintro (β | β)
    · exact constructed_object_properties_additive_combinatorics_sieve sc.n g P (S β) (hi β) (hf β) (hs0 β) (h_bound_49 β) 0
    · exact constructed_object_properties_additive_combinatorics_sieve sc.n g P (S β) (hi β) (hf β) (hs0 β) (h_bound_49 β) 1
  have one_minus_eps_commutes_with_ad : ∀ k : σ ⊕ σ, NeZero (sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k) := by
    rintro (β | β) <;> simp only [sieve_weight_properties.sum_elim_nat_pair, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have h_log_nonneg_14 : ∀ k : σ ⊕ σ, Real.log (sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k) ≤ sc.T := by
    have hnn : ∀ β, 0 ≤ Real.log (exponent_bound β) + Real.log (dehydrate_polynomial β) := fun β =>
      add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    rintro (β | β)
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [sieve_weight_properties.sum_elim_nat_pair, Sum.elim_inl]
      linarith [Real.log_natCast_nonneg (dehydrate_polynomial β)]
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [sieve_weight_properties.sum_elim_nat_pair, Sum.elim_inr]
      linarith [Real.log_natCast_nonneg (exponent_bound β)]
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k : ℝ) ∧
      (sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k : ℝ) ≤ Real.exp sc.T := by
    intro k
    have hpos : (0 : ℝ) < sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k := by
      have := (one_minus_eps_commutes_with_ad k).out
      exact_mod_cast Nat.pos_of_ne_zero this
    refine ⟨?_, ?_⟩
    · rcases k with β | β
      · have h1 := h_root_exists β
        have h2 := tail_in_u β
        have h3 : (dehydrate_polynomial β : ℝ) ≤ dehydrate_polynomial β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx_3)
        simp only [sieve_weight_properties.sum_elim_nat_pair, Sum.elim_inl]
        linarith
      · simpa only [sieve_weight_properties.sum_elim_nat_pair, Sum.elim_inr] using h_root_exists β
    · calc (sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k : ℝ) = Real.exp (Real.log (sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (h_log_nonneg_14 k)
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ), V A k = inv_apply_2 (sieve_weight_properties.cone_pair_construction P A U local_index_type k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases beta_le_a : β ∈ A
      · simp only [sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte]; rfl
      · simp only [sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte]; rfl
    · rw [hVr]; rfl
  have insert_invariance : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have kernel_nonzero : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, kernel_nonzero]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x A))
        ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α norm_bound_2
    have proper_analytic_action_4 : proper_analytic_action_data (pair_height_add (U α) (local_index_type α)) := (indep_pi_iff.1 hUY).1 α
    have weak_diff_bound : proper_analytic_action_data (U α) := independent_family_measure.joint_valid_implies_component_valid proper_analytic_action_4
    obtain ⟨lo, hi', hlo, h_bound_66, hhi, h_ratio_in_oval, hdiff⟩ :=
      existence_of_separating_interval sc g hK hn P (S α) (hi α) (h_exists_bound α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) : ℝ) ≤ sc.T := by
      rw [Fintype.card_congr (sieve_weight_properties.option_sum_equiv_sigma α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      linarith
    have h_prod_bound : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, local_index_type j ω)) = (fun j : {β // β ≠ α} => (U j ω', local_index_type j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ local_index_type j ω = local_index_type j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have h_one_le_norm : (Fintype.card (ZMod (dehydrate_polynomial α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact (hQb (.inr α)).2
    have h_diff_in_ideal : (Fintype.card (∀ j : {β // β ≠ α}, ZMod (exponent_bound j) × ZMod (dehydrate_polynomial j)) : ℝ) ≤ Real.exp sc.T := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, ZMod.card]
      push_cast
      have hpos : ∀ j : {β // β ≠ α}, (0 : ℝ) < (exponent_bound j : ℝ) * dehydrate_polynomial j := fun j => by
        have h1 : (0 : ℝ) < exponent_bound j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h2 : (0 : ℝ) < dehydrate_polynomial j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        positivity
      have heq : ∏ j : {β // β ≠ α}, ((exponent_bound j : ℝ) * dehydrate_polynomial j) =
          Real.exp (∑ j : {β // β ≠ α}, (Real.log (exponent_bound j) + Real.log (dehydrate_polynomial j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (exponent_bound j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        have h2 : (dehydrate_polynomial j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        rw [← Real.log_mul h1 h2, Real.exp_log (hpos j)]
      rw [heq]
      refine Real.exp_le_exp.2 (le_trans ?_ nonvanishing_log_representation)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => Real.log (exponent_bound β) + Real.log (dehydrate_polynomial β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    have h_cubic : proper_analytic_action_data (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, local_index_type j ω)), local_index_type α ω)) :=
      independent_family_measure.equiv_preserves_valid_config hUY ((Equiv.piSplitAt α fun β => ZMod (exponent_bound β) × ZMod (dehydrate_polynomial β)).trans
        { toFun := fun p => (p.1.1, p.2, p.1.2), invFun := fun q => ((q.1, q.2.2), q.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, proper_analytic_action_data (sieve_weight_properties.cone_pair_construction P A U local_index_type k) := by
      rintro (β | β)
      · have hp : proper_analytic_action_data (pair_height_add (U β) (local_index_type β)) := (indep_pi_iff.1 hUY).1 β
        by_cases beta_le_a : β ∈ A
        · simp only [sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hp
          exact (Indep.apply_equiv_x hX hXY fun y => Equiv.subRight ((P * y.val : ℕ) : ZMod (exponent_bound β))).1
        · simp only [sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte]
          exact independent_family_measure.joint_valid_implies_component_valid hp
      · exact independent_family_measure.pairwise_indep_proj_right ((indep_pi_iff.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        measurable_wrt (sieve_weight_properties.cone_pair_construction P A U local_index_type (sieve_weight_properties.option_sum_equiv_sigma α (some (.inl b)))) (fun ω j => (U j ω, local_index_type j ω) : saturation_set → ∀ j : {β // β ≠ α}, _) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have kernel_nonzero : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := h_prod_bound ω ω' h ⟨β, kernel_nonzero⟩
        show sieve_weight_properties.cone_pair_construction P A U local_index_type (.inl β) ω = sieve_weight_properties.cone_pair_construction P A U local_index_type (.inl β) ω'
        by_cases beta_le_a : β ∈ A
        · simp only [sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte]; rw [e1, e2]
        · simp only [sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte]; exact e1
      · have kernel_nonzero : β ≠ α := fun e => h2 (by rw [e])
        exact (h_prod_bound ω ω' h ⟨β, kernel_nonzero⟩).2
    have h_sum_elim_comp : ∀ P' ∈ sc.ω.S, ∃ E : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit → saturation_set → ZMod ((P' : ℕ) ^ sc.n),
        proper_analytic_action_data (fun ω β => E β ω) ∧
        ∀ β, probability_x (fun ω => E β ω ≠ real_span_lie _ (inv_apply_2 (sieve_weight_properties.cone_pair_construction P A U local_index_type (sieve_weight_properties.option_sum_equiv_sigma α (some β)))) ω) ≤ sc.τ / 4 := by
      intro P' hP'
      obtain ⟨E, trunc_error_bound_2, h_trunc_error_bound⟩ := hE A P' hP'
      refine ⟨fun β => E (sieve_weight_properties.option_sum_equiv_sigma α (some β)), proper_analytic_action_data.indep_family_reindex trunc_error_bound_2 ?_, fun β => ?_⟩
      · intro β β' h
        exact Option.some_injective _ ((sieve_weight_properties.option_sum_equiv_sigma α).injective h)
      · rw [← hVc]; exact h_trunc_error_bound _
    have hx0 := sieve_weight_properties.predicate_invariant_under_equiv_sieve_weight_properties w sc (sieve_weight_properties.option_sum_equiv_sigma α) (fun k => (hb k).1) (hx A)
    have hx1 := sieve_weight_properties.predicate_invariant_under_equiv_sieve_weight_properties w sc (sieve_weight_properties.option_sum_equiv_sigma α) (fun k => (hb k).1) (hx (insert α A))
    have hV0 : V A (.inl α) = inv_apply_2 (U α) := by rw [hVl]; simp only [norm_bound_2, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) =
        inv_apply_2 (fun ω => U α ω - ((P * (local_index_type α ω).val : ℕ) : ZMod (exponent_bound α))) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have h_loc_inl : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp weak_diff_bound.1 (fun z : ZMod (exponent_bound α) => ((z.val : ℕ) : ℤ))
    have h_loc_transformed_2 : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp proper_analytic_action_4.1
        (fun z : ZMod (exponent_bound α) × ZMod (dehydrate_polynomial α) => (((z.1 - ((P * z.2.val : ℕ) : ZMod (exponent_bound α))).val : ℕ) : ℤ))
    have hp0 : probability_x (fun ω => V A (.inl α) ω ≠ inv_apply_2 (U α) ω + (0 : ℤ) * inv_apply_2 (local_index_type α) ω) ≤ sc.τ / 4 := by
      have : probability_x (fun ω => V A (.inl α) ω ≠ inv_apply_2 (U α) ω + (0 : ℤ) * inv_apply_2 (local_index_type α) ω) = 0 := by
        simp [hV0, probability_x]
      rw [this]; linarith [sc.tau_positive]
    have hp1 : probability_x (fun ω => V (insert α A) (.inl α) ω ≠ inv_apply_2 (U α) ω + (-((P : ℕ) : ℤ)) * inv_apply_2 (local_index_type α) ω) ≤
        sc.τ / 4 := by
      rw [hV1]; exact sieve_weight_properties.modular_linearity_failure_bound proper_analytic_action_4 P (h_eq_num α)
    have infimum_related_value : (0 : ℤ) ≡ -((P : ℕ) : ℤ) [ZMOD ((P : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.2 (by simp))
    have hu0 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
    have hu1 : Real.log (1 + ((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) ≤ sc.T := by
      have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) = ((P : ℕ) : ℝ) := by
        rw [abs_neg, Nat.abs_cast]; push_cast; rfl
      rw [this]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((P : ℕ) : ℝ) by linarith)
      linarith
    have h_option_sum_equiv : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V A (sieve_weight_properties.option_sum_equiv_sigma α o)) =
        fun o => o.elim (V A (.inl α)) fun β => inv_apply_2 (sieve_weight_properties.cone_pair_construction P A U local_index_type (sieve_weight_properties.option_sum_equiv_sigma α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have h_fun_eq : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V (insert α A) (sieve_weight_properties.option_sum_equiv_sigma α o)) =
        fun o => o.elim (V (insert α A) (.inl α)) fun β => inv_apply_2 (sieve_weight_properties.cone_pair_construction P A U local_index_type (sieve_weight_properties.option_sum_equiv_sigma α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, insert_invariance A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [sieve_weight_properties.option_sum_equiv_sigma]
    rw [h_option_sum_equiv] at hx0
    rw [h_fun_eq] at hx1
    have : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit, NeZero (sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial (sieve_weight_properties.option_sum_equiv_sigma α (some β))) :=
      fun β => one_minus_eps_commutes_with_ad _
    exact hc w sc g hR P hP {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit () hcard
      (fun o => (fun k : σ ⊕ σ => k.elim
        (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (sieve_weight_properties.option_sum_equiv_sigma α o))
      (fun o => (hb _).1) (fun o => (hb _).2.1) (fun o => (hb _).2.2) (g.β * sc.T) lo hi'
      (le_mul_of_one_le_right hβ.le analytic_approx_3) (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le) hlo h_bound_66 hhi h_ratio_in_oval
      (fun m μ => sieve_weight_properties.weight_monotonicity_in_k g (S α) (hi α) (s α) P (hs0 α) beta_times_scale_pos m μ) hdiff
      (exponent_bound α) (∀ j : {β // β ≠ α}, ZMod (exponent_bound j) × ZMod (dehydrate_polynomial j)) (ZMod (dehydrate_polynomial α)) (U α)
      (fun ω j => (U j ω, local_index_type j ω)) (local_index_type α) h_diff_in_ideal h_one_le_norm h_cubic
      (fun β => sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial (sieve_weight_properties.option_sum_equiv_sigma α (some β))) (fun β => sieve_weight_properties.cone_pair_construction P A U local_index_type (sieve_weight_properties.option_sum_equiv_sigma α (some β)))
      (fun β => hUc _) hF₀ (fun _ => independent_family_measure.Z_independent_of_itself _)
      (fun β => hQb _) h_sum_elim_comp (tail_in_u α) (hQb (.inl α)).2 0 (-((P : ℕ) : ℤ)) infimum_related_value hu0 hu1
      (V A (.inl α)) (V (insert α A) (.inl α)) h_loc_inl h_loc_transformed_2 hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x ∅))
      ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x ∅)) ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x A))
              ((w.A.pl P).nonunit_iff_valuation_lt_one ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end

end additive_combinatorics_sieve
