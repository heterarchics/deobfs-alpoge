module
public import Proofs.conditional_expectation_truncation
public import Proofs.weight_defect_density
public import Proofs.interval_indicator_bounds
public import Proofs.weight_function_validity
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.truncation_partition_and_conditional_expectation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime]

def low_value_truncation (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}.indicator f

def high_value_truncation (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ.indicator f

theorem truncation_set_measurable (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    MeasurableSet {μ : ℝ | 2 * μ ≤ k * (f μ : ℝ)} :=
  measurableSet_le (measurable_const.mul measurable_id) (measurable_const.mul hf.coe_nnreal_real)

theorem low_truncation_preserves_property (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) : measurable_bdd_above_on_Ico p (low_value_truncation k f) :=
  hf.pred_dom_indicator (truncation_set_measurable k hf.1)

theorem high_truncation_preserves_property (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) : measurable_bdd_above_on_Ico p (high_value_truncation k f) :=
  hf.pred_dom_indicator (truncation_set_measurable k hf.1).compl

theorem truncations_partition_identity (k : ℕ) (f : ℝ → ℝ≥0) : low_value_truncation k f + high_value_truncation k f = f := by
  funext μ
  simp only [Pi.add_apply, low_value_truncation, high_value_truncation]
  exact Set.indicator_self_add_compl_apply _ _ _

theorem truncations_have_disjoint_support (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : low_value_truncation k f μ * high_value_truncation k f μ = 0 := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [low_value_truncation, high_value_truncation, h]

theorem operator_additive_over_truncations (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    upper_bound_function_additive_combinatorics_sieve k f μ = upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f) μ + upper_bound_function_additive_combinatorics_sieve k (high_value_truncation k f) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [low_value_truncation, high_value_truncation, h, upper_bound_function_additive_combinatorics_sieve]

theorem residual_additive_over_truncations (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f - upper_bound_function_additive_combinatorics_sieve k f) μ = (low_value_truncation k f - upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f)) μ + (high_value_truncation k f - upper_bound_function_additive_combinatorics_sieve k (high_value_truncation k f)) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [low_value_truncation, high_value_truncation, h, upper_bound_function_additive_combinatorics_sieve]


theorem integral_bound_by_sup {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) {g : ℝ → ℝ} {C : ℝ} (h0 : ∀ μ, 0 ≤ g μ)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ C) : ∫ μ, g μ ∂B.m ≤ C * B.m.real Set.univ := by
  have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (integrable_const C)
    ((measure_ae_in_interval (admissible_data_probabilistic_independence_bounds.measure_complement_ico_zero B)).mono fun μ hμ => h μ hμ)
  simpa [integral_const, mul_comm] using hle

theorem dist_sq_le_implies_dist_le_sqrt {X' : Type*} [MetricSpace X'] [Zero X'] {x : X'} {X L : ℝ} (hX : 0 ≤ X)
    (h : dist x 0 ^ 2 ≤ X ^ 2 * L) : dist x 0 ≤ X * √L := by
  calc dist x 0 = √(dist x 0 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(X ^ 2 * L) := Real.sqrt_le_sqrt h
    _ = X * √L := by rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX]

section admissible_data_probabilistic_independence_bounds
variable {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M)

theorem one_point_eval_equals_finsupp_identity : one_point_linear_evaluation p (e p 0) (e p 1) = one_point_to_finsupp := by
  funext v
  cases v <;> rfl

theorem linear_independent_pair_zmod : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  have h := dual_basis_linear_independent_lipschitz_homomorphism_fiber_function (p := p) (s := ((0 : ZMod p) : OnePoint (ZMod p))) (t := OnePoint.infty)
    (OnePoint.coe_ne_infty 0)
  simpa [one_point_to_finsupp] using h

theorem sum_decomposition_as_scaled_convolution (N : Finset (OnePoint (ZMod p))) (hk : N.card ≠ 0) (s : ZMod p) {f : ℝ → ℝ≥0}
    (hf : measurable_bdd_above_on_Ico p f) (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) :
    fibonacci_map_zmod_p p N (linear_combination_of_evaluations B (low_value_truncation N.card f)) s = (N.card : ℝ≥0) • (linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve N.card (low_value_truncation N.card f)) s ⊞₂
      linear_combination_of_evaluations B (low_value_truncation N.card f - upper_bound_function_additive_combinatorics_sieve N.card (low_value_truncation N.card f)) OnePoint.infty) := by
  set k := N.card with k_def
  have transition_matrix_existence : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h_k_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hd := linear_independent_pair_zmod (p := p)
  have h1 := low_truncation_preserves_property k hf
  have he1 := conditional_expectation_preserves_integrability k h1
  have hr1 := residual_preserves_integrability k h1
  have h_nilpotent_2 : ∀ μ ∈ Set.Ico (1 : ℝ) p, low_value_truncation k f μ = 0 ∨
      2 * μ ≤ k * (low_value_truncation k f μ : ℝ) ∧ (low_value_truncation k f μ : ℝ) ≤ μ := by
    intro μ hμ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · right
      have hb : low_value_truncation k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
      rw [hb]
      exact ⟨h, hfμ μ hμ⟩
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  have hc := admissible_data_probabilistic_independence_bounds.split_into_two_components B hd h1 N h_nilpotent_2 (s := (s : OnePoint (ZMod p)))
    (t := OnePoint.infty) (OnePoint.coe_ne_infty s)
  rw [one_point_eval_equals_finsupp_identity] at hc
  refine hc.trans ?_
  rw [box_equivariant, ← admissible_data_probabilistic_independence_bounds.f_map_smul B he1 _ (one_point_embedding_nonzero _), ← admissible_data_probabilistic_independence_bounds.f_map_smul B hr1 _ (one_point_embedding_nonzero _)]
  have h_det_norm_lower_bound : ∀ μ, 0 < μ → 2 * μ ≤ k * (f μ : ℝ) →
      low_value_truncation k f μ = f μ ∧ (upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f) μ : ℝ) = f μ - μ / k ∧ (μ : ℝ) ≤ k * (f μ : ℝ) := by
    intro μ hμ h
    have hb : low_value_truncation k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
    refine ⟨hb, ?_, by linarith⟩
    have h2 : μ / k ≤ (f μ : ℝ) / 2 := by
      rw [div_le_div_iff₀ h_k_pos two_pos]
      linarith
    have hle : Real.toNNReal μ / k ≤ f μ := by
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ hμ.le]
      linarith [(f μ).2]
    simp only [upper_bound_function_additive_combinatorics_sieve, hb]
    rw [NNReal.coe_max, NNReal.coe_sub hle]
    push_cast [Real.coe_toNNReal _ hμ.le]
    exact max_eq_left (by linarith)
  have h_j_bound_2 : ∀ μ, ¬ 2 * μ ≤ k * (f μ : ℝ) → low_value_truncation k f μ = 0 :=
    fun μ h => Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  congr 1
  · refine B_F_congr_on_Ico B (h1.smul _ |>.sub_2 measurable_real_toNNReal) (he1.smul _) (one_point_embedding_nonzero _) fun μ hμ => ?_
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := h_det_norm_lower_bound μ hμ0 h
      apply NNReal.eq
      have hle : Real.toNNReal μ ≤ (k : ℝ≥0) * low_value_truncation k f μ := by
        rw [← NNReal.coe_le_coe, hb]
        push_cast [Real.coe_toNNReal _ hμ0.le]
        exact hl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [NNReal.coe_sub hle]
      push_cast [Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
    · have hb := h_j_bound_2 μ h
      simp [hb, upper_bound_function_additive_combinatorics_sieve]
  · refine B_F_congr_on_Ico B ((measurable_bdd_above_on_Ico.identity_is_polynomial_growth).pred_dom_indicator ?_) (hr1.smul _) (one_point_embedding_nonzero _) fun μ hμ => ?_
    · exact (h1.1 (measurableSet_singleton 0)).compl
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := h_det_norm_lower_bound μ hμ0 h
      have rational_in_zmultiples_implies_zero : low_value_truncation k f μ ≠ 0 := by
        rw [hb]
        intro h0
        rw [h0] at h
        simp at h
        linarith
      apply NNReal.eq
      have hle : upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f) μ ≤ low_value_truncation k f μ := approx_le_density k _ μ
      rw [Set.indicator_of_mem (show μ ∈ {μ | low_value_truncation k f μ ≠ 0} from rational_in_zmultiples_implies_zero)]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast [NNReal.coe_sub hle, Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
      ring
    · have hb := h_j_bound_2 μ h
      simp [hb, upper_bound_function_additive_combinatorics_sieve]

theorem sum_approximation_error_bound_truncation_partition_and_conditional_expectation (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_f_vanishes : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (fibonacci_map_zmod_p p N (linear_combination_of_evaluations B (high_value_truncation N.card f)) s) ((N.card : ℝ≥0) • (linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve N.card (high_value_truncation N.card f)) s ⊞₂
      linear_combination_of_evaluations B (high_value_truncation N.card f - upper_bound_function_additive_combinatorics_sieve N.card (high_value_truncation N.card f)) OnePoint.infty)) ≤
      2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with k_def
  have transition_matrix_existence : k ≠ 0 := by omega
  have h_k_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero transition_matrix_existence)
  have h2 : measurable_bdd_above_on_Ico p (high_value_truncation k f) := high_truncation_preserves_property k hf
  set f₂ := high_value_truncation k f with f2_def
  have h_witt := field_holds_lipschitz_homomorphism_fiber_function N (s : OnePoint (ZMod p)) h2
  set σ := one_point_from_gamma N (s : OnePoint (ZMod p)) f₂
  set a := hom (lift_to_extended_index N) f₂ with ha_def
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => hom (val_power_bound N (s : OnePoint (ZMod p)) t) f₂ with b_def_3
  set h₂ : ℝ → ℝ≥0 := (1 / 2 : ℝ≥0) • f₂ with h_def_eq
  have hh₂ : measurable_bdd_above_on_Ico p h₂ := h2.smul _
  set g₂ : ℝ → ℝ≥0 := (k : ℝ≥0) • h₂ with g2_def_eq
  have hg₂ : measurable_bdd_above_on_Ico p g₂ := hh₂.smul _
  set D : ℝ → ℝ≥0 := fun μ => limit_delta_constant_weight N (f₂ μ / Real.toNNReal μ) with hd_def
  set X : ℝ := hi * k / p with h_ratio_quantity_eq
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hX : 0 ≤ X := by positivity
  have kernel_nonzero : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have P_holds_for_algebra_map : ∀ μ, f₂ μ = 0 ∨ (f₂ μ = f μ ∧ (k : ℝ) * f μ < 2 * μ) := by
    intro μ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) (by simpa using h) f
    · right
      exact ⟨Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) h f, by linarith [not_le.1 h]⟩
  have h_obtain_mid : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ * (D μ : ℝ) ≤ X := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases hz : f₂ μ = 0
    · simp [hd_def, hz, zero_lipschitz_homomorphism_fiber_function, hX]
    obtain ⟨hfe, hlt⟩ := (P_holds_for_algebra_map μ).resolve_left hz
    have mu_second : μ ≤ hi := by
      by_contra hc
      exact hz (hfe.trans (h_f_vanishes μ hμ (lt_of_not_ge hc)))
    have card_weight_bound : (N.card : ℝ) * ((f₂ μ / Real.toNNReal μ : ℝ≥0) : ℝ) ≤ 2 := by
      rw [nnreal_div_coe hμ0.le, hfe, ← mul_div_assoc, div_le_iff₀ hμ0]
      linarith
    have hD := additive_combinatorics_sieve.frobenius_energy_measure.uniform_weight_small_bound N hk card_weight_bound
    calc μ * (D μ : ℝ) ≤ hi * ((N.card : ℝ) / p) :=
          mul_le_mul mu_second hD (D μ).2 hhi
      _ = X := by rw [h_ratio_quantity_eq]; ring
  have h_log_disc_nonneg_2 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 0 ≤ μ * (D μ : ℝ) := fun μ hμ =>
    mul_nonneg (zero_le_one.trans hμ.1) (D μ).2
  have hale : ∀ μ, a μ ≤ g₂ μ := by
    intro μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [ha_def, hom, Real.toNNReal_of_nonpos hμ]
    rw [← NNReal.coe_le_coe, ha_def, hom_coe_real hμ.le, half_deficit_coeq, nnreal_div_coe hμ.le]
    simp only [g2_def_eq, h_def_eq, Pi.smul_apply, smul_eq_mul]
    push_cast
    have hD0 : (0 : ℝ) ≤ limit_delta_constant_weight N (f₂ μ / Real.toNNReal μ) := (limit_delta_constant_weight N _).2
    have : μ * (((k : ℝ) * (f₂ μ / μ) - limit_delta_constant_weight N (f₂ μ / Real.toNNReal μ)) / 2) =
        (k * f₂ μ - μ * limit_delta_constant_weight N (f₂ μ / Real.toNNReal μ)) / 2 := by field_simp
    rw [this]
    nlinarith [hμ]
  set c : ℝ → ℝ≥0 := g₂ - a with h_c_def_4
  have hc : measurable_bdd_above_on_Ico p c := hg₂.sub_2 h_witt.base.1
  have hac : a + c = g₂ := funext fun μ => add_tsub_cancel_of_le (hale μ)
  have c_eq_algebra_map : ∀ μ ∈ Set.Ico (1 : ℝ) p, (c μ : ℝ) = μ * D μ / 2 := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    simp only [h_c_def_4, Pi.sub_apply]
    rw [NNReal.coe_sub (hale μ), ha_def, hom_coe_real hμ0.le, half_deficit_coeq, nnreal_div_coe hμ0.le]
    simp only [g2_def_eq, h_def_eq, hd_def, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h_tendsto_cubic : parameter_constraints_modular_lift_approximations σ a (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨h_witt.base, fun _ => measurable_bdd_above_on_Ico.const 0, fun t μ h => (h rfl).elim⟩
  have cubic_bound_tendsto : parameter_constraints_modular_lift_approximations σ (0 : ℝ → ℝ≥0) b := ⟨measurable_bdd_above_on_Ico.const 0, h_witt.val_power_bound, h_witt.supp⟩
  have f_minus_c_ne_zero : parameter_constraints_modular_lift_approximations σ c (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨hc, fun _ => measurable_bdd_above_on_Ico.const 0, fun t μ h => (h rfl).elim⟩
  have field_b_additive : field B a b = field B a 0 ⊞₂ field B 0 b := by
    have h := parameter_constraints_modular_lift_approximations.field_additive_field_decomposition_admissible_set_3 B h_tendsto_cubic cubic_bound_tendsto
    simpa using h
  have h_field_decomp : field B g₂ 0 = field B a 0 ⊞₂ field B c 0 := by
    have h := parameter_constraints_modular_lift_approximations.field_additive_field_decomposition_admissible_set_3 B h_tendsto_cubic f_minus_c_ne_zero
    rwa [hac, add_zero] at h
  have hV : field B g₂ 0 = V B g₂ := by
    unfold field
    have hz : (span_of_finset_pairwise Finset.univ fun t => linear_combination_of_evaluations B ((0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t) t) = 0 :=
      modular_pair_constructions.finset_sum_zero fun t _ => B_F_zero_on_Ico B (measurable_bdd_above_on_Ico.const 0) (one_point_embedding_nonzero t) (fun _ _ => rfl)
    rw [hz, op_zero_right]
  have hT : (k : ℝ≥0) • (linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve k f₂) s ⊞₂ linear_combination_of_evaluations B (f₂ - upper_bound_function_additive_combinatorics_sieve k f₂) OnePoint.infty) = V B g₂ := by
    have complex_sign_to_zmod2 : ∀ μ, upper_bound_function_additive_combinatorics_sieve k f₂ μ = h₂ μ ∧ (f₂ - upper_bound_function_additive_combinatorics_sieve k f₂) μ = h₂ μ := by
      intro μ
      rcases P_holds_for_algebra_map μ with h0 | ⟨hfe, hlt⟩
      · simp [upper_bound_function_additive_combinatorics_sieve, h0, h_def_eq]
      have hμ0 : 0 ≤ μ := by
        by_contra hn
        push_neg at hn
        nlinarith [mul_nonneg h_k_pos.le (f μ).2]
      have hle : f₂ μ - Real.toNNReal μ / k ≤ f₂ μ / 2 := by
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
        push_cast [Real.coe_toNNReal _ hμ0]
        rw [hfe]
        have : (f μ : ℝ) / 2 ≤ μ / k := by
          rw [div_le_div_iff₀ two_pos h_k_pos]
          linarith
        linarith
      have he : upper_bound_function_additive_combinatorics_sieve k f₂ μ = f₂ μ / 2 := by
        simp only [upper_bound_function_additive_combinatorics_sieve]
        exact max_eq_right hle
      refine ⟨by rw [he]; simp [h_def_eq, div_eq_inv_mul], ?_⟩
      rw [Pi.sub_apply, he]
      apply NNReal.eq
      rw [NNReal.coe_sub (half_le_self (f₂ μ).2)]
      simp [h_def_eq]
      ring
    have e1 : linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve k f₂) s = linear_combination_of_evaluations B h₂ s :=
      B_F_congr_on_Ico B (conditional_expectation_preserves_integrability k h2) hh₂ (one_point_embedding_nonzero _) fun μ _ => (complex_sign_to_zmod2 μ).1
    have e2 : linear_combination_of_evaluations B (f₂ - upper_bound_function_additive_combinatorics_sieve k f₂) OnePoint.infty = linear_combination_of_evaluations B h₂ OnePoint.infty :=
      B_F_congr_on_Ico B (residual_preserves_integrability k h2) hh₂ (one_point_embedding_nonzero _) fun μ _ => (complex_sign_to_zmod2 μ).2
    rw [e1, e2, box_equivariant, ← admissible_data_probabilistic_independence_bounds.f_map_smul B hh₂ _ (one_point_embedding_nonzero _),
      ← admissible_data_probabilistic_independence_bounds.f_map_smul B hh₂ _ (one_point_embedding_nonzero _)]
    exact ((v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hg₂ kernel_nonzero).1).symm
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hn1 : dist (field B 0 b) 0 ≤ X * √(Real.log p) := by
    apply dist_sq_le_implies_dist_le_sqrt hX
    have hsq := parameter_constraints_modular_lift_approximations.field_squared_norm_integral B cubic_bound_tendsto
    unfold p_adic_norm_formula at hsq
    rw [hsq, ← hm]
    refine integral_bound_by_sup B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [quadratic_form_energy_lipschitz_homomorphism_fiber_function]
      positivity
    · classical
      have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
      have hsum : quadratic_form_energy_lipschitz_homomorphism_fiber_function ((0 : ℝ → ℝ≥0) μ) (fun t => b t μ) = (μ * D μ) ^ 2 := by
        have ht : ∀ t, ((b t μ : ℝ≥0) : ℝ) * b t μ =
            if jac_times_prod N (f₂ μ / Real.toNNReal μ) (s : OnePoint (ZMod p)) = t then (μ * D μ) ^ 2 else 0 := by
          intro t
          simp only [b_def_3, hom, val_power_bound, hd_def]
          split_ifs <;> push_cast [Real.coe_toNNReal _ hμ0.le] <;> ring
        simp only [quadratic_form_energy_lipschitz_homomorphism_fiber_function, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_add]
        simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hsum]
      exact pow_le_pow_left₀ (h_log_disc_nonneg_2 μ hμ) (h_obtain_mid μ hμ) 2
  have hn2 : dist (field B c 0) 0 ≤ X * √(Real.log p) := by
    apply dist_sq_le_implies_dist_le_sqrt hX
    have hsq := parameter_constraints_modular_lift_approximations.field_squared_norm_integral B f_minus_c_ne_zero
    unfold p_adic_norm_formula at hsq
    rw [hsq, ← hm]
    refine integral_bound_by_sup B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [quadratic_form_energy_lipschitz_homomorphism_fiber_function]
      positivity
    · have hden : quadratic_form_energy_lipschitz_homomorphism_fiber_function (c μ) (fun t => (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t μ) = 2 * (c μ : ℝ) ^ 2 := by
        simp [quadratic_form_energy_lipschitz_homomorphism_fiber_function, sq]
      rw [hden, c_eq_algebra_map μ hμ]
      have h1 := h_log_disc_nonneg_2 μ hμ
      have h2' := h_obtain_mid μ hμ
      nlinarith
  rw [operator_equals_alternative_formulation B N _ h2, hT]
  show dist (field B a b) (V B g₂) ≤ _
  rw [field_b_additive, ← hV, h_field_decomp]
  calc dist (field B a 0 ⊞₂ field B 0 b) (field B a 0 ⊞₂ field B c 0)
      ≤ dist (field B a 0) (field B a 0) + dist (field B 0 b) (field B c 0) := shift_preserves_distance_orthogonal_shift_algebra _ _ _ _
    _ = dist (field B 0 b) (field B c 0) := by rw [dist_self, zero_add]
    _ ≤ dist (field B 0 b) 0 + dist (field B c 0) 0 := dist_triangle_right _ _ 0
    _ ≤ X * √(Real.log p) + X * √(Real.log p) := add_le_add hn1 hn2
    _ = 2 * N.card * hi * √(Real.log p) / p := by rw [h_ratio_quantity_eq]; ring

theorem opaque_sum_approximation_bound_general (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_f_vanishes : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (fibonacci_map_zmod_p p N (linear_combination_of_evaluations B f) s) ((N.card : ℝ≥0) • (linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve N.card f) s ⊞₂
      linear_combination_of_evaluations B (f - upper_bound_function_additive_combinatorics_sieve N.card f) OnePoint.infty)) ≤ 2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with k_def
  have hd := linear_independent_pair_zmod (p := p)
  have h1 := low_truncation_preserves_property k hf
  have h2 := high_truncation_preserves_property k hf
  have hsplit : fibonacci_map_zmod_p p N (linear_combination_of_evaluations B f) s = fibonacci_map_zmod_p p N (linear_combination_of_evaluations B (low_value_truncation k f)) s ⊞₂ fibonacci_map_zmod_p p N (linear_combination_of_evaluations B (high_value_truncation k f)) s := by
    have h := admissible_data_probabilistic_independence_bounds.additive_in_gamma_fourier_mellin_transform B hd h1 h2 (truncations_have_disjoint_support k f) N s
    rw [truncations_partition_identity, one_point_eval_equals_finsupp_identity] at h
    exact h
  have he1 := conditional_expectation_preserves_integrability k h1
  have e2_intertwining := conditional_expectation_preserves_integrability k h2
  have hr1 := residual_preserves_integrability k h1
  have norm_inv_two_real_le_one := residual_preserves_integrability k h2
  have kernel_nonzero : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have htarget : linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve k f) s ⊞₂ linear_combination_of_evaluations B (f - upper_bound_function_additive_combinatorics_sieve k f) OnePoint.infty =
      (linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f)) s ⊞₂ linear_combination_of_evaluations B (low_value_truncation k f - upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f)) OnePoint.infty) ⊞₂
        (linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve k (high_value_truncation k f)) s ⊞₂ linear_combination_of_evaluations B (high_value_truncation k f - upper_bound_function_additive_combinatorics_sieve k (high_value_truncation k f)) OnePoint.infty) := by
    rw [pairing_add_decompose B he1 hr1 e2_intertwining norm_inv_two_real_le_one kernel_nonzero]
    congr 1
    · exact B_F_congr_on_Ico B (conditional_expectation_preserves_integrability k hf) (he1.add e2_intertwining) (one_point_embedding_nonzero _)
        fun μ _ => operator_additive_over_truncations k f μ
    · exact B_F_congr_on_Ico B (residual_preserves_integrability k hf) (hr1.add norm_inv_two_real_le_one) (one_point_embedding_nonzero _)
        fun μ _ => residual_additive_over_truncations k f μ
  rw [hsplit, htarget, box_equivariant, sum_decomposition_as_scaled_convolution B N (by omega) s hf hfμ]
  calc _ ≤ dist ((k : ℝ≥0) • (linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f)) s ⊞₂
          linear_combination_of_evaluations B (low_value_truncation k f - upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f)) OnePoint.infty))
        ((k : ℝ≥0) • (linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f)) s ⊞₂
          linear_combination_of_evaluations B (low_value_truncation k f - upper_bound_function_additive_combinatorics_sieve k (low_value_truncation k f)) OnePoint.infty)) +
        dist (fibonacci_map_zmod_p p N (linear_combination_of_evaluations B (high_value_truncation k f)) s) ((k : ℝ≥0) • (linear_combination_of_evaluations B (upper_bound_function_additive_combinatorics_sieve k (high_value_truncation k f)) s ⊞₂
          linear_combination_of_evaluations B (high_value_truncation k f - upper_bound_function_additive_combinatorics_sieve k (high_value_truncation k f)) OnePoint.infty)) := shift_preserves_distance_orthogonal_shift_algebra _ _ _ _
    _ ≤ _ := by
      rw [dist_self, zero_add]
      exact sum_approximation_error_bound_truncation_partition_and_conditional_expectation B N hk s hm hf hhi h_f_vanishes

end admissible_data_probabilistic_independence_bounds

end additive_combinatorics_sieve.truncation_partition_and_conditional_expectation
