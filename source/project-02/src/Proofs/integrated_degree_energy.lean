module

public import Proofs.lipschitz_path_integrability
public import Proofs.lipschitz_val_bound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant valued_lattice

variable {K : Type}

theorem ultraproduct_transfer_framework.expected_value_bound_probabilistic_independence_bounds_2 {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : ultraproduct_transfer_framework ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)

namespace valuation_extension_structure
variable [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} (L : valuation_extension_structure M hM)

theorem dg_is_bot : extended_subadditive_lipschitz_structure L.dg where
  bot := by rw [← map_bot L.card_le_pow_self, L.norm_of_trivial_submodule]
  top := by rw [← TopHomClass.map_top L.card_le_pow_self, L.norm_of_trivial_submodule]
  sub x y := by simpa using L.drop x y ∅
  rank_lower_semi_continuous := L.limit_bound

theorem ev_s_bot_is_bot (s : K) : L.ev s ⊥ = ⊥ := valued_complete_lattice.val_nonpos_implies_bot_valued_lattice_interval_properties_2 (by rw [L.x1_val_eq, valued_complete_lattice.val_bot])

def lift_scale_factor (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem nonneg_log_expression (s : K) (x y : L.S) : 0 ≤ L.lift_scale_factor s x y := by
  rw [lift_scale_factor, ← L.x1_val_eq s, sub_nonneg]
  exact valued_lattice.val_monotone_modular_lattice_metric_2 ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem sup_inf_val_ne_infty {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.dg_is_bot.sub x y))

variable {L} in
theorem sum_defect_bound_by_degree {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.lift_scale_factor s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := sup_inf_val_ne_infty hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← lift_scale_factor.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.nonneg_log_expression s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.nonneg_log_expression s x y)] at h
  linarith

section polynomial_conditions_structure
variable {L} {ξ : step_function_structure_entropy_decomposition_determinant L.S} {R : ℝ}

theorem dg_step_ae_finite_integrated_degree_energy_2 (h : L.integrated_degree ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.dg_is_bot.D_step_measurable ξ) h).mono fun _ h => h.ne

theorem dg_step_toReal_integrable (h : L.integrated_degree ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.dg_is_bot.D_step_measurable ξ).aemeasurable h

private theorem dg_step_support_subset_Ioc (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.step_eq_top_beyond_bound h, L.dg_is_bot.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.dg_is_bot.bot, ENNReal.toReal_zero]

theorem integral_dg_step_eq_total_degree (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) (h : L.integrated_degree ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.integrated_degree ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (dg_step_support_subset_Ioc hξ),
    integral_toReal (L.dg_is_bot.D_step_measurable ξ).aemeasurable ((dg_step_ae_finite_integrated_degree_energy_2 h).mono fun _ h => h.lt_top), integrated_degree]

theorem total_degree_finite_of_integrable (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.integrated_degree ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (dg_step_support_subset_Ioc hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [integrated_degree, ← e]
  exact ENNReal.ofReal_ne_top

theorem total_degree_truncation_decreases (A : ℝ≥0) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.integrated_degree (ξ.is_unit_dilation A) ≤ L.integrated_degree ξ := by
  refine lintegral_mono fun a => ?_
  rw [restrict_step_eq_ite]
  split_ifs
  exacts [L.dg_is_bot.top.le.trans zero_le, le_rfl, L.dg_is_bot.bot.le.trans zero_le]

end polynomial_conditions_structure

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def approximation_step_frobenius_approximation_convergence (x : L.S) : ℝ := 𝔼 i, inner_product_form (z i) (is_unit_of_is_unit_submodule (L.ev (ν i) x))

def corrected_degree_def (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.approximation_step_frobenius_approximation_convergence ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem weighted_ev_sum_bot_property (hR : 0 ≤ R) (hz : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) R) : lipschitz_condition_probabilistic_independence_bounds R (L.approximation_step_frobenius_approximation_convergence ν z) where
  bot := by simp only [approximation_step_frobenius_approximation_convergence, L.ev_s_bot_is_bot, ((hz _).lipschitz_from_holder hR).bot, Finset.expect_const_zero]
  abs_le {V W} h := by
    rw [approximation_step_frobenius_approximation_convergence, approximation_step_frobenius_approximation_convergence, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.x1_val_eq] using ((hz i).lipschitz_from_holder hR).abs_le ((L.ev (ν i)).mono h)

private theorem subadditivity_with_defect_correction {y : M.F} (hR : 0 ≤ R) (hy : step_function_bounded_support_probabilistic_independence_bounds y R) (s : K) (x x' : L.S) :
    inner_product_form y (is_unit_of_is_unit_submodule (L.ev s x)) + inner_product_form y (is_unit_of_is_unit_submodule (L.ev s x')) ≤
      inner_product_form y (is_unit_of_is_unit_submodule (L.ev s (x ⊔ x'))) + inner_product_form y (is_unit_of_is_unit_submodule (L.ev s (x ⊓ x'))) + 2 * R * L.lift_scale_factor s x x' := by
  have h₁ := eval_sup_inf_subadditive y (L.ev s x) (L.ev s x')
  simp only [dist_symm_normed_cone_structure _ y] at h₁
  have h₂ := (abs_le.1 ((hy.lipschitz_from_holder hR).abs_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.lipschitz_from_holder hR).abs_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.lift_scale_factor s x x' := by
    have m₁ := valued_lattice.val_add_lattice x x'
    have m₂ := valued_lattice.val_add_lattice (L.ev s x) (L.ev s x')
    rw [L.x1_val_eq, L.x1_val_eq] at m₂
    rw [lift_scale_factor, L.x1_val_eq]
    linarith
  rw [e] at h₂
  rw [L.x1_val_eq, ← lift_scale_factor] at h₃
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem corrected_degree_finite_case {x : L.S} (h : L.dg x ≠ ∞) :
    L.corrected_degree_def ν ϑ z x = (L.approximation_step_frobenius_approximation_convergence ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem potential_at_top_equals_base : L.corrected_degree_def ν ϑ z ⊤ = L.approximation_step_frobenius_approximation_convergence ν z ⊤ := by
  rw [L.corrected_degree_finite_case (by simp [L.dg_is_bot.top]), L.dg_is_bot.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem potential_shift_bound (h_threshold_pos : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.corrected_degree_def ν ϑ z x ≤ (L.approximation_step_frobenius_approximation_convergence ν z x - ϑ * (approximate_def L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [corrected_degree_def, ite_eq_left h]; exact bot_le
  · rw [L.corrected_degree_finite_case h, EReal.coe_le_coe_iff]
    gcongr
    exact approximate_def_le_self _ N x

omit [Nonempty ι] in
theorem potential_shift_leq_base (h_threshold_pos : 0 ≤ ϑ) (x : L.S) : L.corrected_degree_def ν ϑ z x ≤ L.approximation_step_frobenius_approximation_convergence ν z x :=
  (L.potential_shift_bound h_threshold_pos 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg h_threshold_pos ENNReal.toReal_nonneg)))

private theorem potential_submodular_inequality (hν : ultraproduct_transfer_framework ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) R)
    (x y : L.S) : L.corrected_degree_def ν ϑ z x + L.corrected_degree_def ν ϑ z y ≤ L.corrected_degree_def ν ϑ z (x ⊔ y) + L.corrected_degree_def ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [corrected_degree_def, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, corrected_degree_def, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := sup_inf_val_ne_infty hx hy
  rw [L.corrected_degree_finite_case hx, L.corrected_degree_finite_case hy, L.corrected_degree_finite_case h₁, L.corrected_degree_finite_case h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have h_frobenius_convergence : L.approximation_step_frobenius_approximation_convergence ν z x + L.approximation_step_frobenius_approximation_convergence ν z y ≤
      L.approximation_step_frobenius_approximation_convergence ν z (x ⊔ y) + L.approximation_step_frobenius_approximation_convergence ν z (x ⊓ y) + 2 * R * 𝔼 i, L.lift_scale_factor (ν i) x y := by
    simp only [approximation_step_frobenius_approximation_convergence, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.subadditivity_with_defect_correction hR (hz i) (ν i) x y
  have mean := hν.expected_value_bound_probabilistic_independence_bounds_2 (fun s => L.nonneg_log_expression s x y) (sum_defect_bound_by_degree hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using sum_defect_bound_by_degree hx hy ∅)
  linarith

private theorem potential_upper_semicontinuous (h_threshold_pos : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) R) :
    @UpperSemicontinuous L.S _ (valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.corrected_degree_def ν ϑ z) := by
  let := valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.approximation_step_frobenius_approximation_convergence ν z x - ϑ * (approximate_def L.dg N x).toReal < r := by
    by_contra! hN
    have build_step_result : L.dg x ≤ ENNReal.ofReal ((L.approximation_step_frobenius_approximation_convergence ν z x - r) / ϑ) := by
      rw [← L.dg_is_bot.approx_sup_equals_D]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.dg_is_bot.approx_ne_infinity N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ h_threshold_pos).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.approximation_step_frobenius_approximation_convergence ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg h_threshold_pos.le (ENNReal.toReal_nonneg (a := approximate_def L.dg 0 x))]) h_threshold_pos.le
    rw [L.corrected_degree_finite_case (ne_top_of_le_ne_top ENNReal.ofReal_ne_top build_step_result), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ h_threshold_pos).1 (ENNReal.toReal_le_of_le_ofReal pos build_step_result)
    linarith
  have c₁ : Continuous (L.approximation_step_frobenius_approximation_convergence ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.weighted_ev_sum_bot_property ν hR hz).abs_diff_le_scaled_val x y).continuous
  have c₂ : Continuous fun x => (approximate_def L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.dg_is_bot.approx_is_additive N).realized_L_lipschitz x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.potential_shift_bound h_threshold_pos.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc

private theorem finset_ereal_sum_bound {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem exists_hull_with_potential_bound (hν : ultraproduct_transfer_framework ν π) (h_threshold_pos : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) R) :
    ∃ h : step_function_structure_entropy_decomposition_determinant L.S, step_function_bounded_support_probabilistic_independence_bounds h R ∧
      (∀ x, L.dg x ≠ ∞ → L.approximation_step_frobenius_approximation_convergence ν z x - ϑ * (L.dg x).toReal ≤ inner_product_form (is_unit_of_is_unit_submodule x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.approximation_step_frobenius_approximation_convergence ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = inner_product_form (is_unit_of_is_unit_submodule (h.step a)) h := by
  have lipschitz_from_holder := L.weighted_ev_sum_bot_property ν hR hz
  obtain ⟨h, hle, heq⟩ := degree_step_existence_main (L.corrected_degree_def ν ϑ z)
    (by rw [L.corrected_degree_finite_case (by simp [L.dg_is_bot.bot])]; simp [lipschitz_from_holder.bot, L.dg_is_bot.bot])
    (by rw [L.potential_at_top_equals_base]; exact EReal.coe_ne_bot _)
    (fun x => ((L.potential_shift_leq_base h_threshold_pos.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.potential_submodular_inequality hν hR hπ hz) (L.potential_upper_semicontinuous h_threshold_pos hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (lipschitz_from_holder.bound hR L.top_val_eq_one hS w c x hx))
      rw [L.potential_at_top_equals_base, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact finset_ereal_sum_bound _ w fun i => L.potential_shift_leq_base h_threshold_pos.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [corrected_degree_def, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, lipschitz_from_holder.auxiliary_bound_via_step ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.potential_at_top_equals_base, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.potential_shift_leq_base (ν := ν) (z := z) h_threshold_pos.le (h.step a)
  · simpa only [L.corrected_degree_finite_case hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.corrected_degree_finite_case (fin a), EReal.coe_eq_coe_iff] using heq a

end valuation_extension_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
