module

public import Proofs.ceil_power_scale

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
open bounded_measurable_function

section affine_line_cover_data
variable {T a : ℝ} [Fact (0 < T)]
theorem exists_approximator_in_dense_set (L : Set C(AddCircle T, ℝ)) (hL : closure L = ⊤) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Ico a (a + T))ᶜ = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ μ ∈ Ico a (a + T), |f μ| ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∃ θ ∈ L, ∫ μ, (f μ - θ μ) ^ 2 ∂m < ε := by
  set F : AddCircle T → ℝ := AddCircle.liftIco T a f
  have hF : Measurable F := (hf.comp measurable_subtype_coe).comp (AddCircle.measurableEquivIco T a).measurable
  set n : Measure (AddCircle T) := m.map (↑)
  have hF₂ : MemLp F 2 n := .of_bound hF.aestronglyMeasurable C (.of_forall fun z => hC _ (AddCircle.equivIco T a z).2)
  have dense := (ContinuousMap.toLp_denseRange ℝ n (p := 2) ℝ ENNReal.ofNat_ne_top).dense_image
    (ContinuousMap.toLp 2 n ℝ).continuous (dense_iff_closure_eq.2 hL)
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hd⟩ := dense.exists_dist_lt (hF₂.toLp F) (Real.sqrt_pos.2 hε)
  refine ⟨θ, hθ, ?_⟩
  have e₁ : ∫ μ, (f μ - θ μ) ^ 2 ∂m = ∫ z, (F z - θ z) ^ 2 ∂n := by
    rw [integral_map (f := fun z => (F z - θ z) ^ 2) AddCircle.measurable_mk'.aemeasurable
      ((hF.sub θ.continuous.measurable).pow_const 2).aestronglyMeasurable]
    refine integral_congr_ae ((show ∀ᵐ μ ∂m, μ ∈ Ico a (a + T) from h).mono fun μ hμ => ?_)
    simp only [F, AddCircle.liftIco_coe_apply hμ]
  have e₂ : ∫ z, (F z - θ z) ^ 2 ∂n = dist (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hF₂.toLp F) (ContinuousMap.toLp 2 n ℝ θ), hF₂.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) n θ] with z h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [e₁, e₂]
  exact (Real.lt_sqrt dist_nonneg).1 hd
end affine_line_cover_data

variable {p : ℕ} (R : bounded_measurable_function (p := p) → bounded_measurable_function (p := p) → Prop)
def homogeneous_eval_membership_relation (θ : ℝ → ℝ) : Prop := ∃ γ γ', R γ γ' ∧ ∀ μ ∈ Ico (1 : ℝ) p, θ μ = γ.1 μ - γ'.1 μ
structure ring_like_structure_on_relation [Fact p.Prime] : Prop where
  add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ')
  smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)
  neg : ∀ γ γ', R γ γ' → R γ' γ
  pos : ∀ γ γ', R γ γ' → R (γ.sub_bounded_measurable_valuations γ') (.const 0)
  one : R (.const 1) (.const 0)
  star : ∀ l, 0 < l → R ((const l).op_a.add (const l).op_b) (.const 0)
variable {R} [Fact p.Prime] (H : ring_like_structure_on_relation R) {θ θ' : ℝ → ℝ}
omit [Fact p.Prime] in
theorem homogeneous_eval_membership_relation.congr (h : homogeneous_eval_membership_relation R θ) (e : ∀ μ ∈ Ico (1 : ℝ) p, θ' μ = θ μ) : homogeneous_eval_membership_relation R θ' :=
  let ⟨γ, γ', hR, h⟩ := h
  ⟨γ, γ', hR, fun μ hμ => (e μ hμ).trans (h μ hμ)⟩
namespace ring_like_structure_on_relation
include H
theorem is_difference_add (h : homogeneous_eval_membership_relation R θ) (h' : homogeneous_eval_membership_relation R θ') : homogeneous_eval_membership_relation R fun μ => θ μ + θ' μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  obtain ⟨δ, δ', hR', h'⟩ := h'
  refine ⟨_, _, H.add _ _ _ _ hR hR', fun μ hμ => ?_⟩
  change θ μ + θ' μ = (γ.1 μ + δ.1 μ : ℝ) - (γ'.1 μ + δ'.1 μ : ℝ)
  rw [h μ hμ, h' μ hμ]
  ring
theorem is_difference_neg (h : homogeneous_eval_membership_relation R θ) : homogeneous_eval_membership_relation R fun μ => -θ μ :=
  let ⟨_, _, hR, h⟩ := h
  ⟨_, _, H.neg _ _ hR, fun μ hμ => (congrArg Neg.neg (h μ hμ)).trans (neg_sub _ _)⟩
theorem pred_comp_nonneg_scalar_mul (c : ℝ≥0) (h : homogeneous_eval_membership_relation R θ) : homogeneous_eval_membership_relation R fun μ => c * θ μ := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.smul c _ _ hR, fun μ hμ => ?_⟩
  change c * θ μ = (c * γ.1 μ : ℝ) - (c * γ'.1 μ : ℝ)
  rw [h μ hμ, mul_sub]
theorem pred_comp_real_scalar_mul (c : ℝ) (h : homogeneous_eval_membership_relation R θ) : homogeneous_eval_membership_relation R fun μ => c * θ μ := by
  rcases le_total 0 c with hc | hc
  · exact H.pred_comp_nonneg_scalar_mul ⟨c, hc⟩ h
  · exact (H.pred_comp_nonneg_scalar_mul ⟨-c, neg_nonneg.2 hc⟩ (H.is_difference_neg h)).congr fun μ _ => (neg_mul_neg c (θ μ)).symm
theorem pred_comp_max_with_zero (h : homogeneous_eval_membership_relation R θ) : homogeneous_eval_membership_relation R fun μ => max (θ μ) 0 := by
  obtain ⟨γ, γ', hR, h⟩ := h
  refine ⟨_, _, H.pos _ _ hR, fun μ hμ => ?_⟩
  change max (θ μ) 0 = ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) - 0
  rw [h μ hμ, sub_zero, NNReal.coe_sub_def]
theorem pred_comp_max_two (h : homogeneous_eval_membership_relation R θ) (h' : homogeneous_eval_membership_relation R θ') : homogeneous_eval_membership_relation R fun μ => max (θ μ) (θ' μ) :=
  (H.is_difference_add (H.pred_comp_max_with_zero (H.is_difference_add h (H.is_difference_neg h'))) h').congr fun μ _ => by
    rw [← max_add_add_right, neg_add_cancel_right, zero_add]
theorem pred_comp_min_two (h : homogeneous_eval_membership_relation R θ) (h' : homogeneous_eval_membership_relation R θ') : homogeneous_eval_membership_relation R fun μ => min (θ μ) (θ' μ) :=
  (H.is_difference_neg (H.pred_comp_max_two (H.is_difference_neg h) (H.is_difference_neg h'))).congr fun μ _ => by rw [max_neg_neg, neg_neg]
theorem pred_comp_constant (c : ℝ) : homogeneous_eval_membership_relation R fun _ => c :=
  (H.pred_comp_real_scalar_mul c (θ := fun _ => 1) ⟨_, _, H.one, fun _ _ => (sub_zero _).symm⟩).congr fun _ _ => (mul_one c).symm
theorem pred_comp_positive_l {l : ℝ} (hl : 0 < l) : homogeneous_eval_membership_relation R (approx_error p l) := by
  lift l to ℝ≥0 using hl.le
  refine ⟨_, _, H.star l hl, fun μ hμ => ?_⟩
  have hc : 0 ≤ ceil_power_scale p l μ := hl.le.trans (round_up_bounds hl (one_pos.trans_le hμ.1)).1
  change approx_error p l μ = (((ceil_power_scale p l μ).toNNReal - (p + 1) / 2 * l : ℝ≥0) : ℝ) +
    (((p + 1) / 2 * l - (ceil_power_scale p l μ).toNNReal : ℝ≥0) : ℝ) - 0
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def, Real.coe_toNNReal _ hc, sub_zero, approx_error]
  push_cast
  rw [mul_div_right_comm, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, add_comm]
end ring_like_structure_on_relation

instance fact_p_minus_one_pos : Fact (0 < (p : ℝ) - 1) := ⟨sub_pos.2 p_gt_one_approximation_error_and_difference_quotients⟩
def add_circle_lift {l : ℝ} (hl : 0 ≤ l) : C(AddCircle ((p : ℝ) - 1), ℝ) :=
  ⟨AddCircle.liftIco ((p : ℝ) - 1) 1 (approx_error p l), AddCircle.liftIco_continuous
    (by rw [add_sub_cancel, approx_error, approx_error, ← round_up_scale_invariance one_pos hl, mul_one])
    ((approx_error_continuous_on hl).mono fun _ hμ => one_pos.trans_le hμ.1)⟩
theorem add_circle_lift_eval {l μ : ℝ} (hl : 0 ≤ l) (hμ : μ ∈ Ico (1 : ℝ) p) : add_circle_lift (p := p) hl μ = approx_error p l μ :=
  AddCircle.liftIco_coe_apply (a := (1 : ℝ)) (p := (p : ℝ) - 1) (f := approx_error p l) (by rwa [add_sub_cancel])
theorem vanishes_iff_eq {μ ν : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) (hν : ν ∈ Ico (1 : ℝ) p) :
    approx_error p (2 * μ / (p + 1)) ν = 0 ↔ ν = μ := by
  have hp : (1 : ℝ) < p := p_gt_one_approximation_error_and_difference_quotients
  have hμ₀ : 0 < μ := one_pos.trans_le hμ.1
  have hl : 0 < 2 * μ / (p + 1) := by positivity
  rw [approx_error, abs_eq_zero, sub_eq_zero, show (p + 1) * (2 * μ / (p + 1)) / 2 = μ by field_simp]
  constructor
  · intro e
    rw [round_up_formula hl] at e
    have h₀ := geometric_sequence_bounds.unique_2 hp (one_pos.trans_le hν.1) (t := 1) (m := ⌈Real.logb p (2 * μ / (p + 1) / ν)⌉)
      (n := 0) (by rw [← e, mul_one]; exact hμ) ⟨by simpa using hν.1, by simpa using hν.2⟩
    rw [e, h₀, zpow_zero, mul_one]
  · rintro rfl
    refine (round_up_unit_interval hl ?_ ?_).symm
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; nlinarith

theorem ring_like_structure_on_relation.pred_comp_dense_in_continuous_functions (H : ring_like_structure_on_relation R) :
    closure {θ : C(AddCircle ((p : ℝ) - 1), ℝ) | homogeneous_eval_membership_relation R fun μ => θ μ} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨.const _ 0, H.pred_comp_constant 0⟩ (fun f hf g hg => H.pred_comp_min_two hf hg)
    (fun f hf g hg => H.pred_comp_max_two hf hg) fun v x y => ?_
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨.const _ (v x), H.pred_comp_constant _, rfl, rfl⟩
  have lift : ∀ z : AddCircle ((p : ℝ) - 1), ∃ μ ∈ Ico (1 : ℝ) p, (μ : AddCircle ((p : ℝ) - 1)) = z := fun z =>
    ⟨_, by simpa using (AddCircle.equivIco _ 1 z).2, (AddCircle.equivIco _ 1).symm_apply_apply z⟩
  obtain ⟨μ, hμ, rfl⟩ := lift x
  obtain ⟨ν, hν, rfl⟩ := lift y
  have hl : 0 < 2 * μ / (p + 1) := div_pos (by linarith [hμ.1]) (by positivity)
  have error_nonzero : approx_error p (2 * μ / (p + 1)) ν ≠ 0 := fun e => hxy (by rw [(vanishes_iff_eq hμ hν).1 e])
  refine ⟨.const _ (v μ) + ((v ν - v μ) / approx_error p (2 * μ / (p + 1)) ν) • add_circle_lift hl.le,
    H.is_difference_add (H.pred_comp_constant _) (H.pred_comp_real_scalar_mul _ ((H.pred_comp_positive_l hl).congr fun _ h => add_circle_lift_eval _ h)), ?_, ?_⟩
  · change v μ + _ * add_circle_lift hl.le μ = _
    rw [add_circle_lift_eval _ hμ, (vanishes_iff_eq hμ hμ).2 rfl, mul_zero, add_zero]
  · change v μ + _ * add_circle_lift hl.le ν = _
    rw [add_circle_lift_eval _ hν, div_mul_cancel₀ _ error_nonzero, add_sub_cancel]

theorem ring_like_structure_on_relation.approximation_by (H : ring_like_structure_on_relation R) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
    (γ γ' : bounded_measurable_function (p := p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ δ', R δ δ' ∧ ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  obtain ⟨θ, ⟨δ, δ', hR, hθ⟩, hε⟩ := exists_approximator_in_dense_set (a := 1) _ H.pred_comp_dense_in_continuous_functions (m := m)
    (by rwa [add_sub_cancel]) (γ.2.1.coe_nnreal_real.sub γ'.2.1.coe_nnreal_real) (C := C + C') (fun μ hμ => by
      rw [add_sub_cancel] at hμ
      have h₁ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
      have h₂ : (γ'.1 μ : ℝ) ≤ C' := hC' ⟨μ, hμ, rfl⟩
      refine (abs_sub _ _).trans ?_
      rw [NNReal.abs_eq, NNReal.abs_eq]
      exact add_le_add h₁ h₂) hε
  refine ⟨δ, δ', hR, lt_of_eq_of_lt (integral_congr_ae ?_) hε⟩
  exact (show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono fun μ hμ => by simp only [← hθ μ hμ, Pi.sub_apply]

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_error_and_difference_quotients
