module

public import Proofs.lp_piecewise_measurable

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space full_equivalence_data

section section_name_15
variable {p : ℕ} [Fact p.Prime]
theorem floor_padic_strict_bounds {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : t ≤ bounded_measurable_function.ceil_power_scale p t μ ∧ bounded_measurable_function.ceil_power_scale p t μ < p * t := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hx : 0 < t / μ := div_pos ht hμ
  have e : (p : ℝ) ^ Real.logb p (t / μ) = t / μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [bounded_measurable_function.ceil_power_scale, ite_eq_right ht.ne']
  constructor <;> linarith
theorem gamma_component_equals_ceil_power_scale (γ : bounded_measurable_function (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.ceil_power_op.1 μ : ℝ) = bounded_measurable_function.ceil_power_scale p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have : 0 ≤ μ := zero_le_one.trans hμ.1
  rw [bounded_measurable_function.ceil_power_scale]
  split_ifs <;> positivity
theorem gamma_component_is_step_function (γ : bounded_measurable_function (p := p)) : is_step_function_on_interval γ.ceil_power_op := fun μ hμ => by
  have h := gamma_component_equals_ceil_power_scale γ hμ
  rw [bounded_measurable_function.ceil_power_scale] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
theorem smul_component_bounds (γ : bounded_measurable_function (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.ceil_power_op.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.ceil_power_op.1 μ := by
  rw [lp_smul_pointwise]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀ : γ.ceil_power_op.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [gamma_component_equals_ceil_power_scale γ hμ, h, bounded_measurable_function.ceil_power_scale]; simp)
    simp [h, h₀]
  · have h₁ := floor_padic_strict_bounds (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← gamma_component_equals_ceil_power_scale γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end section_name_15

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} {B : measure_supported_on_interval_with_add_smul_inner_product_axioms X}
theorem const_smul_ae_bounds {l : ℝ≥0} (hl : nonneg_measure_condition p B.m l) : ∀ᵐ μ ∂B.m,
    (bounded_measurable_function.const (p := p) l).ceil_power_op.1 μ < ((bounded_measurable_function.const (p := p) l).smul p).1 μ ∧
      ((bounded_measurable_function.const (p := p) l).smul p).1 μ < p * (bounded_measurable_function.const (p := p) l).ceil_power_op.1 μ := by
  have hp : (0 : ℝ≥0) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  filter_upwards [ae_mem_ico_one_p B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ kernel_nonzero
  have h₁ := floor_padic_strict_bounds (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := gamma_component_equals_ceil_power_scale (bounded_measurable_function.const (p := p) l) hμ
  change _ = bounded_measurable_function.ceil_power_scale p l μ at h₂
  have h₃ : (l : ℝ) < (bounded_measurable_function.const (p := p) l).ceil_power_op.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm kernel_nonzero)
  rw [← h₂] at h₁
  change _ < p * l ∧ p * l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩

def small_truncation_span (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.to_module_map (choose_morphism_galois_descent_heights s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem inner_product_form_truncation_relations (W : full_equivalence_data a) (s) : inner_product_form (small_truncation_span a z₀ s) (W.F (one_point_to_finsupp s)) = inner_product_form z₀ (W.f 0) ∧
    inner_product_form (small_truncation_span a z₀ s) (W.F (one_point_to_sign_map s)) = inner_product_form z₀ (W.f 1) ∧ inner_product_form (small_truncation_span a z₀ s) (W.H (one_point_to_dual s)) = inner_product_form z₀ (W.h 1) := by
  rw [← chosen_morphism_first_comp_at_e0, ← chosen_morphism_first_comp_at_e1, ← chosen_morphism_invariant_eq_third_coord, ← W.module_map_equiv _ _ (basis_ne_zero_x 0), ← W.module_map_equiv _ _ (basis_ne_zero_x 1),
    ← W.module_map_eq _ _ (dual_basis_finite_support 1)]
  exact ⟨preserves_distance_matroid_filtration_valuation _ _ _ _, preserves_distance_matroid_filtration_valuation _ _ _ _, preserves_distance_matroid_filtration_valuation _ _ _ _⟩
def lifted_rational_point_structure (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (z₀ : M.F) : Prop := ∀ δ, inner_product_form z₀ ((B.invariant_extends_to_all_levels δ).f 1) = 0 ∧ inner_product_form z₀ ((B.invariant_extends_to_all_levels δ).h 1) = 0
theorem lifted_rational_point_structure.pair_from_finset (h : lifted_rational_point_structure B z₀) : admissible_sequence_structure B (small_truncation_span a z₀) := fun δ s =>
  ⟨(inner_product_form_truncation_relations _ s).2.1.trans (h δ).1, (inner_product_form_truncation_relations _ s).2.2.trans (h δ).2⟩
theorem lifted_rational_point_structure.nonzero_variable_set_formula_under_vanishing (h : lifted_rational_point_structure B z₀) (c ψ) : height_difference (small_truncation_span a z₀) c (galois_descent_data_galois_descent_heights.init (special_pairs_are_orthogonal B)) ψ =
    (p + 1) * (inner_product_form z₀ ((B.invariant_extends_to_all_levels ψ).f 0) - f_zero_distance (B.invariant_extends_to_all_levels ψ) (B.invariant_extends_to_all_levels c)) := by
  have h₁ := fun s => h.pair_from_finset.quadratic_form_and_relation (galois_descent_data_galois_descent_heights.init (special_pairs_are_orthogonal B)) ψ s
  have h₂ : ∀ s, inner_product_form ((galois_descent_data_galois_descent_heights.init (special_pairs_are_orthogonal B)).d.to_module_map (small_truncation_span a z₀ s))
      ((galois_descent_data_galois_descent_heights.init (special_pairs_are_orthogonal B)).d.to_module_map ((B.invariant_extends_to_all_levels ψ).F (one_point_to_finsupp s))) = inner_product_form z₀ ((B.invariant_extends_to_all_levels ψ).f 0) := fun s => by
    rw [galois_descent_data_galois_descent_heights.galois_descent_data_init_map_id, galois_descent_data_galois_descent_heights.galois_descent_data_init_map_id]
    exact (inner_product_form_truncation_relations (B.invariant_extends_to_all_levels ψ) s).1
  rw [height_difference, cross_sum_definition, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, three_point_set_card, mul_sub]
theorem linear_indep_transfer_formula (c) : idx_2 B (small_truncation_span a z₀) c =
    ((p + 1) ^ 2 * norm_from_origin z₀ ^ 2 - norm_at_infty (small_truncation_span a z₀) ^ 2) / 2 - p * norm_from_origin ((B.invariant_extends_to_all_levels c).f 0) ^ 2 := by
  have h : ∀ s, norm_from_origin (small_truncation_span a z₀ s) = norm_from_origin z₀ := fun s => isometry_preserves_norm_probabilistic_independence_bounds_2 _ (a.log_cubed_bound _ Unit) _
  simp only [idx_2, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, three_point_set_card]
  ring

variable [IsAlgClosed K] (hM : M.top_val = 1) (h : lifted_rational_point_structure B z₀)
include hM h
theorem lifted_rational_point_structure.linear_indep_transfer_lower_bound (γ : bounded_measurable_function (p := p)) :
    p * ((p + 1) * (inner_product_form z₀ ((B.invariant_extends_to_all_levels γ).f 0) - f_zero_distance (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ.ceil_power_op))) ≤ idx_2 B (small_truncation_span a z₀) γ.ceil_power_op := by
  have h₁ := single_step_bound hM h.pair_from_finset (gamma_component_is_step_function γ) (smul_component_bounds γ) (galois_descent_data_galois_descent_heights.init (special_pairs_are_orthogonal B))
  rwa [height_difference_smul, h.nonzero_variable_set_formula_under_vanishing, NNReal.coe_natCast] at h₁

variable {l : ℝ≥0} (hl : nonneg_measure_condition p B.m l) {E : ℝ}
  (hE : E ≤ inner_product_form z₀ ((B.invariant_extends_to_all_levels (.const l)).f 0) - f_zero_distance (B.invariant_extends_to_all_levels (.const l)) (B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op))
  (hcap : idx_2 B (small_truncation_span a z₀) (bounded_measurable_function.const l).ceil_power_op ≤ p * ((p + 1) * E))
include hl hE hcap
theorem lifted_rational_point_structure.quantity_E_nonpositive : E ≤ 0 := by
  have hl₀ : (0 : ℝ) < l := hl.1
  have hk : (0 : ℝ) < p + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((eventual_epsilon_bound hM h.pair_from_finset (gamma_component_is_step_function _) (smul_component_bounds (.const l)) (const_smul_ae_bounds hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have main_result_with_hypotheses_padic_matrix_lie_algebra : ε = t * l := by rw [ht]; field_simp
  have h₁ := hε ((bounded_measurable_function.const l).smul (p + t)) (fun μ _ => by
    change |(((p + t) * l : ℝ≥0) : ℝ) - ((p * l : ℝ≥0) : ℝ)| ≤ ε
    push_cast
    rw [show ((p : ℝ) + t) * l - p * l = ε by rw [main_result_with_hypotheses_padic_matrix_lie_algebra]; ring, abs_of_pos hε₀]) (galois_descent_data_galois_descent_heights.init (special_pairs_are_orthogonal B))
  rw [height_difference_smul, h.nonzero_variable_set_formula_under_vanishing, show η / l * ε = t * η by rw [main_result_with_hypotheses_padic_matrix_lie_algebra]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0 : ℝ) ≤ p + t by positivity)
  have h₃ : (p + 1) * E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem lifted_rational_point_structure.opaque_function_nonnegativity :
    0 ≤ height_difference (small_truncation_span a z₀) (bounded_measurable_function.const l).ceil_power_op (galois_descent_data_galois_descent_heights.init (special_pairs_are_orthogonal B)) (bounded_measurable_function.const l).ceil_power_op := by
  have hR : (0 : ℝ) < p * l := mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((eventual_epsilon_bound hM h.pair_from_finset (gamma_component_is_step_function _) (smul_component_bounds (.const l)) (const_smul_ae_bounds hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / (p * l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁ : t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have main_result_with_hypotheses_padic_matrix_lie_algebra : ε = t * (p * l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (bounded_measurable_function.const (p := p) l).ceil_power_op with hc
  set h_iso_2 := (bounded_measurable_function.const (p := p) l).smul p with h_partition_cover
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul t).1 μ ≤ h_iso_2.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (smul_component_bounds _ μ hμ).1
  have h₁ := (hε (h_iso_2.sub_bounded_measurable_valuations (c.smul t)) fun μ hμ => by
    have h₂ : (c.1 μ : ℝ) ≤ p * l := by exact_mod_cast (smul_component_bounds _ μ hμ).1
    rw [lp_sub_pointwise, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, lp_smul_pointwise, NNReal.coe_mul,
      abs_of_nonneg (by positivity), main_result_with_hypotheses_padic_matrix_lie_algebra]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).add_le_pow_two_succ
    (lp_additive_on_sum B (ψ := h_iso_2) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm) (galois_descent_data_galois_descent_heights.init (special_pairs_are_orthogonal B))
  rw [h_partition_cover, height_difference_smul, height_difference_smul, h.nonzero_variable_set_formula_under_vanishing _ (.const l), NNReal.coe_natCast,
    show η / (p * l) * ε = t * η by rw [main_result_with_hypotheses_padic_matrix_lie_algebra, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ p + 1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀

theorem lifted_rational_point_structure.squared_bound_and_E_zero_at_zeroth_coord :
    norm_from_origin ((B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op).f 0) ^ 2 ≤ inner_product_form z₀ ((B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op).f 0) ∧ E = 0 := by
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have hk : (0 : ℝ) < p + 1 := by positivity
  have h₁ := h.opaque_function_nonnegativity hM hl hE hcap
  have h₂ := single_step_bound hM h.pair_from_finset (gamma_component_is_step_function (.const l)) (ψ := (bounded_measurable_function.const l).ceil_power_op)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (galois_descent_data_galois_descent_heights.init (special_pairs_are_orthogonal B))
  have h₃ : 0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) hk
  rw [h.nonzero_variable_set_formula_under_vanishing, f_zero_distance, inner_self_eq_norm_sq_normed_cone_structure_2] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.quantity_E_nonpositive hM hl hE hcap) h₃⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
