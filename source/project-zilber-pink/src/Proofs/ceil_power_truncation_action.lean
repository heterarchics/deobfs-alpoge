module

public import Proofs.galois_automorphism_functions

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
open normed_smul_metric_space katet_metric_space full_equivalence_data
section section_name_54
variable {p : ℕ} [Fact p.Prime]
theorem round_strict_bounds {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ bounded_measurable_function.ceil_power_scale p t μ ∧ bounded_measurable_function.ceil_power_scale p t μ < p * t := by
  have hq : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_intCast, e] at h₁
  rw [Real.rpow_intCast, Real.rpow_add_one (by linarith), e] at h₂
  simp only [bounded_measurable_function.ceil_power_scale, ht.ne', ↓reduceIte]
  have h₃ : μ * ((t / μ) * p) = p * t := by field_simp
  exact ⟨(div_le_iff₀' hμ).1 h₁, by nlinarith⟩
theorem ceil_power_op_first_component_identity (γ : bounded_measurable_function (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ : ℝ) = bounded_measurable_function.ceil_power_scale p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  unfold bounded_measurable_function.ceil_power_scale; split_ifs
  exacts [le_rfl, mul_nonneg (by linarith [hμ.1]) (zpow_nonneg (Nat.cast_nonneg _) _)]
theorem satisfies_galois_descent_heights (γ : bounded_measurable_function (p := p)) : power_law_condition γ.nat_ceil_bound_bounded_arithmetic_instances_3 := fun μ hμ => by
  have h := ceil_power_op_first_component_identity γ hμ
  unfold bounded_measurable_function.ceil_power_scale at h; split_ifs at h
  exacts [.inl (by exact_mod_cast h), .inr ⟨_, h⟩]
theorem smul_p_component_bounds (γ : bounded_measurable_function (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.nat_ceil_bound_bounded_arithmetic_instances_3.1 μ := by
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, smul_pointwise, NNReal.coe_mul, NNReal.coe_mul,
    ceil_power_op_first_component_identity γ hμ, NNReal.coe_natCast]
  rcases (γ.1 μ).coe_nonneg.eq_or_lt with h0 | h0
  · simp [← h0, bounded_measurable_function.ceil_power_scale]
  · have h := round_strict_bounds (p := p) h0 (one_pos.trans_le hμ.1)
    exact ⟨by linarith, mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg p)⟩
end section_name_54
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} {B : hilbert_space_like_structure X}
theorem const_smul_p_strict_bounds_ae {l : ℝ≥0} (hl : nonneg_measure_condition p B.m l) : ∀ᵐ μ ∂B.m,
    (bounded_measurable_function.const (p := p) l).nat_ceil_bound_bounded_arithmetic_instances_3.1 μ < ((bounded_measurable_function.const (p := p) l).smul p).1 μ ∧
      ((bounded_measurable_function.const (p := p) l).smul p).1 μ < p * (bounded_measurable_function.const (p := p) l).nat_ceil_bound_bounded_arithmetic_instances_3.1 μ := by
  filter_upwards [in_Ico_one_p_galois_descent_heights B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ kernel_nonzero
  have h := round_strict_bounds (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have hne' : bounded_measurable_function.ceil_power_scale p l μ ≠ l := kernel_nonzero
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, smul_pointwise, NNReal.coe_mul, NNReal.coe_mul,
    ceil_power_op_first_component_identity _ hμ, NNReal.coe_natCast]
  exact ⟨h.2, mul_lt_mul_of_pos_left (h.1.lt_of_ne hne'.symm)
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)⟩
def small_truncation_span (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.to_module_map (choose_morphism_galois_descent_heights s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem transport_map_preserves_distances (W : full_equivalence_data a) (s) : fin_sum_inclusion (small_truncation_span a z₀ s) (W.F (one_point_to_finsupp s)) = fin_sum_inclusion z₀ (W.f 0) ∧
    fin_sum_inclusion (small_truncation_span a z₀ s) (W.F (one_point_to_sign_map s)) = fin_sum_inclusion z₀ (W.f 1) ∧
      fin_sum_inclusion (small_truncation_span a z₀ s) (W.H (one_point_embedding s)) = fin_sum_inclusion z₀ (W.h 1) := by
  have hF : ∀ i, W.F ((choose_morphism_galois_descent_heights s).1 (e p i)) = a.to_module_map (choose_morphism_galois_descent_heights s) (W.f i) := fun i =>
    (W.module_map_equiv _ _ (basis_ne_zero_x i)).symm
  have hH : W.H (one_point_embedding s) = a.to_module_map (choose_morphism_galois_descent_heights s) (W.h 1) := by
    rw [W.module_map_eq _ _ (basis_vector_is_finite_support 1), ← predicate_holds_for_constructed_map s]
  simp only [small_truncation_span, ← map_eval_zero_eq_first_value s, ← map_eval_one_eq_second_value s, hF, hH, group_action_on_matroid.to_module_map, preserves_inner_product, and_self]
def structure_rational_lift_with_offset (B : hilbert_space_like_structure X) (z₀ : M.F) : Prop :=
  ∀ δ, fin_sum_inclusion z₀ ((B.is_orthogonal_to_span_generalized δ).f 1) = 0 ∧ fin_sum_inclusion z₀ ((B.is_orthogonal_to_span_generalized δ).h 1) = 0
theorem structure_rational_lift_with_offset.select_by_onepoint (h : structure_rational_lift_with_offset B z₀) : admissible_sequence_structure B (small_truncation_span a z₀) := fun δ s =>
  ⟨(transport_map_preserves_distances _ s).2.1.trans (h δ).1, (transport_map_preserves_distances _ s).2.2.trans (h δ).2⟩
theorem structure_rational_lift_with_offset.bilinear_form_under_vanishing_condition (h : structure_rational_lift_with_offset B z₀) (c ψ) : def_energy_form (small_truncation_span a z₀) c (galois_descent_data_galois_descent_heights.init (edge_set_implies_relation B)) ψ =
    (p + 1) * (fin_sum_inclusion z₀ ((B.is_orthogonal_to_span_generalized ψ).f 0) - f_zero_distance (B.is_orthogonal_to_span_generalized ψ) (B.is_orthogonal_to_span_generalized c)) := by
  have hs : ∀ s, fin_sum_inclusion ((galois_descent_data_galois_descent_heights.init (edge_set_implies_relation B)).d.to_module_map (small_truncation_span a z₀ s))
      ((galois_descent_data_galois_descent_heights.init (edge_set_implies_relation B)).d.to_module_map (B.is_orthogonal_to_span_generalized ψ).V) = fin_sum_inclusion z₀ ((B.is_orthogonal_to_span_generalized ψ).f 0) := fun s =>
    (h.select_by_onepoint.weight_additive_on_sum _ ψ s).trans (transport_map_preserves_distances _ s).1
  rw [def_energy_form, cross_sum_definition, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, onepoint_image_card_eq_k, mul_sub]
theorem conditional_quadratic_form_expansion (c) : idx_2 B (small_truncation_span a z₀) c =
    ((p + 1) ^ 2 * p_adic_norm_formula z₀ ^ 2 - norm_at_infty (small_truncation_span a z₀) ^ 2) / 2 - p * p_adic_norm_formula ((B.is_orthogonal_to_span_generalized c).f 0) ^ 2 := by
  rw [idx_2, Finset.sum_congr rfl fun s _ => by rw [small_truncation_span, group_action_on_matroid.to_module_map, isometry_preserves_norm_probabilistic_independence_bounds_4], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, onepoint_image_card_eq_k]
  ring
variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (h : structure_rational_lift_with_offset B z₀)
include hM h
theorem structure_rational_lift_with_offset.quadratic_form_lower_bound_at_galois_element (γ : bounded_measurable_function (p := p)) : p * ((p + 1) * (fin_sum_inclusion z₀ ((B.is_orthogonal_to_span_generalized γ).f 0) -
    f_zero_distance (B.is_orthogonal_to_span_generalized γ) (B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3))) ≤ idx_2 B (small_truncation_span a z₀) γ.nat_ceil_bound_bounded_arithmetic_instances_3 := by
  have hb := unit_bound_for_psi hM h.select_by_onepoint (satisfies_galois_descent_heights γ) (ψ := γ.smul p) (fun μ hμ => smul_p_component_bounds γ μ hμ)
    (galois_descent_data_galois_descent_heights.init (edge_set_implies_relation B))
  rwa [energy_form_smul_linearity, h.bilinear_form_under_vanishing_condition, NNReal.coe_natCast] at hb
variable {l : ℝ≥0} (hl : nonneg_measure_condition p B.m l) {E : ℝ}
  (hE : E ≤ fin_sum_inclusion z₀ ((B.is_orthogonal_to_span_generalized (.const l)).f 0) - f_zero_distance (B.is_orthogonal_to_span_generalized (.const l)) (B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3))
  (hcap : idx_2 B (small_truncation_span a z₀) (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3 ≤ p * ((p + 1) * E))
include hl hE hcap
omit hE in
private theorem structure_rational_lift_with_offset.Z_satisfies_relation {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε < p * l ∧ ∀ ψ : bounded_measurable_function (p := p),
    (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - p * l| ≤ ε) → height_bounded_by B (small_truncation_span a z₀) (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3 ψ
      (p * ((p + 1) * E) + η * ε) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 := epsilon_approximation_bound hM h.select_by_onepoint (satisfies_galois_descent_heights _) (h_iso_2 := (bounded_measurable_function.const l).smul p)
    (fun μ hμ => smul_p_component_bounds _ μ hμ) (const_smul_p_strict_bounds_ae hl) hη
  obtain ⟨ε, hε, hε₀⟩ := (homogeneous_form_eval_diophantine_approximation_main_2.and (Ioo_mem_nhdsGT (show (0 : ℝ) < p * l by
    have := (Fact.out : p.Prime).pos; have := hl.1; positivity))).exists
  exact ⟨ε, hε₀.1, hε₀.2, fun ψ hψ σ => ((hε ψ fun μ hμ => by
    rw [smul_pointwise, NNReal.coe_mul, NNReal.coe_natCast]; exact hψ μ hμ) σ).trans (by linarith)⟩
private theorem structure_rational_lift_with_offset.e_vanishes_above_R : E = 0 := by
  by_contra h_e_eq_zero
  have h_last_bound_4 : (0 : ℝ) < l := hl.1
  have hA : 0 < (p + 1) * |E| := by have := abs_pos.2 h_e_eq_zero; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.Z_satisfies_relation hM hl hcap (η := (p + 1) * |E| / (2 * l)) (by positivity)
  set τ : ℝ≥0 := ⟨ε / l, by positivity⟩
  have hτ : (τ : ℝ) * l = ε := div_mul_cancel₀ _ h_last_bound_4.ne'
  have tau_norm_pos : τ ≤ p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact (div_le_iff₀ h_last_bound_4).2 hεp.le
  have key : ∀ s : ℝ≥0, |(s : ℝ) - p| ≤ τ →
      s * ((p + 1) * E) ≤ p * ((p + 1) * E) + (p + 1) * |E| * τ / 2 :=
    fun s hs => by
    have h₁ := hb ((bounded_measurable_function.const l).smul s) (fun μ _ => by
      simp only [smul_pointwise, NNReal.coe_mul]
      change |(s : ℝ) * l - p * l| ≤ ε
      rw [← hτ, show (s : ℝ) * l - p * l = (s - p) * l by ring, abs_mul, abs_of_pos h_last_bound_4]
      exact mul_le_mul_of_nonneg_right hs h_last_bound_4.le) (galois_descent_data_galois_descent_heights.init (edge_set_implies_relation B))
    rw [energy_form_smul_linearity, h.bilinear_form_under_vanishing_condition, ← hτ] at h₁
    have e : (p + 1) * |E| / (2 * l) * (τ * l) = (p + 1) * |E| * τ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
      s.coe_nonneg]
  have h₁ := key (p + τ) (by simp)
  have h₂ := key (p - τ) (by rw [NNReal.coe_sub tau_norm_pos]; simp)
  rw [NNReal.coe_sub tau_norm_pos] at h₂
  push_cast at h₁ h₂
  have h₃ := mul_pos hA (show (0 : ℝ) < τ from div_pos hε h_last_bound_4)
  rcases abs_cases E with ⟨h_k_exists_3, -⟩ | ⟨h_k_exists_3, -⟩ <;> rw [h_k_exists_3] at h₁ h₂ h₃ <;> nlinarith
theorem structure_rational_lift_with_offset.error_term_nonpositive : E ≤ 0 := (h.e_vanishes_above_R hM hl hE hcap).le
theorem structure_rational_lift_with_offset.bilinear_energy_form_nonnegativity :
    0 ≤ def_energy_form (small_truncation_span a z₀) (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3 (galois_descent_data_galois_descent_heights.init (edge_set_implies_relation B)) (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3 := by
  set c := (bounded_measurable_function.const (p := p) l).nat_ceil_bound_bounded_arithmetic_instances_3
  set N := def_energy_form (small_truncation_span a z₀) c (galois_descent_data_galois_descent_heights.init (edge_set_implies_relation B)) c
  by_contra! hN
  have intertwining_structured_decomposition_partition_3 : (0 : ℝ) < p * l := by have := (Fact.out : p.Prime).pos; have := hl.1; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.Z_satisfies_relation hM hl hcap (η := -N / (2 * (p * l)))
    (by have := neg_pos.2 hN; positivity)
  set τ : ℝ≥0 := ⟨ε / (p * l), by positivity⟩
  have hτ : (τ : ℝ) * (p * l) = ε := div_mul_cancel₀ _ intertwining_structured_decomposition_partition_3.ne'
  have hcle : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ : ℝ) ≤ p * l := fun μ hμ => by
    have h₁ := NNReal.coe_le_coe.2 (smul_p_component_bounds (bounded_measurable_function.const l) μ hμ).1
    rwa [smul_pointwise, NNReal.coe_mul, NNReal.coe_natCast] at h₁
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul τ).1 μ ≤ ((bounded_measurable_function.const (p := p) l).smul p).1 μ :=
    fun μ hμ => by
    have h₁ : (τ : ℝ) * c.1 μ ≤ p * l := by
      nlinarith [mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg]
    rwa [← NNReal.coe_le_coe, smul_pointwise, smul_pointwise, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
  have hs := additive_decomposition_preserved B (h_iso_2 := ((bounded_measurable_function.const l).smul p).sub_bounded_measurable_valuations (c.smul τ)) (ψ₁ := c.smul τ)
    (ψ := (bounded_measurable_function.const l).smul p) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm
  have h₁ := (hb (((bounded_measurable_function.const l).smul p).sub_bounded_measurable_valuations (c.smul τ)) fun μ hμ => by
    rw [sub_pointwise, NNReal.coe_sub (hle μ hμ), smul_pointwise, smul_pointwise, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    change |(p : ℝ) * l - τ * c.1 μ - p * l| ≤ ε
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), ← hτ]
    exact mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg).approximate_bound_transfer hs
    (galois_descent_data_galois_descent_heights.init (edge_set_implies_relation B))
  rw [energy_form_smul_linearity, energy_form_smul_linearity, h.bilinear_form_under_vanishing_condition c (bounded_measurable_function.const l), NNReal.coe_natCast, ← hτ] at h₁
  change _ ≤ _ + _ + τ * N at h₁
  have e : -N / (2 * (p * l)) * (τ * (p * l)) = -N * τ / 2 := by
    rw [div_mul_eq_mul_div, show -N * (τ * (p * l)) = -N * τ * (p * l) by ring,
      mul_div_mul_right _ _ intertwining_structured_decomposition_partition_3.ne']
  nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
    (Nat.cast_nonneg (α := ℝ) p), mul_pos (neg_pos.2 hN) (show (0 : ℝ) < τ from div_pos hε intertwining_structured_decomposition_partition_3)]
theorem structure_rational_lift_with_offset.square_bound_and_error_zero : p_adic_norm_formula ((B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).f 0) ^ 2 ≤
    fin_sum_inclusion z₀ ((B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3).f 0) ∧ E = 0 := by
  have hN := h.bilinear_energy_form_nonnegativity hM hl hE hcap
  rw [h.bilinear_form_under_vanishing_condition, f_zero_distance, norm_sq_eq_sq_norm] at hN
  exact ⟨by nlinarith [show (0 : ℝ) < p + 1 by positivity], h.e_vanishes_above_R hM hl hE hcap⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.galois_descent_heights
