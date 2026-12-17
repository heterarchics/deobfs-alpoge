module

public import Proofs.langlands_integral_bounds
public import Proofs.lipschitz_hom_scaling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (alg_closure p)} (B : admissible_data_probabilistic_independence_bounds p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

def chi_extended (γ : ℝ → ℝ≥0) : M.F := field B (hom (lift_to_extended_index N) γ) fun t => hom (distance_p1X_2L N s t) γ
def one_point_from_gamma (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := frobenius_endomorphism_exists N (γ μ / μ.toNNReal) s

theorem extension_agreement (hγ : measurable_bdd_above_condition p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    tendsto_cubic_bound (one_point_from_gamma N s γ') (hom (lift_to_extended_index N) γ) fun t => hom (distance_p1X_2L N s t) γ where
  base := (card_property_lipschitz_homomorphism_fiber_function_2 N).hom_preserves_property_hom_lipschitz_continuity_properties_2 hγ
  distance_p1X_2L t := (card_property_lipschitz_homomorphism_fiber_function_3 N s t).hom_preserves_property_hom_lipschitz_continuity_properties_2 hγ
  supp t μ h0 := by rw [one_point_from_gamma, ← h μ (hom_nonzero_implies_evaluation N s t h0).1, (hom_nonzero_implies_evaluation N s t h0).2]
theorem structure_property_gamma (hγ : measurable_bdd_above_condition p γ) : tendsto_cubic_bound (one_point_from_gamma N s γ) (hom (lift_to_extended_index N) γ) fun t => hom (distance_p1X_2L N s t) γ :=
  extension_agreement N s hγ fun _ _ => rfl
theorem additive_split_support_disjoint (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    tendsto_cubic_bound (one_point_from_gamma N s (γ + γ')) (hom (lift_to_extended_index N) γ) (fun t => hom (distance_p1X_2L N s t) γ) ∧
      tendsto_cubic_bound (one_point_from_gamma N s (γ + γ')) (hom (lift_to_extended_index N) γ') fun t => hom (distance_p1X_2L N s t) γ' :=
  ⟨extension_agreement N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    extension_agreement N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
theorem chi_multiplication_rule (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    chi_extended B N s (γ + γ') = chi_extended B N s γ ⊞₂ chi_extended B N s γ' := by
  have parts := additive_split_support_disjoint N s hγ hγ' h0
  simp only [chi_extended, (card_property_lipschitz_homomorphism_fiber_function_2 N).hom_additive_disjoint_hom_lipschitz_continuity_properties_2 h0, (card_property_lipschitz_homomorphism_fiber_function_3 N s _).hom_additive_disjoint_hom_lipschitz_continuity_properties_2 h0]
  exact parts.1.field_additive_field_decomposition_admissible_set_2 B parts.2
theorem map_scalar_indicator_decomposition {I : Set ℝ} (hγ : measurable_bdd_above_condition p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    chi_extended B N s (ω • γ) = lift_to_extended_index N ω • V B γ ⊞₂ limit_delta_constant_weight N ω • linear_map_preserves_reduction B γ (frobenius_endomorphism_exists N ω s) := by
  have truncated_expression_identity : ∀ t, hom (distance_p1X_2L N s t) (ω • γ) = distance_p1X_2L N s t ω • γ := fun t => hI ▸ hom_indicator_lipschitz_homomorphism_fiber_function_2 _ (card_property_lipschitz_homomorphism_fiber_function_3 N s t).zero ω I
  have shift_base_is_origin : hom (lift_to_extended_index N) (ω • γ) = lift_to_extended_index N ω • γ := hI ▸ hom_indicator_lipschitz_homomorphism_fiber_function_2 _ (card_property_lipschitz_homomorphism_fiber_function_2 N).zero ω I
  rw [chi_extended, (structure_property_gamma N s (hγ.smul ω)).field_decompose_one_nonzero B (s := frobenius_endomorphism_exists N ω s) fun u hu μ _ => by simp [truncated_expression_identity, distance_p1X_2L, hu.symm],
    shift_base_is_origin, truncated_expression_identity, V_scales_linearly B hγ, linear_map_preserves_reduction, B.F_nnreal_smul hγ _ (one_point_map_nonzero_probabilistic_independence_bounds _)]
  simp [distance_p1X_2L]
theorem map_lipschitz_bound (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (chi_extended B N s γ) (chi_extended B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have realized_L_lipschitz : ∀ f, lipschitz_at_zero N.card f → ∀ μ ∈ Set.Ico 1 (p : ℝ), |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    fun f hf μ hμ => (hf.hom_lipschitz_in_gamma (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (structure_property_gamma N s hγ).field_lipschitz_bound B (structure_property_gamma N s hγ') (by positivity) (realized_L_lipschitz _ (card_property_lipschitz_homomorphism_fiber_function_2 N))
    fun t => realized_L_lipschitz _ (card_property_lipschitz_homomorphism_fiber_function_3 N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.is_invariant (y v))
def commutes_with_binary_op (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  map_fiber_function p N (fun v => linear_map_preserves_reduction B γ v ⊞₂ y v) s = chi_extended B N s γ ⊞₂ map_fiber_function p N y s

theorem commutes_with_binary_op_zero : commutes_with_binary_op B N s y 0 := by
  have h0 : measurable_bdd_above_condition p 0 := .const 0
  have convolution_identity_D := map_scalar_indicator_decomposition B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [_root_.zero_smul, (card_property_lipschitz_homomorphism_fiber_function_2 N).zero, delta_constant_weight_at_zero_is_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, infop_zero_right] at convolution_identity_D
  rw [commutes_with_binary_op, convolution_identity_D, midpoint_zero_left]
  exact sum_congr_left N s fun v _ => by rw [linear_map_preserves_reduction, B_F_zero_of_vanishing_on_Ico B h0 (one_point_map_nonzero_probabilistic_independence_bounds v) fun _ _ => rfl, midpoint_zero_left]
include hy
theorem commutes_with_binary_op.commutes_with_binary_op_inductive_step {I : Set ℝ} (hγ : measurable_bdd_above_condition p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : measurable_bdd_above_condition p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : commutes_with_binary_op B N s y γ') : commutes_with_binary_op B N s y (ω • γ + γ') := by
  have k_nonneg_2 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have pair_from_finset : ∀ v ∈ N, linear_map_preserves_reduction B (ω • γ + γ') v ⊞₂ y v = ω • linear_map_preserves_reduction B γ v ⊞₂ (linear_map_preserves_reduction B γ' v ⊞₂ y v) := fun v ratio_le_sum_cross => by
    have mem : ∀ β, measurable_bdd_above_condition p β → linear_map_preserves_reduction B β v ∈ special_inverse_set (sigma_dependent_set B fun _ => v) := fun β hβ =>
      (sigma_set_has_property B _).mem_2 (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [linear_map_preserves_reduction, B.indicator_add_union (hγ.smul ω) hγ' (one_point_map_nonzero_probabilistic_independence_bounds v), ← B.F_nnreal_smul hγ ω (one_point_map_nonzero_probabilistic_independence_bounds v)]
    exact special_inverse_set.shift_assoc (mem _ (hγ.smul ω)) (special_inverse_set.eval_with_bound (mem _ hγ')) (apply_twist_preserves_support (hy v ratio_le_sum_cross) _)
  have parts := additive_split_support_disjoint N s (hγ.smul ω) hγ' k_nonneg_2
  rw [commutes_with_binary_op, sum_congr_left N s pair_from_finset,
    weighted_sum_decomposition_lipschitz_homomorphism_fiber_function_2 hγ hI ω N fun v ratio_le_sum_cross => (has_nonneg_pairing hγ' hγ h0 v).box (nonneg_pairing_from_positive hγ (hy v ratio_le_sum_cross)), h,
    chi_multiplication_rule B N s (hγ.smul ω) hγ' k_nonneg_2, ← lift_to_extended_index, ← map_scalar_indicator_decomposition B N s hγ hI]
  exact (special_inverse_set.shift_assoc (parts.1.mem_2 B) (special_inverse_set.eval_with_bound (parts.2.mem_2 B))
    (apply_twist_preserves_support (B.invariant_set_is_open.fib N y s hy) _)).symm
theorem commutes_with_binary_op_step_function {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    measurable_bdd_above_condition p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      commutes_with_binary_op B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, commutes_with_binary_op_zero B N s⟩
  | succ n ih =>
    have convolution_identity_D : measurable_bdd_above_condition p ((κ ⁻¹' {n}).indicator Real.toNNReal) := measurable_bdd_above_condition.identity_is_polynomial_growth.admissible_indicator (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(convolution_identity_D.smul _).add ih.1, commutes_with_binary_op.commutes_with_binary_op_inductive_step B N s hy convolution_identity_D rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

omit hy [Fact p.Prime] in
theorem approximation_by_step_function (hγ : measurable_bdd_above_condition p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have h_delta_prime_bound : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right h_delta_prime_bound.le hμ.1
  · have pos : 0 < δ * μ := mul_pos h_delta_prime_bound (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le h_delta_prime_bound.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

theorem commutes_with_binary_op_general (hγ : measurable_bdd_above_condition p γ) : commutes_with_binary_op B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have of_target : ∀ δ : ℝ≥0, 0 < δ →
      dist (map_fiber_function p N (fun v => linear_map_preserves_reduction B γ v ⊞₂ y v) s) (chi_extended B N s γ ⊞₂ map_fiber_function p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := approximation_by_step_function hγ hδ
    obtain ⟨hγ', e⟩ := commutes_with_binary_op_step_function B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have close : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (map_fiber_function p N (fun v => linear_map_preserves_reduction B γ v ⊞₂ y v) s) (map_fiber_function p N (fun v => linear_map_preserves_reduction B γ' v ⊞₂ y v) s) ≤
        N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (distance_triangle_inequality_sum N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (shift_isometry _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact dist_bound_via_meet B hγ hγ' (one_point_map_nonzero_probabilistic_independence_bounds v) (by positivity) close
    have h₂ := (shift_isometry (chi_extended B N s γ) (map_fiber_function p N y s) (chi_extended B N s γ') (map_fiber_function p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := map_lipschitz_bound B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall of_target))

omit hy in
theorem equals_lipschitz_homomorphism_fiber_function (hγ : measurable_bdd_above_condition p γ) : map_fiber_function p N (linear_map_preserves_reduction B γ) s = chi_extended B N s γ := by
  have := commutes_with_binary_op_general B N s (y := fun _ => 0) (fun _ _ => B.invariant_set_is_open.cone.zero) hγ
  simpa only [commutes_with_binary_op, infop_zero_right, zero_map_x] using this

omit hy in
theorem basis_change_preserves_F {d d' : finsupp_zmod_p p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : admissible_data_probabilistic_independence_bounds p M, B'.m = B.m ∧
    (∀ y, B.is_invariant y → B'.is_invariant y) ∧ ∀ γ, measurable_bdd_above_condition p γ → ∀ v, B.F γ (one_point_linear_evaluation p d d' v) = linear_map_preserves_reduction B' γ v := by
  obtain ⟨φ, fin, dual⟩ := linear_independent_implies_dual_functionals _ hd
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization _ φ fin dual
  let B' : admissible_data_probabilistic_independence_bounds p M :=
    { B with φ := B.φ.comp (B.a.hom g), r_log_bound := fun ι _ S => (B.r_log_bound ι _).trans (B.a.r_log_bound g ι S) }
  have hF : ∀ γ, measurable_bdd_above_condition p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v ratio_le_sum_cross => by
    rw [F_eq_via_subtype B' hγ, F_eq_via_subtype B hγ, ← full_equivalence_data.module_map_equiv _ g v ratio_le_sum_cross]; rfl
  have hH : ∀ γ, measurable_bdd_above_condition p γ → ∀ ψ, is_nonzero_vanishing_eventually p ψ → B'.H γ ψ = B.H γ (finite_support_shift g ψ) := fun γ hγ ψ hψ => by
    rw [H_eq_via_subtype B' hγ, H_eq_via_subtype B hγ, ← full_equivalence_data.module_map_eq _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ ratio_le_sum_cross => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => ratio_le_sum_cross (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.finite_support_shift g) (by simpa using ratio_le_sum_cross)
  · have h₀ : g.1 (e p 0) = d := (hg 0).1
    have h₁ : g.1 (e p 1) = d' := (hg 1).1
    rw [linear_map_preserves_reduction, hF γ hγ _ (one_point_map_nonzero_probabilistic_independence_bounds v)]
    induction v <;> simp [one_point_linear_evaluation, one_point_to_finsupp, h₀, h₁]

end entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function
