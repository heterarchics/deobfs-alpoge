module

public import Proofs.witness_valuation_weight
public import Proofs.measure_total_variation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

theorem place_type_measure_minkowski_constructions.valid_encoding_structure_conditional_midpoint_protocol.log_u_over_J_tends_to_depth_measure_minkowski_constructions_2 {R : ultrafilter_growth_data} {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.tendsto_log_approximation.1

theorem place_type_measure_minkowski_constructions.valid_encoding_structure_conditional_midpoint_protocol.log_u_eventually_positive_measure_minkowski_constructions_2 {R : ultrafilter_growth_data} {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

theorem lam_tends_to_atTop_witness_weighted_valuation_3 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.lam_tendsto_at_top_asymptotic_bounds_and_scaling).mono_left R.hU

theorem lam_and_J_eventually_ge_one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.lam_tends_to_atTop_witness_weighted_valuation_3.eventually_ge_atTop 1).and (R.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1)

theorem replace_J_with_log_u {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.log_u_over_J_tends_to_depth_measure_minkowski_constructions_2.mul hf).congr' ?_
  filter_upwards [h.log_u_eventually_positive_measure_minkowski_constructions_2, S.lam_and_J_eventually_ge_one] with i hu ⟨h₁, h₂⟩
  field_simp

theorem replace_log_u_with_J {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.log_u_over_J_tends_to_depth_measure_minkowski_constructions_2 hd.ne').congr' ?_
  filter_upwards [h.log_u_eventually_positive_measure_minkowski_constructions_2, S.lam_and_J_eventually_ge_one] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem homogeneous_eval_membership_relation.tendsto_scaled_seq_to_value {x : S.X} {y} (h : S.homogeneous_eval_membership_relation y x.1) :
    Tendsto (fun i => normed_smul_metric_space.norm_from_origin (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (norm_from_origin x)) := (homogeneous_eval_membership_relation.tendsto_evaluation_at_limit h).1

theorem homogeneous_eval_membership_relation.tendsto_scaled_dist_to_dist {x z : S.X} {y y'} (h : S.homogeneous_eval_membership_relation y x.1) (h' : S.homogeneous_eval_membership_relation y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := homogeneous_eval_membership_relation.distance_tendsto h h'

theorem exists_approximation_bounded {a : ℝ≥0} {x : S.X} (hx : x ∈ S.cauchy_bounded_distance a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.homogeneous_eval_membership_relation y x.1 ∧ S.ht y = S.D x ∧ ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.depth_witness_with_bound (a := c) (x := x) (specialized_witness_weighted_valuation_3.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this

theorem in_ball_2a (a : ℝ≥0) (x : S.X) : S.truncate_step a x ∈ S.cauchy_bounded_distance (2 * a) := S.scaled_rep_in_bounded_set a x.1 x.2

namespace embedding_data_witness_weighted_valuation_2.entropy_admissibility
variable {v : S.embedding_data_witness_weighted_valuation_2} (h : v.entropy_admissibility)
include h

theorem zero_left_indexed_family_kernel (p : v.B) : v.eval_right_branch 0 p = 0 := by
  simpa [normed_lattice_class.zero_smul'] using h.b_scalar_linearity 0 0 p

theorem lipschitz_bound_eval_right_branch_continuity_2 (x y : S.X) (p q : v.B) :
    v.eval_right_branch x p - v.eval_right_branch y q ≤ dist x y * dist p (v.ν 0) + norm_from_origin y * dist p q := by
  have h₁ := h.bilinear_form_difference_bound_restricted_product_l2_action x y p (v.ν 0)
  have h₂ := h.bilinear_form_difference_bound_restricted_product_l2_action y 0 p q
  rw [h.b_at_zero_is_zero_restricted_product_l2_action, h.b_at_zero_is_zero_restricted_product_l2_action] at h₁
  rw [h.zero_left_indexed_family_kernel, h.zero_left_indexed_family_kernel] at h₂
  rw [norm_from_origin]
  linarith

theorem continuous_in_both_args {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.eval_right_branch (x a) (p a)) l (𝓝 (v.eval_right_branch x₀ p₀)) := by
  have standard_derivative_on_ratfunc := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (standard_derivative_on_ratfunc.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (norm_from_origin x₀))
  have low := (standard_derivative_on_ratfunc.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.eval_right_branch x₀ p₀))
    (by simpa using up.const_add (v.eval_right_branch x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.lipschitz_bound_eval_right_branch_continuity_2 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), norm_from_origin] at this
    linarith
  · linarith [h.lipschitz_bound_eval_right_branch_continuity_2 (x a) x₀ (p a) p₀]

theorem nu_map_is_continuous : Continuous v.ν :=
  (LipschitzWith.mk_one h.lipschitz_2).continuous

theorem tendsto_scaled (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.eval_right_branch (S.truncate_step a y) (v.ν (ξ • S.truncate_step a z))) atTop (𝓝 (v.eval_right_branch y (v.ν (ξ • z)))) :=
  h.continuous_in_both_args (S.flow_tendsto_to_point y) ((h.nu_map_is_continuous.tendsto _).comp
    ((normed_lattice_class.scalar_mult_continuous.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.flow_tendsto_to_point z))))
end embedding_data_witness_weighted_valuation_2.entropy_admissibility
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
