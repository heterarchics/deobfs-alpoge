module

public import Proofs.integral_element_lattice
public import Proofs.scaled_element_support

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem h_metric_bound.finite_step_locally_constant {L : Type*} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  have fin : ((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, of_target⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.step_val_left_continuous_orthogonal_pair_lattice_steps_2 a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a - l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e : val (x.step s) = val (x.step a) := by
    by_contra ne
    exact of_target ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (valued_lattice.val_antisymm (x.anti lt.le) e.le).symm

private theorem le_of_forall_delta {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  have lim : Tendsto (fun δ : ℝ => b + C * δ) (𝓝[>] 0) (𝓝 (b + C * 0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)

namespace step_function_structure_matrix_step_filtration_foundations

def lift_step_to_const (y : M.F) (hy : (Set.range y.step).Finite) : step_function_structure_matrix_step_filtration_foundations M where
  step a := integral_element_structure.const (y.step a)
  fin := (hy.image integral_element_structure.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (integral_element_structure.const_bounded_density_zero _).1
  anti _ _ h _ := pi_submodule_mono fun _ => y.anti h
  left a := (h_metric_bound.finite_step_locally_constant hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (step_function_structure_entropy_decomposition_determinant.finite_range_implies_step_function hy).low.imp fun _ => congrArg _
  high := (step_function_structure_entropy_decomposition_determinant.finite_range_implies_step_function hy).high.imp fun _ => congrArg _

theorem lift_const_eval_eq (y : M.F) (hy) (p : K × K) : (lift_step_to_const y hy).support_pair p = y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => integral_element_structure.const_eval_eq _ p)

theorem lift_matrix_action_compat (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (lift_step_to_const y hy).truncation_submodule g hg q = pi_submodule fun _ => y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => integral_element_structure.const_theta_identity _ hg q)

variable (c : step_function_structure_matrix_step_filtration_foundations M)

theorem eval_at_nonzero_point {p : K × K} (hp : p ≠ 0) : norm_from_origin (c.support_pair p) = √(c.pairing_integral c) := by
  rw [← one_mul (c.pairing_integral c), (eval_map_scaled_one hp).cross_product_self_sq (x := c.support_pair p) fun _ => rfl, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]

theorem eval_lipschitz_bound_integral_step_evaluation_transform (z z' : M.F) (s : OnePoint K) :
    inner_product_form z (c.support_pair (embed_pair_at_index s)) - inner_product_form z' (c.support_pair (embed_pair_at_index s)) ≤ √(c.pairing_integral c) * dist z z' := by
  rw [dist_symm_normed_cone_structure z, dist_symm_normed_cone_structure z', ← c.eval_at_nonzero_point (pair_s_one_ne_zero s)]
  exact bregman_one_sided_lipschitz _ z z'

variable [Infinite K]

theorem eval_tendsto_limit (y : M.F) (hy) : Tendsto (fun s : OnePoint K => inner_product_form y (c.support_pair (embed_pair_at_index s))) cofinite
    (𝓝 ((lift_step_to_const y hy).pairing_integral c)) := by
  simpa only [lift_const_eval_eq] using (lift_step_to_const y hy).cross_product_tendsto_pairing c

theorem eval_tendsto_exists (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => inner_product_form z (c.support_pair (embed_pair_at_index s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, of_target⟩ := z.dense_finite_step_approximation (ε := ε / 4 / (√(c.pairing_integral c) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at of_target
  refine ⟨Metric.ball ((lift_step_to_const y hy).pairing_integral c) (ε / 2), ?_, fun u hu v boolean_component_weight =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu boolean_component_weight).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.eval_tendsto_limit y hy) (ε / 4) (by positivity)] with s hs
  have h₁ := c.eval_lipschitz_bound_integral_step_evaluation_transform z y s
  have h₂ := c.eval_lipschitz_bound_integral_step_evaluation_transform y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]

theorem matrix_action_limit_ineq {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => inner_product_form z (c.support_pair (embed_pair_at_index s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ inner_product_form (c.truncation_submodule g hg q) (pi_submodule fun _ => z) := by
  refine le_of_forall_delta (C := q * √(c.pairing_integral c) + norm_from_origin (c.truncation_submodule g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, of_target⟩ := z.dense_finite_step_approximation hδ
  have h₁ : r - (lift_step_to_const y hy).pairing_integral c ≤ √(c.pairing_integral c) * δ :=
    le_of_tendsto' (hr.sub (c.eval_tendsto_limit y hy)) fun s =>
      (c.eval_lipschitz_bound_integral_step_evaluation_transform z y s).trans (mul_le_mul_of_nonneg_left of_target.le (Real.sqrt_nonneg _))
  have h₂ := (matrix_action_scaled hg q).cross_product_lower_bound (c := lift_step_to_const y hy) (c' := c) (x := (lift_step_to_const y hy).truncation_submodule g hg q)
    (y := c.truncation_submodule g hg q) (fun _ => rfl) fun _ => rfl
  rw [lift_matrix_action_compat, dist_symm_normed_cone_structure] at h₂
  have sum : dist (pi_submodule fun _ : Fin q => y) (pi_submodule fun _ => z) ≤ √q * δ := by
    rw [← Real.sqrt_sq dist_nonneg, product_metric_isometry, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left of_target.le (Real.sqrt_nonneg _)
  have h₃ := (bregman_one_sided_lipschitz (c.truncation_submodule g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (norm_nonneg_normed_cone_structure_2 _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith

end step_function_structure_matrix_step_filtration_foundations
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
