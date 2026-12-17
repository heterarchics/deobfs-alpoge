module
public import Proofs.integral_element_lattice
public import Proofs.step_filtration_foundations

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem h_metric_bound.step_locally_constant_finite_range {L : Type*} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  obtain ⟨b, hb, hba⟩ := step_function_structure_entropy_decomposition_determinant.step_eventually_periodic hx a
  refine ⟨a - b, sub_pos.2 hb, fun s hs => le_antisymm ?_ (x.anti hs.2)⟩
  rw [← hba]
  exact x.anti (by linarith [hs.1])

private theorem le_of_forall_delta_le {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (h (ε / (|C| + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

omit [Field K] in
private theorem one_point_cofinite_neBot [Infinite K] : (cofinite : Filter (OnePoint K)).NeBot := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ (OnePoint.coe_injective (X := K))
  infer_instance

namespace step_function_structure_matrix_step_filtration_foundations

def const_step_function (y : M.F) (hy : (Set.range y.step).Finite) : step_function_structure_matrix_step_filtration_foundations M where
  step a := integral_element_structure.const (y.step a)
  fin := (hy.image integral_element_structure.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (integral_element_structure.const_satisfies_with_zero_limit _).1
  anti _ _ h _ := pi_map_mono fun _ => y.anti h
  left a := (h_metric_bound.step_locally_constant_finite_range hy a).imp fun _ h => h.imp_right fun h s hs => by rw [h s hs]
  low := (step_function_structure_entropy_decomposition_determinant.finite_range_step_has_bounded_variation hy).elim fun R hR => ⟨-(R : ℝ), by rw [hR.low _ le_rfl]⟩
  high := (step_function_structure_entropy_decomposition_determinant.finite_range_step_has_bounded_variation hy).elim fun R hR => ⟨(R : ℝ) + 1, by rw [hR.high _ (by linarith)]⟩

theorem const_step_function_eval_id (y : M.F) (hy) (p : K × K) : (const_step_function y hy).support_pair p = y :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun a => (step_function_props.step_eval_eq _ a).trans (integral_element_structure.const_eq_set _ _)

theorem matrix_transform_action_on_constant (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const_step_function y hy).truncation_submodule g hg q = pi_submodule fun _ => y :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun a =>
    (step_function_props.step_eval_eq _ a).trans ((integral_element_structure.const_theta_identity _ hg q).trans (step_function_props.step_eval_eq (pi_map_step_mem _) a).symm)

variable (c : step_function_structure_matrix_step_filtration_foundations M)

theorem norm_of_nonzero_pair_eq_sqrt {p : K × K} (hp : p ≠ 0) : norm_from_origin (c.support_pair p) = √(c.pairing_integral c) := by
  have h := (linear_form_mono (M := M) hp).pairing_self_distance_squared (c := c) (x := c.support_pair p) fun a => by
    rw [step_function_structure_matrix_step_filtration_foundations.support_pair, step_function_props.step_eval_eq]
  rw [← one_mul (c.pairing_integral c), h, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]

theorem lipschitz_bound_via_sqrt (z z' : M.F) (s : OnePoint K) :
    inner_product_form z (c.support_pair (def_height_bounds_and_constructions_3 s)) - inner_product_form z' (c.support_pair (def_height_bounds_and_constructions_3 s)) ≤ √(c.pairing_integral c) * dist z z' := by
  rw [inner_symm_normed_cone_structure z, inner_symm_normed_cone_structure z', ← c.norm_of_nonzero_pair_eq_sqrt (one_point_coord_nonzero s)]
  exact inner_lipschitz_in_second_arg _ _ _

variable [Infinite K]

theorem tendsto_cofinite_to_limit (y : M.F) (hy) : Tendsto (fun s : OnePoint K => inner_product_form y (c.support_pair (def_height_bounds_and_constructions_3 s))) cofinite
    (𝓝 ((const_step_function y hy).pairing_integral c)) :=
  (step_function_structure_matrix_step_filtration_foundations.pairing_tendsto_distance (const_step_function y hy) c).congr fun s => by rw [const_step_function_eval_id]

theorem exists_limit_on_cofinite (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => inner_product_form z (c.support_pair (def_height_bounds_and_constructions_3 s))) cofinite (𝓝 r) := by
  have := one_point_cofinite_neBot (K := K)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  have hC : 0 < √(c.pairing_integral c) + 1 := by positivity
  obtain ⟨y, -, hy, -, d⟩ := step_function_structure_entropy_decomposition_determinant.finite_step_dense_approximation z (div_pos (div_pos hε four_pos) hC)
  rw [lt_div_iff₀ hC] at d
  have close : ∀ s, |inner_product_form z (c.support_pair (def_height_bounds_and_constructions_3 s)) - inner_product_form y (c.support_pair (def_height_bounds_and_constructions_3 s))| < ε / 4 := fun s =>
    (abs_sub_le_iff.2 ⟨c.lipschitz_bound_via_sqrt z y s, dist_comm z y ▸ c.lipschitz_bound_via_sqrt y z s⟩).trans_lt
      (by nlinarith [dist_nonneg (x := z) (y := y), Real.sqrt_nonneg (c.pairing_integral c)])
  refine ⟨_, image_mem_map ((c.tendsto_cofinite_to_limit y hy).eventually
    (Metric.ball_mem_nhds _ (div_pos hε four_pos))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hs hs'
  have h₁ := close s
  have h₂ := close s'
  show |inner_product_form z (c.support_pair (def_height_bounds_and_constructions_3 s)) - inner_product_form z (c.support_pair (def_height_bounds_and_constructions_3 s'))| < ε
  rw [abs_lt] at h₁ h₂ hs hs' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hs.1, hs.2, hs'.1, hs'.2]

theorem scaled_limit_bound {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => inner_product_form z (c.support_pair (def_height_bounds_and_constructions_3 s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ inner_product_form (c.truncation_submodule g hg q) (pi_submodule fun _ => z) := by
  have := one_point_cofinite_neBot (K := K)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hC : 0 ≤ (q : ℝ) * √(c.pairing_integral c) + norm_from_origin (c.truncation_submodule g hg q) * √q :=
    add_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (mul_nonneg (norm_nonneg_normed_cone_structure_3 _) (Real.sqrt_nonneg _))
  refine le_of_forall_delta_le (C := (q : ℝ) * √(c.pairing_integral c) + norm_from_origin (c.truncation_submodule g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, -, hy, -, d⟩ := step_function_structure_entropy_decomposition_determinant.finite_step_dense_approximation z hδ
  have e₀ := (matrix_transform_mono hg q).pairing_lower_bound (c := const_step_function y hy) (c' := c)
    (x := pi_submodule fun _ : Fin q => y) (y := c.truncation_submodule g hg q) (fun a => by rw [← matrix_transform_action_on_constant y hy hg q, step_function_structure_matrix_step_filtration_foundations.truncation_submodule, step_function_props.step_eval_eq])
    (fun a => by rw [step_function_structure_matrix_step_filtration_foundations.truncation_submodule, step_function_props.step_eval_eq])
  rw [inner_symm_normed_cone_structure] at e₀
  have e₁ := mul_le_mul_of_nonneg_left
    (le_of_tendsto' (hr.sub (c.tendsto_cofinite_to_limit y hy)) fun s => c.lipschitz_bound_via_sqrt z y s) hq
  have shifted_val_difference : dist (pi_submodule fun _ : Fin q => y) (pi_submodule fun _ => z) = √q * dist z y := by
    rw [← Real.sqrt_sq dist_nonneg, pi_map_dist_sq_eq_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul hq, Real.sqrt_sq dist_nonneg, dist_comm]
  have e₂ := inner_lipschitz_in_second_arg (c.truncation_submodule g hg q) (pi_submodule fun _ : Fin q => y) (pi_submodule fun _ => z)
  rw [shifted_val_difference] at e₂
  have e₃ := mul_le_mul_of_nonneg_left d.le hC
  nlinarith

end step_function_structure_matrix_step_filtration_foundations
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
