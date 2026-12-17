module

public import Proofs.step_function_energy_density
public import Proofs.step_integral_convergence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace integral_element_structure
theorem basis_leq_const_top (𝔟 : integral_element_structure M) : 𝔟 ≤ const ⊤ := fun e => le_top.trans (const_top_eval e).ge
theorem const_bot_leq_basis (𝔟 : integral_element_structure M) : const ⊥ ≤ 𝔟 := fun e => (const_bot_eval e).le.trans bot_le
theorem meet_le_left_filtration_winding_number_lattice_2 (𝔟 approx_extension_2 : integral_element_structure M) : 𝔟.combine_x approx_extension_2 ≤ 𝔟 := fun _ => inf_le_left
theorem meet_le_right_filtration_winding_number_lattice_2 (𝔟 approx_extension_2 : integral_element_structure M) : 𝔟.combine_x approx_extension_2 ≤ approx_extension_2 := fun _ => inf_le_right
theorem meet_of_le_left {𝔟 approx_extension_2 : integral_element_structure M} (h : 𝔟 ≤ approx_extension_2) : 𝔟.combine_x approx_extension_2 = 𝔟 := integral_element_structure.ext (funext fun e => inf_eq_left.2 (h e))
theorem meet_of_le_right {𝔟 approx_extension_2 : integral_element_structure M} (h : approx_extension_2 ≤ 𝔟) : 𝔟.combine_x approx_extension_2 = approx_extension_2 :=
  integral_element_structure.ext (funext fun e => inf_eq_right.2 (h e))
theorem const_bot_sub_unit_eq_zero : (const (⊥ : M.Sub Unit)).rank_in_subset = 0 := by rw [const_growth_rate, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
end integral_element_structure

namespace step_function_structure_matrix_step_filtration_foundations
variable (c c' : step_function_structure_matrix_step_filtration_foundations M)

def linear_map_preserves_reduction (χ : integral_element_structure M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (integral_element_structure.const ⊤) else 0)

theorem integral_step_integrable {χ : integral_element_structure M → ℝ} (h₀ : χ (integral_element_structure.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (integral_element_structure.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_step_minus_indicator_entropy_decomposition_determinant c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => (integral_element_structure.basis_leq_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (integral_element_structure.const_bot_leq_basis _)) χ h₀

theorem integral_step_congr {χ χ' : integral_element_structure M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.linear_map_preserves_reduction χ = c.linear_map_preserves_reduction χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [linear_map_preserves_reduction, ← hlo, h]

theorem integral_step_zero_fn {χ : integral_element_structure M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.linear_map_preserves_reduction χ = 0 := by simp [linear_map_preserves_reduction, h]

theorem integral_step_monotone {χ χ' : integral_element_structure M → ℝ} (h₀ : χ (integral_element_structure.const ⊥) = 0) (h₀' : χ' (integral_element_structure.const ⊥) = 0)
    (top : χ (integral_element_structure.const ⊤) = χ' (integral_element_structure.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) : c.linear_map_preserves_reduction χ ≤ c.linear_map_preserves_reduction χ' :=
  integral_mono (c.integral_step_integrable h₀) (c.integral_step_integrable h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _

theorem integral_step_smul (r : ℝ) (χ : integral_element_structure M → ℝ) : r * c.linear_map_preserves_reduction χ = c.linear_map_preserves_reduction fun 𝔟 => r * χ 𝔟 := by
  simp only [linear_map_preserves_reduction, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

open Classical in
theorem integral_step_decompose {χ : integral_element_structure M → ℝ} (h₀ : χ (integral_element_structure.const ⊥) = 0) :
    c.linear_map_preserves_reduction χ = ∑ S ∈ c.fin.toFinset, χ S * c.linear_map_preserves_reduction fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split : ∀ a, ∑ S ∈ c.fin.toFinset, χ S * (if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [integral_step_smul]
  simp only [linear_map_preserves_reduction]
  rw [← integral_finsetSum _ fun S _ => c.integral_step_integrable (χ := fun 𝔟 => χ S * if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]

theorem integral_step_tendsto {ι : Type*} {l : Filter ι} {χ : ι → integral_element_structure M → ℝ} {χ₀ : integral_element_structure M → ℝ}
    (h₀ : ∀ i, χ i (integral_element_structure.const ⊥) = 0) (h₀' : χ₀ (integral_element_structure.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.linear_map_preserves_reduction (χ i)) l (𝓝 (c.linear_map_preserves_reduction χ₀)) := by
  simp only [fun i => c.integral_step_decompose (h₀ i), c.integral_step_decompose h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a

theorem const_top_action_eq_val {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (integral_element_structure.const ⊤).congruence_bound g z = z.step_mean) :
    c.congruence_bound g z = c.linear_map_preserves_reduction (·.congruence_bound g z) := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

def pairing_integral : ℝ := c.linear_map_preserves_reduction fun 𝔟 => c'.linear_map_preserves_reduction fun approx_extension_2 => (𝔟.combine_x approx_extension_2).rank_in_subset
end step_function_structure_matrix_step_filtration_foundations

structure scaled_monotone_map {L : Type*} [valued_complete_lattice L] (f : integral_element_structure M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (integral_element_structure.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.rank_in_subset

theorem eval_map_scaled_one {p : K × K} (hp : p ≠ 0) : scaled_monotone_map (fun 𝔟 : integral_element_structure M => 𝔟.ef p) 1 :=
  ⟨fun _ _ h => integral_element_structure.valuation_monotone_in_basis h p, integral_element_structure.const_eval_eq _ p, fun 𝔟 => (𝔟.pointwise_equals_global_limit hp).trans (one_mul _).symm⟩

theorem matrix_action_scaled {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    scaled_monotone_map (fun 𝔟 : integral_element_structure M => 𝔟.taylor_series_at g q) q :=
  ⟨fun _ _ h => integral_element_structure.lattice_monotone_in_bound h g q, (integral_element_structure.const_theta_identity _ hg q).trans pi_submodule_top_eq_top, fun 𝔟 => 𝔟.basis_map_formula hg q⟩

namespace scaled_monotone_map
variable {L : Type*} [valued_complete_lattice L] {f : integral_element_structure M → L} {q : ℝ} (h : scaled_monotone_map f q) {c c' : step_function_structure_matrix_step_filtration_foundations M} {x y : step_function_structure_entropy_decomposition_determinant L}
include h

theorem meet_val_lower_bound (𝔟 approx_extension_2 : integral_element_structure M) : q * (𝔟.combine_x approx_extension_2).rank_in_subset ≤ val (f 𝔟 ⊓ f approx_extension_2) :=
  h.val_eq _ ▸ step_function_structure_entropy_decomposition_determinant.val_monotone_modular_lattice_metric_2 (le_inf (h.mono (𝔟.meet_le_left_filtration_winding_number_lattice_2 approx_extension_2)) (h.mono (𝔟.meet_le_right_filtration_winding_number_lattice_2 approx_extension_2)))

theorem meet_val_eq_of_le_meet_val_cross_product_pairing_2 {𝔟 approx_extension_2 : integral_element_structure M} (le : 𝔟 ≤ approx_extension_2) : q * (𝔟.combine_x approx_extension_2).rank_in_subset = val (f 𝔟 ⊓ f approx_extension_2) := by
  rw [integral_element_structure.meet_of_le_left le, inf_eq_left.2 (h.mono le), h.val_eq]

theorem meet_val_eq_of_ge_meet_val_cross_product_pairing_2 {𝔟 approx_extension_2 : integral_element_structure M} (le : approx_extension_2 ≤ 𝔟) : q * (𝔟.combine_x approx_extension_2).rank_in_subset = val (f 𝔟 ⊓ f approx_extension_2) := by
  rw [integral_element_structure.meet_of_le_right le, inf_eq_right.2 (h.mono le), h.val_eq]

theorem app_bot : f (integral_element_structure.const ⊥) = ⊥ := valued_complete_lattice.val_nonpos_eq_bot (by rw [h.val_eq, integral_element_structure.const_bot_sub_unit_eq_zero, mul_zero])

theorem bot_meet_val_zero (S : L) : val (f (integral_element_structure.const ⊥) ⊓ S) = 0 := by rw [h.app_bot, bot_inf_eq, valued_complete_lattice.val_bot]
theorem meet_bot_val_zero (S : L) : val (S ⊓ f (integral_element_structure.const ⊥)) = 0 := by rw [inf_comm, h.bot_meet_val_zero]

theorem cross_one_side (hx : ∀ a, x.step a = f (c.step a)) (y : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form x y = c.linear_map_preserves_reduction fun 𝔟 => inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (f 𝔟)) y := by
  simp only [step_function_structure_entropy_decomposition_determinant.bilinear_form_integral_formula x, step_function_structure_matrix_step_filtration_foundations.linear_map_preserves_reduction, hx, h.top, step_function_structure_entropy_decomposition_determinant.inner_top_eq]

theorem cross_product_double_integral (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    inner_product_form x y = c.linear_map_preserves_reduction fun 𝔟 => c'.linear_map_preserves_reduction fun approx_extension_2 => val (f 𝔟 ⊓ f approx_extension_2) := by
  rw [h.cross_one_side hx]
  refine congrArg _ (funext fun 𝔟 => ?_)
  simp only [dist_symm_normed_cone_structure _ y, h.cross_one_side hy, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_comm (f 𝔟)]

theorem cross_product_lower_bound (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.pairing_integral c' ≤ inner_product_form x y := by
  have bot := fun 𝔟 => (h.meet_val_eq_of_ge_meet_val_cross_product_pairing_2 (integral_element_structure.const_bot_leq_basis 𝔟)).trans (h.meet_bot_val_zero _)
  have bot' := fun 𝔟 => (h.meet_val_eq_of_le_meet_val_cross_product_pairing_2 (integral_element_structure.const_bot_leq_basis 𝔟)).trans (h.bot_meet_val_zero _)
  simp only [h.cross_product_double_integral hx hy, step_function_structure_matrix_step_filtration_foundations.pairing_integral, step_function_structure_matrix_step_filtration_foundations.integral_step_smul]
  exact c.integral_step_monotone (c'.integral_step_zero_fn bot') (c'.integral_step_zero_fn fun _ => h.bot_meet_val_zero _)
    (c'.integral_step_congr fun _ => h.meet_val_eq_of_ge_meet_val_cross_product_pairing_2 (integral_element_structure.basis_leq_const_top _)) fun a =>
      c'.integral_step_monotone (bot _) (h.meet_bot_val_zero _) (h.meet_val_eq_of_le_meet_val_cross_product_pairing_2 (integral_element_structure.basis_leq_const_top _)) fun _ => h.meet_val_lower_bound _ _

theorem cross_product_self_sq (hx : ∀ a, x.step a = f (c.step a)) : q * c.pairing_integral c = norm_from_origin x ^ 2 := by
  simp only [← dist_self_eq_norm_sq, h.cross_product_double_integral hx hx, step_function_structure_matrix_step_filtration_foundations.pairing_integral, step_function_structure_matrix_step_filtration_foundations.integral_step_smul]
  refine c.integral_step_congr fun a => c.integral_step_congr fun b => ?_
  rcases le_total a b with le | le
  exacts [h.meet_val_eq_of_ge_meet_val_cross_product_pairing_2 (c.anti le), h.meet_val_eq_of_le_meet_val_cross_product_pairing_2 (c.anti le)]
end scaled_monotone_map

theorem step_function_structure_matrix_step_filtration_foundations.cross_product_tendsto_pairing [Infinite K] (c c' : step_function_structure_matrix_step_filtration_foundations M) :
    Tendsto (fun s : OnePoint K => inner_product_form (c.ef (frame_point_map s)) (c'.ef (frame_point_map s))) cofinite (𝓝 (c.pairing_integral c')) := by
  have read := fun s => eval_map_scaled_one (M := M) (pair_s_one_ne_zero s)
  simp only [fun s => (read s).cross_product_double_integral (c := c) (c' := c') (x := c.ef (frame_point_map s)) (y := c'.ef (frame_point_map s))
    (fun _ => rfl) fun _ => rfl]
  refine c.integral_step_tendsto (fun s => c'.integral_step_zero_fn fun _ => (read s).bot_meet_val_zero _) (c'.integral_step_zero_fn fun 𝔟 => ?_) fun a =>
    c'.integral_step_tendsto (fun s => (read s).meet_bot_val_zero _) ?_ fun b => integral_element_structure.tendsto_inf_of_pair (c.deg a) (c'.deg b)
  · rw [integral_element_structure.meet_of_le_left (integral_element_structure.const_bot_leq_basis _), integral_element_structure.const_bot_sub_unit_eq_zero]
  · rw [integral_element_structure.meet_of_le_right (integral_element_structure.const_bot_leq_basis _), integral_element_structure.const_bot_sub_unit_eq_zero]

theorem tendsto_f_of_s_one {F : K × K → ℝ} {r : ℝ} (h : Tendsto (fun s : OnePoint K => F (frame_point_map s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem step_function_structure_matrix_step_filtration_foundations.equiv_relation_coincides_with_eqv_on_infinite [Infinite K] (c c' : step_function_structure_matrix_step_filtration_foundations M) : c.cofinite_limit_distance c' = c.pairing_integral c' :=
  (tendsto_f_of_s_one (F := fun p => inner_product_form (c.ef p) (c'.ef p)) (c.cross_product_tendsto_pairing c')).limUnder_eq

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
