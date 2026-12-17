module
public import Proofs.step_function_subunit
public import Proofs.path_integral_convergence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace integral_element_structure
theorem const_le_top (𝔟 : integral_element_structure M) : 𝔟 ≤ const ⊤ := le_iff_forall_b_le.2 fun e => by rw [const_top_eval]; exact le_top
theorem bot_le_const (𝔟 : integral_element_structure M) : const ⊥ ≤ 𝔟 := le_iff_forall_b_le.2 fun e => by rw [const_bot_eval_is_bot]; exact bot_le
theorem meet_le_left_filtration_winding_number_lattice_3 (𝔟 approx_extension : integral_element_structure M) : 𝔟.good_map_inter approx_extension ≤ 𝔟 := le_iff_forall_b_le.2 fun _ => inf_le_left
theorem meet_le_right_filtration_winding_number_lattice_3 (𝔟 approx_extension : integral_element_structure M) : 𝔟.good_map_inter approx_extension ≤ approx_extension := le_iff_forall_b_le.2 fun _ => inf_le_right
theorem meet_of_le_eq_left {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) : 𝔟.good_map_inter approx_extension = 𝔟 :=
  le_antisymm (meet_le_left_filtration_winding_number_lattice_3 _ _) (le_iff_forall_b_le.2 fun e => le_inf le_rfl (le_iff_forall_b_le.1 h e))
theorem meet_of_le_eq_right {𝔟 approx_extension : integral_element_structure M} (h : approx_extension ≤ 𝔟) : 𝔟.good_map_inter approx_extension = approx_extension :=
  le_antisymm (meet_le_right_filtration_winding_number_lattice_3 _ _) (le_iff_forall_b_le.2 fun e => le_inf (le_iff_forall_b_le.1 h e) le_rfl)
theorem const_bot_sub_unit_eq_zero : (const (⊥ : M.Sub Unit)).rank_in_subset = 0 := by rw [const_step_size_eq_norm_S, finite_strict_complete_distance.rank_bot_zero]
end integral_element_structure

namespace step_function_structure_matrix_step_filtration_foundations
variable (c c' : step_function_structure_matrix_step_filtration_foundations M)

def linear_combination_of_evaluations (χ : integral_element_structure M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (integral_element_structure.const ⊤) else 0)

private theorem two_element_finset :
    (∃ a₀, ∀ a ≤ a₀, c.step a = integral_element_structure.const ⊤) ∧ ∃ a₁, ∀ a ≥ a₁, c.step a = integral_element_structure.const ⊥ := by
  obtain ⟨⟨a₀, h⟩, a₁, h'⟩ := And.intro c.low c.high
  exact ⟨⟨a₀, fun a ha => le_antisymm (integral_element_structure.const_le_top _) (h ▸ c.anti ha)⟩,
    a₁, fun a ha => le_antisymm (h' ▸ c.anti ha) (integral_element_structure.bot_le_const _)⟩

theorem integrable_step_minus_indicator_integral_step_evaluation_transform {χ : integral_element_structure M → ℝ} (h₀ : χ (integral_element_structure.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (integral_element_structure.const ⊤) else 0 := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := c.two_element_finset
  exact integrable_step_minus_boundary_correction c.anti c.fin hlo hhi χ h₀

theorem integral_congr_step {χ χ' : integral_element_structure M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.linear_combination_of_evaluations χ = c.linear_combination_of_evaluations χ' := by
  obtain ⟨a₀, h₀⟩ := c.low
  have ht : χ (integral_element_structure.const ⊤) = χ' (integral_element_structure.const ⊤) := by rw [← h₀]; exact h a₀
  simp only [linear_combination_of_evaluations, h, ht]

theorem base_zero_as {χ : integral_element_structure M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.linear_combination_of_evaluations χ = 0 := by simp [linear_combination_of_evaluations, h]

theorem integral_mono_integral_step_evaluation_transform {χ χ' : integral_element_structure M → ℝ} (h₀ : χ (integral_element_structure.const ⊥) = 0) (h₀' : χ' (integral_element_structure.const ⊥) = 0)
    (top : χ (integral_element_structure.const ⊤) = χ' (integral_element_structure.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) :
    c.linear_combination_of_evaluations χ ≤ c.linear_combination_of_evaluations χ' :=
  integral_mono (c.integrable_step_minus_indicator_integral_step_evaluation_transform h₀) (c.integrable_step_minus_indicator_integral_step_evaluation_transform h₀') fun a => by
    rw [top]
    exact sub_le_sub_right (h a) _

theorem integral_step_smul (r : ℝ) (χ : integral_element_structure M → ℝ) : r * c.linear_combination_of_evaluations χ = c.linear_combination_of_evaluations fun 𝔟 => r * χ 𝔟 := by
  simp only [linear_combination_of_evaluations, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

private theorem eval_zero_one_eq_sum {ι : Type*} (s : Finset ι) {χ : ι → integral_element_structure M → ℝ}
    (h₀ : ∀ i, χ i (integral_element_structure.const ⊥) = 0) : c.linear_combination_of_evaluations (fun 𝔟 => ∑ i ∈ s, χ i 𝔟) = ∑ i ∈ s, c.linear_combination_of_evaluations (χ i) := by
  simp only [linear_combination_of_evaluations]
  rw [← integral_finsetSum s fun i _ => c.integrable_step_minus_indicator_integral_step_evaluation_transform (h₀ i)]
  congr 1; funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

open Classical in
theorem integral_expand_basis {χ : integral_element_structure M → ℝ} (h₀ : χ (integral_element_structure.const ⊥) = 0) :
    c.linear_combination_of_evaluations χ = ∑ S ∈ c.fin.toFinset, χ S * c.linear_combination_of_evaluations fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have z : ∀ S, (fun S 𝔟 => χ S * if 𝔟 = S then (1 : ℝ) else 0) S (integral_element_structure.const ⊥) = 0 := fun S => by
    by_cases hS : integral_element_structure.const ⊥ = S
    · simp [← hS, h₀]
    · simp [hS]
  simp only [c.integral_step_smul]
  rw [← c.eval_zero_one_eq_sum _ z]
  exact c.integral_congr_step fun a => by simp [mul_ite, Finset.sum_ite_eq]

theorem integral_tendsto {ι : Type*} {l : Filter ι} {χ : ι → integral_element_structure M → ℝ} {χ₀ : integral_element_structure M → ℝ}
    (h₀ : ∀ i, χ i (integral_element_structure.const ⊥) = 0) (h₀' : χ₀ (integral_element_structure.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.linear_combination_of_evaluations (χ i)) l (𝓝 (c.linear_combination_of_evaluations χ₀)) := by
  rw [c.integral_expand_basis h₀']
  refine (tendsto_finsetSum _ fun S hS => ?_).congr fun i => (c.integral_expand_basis (h₀ i)).symm
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact (lim a).mul_const _

theorem integral_matrix_action_eq {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (integral_element_structure.const ⊤).derivation_image g z = z.step_mean) :
    c.derivation_image g z = c.linear_combination_of_evaluations (·.derivation_image g z) := by
  rw [show c.derivation_image g z = ∫ a, ((c.step a).derivation_image g z - if a < 0 then z.step_mean else 0) from rfl]
  simp only [linear_combination_of_evaluations, top]
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
  rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.1 ha) with h | h <;> simp [h, h.le, h.not_gt, h.not_ge]

def pairing_integral : ℝ := c.linear_combination_of_evaluations fun 𝔟 => c'.linear_combination_of_evaluations fun approx_extension => (𝔟.good_map_inter approx_extension).rank_in_subset
end step_function_structure_matrix_step_filtration_foundations

structure scaled_monotone_map {L : Type*} [valued_complete_lattice L] (f : integral_element_structure M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (integral_element_structure.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.rank_in_subset

theorem linear_form_mono {p : K × K} (hp : p ≠ 0) : scaled_monotone_map (fun 𝔟 : integral_element_structure M => 𝔟.box_sum_over_finite_set p) 1 where
  mono _ _ h := integral_element_structure.monotone_in_height_filtration_winding_number_lattice h p
  top := integral_element_structure.const_eq_set ⊤ p
  val_eq 𝔟 := (𝔟.norm_of_eq_step_size hp).trans (one_mul _).symm

theorem matrix_transform_mono {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    scaled_monotone_map (fun 𝔟 : integral_element_structure M => 𝔟.cons_vector g q) q where
  mono _ _ h := integral_element_structure.monotone_in_lattice_order h g q
  top := by rw [integral_element_structure.const_theta_identity ⊤ hg, pi_map_top]
  val_eq 𝔟 := 𝔟.degree_of_group_action hg q

namespace scaled_monotone_map
variable {L : Type*} [valued_complete_lattice L] {f : integral_element_structure M → L} {q : ℝ} (h : scaled_monotone_map f q) {c c' : step_function_structure_matrix_step_filtration_foundations M} {x y : step_function_structure_entropy_decomposition_determinant L}
include h

theorem meet_val_bound (𝔟 approx_extension : integral_element_structure M) : q * (𝔟.good_map_inter approx_extension).rank_in_subset ≤ val (f 𝔟 ⊓ f approx_extension) := by
  rw [← h.val_eq]
  exact valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_inf (h.mono (integral_element_structure.meet_le_left_filtration_winding_number_lattice_3 _ _)) (h.mono (integral_element_structure.meet_le_right_filtration_winding_number_lattice_3 _ _)))
theorem meet_val_eq_of_le_meet_val_cross_product_pairing_3 {𝔟 approx_extension : integral_element_structure M} (le : 𝔟 ≤ approx_extension) :
    q * (𝔟.good_map_inter approx_extension).rank_in_subset = val (f 𝔟 ⊓ f approx_extension) := by
  rw [integral_element_structure.meet_of_le_eq_left le, inf_eq_left.2 (h.mono le), h.val_eq]
theorem meet_val_eq_of_ge_meet_val_cross_product_pairing_3 {𝔟 approx_extension : integral_element_structure M} (le : approx_extension ≤ 𝔟) :
    q * (𝔟.good_map_inter approx_extension).rank_in_subset = val (f 𝔟 ⊓ f approx_extension) := by
  rw [integral_element_structure.meet_of_le_eq_right le, inf_eq_right.2 (h.mono le), h.val_eq]
theorem bot_2 : f (integral_element_structure.const ⊥) = ⊥ :=
  valued_complete_lattice.nonpositive_implies_bot (le_of_eq (by rw [h.val_eq, integral_element_structure.const_bot_sub_unit_eq_zero, mul_zero]))
theorem bot_meet_val_zero (S : L) : val (f (integral_element_structure.const ⊥) ⊓ S) = 0 := by rw [h.bot_2, bot_inf_eq, valued_complete_lattice.val_bot]
theorem inf_f_bot_val_zero (S : L) : val (S ⊓ f (integral_element_structure.const ⊥)) = 0 := by rw [h.bot_2, inf_bot_eq, valued_complete_lattice.val_bot]

theorem pairing_step_factorization (hx : ∀ a, x.step a = f (c.step a)) (y : step_function_structure_entropy_decomposition_determinant L) :
    fin_sum_inclusion x y = c.linear_combination_of_evaluations fun 𝔟 => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (f 𝔟)) y := by
  rw [step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps]
  simp only [step_function_structure_matrix_step_filtration_foundations.linear_combination_of_evaluations, hx, h.top, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]

theorem pairing_double_factorization (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    fin_sum_inclusion x y = c.linear_combination_of_evaluations fun 𝔟 => c'.linear_combination_of_evaluations fun approx_extension => val (f 𝔟 ⊓ f approx_extension) := by
  rw [h.pairing_step_factorization hx]
  congr 1; funext 𝔟
  rw [step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set]
  simp only [step_function_structure_matrix_step_filtration_foundations.linear_combination_of_evaluations, hy, h.top, inf_top_eq]

theorem pairing_lower_bound (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.pairing_integral c' ≤ fin_sum_inclusion x y := by
  rw [h.pairing_double_factorization hx hy, step_function_structure_matrix_step_filtration_foundations.pairing_integral]
  simp only [c.integral_step_smul, c'.integral_step_smul]
  refine c.integral_mono_integral_step_evaluation_transform (c'.base_zero_as fun _ => ?_) (c'.base_zero_as fun _ => h.bot_meet_val_zero _)
    (c'.integral_congr_step fun _ => h.meet_val_eq_of_ge_meet_val_cross_product_pairing_3 (integral_element_structure.const_le_top _)) fun a => ?_
  · rw [integral_element_structure.meet_of_le_eq_left (integral_element_structure.bot_le_const _), integral_element_structure.const_bot_sub_unit_eq_zero, mul_zero]
  refine c'.integral_mono_integral_step_evaluation_transform ?_ (h.inf_f_bot_val_zero _) (h.meet_val_eq_of_le_meet_val_cross_product_pairing_3 (integral_element_structure.const_le_top _)) fun _ => h.meet_val_bound _ _
  rw [integral_element_structure.meet_of_le_eq_right (integral_element_structure.bot_le_const _), integral_element_structure.const_bot_sub_unit_eq_zero, mul_zero]

theorem pairing_self_distance_squared (hx : ∀ a, x.step a = f (c.step a)) : q * c.pairing_integral c = p_adic_norm_formula x ^ 2 := by
  rw [← norm_sq_eq_sq_norm, h.pairing_double_factorization hx hx, step_function_structure_matrix_step_filtration_foundations.pairing_integral]
  simp only [c.integral_step_smul]
  refine c.integral_congr_step fun a => c.integral_congr_step fun b => ?_
  rcases le_total a b with hab | hab
  · exact h.meet_val_eq_of_ge_meet_val_cross_product_pairing_3 (c.anti hab)
  · exact h.meet_val_eq_of_le_meet_val_cross_product_pairing_3 (c.anti hab)
end scaled_monotone_map

theorem step_function_structure_matrix_step_filtration_foundations.pairing_tendsto_distance [Infinite K] (c c' : step_function_structure_matrix_step_filtration_foundations M) :
    Tendsto (fun s : OnePoint K => fin_sum_inclusion (c.box_sum_over_finite_set (scaled_y0 s)) (c'.box_sum_over_finite_set (scaled_y0 s))) cofinite (𝓝 (c.pairing_integral c')) := by
  have e : ∀ s : OnePoint K, fin_sum_inclusion (c.box_sum_over_finite_set (scaled_y0 s)) (c'.box_sum_over_finite_set (scaled_y0 s)) =
      c.linear_combination_of_evaluations fun 𝔟 => c'.linear_combination_of_evaluations fun approx_extension => finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set (scaled_y0 s) ⊓ approx_extension.box_sum_over_finite_set (scaled_y0 s)) := fun s =>
    (linear_form_mono (one_point_coord_nonzero s)).pairing_double_factorization (fun _ => rfl) (fun _ => rfl)
  simp only [e, step_function_structure_matrix_step_filtration_foundations.pairing_integral]
  refine c.integral_tendsto (fun s => c'.base_zero_as fun _ => ?_) (c'.base_zero_as fun _ => ?_) fun a => ?_
  · rw [integral_element_structure.const_eq_set, bot_inf_eq, finite_strict_complete_distance.rank_bot_zero]
  · rw [integral_element_structure.meet_of_le_eq_left (integral_element_structure.bot_le_const _), integral_element_structure.const_bot_sub_unit_eq_zero]
  refine c'.integral_tendsto (fun s => ?_) ?_ fun b => integral_element_structure.inf_tendsto (c.deg a) (c'.deg b)
  · rw [integral_element_structure.const_eq_set, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero]
  · rw [integral_element_structure.meet_of_le_eq_right (integral_element_structure.bot_le_const _), integral_element_structure.const_bot_sub_unit_eq_zero]

theorem tendsto_slice_cofinite {F : K × K → ℝ} {r : ℝ}
    (h : Tendsto (fun s : OnePoint K => F (scaled_y0 s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem step_function_structure_matrix_step_filtration_foundations.equiv_relation_coincides_with_eqv_on_infinite [Infinite K] (c c' : step_function_structure_matrix_step_filtration_foundations M) : c.cofinite_limit_distance c' = c.pairing_integral c' :=
  (tendsto_slice_cofinite (F := fun p => fin_sum_inclusion (c.box_sum_over_finite_set p) (c'.box_sum_over_finite_set p)) (c.pairing_tendsto_distance c')).limUnder_eq

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
