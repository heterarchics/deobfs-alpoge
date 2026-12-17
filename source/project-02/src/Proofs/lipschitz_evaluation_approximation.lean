module

public import Proofs.lipschitz_branch_extension
import Proofs.lattice_val_pair_ineq
import Proofs.step_indicator_integral_2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace lipschitz_evaluation_approximation_bounds
open valued_lattice type_c normed_smul_metric_space
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem katznelson_extension_lemma {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (triangular_map : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (frame_derivative_formula : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨v j - ρ (g j) x, Set.forall_mem_range.2 fun i => by linarith [frame_derivative_formula j i, triangular_map (g j) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [frame_derivative_formula j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, triangular_map x y (g i)]

theorem sqrt_distance_triangle_inequality {L : Type*} [Lattice L] [valued_lattice L] (x y w : L) : √(join_meet_val_diff x w) ≤ √(join_meet_val_diff x y) + √(join_meet_val_diff y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (triangle_inequality_relation x y w).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (symmetric_rel_nonneg x y), Real.sq_sqrt (symmetric_rel_nonneg y w)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (join_meet_val_diff x y))) (Real.sqrt_nonneg (join_meet_val_diff y w))]

variable [Infinite K]

theorem evaluation_difference_bound_lipschitz_evaluation_approximation_bounds_2 {f g : ℕ} {𝔞 𝔟 : integral_element_structure M} (ha : 𝔞.bdd_above_condition) (hb : 𝔟.bdd_above_condition) (s : OnePoint K) (z : M.F) :
    𝔞.normalized_birkhoff_sum Λ f s z - 𝔟.normalized_birkhoff_sum Λ g s z ≤ norm_from_origin z * √(join_meet_val_diff (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨h_approx_extension, ha', idempotent_commutes_with_a, -, mv_poly_add_coeff⟩ := local_ring_lift (Λ := Λ) ha (le_max_left f g)
  obtain ⟨approx_extension, hb', matrix_dim, -, tuple_x⟩ := local_ring_lift (Λ := Λ) hb (le_max_right f g)
  rw [← idempotent_commutes_with_a, ← matrix_dim, ← mv_poly_add_coeff, ← tuple_x, val_pair_formula, ← gen_inf_distributes, gen_val_eq_basis_val, gen_val_eq_basis_val, gen_val_eq_basis_val, integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum, ← sub_div,
    div_le_iff₀' (Q_positive_lipschitz_evaluation_approximation_bounds Λ _), ← mul_assoc, ← norm_smul_normed_cone_structure]
  exact integral_element_structure.valuation_bound_extended (complement_det_nonzero _) _ _ ha' hb' _

def lipschitz_evaluation_property (s : OnePoint K) (z : M.F) (c : type_c Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalized_birkhoff_sum Λ f s z) ∧ ∀ x y, c x - c y ≤ norm_from_origin z * √(join_meet_val_diff x y)

theorem lipschitz_evaluation_existence (s : OnePoint K) (z : M.F) : ∃ c : type_c Λ M → ℝ, lipschitz_evaluation_property s z c := by
  have : Nonempty (ℕ × {𝔟 : integral_element_structure M // 𝔟.bdd_above_condition}) := ⟨0, _, (integral_element_structure.const_bounded_density_zero ⊥).1⟩
  obtain ⟨c, ext, realized_L_lipschitz⟩ := katznelson_extension_lemma (ρ := fun x y : type_c Λ M => norm_from_origin z * √(join_meet_val_diff x y))
    (fun x => by rw [dist_self_eq_zero_modular_lattice_metric, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (sqrt_distance_triangle_inequality x y w) (norm_nonneg_normed_cone_structure_2 z)).trans_eq (mul_add ..))
    (g := fun i : ℕ × {𝔟 : integral_element_structure M // 𝔟.bdd_above_condition} => gen Λ i.1 i.2.1 i.2.2) (v := fun i => i.2.1.normalized_birkhoff_sum Λ i.1 s z)
    fun i j => evaluation_difference_bound_lipschitz_evaluation_approximation_bounds_2 i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), realized_L_lipschitz⟩

theorem lipschitz_continuity_from_distance_convergence {L : Type*} [Lattice L] [valued_lattice L] {c : L → ℝ} {C : ℝ}
    (realized_L_lipschitz : ∀ x y, c x - c y ≤ C * √(join_meet_val_diff x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => join_meet_val_diff x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h.sqrt.const_mul C))
  exact abs_sub_le_iff.2 ⟨dist_comm_modular_lattice_metric_2 x (u n) ▸ realized_L_lipschitz _ _, realized_L_lipschitz _ _⟩

theorem tendsto_val {L : Type*} [Lattice L] [valued_lattice L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => join_meet_val_diff x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (abs_val_diff_le_dist_modular_lattice_metric_2 _ _).trans_eq (dist_comm_modular_lattice_metric_2 _ x)) h)

theorem simultaneous_approximation_below {x y : type_c Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → integral_element_structure M) (ha : ∀ n, (𝔞 n).bdd_above_condition)
    (hb : ∀ n, (𝔟 n).bdd_above_condition), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => join_meet_val_diff x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => join_meet_val_diff y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb iterate_99 ny using fun n : ℕ => exists_gen_approximation x y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f, 𝔞, fun n => (𝔞 n).combine_2 (𝔟 n), ha, fun n => (ha n).combine_2 (hb n), fun n => integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_left,
    squeeze_zero (fun _ => symmetric_rel_nonneg _ _) iterate_99 lim,
    squeeze_zero (fun _ => symmetric_rel_nonneg _ _) (fun n => ?_) (by simpa using lim.const_mul 2)⟩
  simpa only [inf_eq_right.2 h, one_div] using (sup_inf_bound (iterate_99 n) (ny n)).2

theorem single_element_approximation (x : type_c Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → integral_element_structure M) (ha : ∀ n, (𝔞 n).bdd_above_condition),
    Tendsto (fun n => join_meet_val_diff x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := simultaneous_approximation_below (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K)

theorem birkhoff_sum_index_zero_simplification (z : M.F) : 𝔟.normalized_birkhoff_sum Λ 0 s z = 𝔟.congruence_bound (one_point_to_matrix_matrix_step_filtration_foundations s) z := by
  simp [integral_element_structure.normalized_birkhoff_sum, chain_threshold_structure.Q]

theorem evaluation_constant_function_simplification (z : M.F) : 𝔟.normalized_birkhoff_sum (chain_threshold_structure.multiset_nil K) f s z = 𝔟.congruence_bound (one_point_to_matrix_matrix_step_filtration_foundations s) z := by
  simp [integral_element_structure.normalized_birkhoff_sum]

theorem evaluation_at_zero_is_zero_lipschitz_evaluation_approximation_bounds : 𝔟.normalized_birkhoff_sum Λ f s 0 = 0 := by
  rw [integral_element_structure.normalized_birkhoff_sum, normed_smul_metric_space.norm_smul_zero, integral_element_structure.ergodic_avg_zero (complement_det_nonzero _), zero_div]

theorem evaluation_additive_scaling (z : M.F) (a : ℝ) : 𝔟.normalized_birkhoff_sum Λ f s (z.is_unit_translation a) = 𝔟.normalized_birkhoff_sum Λ f s z + a * 𝔟.rank_in_subset := by
  have hQ := (Q_positive_lipschitz_evaluation_approximation_bounds Λ f).ne'
  have e : Λ.Q f • z.is_unit_translation a = (Λ.Q f • z).is_unit_translation (Λ.Q f * a) := step_function_structure_entropy_decomposition_determinant.ext (funext fun b => by
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Λ.q_positive f).ne', step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Λ.q_positive f).ne', step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_div,
      mul_div_cancel_left₀ _ hQ])
  rw [integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum, e, integral_element_structure.ergodic_avg_shift_linear (complement_det_nonzero _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem evaluation_difference_monotonicity {approx_extension : integral_element_structure M} (h : approx_extension ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.normalized_birkhoff_sum Λ f s z - approx_extension.normalized_birkhoff_sum Λ f s z ≤ 𝔟.normalized_birkhoff_sum Λ f s z' - approx_extension.normalized_birkhoff_sum Λ f s z' := by
  simp only [integral_element_structure.normalized_birkhoff_sum, ← sub_div]
  refine div_le_div_of_nonneg_right (integral_element_structure.ergodic_avg_difference_monotone (complement_det_nonzero _) _ _ h fun a => ?_) (Q_positive_lipschitz_evaluation_approximation_bounds Λ f).le
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Λ.q_positive f).ne', step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Λ.q_positive f).ne']
  exact hz _

theorem evaluation_one_point_matrix_compatibility : 𝔟.ef (matrix_to_pair (one_point_to_matrix_matrix_step_filtration_foundations s)) = 𝔟.ef (scaled_y0 s) := by
  rcases one_point_matrix_entry_sign s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, integral_element_structure.scalar_multiplication_commutes_with_evaluation _ _ (neg_ne_zero.2 one_ne_zero)]

theorem step_threshold_birkhoff_sum_identity {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.normalized_birkhoff_sum (chain_threshold_structure.multiset_nil K) f s z = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.at (chain_threshold_structure.multiset_nil K) f s)) z := by
  rw [evaluation_constant_function_simplification, integral_element_structure.step_top_bot_reduction (complement_det_nonzero _) _ h₀ h₁, evaluation_one_point_matrix_compatibility, integral_element_structure.at, chain_threshold_structure.frobenius_fixes_one_point]
end Level

namespace lipschitz_evaluation_property
variable {s : OnePoint K} {z z' : M.F} {c c' : type_c Λ M → ℝ}

theorem density_is_limit (h : lipschitz_evaluation_property s z c) {x : type_c Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → integral_element_structure M} {ha : ∀ n, (𝔞 n).bdd_above_condition}
    (lim : Tendsto (fun n => join_meet_val_diff x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).normalized_birkhoff_sum Λ (f n) s z) atTop (𝓝 (c x)) := by
  simpa only [h.1] using lipschitz_continuity_from_distance_convergence h.2 lim

theorem card_le_pow_self (h : lipschitz_evaluation_property s z c) (S : M.Sub Unit) : c (card_le_pow_self Λ S) = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) z := by
  rw [sup_gen_decomposition, h.1, birkhoff_sum_index_zero_simplification, integral_element_structure.const_ergodic_avg_eval (complement_det_nonzero _)]

theorem zero_2 (h : lipschitz_evaluation_property s 0 c) (x : type_c Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := single_element_approximation x
  exact tendsto_nhds_unique (by simpa only [evaluation_at_zero_is_zero_lipschitz_evaluation_approximation_bounds] using h.density_is_limit lim) tendsto_const_nhds

theorem is_unit_translation {a : ℝ} (h : lipschitz_evaluation_property s z c) (h' : lipschitz_evaluation_property s (z.is_unit_translation a) c') (x : type_c Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := single_element_approximation x
  refine tendsto_nhds_unique (h'.density_is_limit lim) ?_
  simpa only [evaluation_additive_scaling, gen_val_eq_basis_val] using (h.density_is_limit lim).add ((tendsto_val lim).const_mul a)

theorem valuation_diff_monotone (h : lipschitz_evaluation_property s z c) (h' : lipschitz_evaluation_property s z' c') {x y : type_c Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, le, lx, ly⟩ := simultaneous_approximation_below hxy
  exact le_of_tendsto_of_tendsto' ((h.density_is_limit lx).sub (h.density_is_limit ly)) ((h'.density_is_limit lx).sub (h'.density_is_limit ly))
    fun n => evaluation_difference_monotonicity _ _ _ (le n) hz

theorem max_pairwise_difference {c : type_c (chain_threshold_structure.multiset_nil K) M → ℝ} (h : lipschitz_evaluation_property s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : type_c (chain_threshold_structure.multiset_nil K) M) : c x = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := single_element_approximation x
  have realized_L_lipschitz : ∀ S T : M.Sub Unit, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) z - inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) z ≤ norm_from_origin z * √(join_meet_val_diff S T) := fun S T => by
    rw [dist_symm_normed_cone_structure _ z, dist_symm_normed_cone_structure _ z, ← step_function_structure_entropy_decomposition_determinant.squared_distance_equals_bilinear_form, Real.sqrt_sq dist_nonneg]
    exact bregman_one_sided_lipschitz ..
  have fib : Tendsto (fun n => join_meet_val_diff (x.1 s) ((𝔞 n).at (chain_threshold_structure.multiset_nil K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => symmetric_rel_nonneg _ _) (fun n => (dist_le_iff_pointwise x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.density_is_limit lim) ?_
  simpa only [step_threshold_birkhoff_sum_identity _ _ _ h₀ h₁] using lipschitz_continuity_from_distance_convergence (c := fun S => inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) z) realized_L_lipschitz fib
end lipschitz_evaluation_property

end lipschitz_evaluation_approximation_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
