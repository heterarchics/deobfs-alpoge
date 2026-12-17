module

public import Proofs.positive_integral_duality
import Proofs.twist_valuation_split

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace integral_element_structure
variable (𝔟 approx_extension : integral_element_structure M)
theorem valuation_difference_formula_filtration_winding_number_lattice {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    finite_strict_complete_distance.log_cubed_bound (M := M) ((𝔟.b (e + 1)).map (pair_to_monomial_matrix p (e + 1))) = finite_strict_complete_distance.log_cubed_bound (𝔟.b (e + 1)) - finite_strict_complete_distance.log_cubed_bound (𝔟.b e) := by
  rw [linear_product_factorization_valuations.valuation_split_perpendicular hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (linear_product_factorization_valuations.linear_form_ne_zero hp), add_sub_cancel_right]

theorem ev_mono {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (pair_to_monomial_matrix p e) := linear_product_factorization_valuations.ev_mono 𝔟.sat.mul hp

private theorem mapped_basis_bounded (p : K × K) (e : ℕ) : (𝔟.b e).map (pair_to_monomial_matrix p e) ≤ 𝔟.support_pair p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (pair_to_monomial_matrix p e)) e

private theorem valuation_diff_tendsto {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => finite_strict_complete_distance.log_cubed_bound (𝔟.b (e + 1)) - finite_strict_complete_distance.log_cubed_bound (𝔟.b e)) atTop (𝓝 (finite_strict_complete_distance.log_cubed_bound (𝔟.support_pair p))) := by
  simp only [← 𝔟.valuation_difference_formula_filtration_winding_number_lattice hp]
  exact (valued_complete_lattice.val_monotone_tendsto_iSup (L := M.Sub Unit) (𝔟.ev_mono hp)).comp (tendsto_add_atTop_nat 1)

private theorem valuation_diff_monotone : Monotone fun e => finite_strict_complete_distance.log_cubed_bound (𝔟.b (e + 1)) - finite_strict_complete_distance.log_cubed_bound (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.valuation_difference_formula_filtration_winding_number_lattice (pair_s_one_ne_zero OnePoint.infty)]
  exact finite_strict_complete_distance.rank_mono_x (𝔟.ev_mono (pair_s_one_ne_zero _) (Nat.succ_le_succ h))

theorem valuation_diff_tendsto_global : Tendsto (fun e => finite_strict_complete_distance.log_cubed_bound (𝔟.b (e + 1)) - finite_strict_complete_distance.log_cubed_bound (𝔟.b e)) atTop (𝓝 𝔟.rank_in_subset) :=
  tendsto_atTop_ciSup 𝔟.valuation_diff_monotone
    ⟨_, Set.forall_mem_range.2 (𝔟.valuation_diff_monotone.ge_of_tendsto (𝔟.valuation_diff_tendsto (pair_s_one_ne_zero OnePoint.infty)))⟩

theorem pointwise_equals_global_limit {p : K × K} (hp : p ≠ 0) : finite_strict_complete_distance.log_cubed_bound (𝔟.support_pair p) = 𝔟.rank_in_subset :=
  tendsto_nhds_unique (𝔟.valuation_diff_tendsto hp) 𝔟.valuation_diff_tendsto_global

theorem scalar_multiplication_commutes_with_evaluation (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.support_pair (c • p) = 𝔟.support_pair p :=
  iSup_congr fun e => by rw [linear_product_factorization_valuations.linear_recurrence_smul, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq (pow_ne_zero _ hc).isUnit]

theorem valuation_monotone_in_basis {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) (p : K × K) : 𝔟.support_pair p ≤ approx_extension.support_pair p :=
  iSup_mono fun e => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (le_iff_forall_b_le.1 h e)

theorem linear_minus_valuation_monotone : Monotone fun e : ℕ => e * 𝔟.rank_in_subset - finite_strict_complete_distance.log_cubed_bound (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.valuation_diff_monotone.ge_of_tendsto 𝔟.valuation_diff_tendsto_global e
    push_cast
    linarith

private theorem valuation_linear_upper_bound (e : ℕ) : finite_strict_complete_distance.log_cubed_bound (𝔟.b e) ≤ e * 𝔟.rank_in_subset := by
  simpa [linear_product_factorization_valuations.valuation_empty_zero] using 𝔟.linear_minus_valuation_monotone e.zero_le

theorem density_nonneg_filtration_winding_number_lattice : 0 ≤ 𝔟.sup_value := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.valuation_linear_upper_bound e)

theorem bdd_above_condition.density_is_limit {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    Tendsto (fun e : ℕ => e * 𝔟.rank_in_subset - finite_strict_complete_distance.log_cubed_bound (𝔟.b e)) atTop (𝓝 𝔟.sup_value) := tendsto_atTop_ciSup 𝔟.linear_minus_valuation_monotone h

private theorem bdd_above_condition.density_is_sup {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (e : ℕ) : e * 𝔟.rank_in_subset - finite_strict_complete_distance.log_cubed_bound (𝔟.b e) ≤ 𝔟.sup_value := le_ciSup h e

private theorem bounded_iff_bdd_above {𝔟 : integral_element_structure M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.rank_in_subset - finite_strict_complete_distance.log_cubed_bound (𝔟.b e) ≤ C) :
    𝔟.bdd_above_condition ∧ 𝔟.sup_value ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem rho_unique {𝔟 : integral_element_structure M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ finite_strict_complete_distance.log_cubed_bound (𝔟.b e))
    (high : ∀ e : ℕ, finite_strict_complete_distance.log_cubed_bound (𝔟.b e) ≤ e * ρ) : 𝔟.rank_in_subset = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * finite_strict_complete_distance.log_cubed_bound (𝔟.b e)) atTop (𝓝 𝔟.rank_in_subset) := by
    simpa only [Finset.sum_range_sub fun e => finite_strict_complete_distance.log_cubed_bound (𝔟.b e), linear_product_factorization_valuations.valuation_empty_zero, sub_zero] using 𝔟.valuation_diff_tendsto_global.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have coroot_commutes_with_other_e : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ coroot_commutes_with_other_e, mul_sub, mul_inv_cancel_left₀ coroot_commutes_with_other_e.ne']
    exact low e
  · exact (inv_mul_le_iff₀ coroot_commutes_with_other_e).2 (high e)

theorem const_eval_eq (S : M.Sub Unit) (p : K × K) : (const S).support_pair p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => linear_product_factorization_valuations.const_sub_pow_eq S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).mapped_basis_bounded p 1).trans_eq' ?_)
  · rw [hb]
    exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le _ S).trans_eq (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id S)
  · rw [hb, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_eq (s := Matrix.of fun _ _ => 1), matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]
    ext
    simp [Matrix.mul_apply, pair_to_monomial_matrix]

theorem const_growth_rate (S : M.Sub Unit) : (const S).rank_in_subset = finite_strict_complete_distance.log_cubed_bound S := by
  rw [← (const S).pointwise_equals_global_limit (pair_s_one_ne_zero OnePoint.infty), const_eval_eq]

theorem const_bounded_density_zero (S : M.Sub Unit) : (const S).bdd_above_condition ∧ (const S).sup_value = 0 := by
  have h := bounded_iff_bdd_above (𝔟 := const S) (C := 0) fun e => by
    rw [const_growth_rate, show (const S).b e = singletons_iInf fun _ => S from rfl, rank_iSup_family]
    simp
  exact ⟨h.1, h.2.antisymm (density_nonneg_filtration_winding_number_lattice _)⟩

theorem const_top_eval (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := pi_submodule_top_eq_top
theorem const_bot_eval (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := map_bot_family_eq_bot

section
variable [Infinite K] {𝔟 approx_extension}
set_option linter.unusedSectionVars false
omit [Infinite K] in
private theorem length_join_formula (𝔟 approx_extension : integral_element_structure M) (e : ℕ) : finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.b e ⊔ approx_extension.b e) =
    finite_strict_complete_distance.log_cubed_bound (𝔟.b e) + finite_strict_complete_distance.log_cubed_bound (approx_extension.b e) - finite_strict_complete_distance.log_cubed_bound ((𝔟.combine_x approx_extension).b e) :=
  eq_sub_of_add_eq (finite_strict_complete_distance.modular_law _ _)

omit [Infinite K] in
private theorem mapped_join_bound (𝔟 approx_extension : integral_element_structure M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    finite_strict_complete_distance.log_cubed_bound (M := M) ((𝔟.b e ⊔ approx_extension.b e).map (pair_to_monomial_matrix p e)) ≤ 𝔟.rank_in_subset + approx_extension.rank_in_subset - finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.support_pair p ⊓ approx_extension.support_pair p) := by
  rw [← 𝔟.pointwise_equals_global_limit hp, ← approx_extension.pointwise_equals_global_limit hp, ← finite_strict_complete_distance.modular_law, add_sub_cancel_right, matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2]
  exact finite_strict_complete_distance.rank_mono_x (sup_le_sup (𝔟.mapped_basis_bounded p e) (approx_extension.mapped_basis_bounded p e))

theorem meet_val_lower_bound (𝔟 approx_extension : integral_element_structure M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.combine_x approx_extension).rank_in_subset ≤ finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.support_pair p ⊓ approx_extension.support_pair p) := by
  rw [← pointwise_equals_global_limit _ hp]
  exact finite_strict_complete_distance.rank_mono_x (le_inf (valuation_monotone_in_basis (le_iff_forall_b_le.2 fun _ => inf_le_left) p) (valuation_monotone_in_basis (le_iff_forall_b_le.2 fun _ => inf_le_right) p))

private theorem mapped_join_bound_via_onepoint (𝔟 approx_extension : integral_element_structure M) (s : OnePoint K) (e : ℕ) :
    finite_strict_complete_distance.log_cubed_bound (M := M) ((𝔟.b e ⊔ approx_extension.b e).map (pair_to_monomial_matrix (embed_pair_at_index s) e)) ≤ 𝔟.rank_in_subset + approx_extension.rank_in_subset - (𝔟.combine_x approx_extension).rank_in_subset :=
  (mapped_join_bound 𝔟 approx_extension (pair_s_one_ne_zero s) e).trans (sub_le_sub_left (meet_val_lower_bound 𝔟 approx_extension (pair_s_one_ne_zero s)) _)

theorem bdd_above_condition.combine_x (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) : (𝔟.combine_x approx_extension).bdd_above_condition :=
  (bounded_iff_bdd_above (C := 𝔟.sup_value + approx_extension.sup_value) fun e => by
    have := linear_product_factorization_valuations.valuation_linear_bound (.of_forall fun s => mapped_join_bound_via_onepoint 𝔟 approx_extension s e)
    rw [length_join_formula] at this
    linarith [h.density_is_sup e, h'.density_is_sup e]).1

theorem gen_filtration_properties {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) (ρ C : ℝ) (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s e, finite_strict_complete_distance.log_cubed_bound (M := M) ((a e).map (pair_to_monomial_matrix (embed_pair_at_index s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ finite_strict_complete_distance.log_cubed_bound (a e)) :
    (gen a h).bdd_above_condition ∧ (gen a h).rank_in_subset = ρ ∧ (gen a h).sup_value ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => finite_strict_complete_distance.log_cubed_bound (M := M) (⨆ e, (a e).map (pair_to_monomial_matrix (embed_pair_at_index s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ finite_strict_complete_distance.log_cubed_bound ((gen a h).b e) := fun e => (hlg e).trans (finite_strict_complete_distance.rank_mono_x (linear_product_factorization_valuations.le_sup_linearProduct a e))
  have hrk : (gen a h).rank_in_subset = ρ := rho_unique low (linear_product_factorization_valuations.sequence_valuation_linear_bound h homogeneous_form_eval_diophantine_approximation_main_2)
  have main_theorem_assembly_3 := bounded_iff_bdd_above (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨main_theorem_assembly_3.1, hrk, main_theorem_assembly_3.2, linear_product_factorization_valuations.le_sup_linearProduct a, linear_product_factorization_valuations.sup_valuation_tendsto_rho h homogeneous_form_eval_diophantine_approximation_main_2 hlg⟩

private theorem join_norm_and_measure_identity (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    (𝔟.merge_two_families approx_extension).bdd_above_condition ∧ (𝔟.merge_two_families approx_extension).rank_in_subset = 𝔟.rank_in_subset + approx_extension.rank_in_subset - (𝔟.combine_x approx_extension).rank_in_subset :=
  (gen_filtration_properties (𝔟.sat.mul.sup_2 approx_extension.sat.mul) _ (𝔟.sup_value + approx_extension.sup_value) (mapped_join_bound_via_onepoint 𝔟 approx_extension) fun e => by
    rw [length_join_formula]
    linarith [h.density_is_sup e, h'.density_is_sup e, (𝔟.combine_x approx_extension).valuation_linear_upper_bound e]).imp_right And.left

theorem bdd_above_condition.merge_two_families (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) : (𝔟.merge_two_families approx_extension).bdd_above_condition := (join_norm_and_measure_identity h h').1
theorem join_measure_additivity (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) : (𝔟.merge_two_families approx_extension).rank_in_subset + (𝔟.combine_x approx_extension).rank_in_subset = 𝔟.rank_in_subset + approx_extension.rank_in_subset :=
  eq_sub_iff_add_eq.1 (join_norm_and_measure_identity h h').2
theorem first_le_join : 𝔟 ≤ 𝔟.merge_two_families approx_extension :=
  le_iff_forall_b_le.2 fun e => le_sup_left.trans (linear_product_factorization_valuations.le_sup_linearProduct (fun e => 𝔟.b e ⊔ approx_extension.b e) e)
theorem second_le_join : approx_extension ≤ 𝔟.merge_two_families approx_extension :=
  le_iff_forall_b_le.2 fun e => le_sup_right.trans (linear_product_factorization_valuations.le_sup_linearProduct (fun e => 𝔟.b e ⊔ approx_extension.b e) e)

theorem drop (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) (T : Finset (OnePoint K)) :
    (𝔟.merge_two_families approx_extension).sup_value + (𝔟.combine_x approx_extension).sup_value + ∑ s ∈ T, (finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.support_pair (embed_pair_at_index s) ⊓ approx_extension.support_pair (embed_pair_at_index s)) - (𝔟.combine_x approx_extension).rank_in_subset)
      ≤ 𝔟.sup_value + approx_extension.sup_value := by
  obtain ⟨q, hq, lagrange_basis_polynomial_lagrange_interp_polynomials⟩ := linear_product_factorization_valuations.valuation_decomposition_finite_set (M := M) T
  refine le_of_tendsto' (((h.merge_two_families h').density_is_limit.add
    ((h.combine_x h').density_is_limit.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := lagrange_basis_polynomial_lagrange_interp_polynomials e _ rfl (𝔟.b (e + T.card) ⊔ approx_extension.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => mapped_join_bound 𝔟 approx_extension (pair_s_one_ne_zero s) (e + T.card)
  have h₃ : finite_strict_complete_distance.log_cubed_bound (M := M) ((𝔟.b (e + T.card) ⊔ approx_extension.b (e + T.card)).reindex_T (poly_shift_matrix q e (e + T.card))) ≤
      finite_strict_complete_distance.log_cubed_bound ((𝔟.merge_two_families approx_extension).b e) := finite_strict_complete_distance.rank_mono_x (linear_product_factorization_valuations.linearProduct_component_le (a := fun e => 𝔟.b e ⊔ approx_extension.b e) hq rfl)
  have h₄ := h.density_is_sup (e + T.card)
  have h₅ := h'.density_is_sup (e + T.card)
  rw [length_join_formula] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (join_norm_and_measure_identity h h').2,
    Nat.cast_add] at *
  linarith

theorem tendsto_inf_of_pair (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    Tendsto (fun s : OnePoint K => finite_strict_complete_distance.log_cubed_bound (M := M) (𝔟.support_pair (embed_pair_at_index s) ⊓ approx_extension.support_pair (embed_pair_at_index s))) cofinite (𝓝 (𝔟.combine_x approx_extension).rank_in_subset) := by
  have := linear_product_factorization_valuations.summable_tendsto_zero (c := 𝔟.sup_value + approx_extension.sup_value) (fun s => sub_nonneg.2 (meet_val_lower_bound 𝔟 approx_extension (pair_s_one_ne_zero s)))
    fun T => by linarith [drop h h' T, (𝔟.merge_two_families approx_extension).density_nonneg_filtration_winding_number_lattice, (𝔟.combine_x approx_extension).density_nonneg_filtration_winding_number_lattice]
  simpa using this.add_const (𝔟.combine_x approx_extension).rank_in_subset
end

theorem dilation_properties [Infinite K] {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) (h : 𝔟.bdd_above_condition) :
    (𝔟.map_gen_x d).bdd_above_condition ∧ (𝔟.map_gen_x d).rank_in_subset = 𝔟.rank_in_subset ∧ (𝔟.map_gen_x d).sup_value ≤ 𝔟.sup_value ∧
      Tendsto (fun s => valued_lattice.join_meet_val_diff ((𝔟.map_gen_x d).support_pair (embed_pair_at_index s)) (d.full_step_window_sub Unit (𝔟.support_pair (embed_pair_at_index s)))) cofinite (𝓝 0) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s e, (d.full_step_window_sub (Fin e) (𝔟.b e)).map (pair_to_monomial_matrix (embed_pair_at_index s) e) ≤ d.full_step_window_sub Unit (𝔟.support_pair (embed_pair_at_index s)) := fun s e =>
    (d.map_le _ _).trans ((d.full_step_window_sub Unit).monotone (𝔟.mapped_basis_bounded _ e))
  have hgr : ∀ s, finite_strict_complete_distance.log_cubed_bound (d.full_step_window_sub Unit (𝔟.support_pair (embed_pair_at_index s))) = 𝔟.rank_in_subset := fun s => by rw [d.length_preserved_by_graded, 𝔟.pointwise_equals_global_limit (pair_s_one_ne_zero s)]
  obtain ⟨fin, hrk, main_theorem_assembly_3, le, lim⟩ := gen_filtration_properties (𝔟.sat.mul.map_gen_x d) 𝔟.rank_in_subset 𝔟.sup_value
    (fun s e => (finite_strict_complete_distance.rank_mono_x (homogeneous_form_eval_diophantine_approximation_main_2 s e)).trans_eq (hgr s)) fun e => by rw [d.length_preserved_by_graded]; linarith [h.density_is_sup e]
  refine ⟨fin, hrk, main_theorem_assembly_3, squeeze_zero (fun s => valued_lattice.symmetric_rel_nonneg _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.rank_in_subset).const_mul 2)⟩
  have h₁ := finite_strict_complete_distance.modular_law ((𝔟.map_gen_x d).support_pair (embed_pair_at_index s)) (d.full_step_window_sub Unit (𝔟.support_pair (embed_pair_at_index s)))
  have h₂ : finite_strict_complete_distance.log_cubed_bound (M := N) (⨆ e, (d.full_step_window_sub (Fin e) (𝔟.b e)).map (pair_to_monomial_matrix (embed_pair_at_index s) e)) ≤
      finite_strict_complete_distance.log_cubed_bound (M := N) ((𝔟.map_gen_x d).support_pair (embed_pair_at_index s) ⊓ d.full_step_window_sub Unit (𝔟.support_pair (embed_pair_at_index s))) :=
    finite_strict_complete_distance.rank_mono_x (le_inf (iSup_mono fun e => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (le e)) (iSup_le (homogeneous_form_eval_diophantine_approximation_main_2 s)))
  rw [hgr, pointwise_equals_global_limit _ (pair_s_one_ne_zero s), show (𝔟.map_gen_x d).rank_in_subset = 𝔟.rank_in_subset from hrk] at h₁
  simp only [valued_lattice.join_meet_val_diff, finite_strict_complete_distance.val_unfold]
  linarith
end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
