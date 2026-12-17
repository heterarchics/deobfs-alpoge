module

public import Proofs.step_submodule_rank_defects
import Proofs.submodule_filtration_maps
import Proofs.poly_coefficient_maps

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace matrix_step_function_data_structure
variable {k : ℕ} (D : matrix_step_function_data_structure M k)

private theorem step_sequence_is_monotone (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem as_infimum_of_steps (e : ℕ) :
    D.step_infimum_submodule e = ⨅ v, submodule_filtration_coefficient_maps.pair_index_to_nat (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

private theorem double_equals_sum_double_R : 2 * D.total_rank_sum = ∑ v, 2 * D.R v := Finset.mul_sum _ _ _

theorem as_valuation_composition (e : ℕ) : D.step_infimum_submodule e = ⨅ v, (reverse_window_sequence (D.z v) (D.R v)).reindex_T (truncated_inverse_product (D.g v) (2 * D.R v) e) :=
  iInf_congr fun v => submodule_filtration_coefficient_maps.twisted_filtration_stabilizes (D.det v) (D.step_sequence_is_monotone v) (q := 2 * D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e

theorem bilinear_form_sum_is_good_family : good_tuple_structure_truncated_gauge_approximation.is_stable_under_polynomials D.step_infimum_submodule := fun α β e => le_iInf fun v =>
  (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (iInf_le _ v)).trans (submodule_filtration_coefficient_maps.is_monotone_submodule_filtration_coefficient_maps (D.det v) (D.step_sequence_is_monotone v) α β e)

theorem succ_valuation_identity {α β : K} (h : D.twisted_all_steps_in_complement (β, -α)) (e : ℕ) : (D.step_infimum_submodule (e + 1)).reindex_T (bidiagonal_matrix α β e) = D.step_infimum_submodule e := by
  rw [as_infimum_of_steps, as_infimum_of_steps, finite_strict_complete_distance.comap_iInf_x]
  exact iInf_congr fun v => submodule_filtration_coefficient_maps.step_identity (D.det v) (D.step_sequence_is_monotone v)
    (by simpa [linear_2, sub_eq_add_neg] using h.2 v) e

private theorem succ_valuation_pair_identity {p : K × K} (hp : D.twisted_all_steps_in_complement p) (e : ℕ) :
    (D.step_infimum_submodule (e + 1)).reindex_T (bidiagonal_matrix p.2 (-p.1) e) = D.step_infimum_submodule e := by
  have h := D.succ_valuation_identity (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg : bidiagonal_matrix p.2 (-p.1) e = (-1 : K) • bidiagonal_matrix (-p.2) p.1 e := by
    ext i j
    simp only [bidiagonal_matrix, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_comap_smul_matrix_eq isUnit_one.neg, h]

private theorem natDegree_bound_step_submodule_rank_defects : D.polynomial_product_over_places.natDegree ≤ 2 * D.total_rank_sum := by
  rw [double_equals_sum_double_R]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => charpoly_coeff_vector_truncation.matrix_entry_power_degree_bound _ _ _)

private theorem submodule_trivial (e : ℕ) : matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (poly_shift_matrix D.polynomial_product_over_places e (e + 2 * D.total_rank_sum)) ⊥ = ⊥ :=
  companion_matrix_kernel_trivial (cocycle_rotation_degree_bounds.product_nonzero_cocycle_rotation_degree_bounds_2 _ D.det) e _ D.natDegree_bound_step_submodule_rank_defects

private theorem submodule_map_top_and_identity (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.map (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (cocycle_rotation_degree_bounds.block_matrix_entry_definition D.g (fun v => 2 * D.R v) (e + 2 * D.total_rank_sum)) ⊤ = ⊤ ∧
      matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (cocycle_rotation_degree_bounds.block_matrix_entry_definition D.g (fun v => 2 * D.R v) (e + 2 * D.total_rank_sum)) ⊥ =
        matroid_structure_entropy_decomposition_determinant_2.Sub.map (poly_shift_matrix D.polynomial_product_over_places e (e + 2 * D.total_rank_sum)) ⊤ := by
  rw [double_equals_sum_double_R]
  exact pairwise_distinct_slopes_kernel D.g D.det D.reduced_matrix_construction (fun v => 2 * D.R v) e

private theorem as_of (e : ℕ) : D.step_infimum_submodule e = (cocycle_rotation_degree_bounds.sigma_submodule_lift (fun v => 2 * D.R v) fun v =>
    reverse_window_sequence (D.z v) (D.R v)).reindex_T (cocycle_rotation_degree_bounds.block_matrix_entry_definition D.g (fun v => 2 * D.R v) e) := by
  rw [cocycle_rotation_degree_bounds.block_matrix_preimage_decomposition, as_valuation_composition]

theorem sub_map_shifted_le_divisor (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.map (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (poly_shift_matrix D.polynomial_product_over_places e (e + 2 * D.total_rank_sum)) ⊤ ≤ D.step_infimum_submodule (e + 2 * D.total_rank_sum) := by
  rw [← (D.submodule_map_top_and_identity e).2, as_of]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ bot_le

private theorem divisor_colength_eq_top (e : ℕ) : (D.step_infimum_submodule (e + 2 * D.total_rank_sum)).reindex_T (poly_shift_matrix D.polynomial_product_over_places e (e + 2 * D.total_rank_sum)) = ⊤ :=
  top_unique (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 (D.sub_map_shifted_le_divisor e))

private theorem map_zero_index_is_bot (p : K × K) (A : M.Sub (Fin 0)) : A.map (pair_to_monomial_matrix p 0) = ⊥ := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty A ⊥, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3]

theorem norm_map_divisor_eq {p : K × K} (hp : D.twisted_all_steps_in_complement p) (e : ℕ) :
    finite_strict_complete_distance.log_cubed_bound (M := M) ((D.step_infimum_submodule e).map (pair_to_monomial_matrix p e)) = D.density_x e := by
  rcases e with _ | e
  · rw [map_zero_index_is_bot, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, density_x, sub_self]
  · rw [density_x, linear_product_factorization_valuations.valuation_split_perpendicular hp.1 (D.step_infimum_submodule (e + 1)), D.succ_valuation_pair_identity hp, Nat.add_sub_cancel, add_sub_cancel_right]

theorem map_divisor_monotone {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.step_infimum_submodule e).map (pair_to_monomial_matrix p e) :=
  linear_product_factorization_valuations.ev_mono D.bilinear_form_sum_is_good_family hp

private theorem norm_divisor_shifted_formula (e : ℕ) :
    finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule (e + 2 * D.total_rank_sum)) = e * M.top_val + ∑ v, ((D.z v).step_mean + D.R v * M.top_val) := by
  obtain ⟨surjective_cover, ker⟩ := D.submodule_map_top_and_identity e
  rw [cocycle_rotation_degree_bounds.rank_decomposition_via_kernel_image (D.submodule_trivial e) ker, divisor_colength_eq_top, as_of, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_comap, surjective_cover,
    top_inf_eq, cocycle_rotation_degree_bounds.sigma_submodule_rank_additive, finite_strict_complete_distance.val_top_formula, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).F_image_has_zero_mean, reverse_window_sequence, rank_iSup_family, Finset.sum_range]

private theorem large_e_is_const {e : ℕ} (he : 2 * D.total_rank_sum < e) : D.density_x e = M.top_val := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + 2 * D.total_rank_sum := ⟨e - 1 - 2 * D.total_rank_sum, by omega⟩
  rw [density_x, show d + 1 + 2 * D.total_rank_sum - 1 = d + 2 * D.total_rank_sum by omega, norm_divisor_shifted_formula, norm_divisor_shifted_formula]
  push_cast
  ring

theorem map_divisor_eq_top_large_e {p : K × K} (hp : D.twisted_all_steps_in_complement p) {e : ℕ} (he : 2 * D.total_rank_sum < e) : (D.step_infimum_submodule e).map (pair_to_monomial_matrix p e) = ⊤ :=
  cocycle_rotation_degree_bounds.submodule_antisymm_via_rank le_top ((D.norm_map_divisor_eq hp e).trans (D.large_e_is_const he)).ge

theorem norm_divisor_shifted_formula_public (e : ℕ) :
    finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule (e + 2 * D.total_rank_sum)) = e * M.top_val + ∑ v, ((D.z v).step_mean + D.R v * M.top_val) := D.norm_divisor_shifted_formula e

private theorem antitone_step_submodule_rank_defects : Antitone D.top_index := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem locally_constant (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.top_index s = D.top_index a := by
  refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [top_index, top_index, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]

private theorem neg_c_exceeds_2c : 2 * D.total_rank_sum < D.top_index (-D.total_rank_sum) := by
  rw [top_index, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem at_c_plus_one_is_zero : D.top_index (D.total_rank_sum + 1) = 0 := by
  rw [top_index, Int.ceil_add_one, Int.ceil_natCast]
  omega

theorem evaluation_monotone (p : K × K) (hp : D.twisted_all_steps_in_complement p) : step_function_props fun a => (D.step_infimum_submodule (D.top_index a)).map (pair_to_monomial_matrix p _) := by
  refine step_function_props.bounded_monotone_is_lipschitz (fun a b h => D.map_divisor_monotone hp.1 (D.antitone_step_submodule_rank_defects h)) (fun a => ?_)
    ⟨_, D.map_divisor_eq_top_large_e hp D.neg_c_exceeds_2c⟩ ⟨D.total_rank_sum + 1, by rw [at_c_plus_one_is_zero, map_zero_index_is_bot]⟩
  obtain ⟨ε, hε, h⟩ := D.locally_constant a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
def support_pair (p : K × K) : M.F := if hp : D.twisted_all_steps_in_complement p then (D.evaluation_monotone p hp).to_module_map else 0
theorem step_map_divisor_eval {p : K × K} (hp : D.twisted_all_steps_in_complement p) (a : ℝ) : (D.support_pair p).step a = (D.step_infimum_submodule (D.top_index a)).map (pair_to_monomial_matrix p _) := by
  simp [support_pair, hp]

theorem diag_eq_gen (e : ℕ) : D.depth_height_bound e e = D.step_infimum_submodule e := submodule_filtration_coefficient_maps.extend_submodule_self _
theorem diag_le_gen {e e' : ℕ} (h : e ≤ e') : D.depth_height_bound e e' ≤ D.step_infimum_submodule e' := submodule_filtration_coefficient_maps.extend_submodule_le_filtration D.bilinear_form_sum_is_good_family h

private theorem diag_map_eq_gen_map {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.depth_height_bound e e').map (pair_to_monomial_matrix p e') = (D.step_infimum_submodule e).map (pair_to_monomial_matrix p e) := submodule_filtration_coefficient_maps.iterate_map_eq_map hp h

private theorem diag_antitone_upper {e e' E : ℕ} (h : e ≤ e') (h' : e' ≤ E) : D.depth_height_bound e E ≤ D.depth_height_bound e' E :=
  (submodule_filtration_coefficient_maps.iterate_le_iterate_of_le h h').trans (submodule_filtration_coefficient_maps.matrix_span_monotone (D.diag_le_gen h) E)

variable [Infinite K]

private theorem exists_property {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.twisted_all_steps_in_complement p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes : ∀ᶠ s : OnePoint K in cofinite, ∀ v, D.linear_2 v (embed_pair_at_index s) ≠ 0 :=
    eventually_all.2 fun v => linear_product_factorization_valuations.eventually_nonvanishing fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (linear_product_factorization_valuations.eventually_nonvanishing h)).exists
  exact ⟨embed_pair_at_index s, ⟨pair_s_one_ne_zero s, hs⟩, hl⟩

private theorem exists_unit_element_step_submodule_rank_defects : ∃ p, D.twisted_all_steps_in_complement p := (D.exists_property (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem diag_inf_map_eq_map {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.depth_height_bound e (e' + 1) ⊓ (D.step_infimum_submodule e').map (bidiagonal_matrix α β e') = (D.depth_height_bound e e').map (bidiagonal_matrix α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (D.diag_le_gen he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.exists_property h
    refine submodule_filtration_coefficient_maps.iterate_inf_map_bound (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.bilinear_form_sum_is_good_family
      ⟨charpoly_coeff_vector_truncation.linear_form_degree_bound_charpoly_coeff_vector_truncation _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T · _) (binary_fn_equals_poly_fn p.2 (-p.1) d).symm).trans (D.succ_valuation_pair_identity hp d)
  · rw [binary_fn_equals_poly_fn]
    exact submodule_filtration_coefficient_maps.extend_submodule_map_le_extend he (by have := cocycle_rotation_degree_bounds.linear_form_natDegree_le_one α β; omega)

private theorem diag_vanish_inf_eq_diag {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.depth_height_bound e (e' + 1)).reindex_T (bidiagonal_matrix α β e') ⊓ D.step_infimum_submodule e' = D.depth_height_bound e e' := by
  have := congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (bidiagonal_matrix α β e')) (D.diag_inf_map_eq_map h he)
  rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_map, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_map, linear_product_factorization_valuations.vanishing_of_twist h, sup_bot_eq, sup_bot_eq] at this

private theorem diag_orthogonal_vanish {p : K × K} (hp : D.twisted_all_steps_in_complement p) {e e' : ℕ} (he : e ≤ e') :
    (D.depth_height_bound e (e' + 1)).reindex_T (bidiagonal_matrix p.2 (-p.1) e') = D.depth_height_bound e e' := by
  rw [← D.diag_vanish_inf_eq_diag (linear_product_factorization_valuations.linear_form_ne_zero hp.1) he, left_eq_inf, ← D.succ_valuation_pair_identity hp]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ (D.diag_le_gen (he.trans e'.le_succ))

theorem degree_of_diag_offset (e j : ℕ) : finite_strict_complete_distance.log_cubed_bound (D.depth_height_bound e (e + j)) = finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule e) + j * D.density_x e := by
  obtain ⟨p, hp⟩ := D.exists_unit_element_step_submodule_rank_defects
  induction j with
  | zero => simpa using congrArg finite_strict_complete_distance.log_cubed_bound (D.diag_eq_gen e)
  | succ j ih =>
    rw [← add_assoc, linear_product_factorization_valuations.valuation_split_perpendicular hp.1 (D.depth_height_bound e (e + j + 1)), D.diag_orthogonal_vanish hp (Nat.le_add_right e j), ih,
      D.diag_map_eq_gen_map hp.1 (by omega), D.norm_map_divisor_eq hp]
    push_cast
    ring

private theorem diag_eq_gen_large {e e' : ℕ} (he : 2 * D.total_rank_sum < e) (h : e ≤ e') : D.depth_height_bound e e' = D.step_infimum_submodule e' := by
  refine cocycle_rotation_degree_bounds.submodule_antisymm_via_rank (D.diag_le_gen h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [degree_of_diag_offset, D.large_e_is_const he]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 * D.total_rank_sum := ⟨e - 2 * D.total_rank_sum, by omega⟩
  rw [add_right_comm, norm_divisor_shifted_formula_public, norm_divisor_shifted_formula_public]
  push_cast
  ring

omit [Infinite K] in
private theorem min_bound_with_constant (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.total_rank_sum + 1) ≤ e' + 2 * D.total_rank_sum := by omega

theorem chain_is_chain (e : ℕ) : (D.bounded_submodule_family e).truncation_cone_approximation := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | coroot_commutes_with_other_e
  · exact matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty _ _
  have deg := D.natDegree_bound_step_submodule_rank_defects
  have lin := cocycle_rotation_degree_bounds.linear_form_natDegree_le_one α β
  have comm : poly_shift_matrix D.polynomial_product_over_places (e' + 1) (e' + 2 * D.total_rank_sum + 1) * bidiagonal_matrix α β e' =
      bidiagonal_matrix α β (e' + 2 * D.total_rank_sum) * poly_shift_matrix D.polynomial_product_over_places e' (e' + 2 * D.total_rank_sum) := by
    rw [binary_fn_equals_poly_fn, binary_fn_equals_poly_fn, cocycle_rotation_degree_bounds.trunc_matrix_mul_trunc_matrix _ (by omega), cocycle_rotation_degree_bounds.trunc_matrix_mul_trunc_matrix _ (by omega),
      mul_comm D.polynomial_product_over_places]
  rw [bounded_submodule_family, bounded_submodule_family, add_right_comm e' 1, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, comm, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap,
    ← D.diag_vanish_inf_eq_diag h (D.min_bound_with_constant e coroot_commutes_with_other_e), matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, divisor_colength_eq_top, inf_top_eq]

set_option linter.unusedSectionVars false in
theorem chain_function_is_monotone : Monotone D.bounded_submodule_family := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | coroot_commutes_with_other_e
  · exact (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty _ _).le
  · exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ (D.diag_antitone_upper (min_le_min_right _ h) (D.min_bound_with_constant e₂ coroot_commutes_with_other_e))

set_option linter.unusedSectionVars false in
theorem chain_zero_is_bot (e' : ℕ) : D.bounded_submodule_family 0 e' = ⊥ := by
  have bot : D.depth_height_bound 0 (e' + 2 * D.total_rank_sum) = ⊥ :=
    (congrArg (submodule_filtration_coefficient_maps.matrix_image · _) (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty (D.step_infimum_submodule 0) ⊥)).trans (submodule_filtration_coefficient_maps.extend_submodule_bot _ _)
  rw [bounded_submodule_family, Nat.zero_min, bot, submodule_trivial]

theorem chain_large_is_top {e : ℕ} (he : 2 * D.total_rank_sum < e) (e' : ℕ) : D.bounded_submodule_family e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | coroot_commutes_with_other_e
  · exact matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty _ _
  · rw [bounded_submodule_family, D.diag_eq_gen_large (by omega) (D.min_bound_with_constant e coroot_commutes_with_other_e), divisor_colength_eq_top]

theorem lower_bound_le_upper_bound_step_submodule_rank_defects {e e' : ℕ} (h : e ≤ e') : D.depth_height_bound e e' ≤ D.bounded_submodule_family e e' := by
  rcases lt_or_ge (2 * D.total_rank_sum) e with he | he
  · exact le_top.trans_eq (D.chain_large_is_top he e').symm
  · rw [bounded_submodule_family, min_eq_left (he.trans (Nat.le_succ _))]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 (submodule_filtration_coefficient_maps.extend_submodule_map_le_extend h (by have := D.natDegree_bound_step_submodule_rank_defects; omega))

theorem single_lower_le_upper_bound {e e' : ℕ} (h : e' ≤ e) : D.step_infimum_submodule e' ≤ D.bounded_submodule_family e e' :=
  (D.diag_eq_gen e').ge.trans ((D.lower_bound_le_upper_bound_step_submodule_rank_defects le_rfl).trans (D.chain_function_is_monotone h e'))

omit [Infinite K] in
private theorem eval_nonzero_at_point {p : K × K} (hp : D.twisted_all_steps_in_complement p) : charpoly_coeff_vector_truncation.val p (2 * D.total_rank_sum) D.polynomial_product_over_places ≠ 0 := by
  have prod : ∀ s : Finset (Fin k), charpoly_coeff_vector_truncation.val p (∑ v ∈ s, 2 * D.R v) (∏ v ∈ s, matrix_row_to_poly (D.g v) 0 ^ (2 * D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [charpoly_coeff_vector_truncation.homogenized_eval_expanded]
    | insert v s boolean_component_weight ih =>
      rw [Finset.sum_insert boolean_component_weight, Finset.prod_insert boolean_component_weight, charpoly_coeff_vector_truncation.val_mul_degree_bound p (charpoly_coeff_vector_truncation.matrix_entry_power_degree_bound _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => charpoly_coeff_vector_truncation.matrix_entry_power_degree_bound _ _ _)),
        charpoly_coeff_vector_truncation.val_row_pow]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [double_equals_sum_double_R]
  exact prod _

omit [Infinite K] in
private theorem map_inequality_upper_le_lower {p : K × K} (hp : D.twisted_all_steps_in_complement p) (e e' : ℕ) :
    (D.bounded_submodule_family e e').map (pair_to_monomial_matrix p e') ≤ (D.step_infimum_submodule e).map (pair_to_monomial_matrix p e) := by
  rcases eq_or_ne e' 0 with rfl | coroot_commutes_with_other_e
  · exact (map_zero_index_is_bot p _).trans_le bot_le
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq (D.eval_nonzero_at_point hp).isUnit, ← submodule_filtration_coefficient_maps.eval2_mul_coeff_identity p D.natDegree_bound_step_submodule_rank_defects rfl,
    ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]
  refine (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_map_le_submodule_lattice_operations _ _)).trans ?_
  rw [D.diag_map_eq_gen_map hp.1 (D.min_bound_with_constant e coroot_commutes_with_other_e)]
  exact D.map_divisor_monotone hp.1 (min_le_left _ _)

private theorem map_equality_diagonal {p : K × K} (hp : D.twisted_all_steps_in_complement p) (e : ℕ) :
    (D.bounded_submodule_family e e).map (pair_to_monomial_matrix p e) = (D.step_infimum_submodule e).map (pair_to_monomial_matrix p e) :=
  (D.map_inequality_upper_le_lower hp e e).antisymm (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (D.single_lower_le_upper_bound le_rfl))

def make_bound_element (e : ℕ) : integral_element_structure M := ⟨D.bounded_submodule_family e, D.chain_is_chain e⟩

private theorem bound_element_eval_eq_lower_map (e : ℕ) {p : K × K} (hp : D.twisted_all_steps_in_complement p) : (D.make_bound_element e).support_pair p = (D.step_infimum_submodule e).map (pair_to_monomial_matrix p e) :=
  le_antisymm (iSup_le (D.map_inequality_upper_le_lower hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.map_equality_diagonal hp e).ge)

theorem bound_element_second_component (e : ℕ) : (D.make_bound_element e).rank_in_subset = D.density_x e := by
  obtain ⟨p, hp⟩ := D.exists_unit_element_step_submodule_rank_defects
  rw [← integral_element_structure.pointwise_equals_global_limit _ hp.1, D.bound_element_eval_eq_lower_map e hp, D.norm_map_divisor_eq hp]

theorem bound_element_property (e : ℕ) : (D.make_bound_element e).bdd_above_condition := by
  refine ⟨e * D.density_x e - finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.make_bound_element e).linear_minus_valuation_monotone (Nat.le_add_left j e)).trans ?_
  have low : finite_strict_complete_distance.log_cubed_bound (D.depth_height_bound e (e + j)) ≤ finite_strict_complete_distance.log_cubed_bound ((D.make_bound_element e).b (e + j)) :=
    finite_strict_complete_distance.rank_mono_x (D.lower_bound_le_upper_bound_step_submodule_rank_defects (Nat.le_add_right e j))
  rw [degree_of_diag_offset] at low
  simp only [bound_element_second_component, Nat.cast_add]
  linarith

theorem bound_element_eval_nonzero_point (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.make_bound_element e).support_pair p = (D.bounded_submodule_family e e).map (pair_to_monomial_matrix p e) := by
  refine (cocycle_rotation_degree_bounds.submodule_antisymm_via_rank (le_iSup (α := M.Sub Unit) (fun e' => ((D.make_bound_element e).b e').map (pair_to_monomial_matrix p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.exists_unit_element_step_submodule_rank_defects
  rw [show (⨆ e', _) = (D.make_bound_element e).support_pair p from rfl, integral_element_structure.pointwise_equals_global_limit _ hp, bound_element_second_component, ← D.norm_map_divisor_eq hp', ← D.map_equality_diagonal hp']
  rcases e with _ | e
  · rw [map_zero_index_is_bot, map_zero_index_is_bot]
  · exact ((D.make_bound_element _).valuation_difference_formula_filtration_winding_number_lattice hp'.1 e).trans ((D.make_bound_element _).valuation_difference_formula_filtration_winding_number_lattice hp e).symm

theorem bound_element_eval_at_valid_point (e : ℕ) {p : K × K} (hp : D.twisted_all_steps_in_complement p) : (D.make_bound_element e).support_pair p = (D.step_infimum_submodule e).map (pair_to_monomial_matrix p e) :=
  D.bound_element_eval_eq_lower_map e hp

private theorem shift_invariance_of_lower_bound {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.twisted_all_steps_in_complement (matrix_to_pair g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.depth_height_bound e (e' + q)).reindex_T (poly_shift_matrix (matrix_row_to_poly g 0 ^ q) e' (e' + q)) = D.depth_height_bound e e' := by
  induction q with
  | zero => exact (congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T · _) (cocycle_rotation_degree_bounds.trunc_matrix_one_diag e')).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one _)
  | succ q ih =>
    have step := D.diag_orthogonal_vanish hoff (he.trans (Nat.le_add_right e' q))
    rw [matrix_to_pair, neg_neg, binary_fn_equals_poly_fn] at step
    rw [pow_succ', ← cocycle_rotation_degree_bounds.trunc_matrix_mul_trunc_matrix _ (e' := e' + q) (by have := charpoly_coeff_vector_truncation.matrix_entry_power_degree_bound g 0 q; omega),
      ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, ← ih]
    exact congrArg _ step

theorem map_of_lower_bound_eq_bound_element_action {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.twisted_all_steps_in_complement (matrix_to_pair g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.depth_height_bound e (e + j)).map (truncated_inverse_product g q _) = (D.make_bound_element e).truncation_submodule g q := by
  refine cocycle_rotation_degree_bounds.submodule_antisymm_via_rank ?_ (le_of_eq ?_)
  · refine (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (D.lower_bound_le_upper_bound_step_submodule_rank_defects (Nat.le_add_right e j))).trans ?_
    rw [cocycle_rotation_degree_bounds.submodule_map_commute hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.make_bound_element e).b n).reindex_T (matrix_to_companion_matrix g n)).map (trunc K q n)) (e + j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := cocycle_rotation_degree_bounds.rank_decomposition_via_kernel_image (companion_matrix_kernel_trivial (pow_ne_zero q (charpoly_coeff_vector_truncation.g_zero_zero_nonzero hg)) (e + i) q
      (charpoly_coeff_vector_truncation.matrix_entry_power_degree_bound g 0 q)) (submodule_filtration_coefficient_maps.submodule_map_coefficient_identity hg q (e + i)) (D.depth_height_bound e (e + i + q))
    rw [D.shift_invariance_of_lower_bound hoff (Nat.le_add_right e i), add_assoc, degree_of_diag_offset, degree_of_diag_offset, Nat.cast_add] at count
    rw [integral_element_structure.basis_map_formula _ hg, bound_element_second_component]
    linarith

theorem lower_bound_implies_bound_le {e : ℕ} {𝔟 : integral_element_structure M} (h : D.step_infimum_submodule e ≤ 𝔟.b e) : D.make_bound_element e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.exists_unit_element_step_submodule_rank_defects
  have below : ∀ d ≤ e, D.step_infimum_submodule d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.succ_valuation_pair_identity hp, ← 𝔟.sat _ _ d (linear_product_factorization_valuations.linear_form_ne_zero hp.1)]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ ih) h hd
  refine integral_element_structure.le_iff_forall_b_le.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | coroot_commutes_with_other_e
  · exact (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty _ _).le
  rw [← (cocycle_rotation_degree_bounds.basis_product_compatibility_bound 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.total_rank_sum) (by rw [double_equals_sum_double_R])]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ ((submodule_filtration_coefficient_maps.matrix_span_monotone (below _ (min_le_left _ _)) _).trans
    (submodule_filtration_coefficient_maps.extend_submodule_le_filtration 𝔟.sat.mul (D.min_bound_with_constant e coroot_commutes_with_other_e)))

set_option linter.unusedSectionVars false in
theorem unit_set_membership_of_bounds {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 (Fin e') (D.bounded_submodule_family e e') ∧ matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 (Fin e') (D.step_infimum_submodule e') := by
  have word : ∀ n, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 (Fin n) (D.step_infimum_submodule n) := fun n =>
    submodule_filtration_coefficient_maps.generic_iInf fun v => (submodule_filtration_coefficient_maps.generic_iInf fun j => (h v _).comap _).map _
  exact ⟨(submodule_filtration_coefficient_maps.generic_iSup fun i => (word _).map _).comap _, word e'⟩

theorem range_of_bound_elements_finite : (Set.range fun a => D.make_bound_element (D.top_index a)).Finite := by
  refine ((Set.finite_Iic (2 * D.total_rank_sum + 1)).image D.make_bound_element).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.top_index a) (2 * D.total_rank_sum + 1), Set.mem_Iic.2 (min_le_right _ _), integral_element_structure.ext (funext fun e' => ?_)⟩
  simp only [make_bound_element, bounded_submodule_family]
  rw [min_assoc, min_self]
theorem step_function_antitone_step_submodule_rank_defects : Antitone fun a => D.make_bound_element (D.top_index a) := fun _ _ h => D.chain_function_is_monotone (D.antitone_step_submodule_rank_defects h)
theorem step_function_locally_constant_step_submodule_rank_defects (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.make_bound_element (D.top_index s) = D.make_bound_element (D.top_index a) :=
  (D.locally_constant a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
theorem step_function_attains_top : ∃ a, D.make_bound_element (D.top_index a) = integral_element_structure.const ⊤ :=
  ⟨-D.total_rank_sum, integral_element_structure.ext (funext fun e => (D.chain_large_is_top D.neg_c_exceeds_2c e).trans (integral_element_structure.const_top_eval e).symm)⟩
theorem step_function_attains_bot : ∃ a, D.make_bound_element (D.top_index a) = integral_element_structure.const ⊥ :=
  ⟨D.total_rank_sum + 1, integral_element_structure.ext (funext fun e => (D.at_c_plus_one_is_zero ▸ D.chain_zero_is_bot e).trans (integral_element_structure.const_bot_eval e).symm)⟩
def mk_step_function_data : step_function_structure_matrix_step_filtration_foundations M :=
  ⟨fun a => D.make_bound_element (D.top_index a), D.range_of_bound_elements_finite, fun _ => D.bound_element_property _, D.step_function_antitone_step_submodule_rank_defects, D.step_function_locally_constant_step_submodule_rank_defects, D.step_function_attains_top, D.step_function_attains_bot⟩
abbrev h (D : matrix_step_function_data_structure M k) (h_top_val_eq_one : M.top_val = 1) : step_function_structure_matrix_step_filtration_foundations M := D.mk_step_function_data
end matrix_step_function_data_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
