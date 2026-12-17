module
public import Proofs.step_infimum_distance_metric
public import Proofs.lattice_discriminant_bounds
import Proofs.filtration_step_pairings
import Proofs.filtration_step_pairings_2
import Proofs.bidiagonal_valuation_decomp
import Proofs.step_function_convolution_2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem monotone_map_preserves_bound {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.to_module_map (D.z v)) (e : ℕ) : d.to_onnf_abbrev _ (D.step_infimum_submodule e) ≤ D'.step_infimum_submodule e := by
  classical
  unfold matrix_step_function_data_structure.step_infimum_submodule
  refine le_iInf fun v => ((d.to_onnf_abbrev _).mono (iInf_le _ v)).trans ?_
  have hu := (matrix_map_det_nonzero (D.det v) e).isUnit
  rw [d.determinant_map_equiv (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu), hg, hR, hz v]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ?_
  unfold singletons_iInf
  exact le_iInf fun j => ((d.to_onnf_abbrev _).mono (iInf_le _ j)).trans (d.le_comap _ _)
namespace matrix_step_function_data_structure
variable (D : matrix_step_function_data_structure M k)
theorem step_of_eval_map_decomposition (p : K × K) (a : ℝ) : (D.mk_step_function_data.support_pair p).step a = (D.make_bound_element (D.top_index a)).support_pair p :=
  (D.mk_step_function_data.step_is p).step_eval_eq a
theorem step_id_on_valid {p : K × K} (hp : D.twisted_all_steps_in_complement p) : D.mk_step_function_data.support_pair p = D.support_pair p :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by rw [step_of_eval_map_decomposition, D.step_map_divisor_eval hp, D.eq_map_step_submodule_rank_defects _ hp])
set_option linter.unusedVariables false in
theorem bound_at_infinity {p : K × K} (hp : p ≠ 0) : is_step_function_matrix_step_filtration_foundations (D.mk_step_function_data.support_pair p) D.total_rank_sum := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [step_of_eval_map_decomposition, step_of_eval_map_decomposition, top_index, top_index, Int.ceil_intCast]
  · rw [step_of_eval_map_decomposition, filtration_step_bounds_pairings.large_is_top D (by simp [top_index, Int.ceil_neg]; omega),
      integral_element_structure.const_eq_set]
  · rw [step_of_eval_map_decomposition, show D.top_index (D.total_rank_sum + 1) = 0 by simp [top_index], filtration_step_bounds_pairings.at_zero_is_bot,
      integral_element_structure.const_eq_set]
private theorem step_shift_formula (p : K × K) (j : ℕ) :
    (D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j) = (D.make_bound_element (j + 1)).support_pair p := by
  rw [step_of_eval_map_decomposition, filtration_step_bounds_pairings.d_function_shift_eq_succ]
theorem bound_as_sum_of_steps {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    finite_strict_complete_distance.is_pow_of_succ (D.step_infimum_submodule e) = ∑ j ∈ Finset.range e, finite_strict_complete_distance.is_pow_of_succ ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j)) := by
  simp only [step_shift_formula, integral_element_structure.norm_of_eq_step_size _ hp, eq_step_submodule_rank_defects, density_x, Nat.add_one_sub_one]
  rw [Finset.sum_range_sub (fun j => finite_strict_complete_distance.is_pow_of_succ (D.step_infimum_submodule j)), linear_product_factorization_valuations.size_zero_submodule_is_zero, sub_zero]
theorem equals_sum {p : K × K} (hp : p ≠ 0) : (D.mk_step_function_data.support_pair p).step_mean = ∑ v, (D.z v).step_mean := by
  have h := (D.bound_at_infinity hp).eq_integral_step
  have h' := D.degree_of_module_equals_linear_plus_sum 0
  rw [zero_add] at h'
  simp only [Nat.cast_zero, zero_mul, zero_add] at h'
  rw [← D.bound_as_sum_of_steps hp, h', Finset.sum_add_distrib, ← Finset.sum_mul] at h
  simp only [total_rank_sum, Nat.cast_sum] at h
  linarith
theorem sum_bound_quadratic_identity {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.total_rank_sum), finite_strict_complete_distance.is_pow_of_succ (D.step_infimum_submodule (e + 1)) =
    (norm_from_origin (D.mk_step_function_data.support_pair p) ^ 2 + (2 * D.total_rank_sum + 1) * ∑ v, (D.z v).step_mean + D.total_rank_sum * (D.total_rank_sum + 1) * M.top_val) / 2 := by
  have hI := D.bound_at_infinity hp
  have h1 :=
    filtration_step_bounds_pairings.double_sum_reindex_filtration_step_bounds_pairings_3 (fun j => finite_strict_complete_distance.is_pow_of_succ ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j))) (2 * D.total_rank_sum)
  simp only [← D.bound_as_sum_of_steps hp] at h1
  rw [h1, hI.sq_norm_eq_integral_sq, ← D.equals_sum hp]
  have h2 := hI.eq_integral_step
  have h3 : ∑ j ∈ Finset.range (2 * D.total_rank_sum),
        ((2 * D.total_rank_sum : ℕ) - j : ℝ) * finite_strict_complete_distance.is_pow_of_succ ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j)) =
      (∑ j ∈ Finset.range (2 * D.total_rank_sum),
          (2 * ((D.total_rank_sum : ℝ) - j) - 1) * finite_strict_complete_distance.is_pow_of_succ ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j)) +
        (2 * D.total_rank_sum + 1) *
          ∑ j ∈ Finset.range (2 * D.total_rank_sum), finite_strict_complete_distance.is_pow_of_succ ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - j))) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h3, ← h2]
  ring
set_option linter.unusedSectionVars false in
theorem tendsto_limit_of_sequence {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) : Tendsto
    (fun e : ℕ => finite_strict_complete_distance.is_pow_of_succ (M := M) (𝔟.b e ⊓ D.step_infimum_submodule e) - (e - D.total_rank_sum) * 𝔟.rank_in_subset) atTop (𝓝 (D.basis_defect_sum 𝔟)) := by
  have hq : ∑ v, 2 * D.R v = 2 * D.total_rank_sum := by rw [total_rank_sum, Finset.mul_sum]
  have hj := 𝔟.tendsto_meet_intersection D.g D.det D.reduced_matrix_construction (fun v => 2 * D.R v) fun v => reverse_window_sequence (D.z v) (D.R v)
  beta_reduce at hj
  rw [hq] at hj
  simp only [← distance_function_infimum_formula] at hj
  rw [← Filter.tendsto_add_atTop_iff_nat (2 * D.total_rank_sum)]
  convert (hj.sub h.limit_converges_to_c).sub_const (D.total_rank_sum * 𝔟.rank_in_subset) using 1
  · funext e
    push_cast
    ring
  · simp only [basis_defect_sum, integral_element_structure.local_energy_density, Finset.sum_sub_distrib, ← Finset.sum_mul, total_rank_sum, Nat.cast_sum]
    ring_nf
theorem limit_upper_bound_step_submodule_rank_defects {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {p : K × K} (hp : p ≠ 0) :
    D.basis_defect_sum 𝔟 ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.support_pair p)) (D.mk_step_function_data.support_pair p) := by
  refine le_of_tendsto (D.tendsto_limit_of_sequence h) (eventually_atTop.2 ⟨2 * D.total_rank_sum, fun e he => ?_⟩)
  have h1 := filtration_step_bounds_pairings.step_sum_decomposition_filtration_step_bounds_pairings_3 (D.bound_at_infinity hp) (𝔟.support_pair p) he
  have h2 := filtration_step_bounds_pairings.filtration_meet_sum_bound D 𝔟 hp e
  simp only [step_shift_formula, integral_element_structure.norm_of_eq_step_size _ hp] at h1
  linarith
private theorem limit_minus_linear_identity (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((D.make_bound_element e).support_pair p)) (D.mk_step_function_data.support_pair p) = finite_strict_complete_distance.is_pow_of_succ (D.step_infimum_submodule e) - (e - D.total_rank_sum) * D.density_x e := by
  have h1 :=
    filtration_step_bounds_pairings.step_sum_decomposition_filtration_step_bounds_pairings_3 (D.bound_at_infinity hp) ((D.make_bound_element e).support_pair p) (n := e + 2 * D.total_rank_sum) (by omega)
  rw [Finset.sum_range_add] at h1
  have h2 : ∀ i ∈ Finset.range e,
      finite_strict_complete_distance.is_pow_of_succ (M := M) ((D.make_bound_element e).support_pair p ⊓ (D.mk_step_function_data.support_pair p).step (D.total_rank_sum - i)) =
        finite_strict_complete_distance.is_pow_of_succ (M := M) ((D.mk_step_function_data.support_pair p).step (D.total_rank_sum - i)) := fun i hi => by
    rw [step_shift_formula,
      inf_eq_right.2 (integral_element_structure.monotone_in_height_filtration_winding_number_lattice (filtration_step_bounds_pairings.monotone_filtration_step_bounds_pairings D (by simp at hi; omega)) p)]
  have h3 : ∀ i ∈ Finset.range (2 * D.total_rank_sum),
      finite_strict_complete_distance.is_pow_of_succ (M := M) ((D.make_bound_element e).support_pair p ⊓ (D.mk_step_function_data.support_pair p).step (D.total_rank_sum - (e + i : ℕ))) =
        D.density_x e := fun i _ => by
    rw [step_shift_formula, inf_eq_left.2 (integral_element_structure.monotone_in_height_filtration_winding_number_lattice (filtration_step_bounds_pairings.monotone_filtration_step_bounds_pairings D (by omega)) p),
      integral_element_structure.norm_of_eq_step_size _ hp, eq_step_submodule_rank_defects]
  rw [Finset.sum_congr rfl h2, ← D.bound_as_sum_of_steps hp, Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, integral_element_structure.norm_of_eq_step_size _ hp, eq_step_submodule_rank_defects] at h1
  push_cast at h1
  linarith
theorem limit_equals_projection_eval (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.basis_defect_sum (D.make_bound_element e) = inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((D.make_bound_element e).support_pair p)) (D.mk_step_function_data.support_pair p) := by
  refine le_antisymm (D.limit_upper_bound_step_submodule_rank_defects (D.unnamed_step_submodule_rank_defects e) hp) ?_
  rw [D.limit_minus_linear_identity e hp]
  refine ge_of_tendsto (D.tendsto_limit_of_sequence (D.unnamed_step_submodule_rank_defects e)) (eventually_atTop.2 ⟨e, fun n hn => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : D.shifted_supremum_submodule e (e + j) ≤ (D.make_bound_element e).b (e + j) ⊓ D.step_infimum_submodule (e + j) :=
    le_inf (D.diag_le_diag (by omega)) (D.submodule_le_module_at_larger_level (by omega))
  have h2 := finite_strict_complete_distance.rank_monotone_in_naturals h1
  rw [D.diag_add_j] at h2
  rw [eq_step_submodule_rank_defects]
  push_cast
  linarith
theorem limit_subadditivity {𝔟 approx_extension : integral_element_structure M} (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    D.basis_defect_sum 𝔟 + D.basis_defect_sum approx_extension ≤ D.basis_defect_sum (𝔟.min_add_x approx_extension) + D.basis_defect_sum (𝔟.inf_2 approx_extension) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_limit_of_sequence h).add (D.tendsto_limit_of_sequence h'))
    ((D.tendsto_limit_of_sequence (h.min_add_x h')).add (D.tendsto_limit_of_sequence (h.inf_2 h'))) fun e => ?_
  have hm := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (𝔟.b e ⊓ D.step_infimum_submodule e) (approx_extension.b e ⊓ D.step_infimum_submodule e)
  have h1 : 𝔟.b e ⊓ D.step_infimum_submodule e ⊔ approx_extension.b e ⊓ D.step_infimum_submodule e ≤ (𝔟.min_add_x approx_extension).b e ⊓ D.step_infimum_submodule e :=
    sup_le (inf_le_inf_right _ (integral_element_structure.le_iff_forall_b_le.1 integral_element_structure.first_le_join e))
      (inf_le_inf_right _ (integral_element_structure.le_iff_forall_b_le.1 integral_element_structure.second_le_join e))
  have h2 : 𝔟.b e ⊓ D.step_infimum_submodule e ⊓ (approx_extension.b e ⊓ D.step_infimum_submodule e) = (𝔟.inf_2 approx_extension).b e ⊓ D.step_infimum_submodule e := by
    show _ = 𝔟.b e ⊓ approx_extension.b e ⊓ D.step_infimum_submodule e
    exact (inf_inf_distrib_right _ _ _).symm
  have hr : ((e : ℝ) - D.total_rank_sum) * (𝔟.min_add_x approx_extension).rank_in_subset + ((e : ℝ) - D.total_rank_sum) * (𝔟.inf_2 approx_extension).rank_in_subset =
      ((e : ℝ) - D.total_rank_sum) * 𝔟.rank_in_subset + ((e : ℝ) - D.total_rank_sum) * approx_extension.rank_in_subset := by
    rw [← mul_add, ← mul_add, integral_element_structure.rate_additivity_join_meet h h']
  rw [h2] at hm
  linarith [finite_strict_complete_distance.rank_monotone_in_naturals h1]
theorem limit_monotone_under_map {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) (D' : matrix_step_function_data_structure N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.to_module_map (D.z v)) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) : D.basis_defect_sum 𝔟 ≤ D'.basis_defect_sum (𝔟.map_gen_x d) := by
  obtain ⟨hf, hrk, -, -⟩ := 𝔟.restriction_properties d h
  have h_matrix_eq : D'.total_rank_sum = D.total_rank_sum := by simp [total_rank_sum, hR]
  refine le_of_tendsto_of_tendsto' (D.tendsto_limit_of_sequence h) (D'.tendsto_limit_of_sequence hf) fun e => ?_
  rw [hrk, h_matrix_eq]
  have hs : d.to_onnf_abbrev (Fin e) (𝔟.b e) ≤ (𝔟.map_gen_x d).b e :=
    linear_product_factorization_valuations.seq_le_norm_seq (fun e => d.to_onnf_abbrev (Fin e) (𝔟.b e)) e
  have h1 : d.to_onnf_abbrev _ (𝔟.b e ⊓ D.step_infimum_submodule e) ≤ (𝔟.map_gen_x d).b e ⊓ D'.step_infimum_submodule e :=
    ((d.to_onnf_abbrev _).mono.map_inf_le _ _).trans (inf_le_inf hs (monotone_map_preserves_bound d D D' hg hR hz e))
  linarith [finite_strict_complete_distance.rank_monotone_in_naturals h1, d.length_preserved_by_graded _ (𝔟.b e ⊓ D.step_infimum_submodule e)]
omit [Infinite K] in
private theorem limit_integral_representation (c : step_function_structure_matrix_step_filtration_foundations M) :
    Integrable (fun a => D.basis_defect_sum (c.step a) - if a < 0 then ∑ v, (D.z v).step_mean else 0) ∧
      D.divisibility_relation c = ∫ a, (D.basis_defect_sum (c.step a) - if a < 0 then ∑ v, (D.z v).step_mean else 0) := by
  have hi : ∀ v, Integrable fun a =>
      (c.step a).local_energy_density (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).step_mean else 0 := fun v =>
    filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 : integral_element_structure M => 𝔟.local_energy_density (D.g v) (D.z v) (D.R v))
      ((filtration_step_bounds_pairings.const_step_matrix_action (D.det v) (D.int v) ⊥).trans
        (by rw [step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties]))
      ((filtration_step_bounds_pairings.const_step_matrix_action (D.det v) (D.int v) ⊤).trans (step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm _))
  have hd : Integrable fun a => (c.step a).sup_value := by
    simpa using
      filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c integral_element_structure.sup_value (integral_element_structure.const_satisfies_with_zero_limit ⊥).2 (integral_element_structure.const_satisfies_with_zero_limit ⊤).2
  have he : ∀ a, D.basis_defect_sum (c.step a) - (if a < 0 then ∑ v, (D.z v).step_mean else 0) =
      ∑ v, ((c.step a).local_energy_density (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).step_mean else 0) -
        (c.step a).sup_value := by
    intro a
    split_ifs <;> simp [basis_defect_sum, Finset.sum_sub_distrib, sub_right_comm]
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun v _ => hi v).sub hd, ?_⟩
  rw [integral_sub (integrable_finsetSum _ fun v _ => hi v) hd,
    integral_finsetSum _ fun v _ => hi v]
  rfl
private theorem norm_of_eval_le_sum_of_norms (c : step_function_structure_matrix_step_filtration_foundations M) {p : K × K} (hp : p ≠ 0) :
    D.divisibility_relation c ≤ inner_product_form (c.support_pair p) (D.mk_step_function_data.support_pair p) := by
  obtain ⟨hi, he⟩ := D.limit_integral_representation c
  obtain ⟨hi', coroot_commutes_with_other_e⟩ := filtration_step_bounds_pairings.pairing_integral_formula_orthogonal_pair_lattice_steps (c.support_pair p) (D.mk_step_function_data.support_pair p)
  rw [D.equals_sum hp] at hi' coroot_commutes_with_other_e
  rw [he, coroot_commutes_with_other_e]
  refine integral_mono hi hi' fun a => ?_
  simp only [step_function_structure_matrix_step_filtration_foundations.support_pair, step_function_props.step_eval_eq]
  exact sub_le_sub_right (D.limit_upper_bound_step_submodule_rank_defects (c.deg a) hp) _
theorem norm_le_total_norm (c : step_function_structure_matrix_step_filtration_foundations M) : D.divisibility_relation c ≤ c.cofinite_limit_distance D.mk_step_function_data :=
  ge_of_tendsto' (step_function_structure_matrix_step_filtration_foundations.tendsto_cross_ratio_cofinite c D.mk_step_function_data) fun s => D.norm_of_eval_le_sum_of_norms c (one_point_coord_nonzero s)
theorem norm_of_d_eq_total_norm : D.divisibility_relation D.mk_step_function_data = D.mk_step_function_data.cofinite_limit_distance D.mk_step_function_data := by
  have hp : ((1 : K), (0 : K)) ≠ 0 := by simp
  refine le_antisymm (D.norm_le_total_norm _) (le_of_eq ?_)
  rw [step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square _ hp, ← norm_sq_eq_sq_norm, (D.limit_integral_representation _).2,
    (filtration_step_bounds_pairings.pairing_integral_formula_orthogonal_pair_lattice_steps _ _).2, D.equals_sum hp]
  congr 1
  funext a
  rw [step_of_eval_map_decomposition, ← D.limit_equals_projection_eval _ hp]
  rfl
end matrix_step_function_data_structure
theorem pairing_le_sum_of_distances_matrix_step_filtration_foundations_3 (D D' : matrix_step_function_data_structure M k) (hg : D.g = D'.g) : D.mk_step_function_data.sqrt_combined_distance D'.mk_step_function_data ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have hD : ∀ c : step_function_structure_matrix_step_filtration_foundations M, D.divisibility_relation c = ∑ v, c.lipschitz_extension (D.g v) (D.z v) - c.sup_value := fun c => by
    rw [matrix_step_function_data_structure.divisibility_relation, Finset.sum_congr rfl fun v _ => (step_function_structure_matrix_step_filtration_foundations.c_trunc_eq_c_finite (D.det v) c (D.int v)).symm]
  have hD' : ∀ c : step_function_structure_matrix_step_filtration_foundations M, D'.divisibility_relation c = ∑ v, c.lipschitz_extension (D.g v) (D'.z v) - c.sup_value := fun c => by
    rw [matrix_step_function_data_structure.divisibility_relation,
      Finset.sum_congr rfl fun v _ => (step_function_structure_matrix_step_filtration_foundations.c_trunc_eq_c_finite (D'.det v) c (D'.int v)).symm, hg]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    step_function_structure_matrix_step_filtration_foundations.sup_norm_lipschitz_pair (D.det v) D.mk_step_function_data D'.mk_step_function_data (D.z v) (D'.z v)
  rw [← Finset.sum_mul] at hs
  simp only [Finset.sum_sub_distrib] at hs
  have a1 := hD D'.mk_step_function_data ▸ D.norm_le_total_norm D'.mk_step_function_data
  have a2 := hD' D.mk_step_function_data ▸ D'.norm_le_total_norm D.mk_step_function_data
  have a3 := hD D.mk_step_function_data ▸ D.norm_of_d_eq_total_norm
  have a_le_t_minus_invR_times_J_with_Q := hD' D'.mk_step_function_data ▸ D'.norm_of_d_eq_total_norm
  have hc := filtration_step_bounds_pairings.symmetric_filtration_step_bounds_pairings D.mk_step_function_data D'.mk_step_function_data
  unfold step_function_structure_matrix_step_filtration_foundations.sqrt_combined_distance at hs ⊢
  exact filtration_step_bounds_pairings.sqrt_bound_product (Finset.sum_nonneg fun v _ => dist_nonneg) (by linarith)
theorem eval_pairing_le_sum_of_distances (D D' : matrix_step_function_data_structure M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.mk_step_function_data.support_pair p) (D'.mk_step_function_data.support_pair p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine le_trans ?_ (pairing_le_sum_of_distances_matrix_step_filtration_foundations_3 D D' hg)
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_expansion_normed_cone_structure, ← step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square _ hp, ← step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square _ hp]
  linarith [step_function_structure_matrix_step_filtration_foundations.cross_discriminant_bound D.mk_step_function_data D'.mk_step_function_data hp]
theorem u0_lower_bound (D : matrix_step_function_data_structure M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, inner_product_form (D.z v) y ≤ inner_product_form (D.mk_step_function_data.support_pair p) y := by
  have hS : ∀ S : M.Sub Unit,
      ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (D.z v) ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (D.mk_step_function_data.support_pair p) := fun S => by
    have := D.limit_upper_bound_step_submodule_rank_defects (integral_element_structure.const_satisfies_with_zero_limit S).1 hp
    rwa [matrix_step_function_data_structure.basis_defect_sum, (integral_element_structure.const_satisfies_with_zero_limit S).2, sub_zero, integral_element_structure.const_eq_set,
      Finset.sum_congr rfl fun v _ => filtration_step_bounds_pairings.const_step_matrix_action (D.det v) (D.int v) S] at this
  have boolean_component_weight := fun v => filtration_step_bounds_pairings.pairing_integral_formula_orthogonal_pair_lattice_steps y (D.z v)
  obtain ⟨hi, he⟩ := filtration_step_bounds_pairings.pairing_integral_formula_orthogonal_pair_lattice_steps y (D.mk_step_function_data.support_pair p)
  rw [inner_symm_normed_cone_structure, he, Finset.sum_congr rfl fun v _ => (inner_symm_normed_cone_structure _ _).trans (boolean_component_weight v).2,
    ← integral_finsetSum _ fun v _ => (boolean_component_weight v).1]
  refine integral_mono (integrable_finsetSum _ fun v _ => (boolean_component_weight v).1) hi fun a => ?_
  have := hS (y.step a)
  simp only [Finset.sum_sub_distrib, D.equals_sum hp]
  split_ifs <;> simp <;> linarith
theorem eval_at_pair_k2 (D : matrix_step_function_data_structure M 2) (p : K × K) (hp : p ≠ 0) : D.mk_step_function_data.support_pair p = D.z 0 ⊞₂ D.z 1 := by
  refine (step_function_structure_entropy_decomposition_determinant.convolution_eq_of_step_bound (fun a b => ?_) ?_).symm
  · have h := filtration_step_bounds_pairings.step_inf_le_sum_step D ![a, b] p
    rw [Fin.sum_univ_two] at h
    refine le_trans (le_iInf fun v => ?_) h
    fin_cases v
    exacts [inf_le_left, inf_le_right]
  · rw [D.equals_sum hp, Fin.sum_univ_two]
theorem eval_at_pair_k1 (D : matrix_step_function_data_structure M 1) (p : K × K) (hp : p ≠ 0) : D.mk_step_function_data.support_pair p = D.z 0 := by
  refine (step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_3 (fun a => ?_) ?_).symm
  · simpa using filtration_step_bounds_pairings.step_inf_le_sum_step D (fun _ => a) p
  · rw [D.equals_sum hp, Fin.sum_univ_one]
theorem eval_at_pair_k0 (D : matrix_step_function_data_structure M 0) (p : K × K) (hp : p ≠ 0) : D.mk_step_function_data.support_pair p = 0 := by
  have hI := D.bound_at_infinity hp
  rw [show D.total_rank_sum = 0 by simp [matrix_step_function_data_structure.total_rank_sum]] at hI
  refine (step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_3 (fun a => ?_) ?_).symm
  · rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs with ha
    · exact hI.2.1.symm.trans_le ((D.mk_step_function_data.support_pair p).anti (by simpa using ha))
    · exact bot_le
  · rw [D.equals_sum hp, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]
    simp
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
