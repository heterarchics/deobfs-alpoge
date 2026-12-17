module

public import Proofs.partial_sum_norm_bounds

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space finite_strict_complete_distance
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι]

section Normal
variable {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem step_meet_equals_gaussian_pushforward (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariate_gaussian_probability p q r a b) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

private theorem step_meet_val_eq_product (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariate_gaussian_probability p q r a b) : inner_product_form x y = p * q := by
  have q_times_H1_times_exp_le_H1_pi : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := q_times_H1_times_exp_le_H1_pi.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, step_meet_equals_gaussian_pushforward h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((q_times_H1_times_exp_le_H1_pi.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

theorem step_meet_val_multiplicative (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariate_gaussian_probability p q r a b) (h0 : inner_product_form x y = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hx : val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← step_function_structure_entropy_decomposition_determinant.pair_measure_half_line x y, step_meet_equals_gaussian_pushforward h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← step_function_structure_entropy_decomposition_determinant.coupling_real_univ_prod_icI_eq_val_step x y, step_meet_equals_gaussian_pushforward h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, bivariate_gaussian_probability]
  rcases mul_eq_zero.1 ((step_meet_val_eq_product h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal

theorem step_meet_val_multiplicative_disjoint {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x'.is_valid_path I')
    (hd : Disjoint I I') (a b : ℝ) :
    log_cubed_bound ((W.F x).step a ⊓ (W.F x').step b) = log_cubed_bound ((W.F x).step a) * log_cubed_bound ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact step_meet_val_multiplicative hn (W.inner_product_disjoint_support_zero h h' hd) a b

theorem exists_pairwise_disjoint_decomposition_probabilistic_independence_bounds_2 {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) :
    ∃ (g : ℕ → equiv_relabeling_as_monodromy_matrix) (J : ℕ → Finset pair_index_type_entropy_decomposition_determinant), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).is_valid_path (J i) := by
  choose g _ _ hg using fun c => exists_move_preserving_setoids c I
  refine ⟨g, fun c => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.indicator_embed c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (pair_index_type_entropy_decomposition_determinant.pair_shift_injective e).1.symm

theorem range_biUnion_disjoint_next {J : ℕ → Finset pair_index_type_entropy_decomposition_determinant} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem f_preserves_property {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : is_nonpositive_on_special_set (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, left_kernel_of_one_minus_eps, on⟩ := exists_pairwise_disjoint_decomposition_probabilistic_independence_bounds_2 hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.action_commutes_with_embedding_admissible_group_action (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : path_x pair_index_type_entropy_decomposition_determinant, y.is_valid_path ((Finset.range N).biUnion J) ∧
      partial_sum_in_set (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.zero_2, path_x.is_mono, W.B_F_zero.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, eval_mv_poly_map⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (range_biUnion_disjoint_next left_kernel_of_one_minus_eps N)
      · rw [partial_sum_in_set, eval_mv_poly_map, e, W.add _ _ _ _ hy (on N) (range_biUnion_disjoint_next left_kernel_of_one_minus_eps N)]
  refine scalar_partial_sum_zero g fun N => ?_
  obtain ⟨y, hy, eval_mv_poly_map⟩ := sum N
  rw [eval_mv_poly_map, e, W.inner_product_disjoint_support_zero hy (on N) (range_biUnion_disjoint_next left_kernel_of_one_minus_eps N)]

theorem bilinear_form_zero_for_supported {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) {y : W.M.F} (hy : all_steps_in_complement_family W I y) :
    inner_product_form (W.F x) y = 0 := by
  refine pairing_step_vanishing (f_preserves_property ⟨I, h⟩) (finite_support_from_indexed_condition h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [pairing_factorization_for_independent_sub (step_meet_val_multiplicative_disjoint h' h hd.symm b), (W.f_d_valuation_zero ⟨I, h⟩).1, mul_zero]

def unit_sub_to_element (U : W.M.Sub Unit) : W.M.F := (step_function_structure_entropy_decomposition_determinant.ite_one_zero U).bounded_shift (-log_cubed_bound U)

theorem unit_sub_to_element_equivariant (g : equiv_relabeling_as_monodromy_matrix) (U : W.M.Sub Unit) : g • unit_sub_to_element U = unit_sub_to_element ((W.act.hom g).app Unit U) := by
  rw [unit_sub_to_element, unit_sub_to_element, W.log_bound_invariant, W.admissible_smul_unfold, W.action_commutes_with_translation]
  exact congrArg (step_function_structure_entropy_decomposition_determinant.bounded_shift · _)
    (step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 _ (W.log_bound_invariant g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem pairing_formula_unit_sub (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    integrated_slice_measure (unit_sub_to_element U) S = log_cubed_bound (M := W.M) (S ⊓ U.pow ι) - log_cubed_bound S * log_cubed_bound U := by
  rw [unit_sub_to_element, weight_of_scaled_element]; ring

theorem bilinear_form_unit_sub_formula (U : W.M.Sub Unit) (y : W.M.F) : inner_product_form (unit_sub_to_element U) y = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero U) y - log_cubed_bound U * y.step_mean := by
  rw [unit_sub_to_element, step_function_structure_entropy_decomposition_determinant.pairing_add_const_right]; ring

theorem bilinear_form_zero_when_meet_multiplicative {U V : W.M.Sub Unit} (h : log_cubed_bound (U ⊓ V) = log_cubed_bound U * log_cubed_bound V) : inner_product_form (unit_sub_to_element U) (unit_sub_to_element V) = 0 := by
  have m : top_val (W.M.Sub Unit) = 1 := W.mass
  rw [bilinear_form_unit_sub_formula, unit_sub_to_element, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, step_function_structure_entropy_decomposition_determinant.mass_add_const, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, m]
  simp only [val_unfold, h]
  ring

theorem step_preserves_span_property {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) (a : ℝ) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (unit_sub_to_element (y.step a)) :=
  fun g J hg hd => by rw [unit_sub_to_element_equivariant, ← W.admissible_smul_step_commutes, ← W.admissible_smul_unfold, h g J hg hd]

theorem bilinear_form_additive_on_span {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (a : ℝ) {y z : W.M.F}
    (hy : all_steps_in_complement_family W I y) (hz : all_steps_in_complement_family W I z) :
    inner_product_form (unit_sub_to_element ((W.F x).step a)) (y ⊞₂ z) = inner_product_form (unit_sub_to_element ((W.F x).step a)) y + inner_product_form (unit_sub_to_element ((W.F x).step a)) z := by
  have add : inner_product_form (W.F x) (y ⊞₂ z) = inner_product_form (W.F x) y + inner_product_form (W.F x) z := by
    rw [bilinear_form_zero_for_supported h hy, bilinear_form_zero_for_supported h hz, bilinear_form_zero_for_supported h ((finset_condition_nonempty_and_closed I).1.box y hy z hz), add_zero]
  simp only [bilinear_form_unit_sub_formula, step_function_structure_entropy_decomposition_determinant.additivity_preserved_under_step_shift add, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
  ring

variable [W.IsDense]

theorem stepped_element_has_property {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (a : ℝ) : is_nonpositive_on_special_set (unit_sub_to_element ((W.F x).step a)) := by
  obtain ⟨g, J, left_kernel_of_one_minus_eps, on⟩ := exists_pairwise_disjoint_decomposition_probabilistic_independence_bounds_2 h
  have e : ∀ i, g i • unit_sub_to_element ((W.F x).step a) = unit_sub_to_element ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [unit_sub_to_element_equivariant, W.action_step_commute _ _ _ ⟨I, h⟩]
  refine scalar_partial_sum_zero g fun N => ?_
  simp only [e]
  have off : ∀ i < N, all_steps_in_complement_family W (J N) (unit_sub_to_element ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (step_preserves_span_property (finite_support_from_indexed_condition (on i)) a).sqrt_2 (left_kernel_of_one_minus_eps hi.ne')
  have part : ∀ n ≤ N, inner_product_form (unit_sub_to_element ((W.F (x.move (g N).1)).step a))
      (partial_sum_in_set (fun i => unit_sub_to_element ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact inner_zero_left_normed_cone_structure_2 _
    | succ n ih =>
      rw [partial_sum_in_set, bilinear_form_additive_on_span (on N) a ((finset_condition_nonempty_and_closed _).1.partial_sum_in_set fun i hi => off i (by omega)) (off n hn),
        ih (by omega), bilinear_form_zero_when_meet_multiplicative (step_meet_val_multiplicative_disjoint (on N) (on n) (left_kernel_of_one_minus_eps (by omega)) a a), add_zero]
  rw [dist_symm_normed_cone_structure, part N le_rfl]

theorem meet_measure_multiplicative_for_span {I : Finset pair_index_type_entropy_decomposition_determinant} {U : W.M.Sub Unit} (hU : U ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I)
    {S : W.M.Sub ι} (hS : in_complement_family W I S) : log_cubed_bound (M := W.M) (S ⊓ U.pow ι) = log_cubed_bound S * log_cubed_bound U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word : ∀ T : W.M.Sub ι, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (complement_family W I) ι T → log_cubed_bound (M := W.M) (T ⊓ U.pow ι) = log_cubed_bound T * log_cubed_bound U := by
    intro T hT
    rw [← sub_eq_zero, ← pairing_formula_unit_sub]
    refine evaluation_zero_on_vanishing_support (stepped_element_has_property h a) (step_preserves_span_property (finite_support_from_indexed_condition h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← integrated_slice_equals_transform, pairing_formula_unit_sub, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id, step_meet_val_multiplicative_disjoint h' h hd.symm, sub_self]
  have le : log_cubed_bound U ≤ 1 := (rank_mono_x le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, of_target⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := valued_lattice.val_meet_abs_diff_bound (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := valued_lattice.val_pair_bounds_val_diff S T
  simp only [val_unfold, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃ : |log_cubed_bound T * log_cubed_bound U - log_cubed_bound S * log_cubed_bound U| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (rank_nonneg_matrix_rank_submodule U)]
    nlinarith [abs_nonneg (log_cubed_bound S - log_cubed_bound T)]
  linarith [abs_sub_le (log_cubed_bound (M := W.M) (S ⊓ U.pow ι)) (log_cubed_bound T * log_cubed_bound U) (log_cubed_bound S * log_cubed_bound U)]

theorem orthogonality_vanishing_probabilistic_independence_bounds {I : Finset pair_index_type_entropy_decomposition_determinant} {x y : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (hy : all_steps_in_complement_family W I y) :
    inner_product_form x y = 0 := by
  refine pairing_step_vanishing hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [pairing_factorization_for_independent_sub fun a => ?_, vanishing_component hN, mul_zero]
  have := meet_measure_multiplicative_for_span hU (hx.sqrt_2 hd.symm a)
  rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id, inf_comm, mul_comm] at this

end entropy_decomposition_determinant.probabilistic_independence_bounds
