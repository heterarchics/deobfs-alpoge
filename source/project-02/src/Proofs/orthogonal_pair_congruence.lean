module

public import Proofs.step_function_infimum
public import Proofs.modular_lattice_step_metric
public import Proofs.path_step_valuation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L] {x x' n n' y : step_function_structure_entropy_decomposition_determinant L} {S T : L}

theorem is_orthogonal_pair.relation_symmetry_transfer (hx : is_orthogonal_pair x x') (hn : is_orthogonal_pair n n') (h : is_fixed_by_group_element n n' x) (h' : is_fixed_by_group_element n n' x') :
    is_fixed_by_group_element x x' n ∧ is_fixed_by_group_element x x' n' := by
  rw [hn.step_decomposition_iff, dist_symm_normed_cone_structure x, dist_symm_normed_cone_structure x] at h
  rw [hn.step_decomposition_iff, dist_symm_normed_cone_structure x', dist_symm_normed_cone_structure x'] at h'
  rw [hx.step_decomposition_iff, hx.step_decomposition_iff]
  constructor <;> linarith [hx.mirror_inner_product_nonpos n, hx.mirror_inner_product_nonpos n']

theorem is_orthogonal_pair.equiv_congruent_sup_inf (h : is_orthogonal_pair x x') (hS : is_orthogonal_at_level x x' S) (hT : is_orthogonal_at_level x x' T) :
    is_orthogonal_at_level x x' (S ⊔ T) ∧ is_orthogonal_at_level x x' (S ⊓ T) := by
  unfold is_orthogonal_at_level at *
  constructor <;> linarith [h.mirror_inner_product_nonpos (is_unit_of_is_unit_submodule (S ⊔ T)), h.mirror_inner_product_nonpos (is_unit_of_is_unit_submodule (S ⊓ T)), eval_sup_inf_subadditive x S T,
    eval_sup_inf_subadditive x' S T]

theorem step_function_congruent_at_bottom (x x' : step_function_structure_entropy_decomposition_determinant L) : is_orthogonal_at_level x x' ⊥ := by simp [is_orthogonal_at_level, step_fun_bot_equals_zero]

theorem is_orthogonal_pair.orthogonal_pair_valuation_sum_zero (h : is_orthogonal_pair x x') : x.step_mean + x'.step_mean = 0 := by rw [← sup_additivity_of_v, h, mass_zero]

theorem is_orthogonal_pair.orthogonal_pair_congruent_at_top (h : is_orthogonal_pair x x') : is_orthogonal_at_level x x' ⊤ := by
  simpa [is_orthogonal_at_level, step_fun_top_equals_const_one, pairing_const_left] using h.orthogonal_pair_valuation_sum_zero

theorem is_orthogonal_pair.equiv_congruent_finset_sup (h : is_orthogonal_pair x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, is_orthogonal_at_level x x' (A j)) : is_orthogonal_at_level x x' (s.sup A) :=
  Finset.sup_induction (step_function_congruent_at_bottom x x') (fun _ a _ b => (h.equiv_congruent_sup_inf a b).1) hA

theorem is_orthogonal_at_level.smul (h : is_orthogonal_at_level x x' S) (c : ℝ≥0) : is_orthogonal_at_level (c • x) (c • x') S := by
  rw [is_orthogonal_at_level, bregman_smul_right, bregman_smul_right, ← mul_add, h, mul_zero]

theorem is_orthogonal_pair.relation_unique_step (h : is_orthogonal_pair x x') (h' : is_orthogonal_pair x y) (hy : is_fixed_by_group_element x x' y) : y = x' :=
  h.relation_descend hy h.mirror_point_n_prime (Eq.trans h'.symm (Eq.symm h.symm))

theorem is_orthogonal_pair.inf_step_distrib (h : is_orthogonal_pair x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := step_infimum_bounded_by_sum_step x x' a b
  rwa [h, ultrametric_quotient_zero_mk, const_step_eq_bot_gt hab, le_bot_iff] at this

theorem relation_of_step_inf_bot (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.step_mean + x'.step_mean) : is_orthogonal_pair x x' := by
  refine binary_op_characterization (fun a b => ?_) (by rwa [mass_zero])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [ultrametric_quotient_zero_mk, const_step_eq_top_le hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem is_orthogonal_pair.is_unit_translation (h : is_orthogonal_pair x x') (c : ℝ) : is_orthogonal_pair (x.is_unit_translation c) (x'.is_unit_translation (-c)) :=
  relation_of_step_inf_bot (fun a b hab => h.inf_step_distrib (by linarith))
    (by rw [mass_add_const, mass_add_const]; linarith [h.orthogonal_pair_valuation_sum_zero])

theorem is_orthogonal_pair.lift_dist_eq_dist (hx : is_orthogonal_pair x x') (hn : is_orthogonal_pair n n') (h : is_fixed_by_group_element n n' x') (h' : is_fixed_by_group_element x x' n) :
    dist x' n' = dist x n := by
  rw [hn.step_decomposition_iff] at h
  rw [hx.step_decomposition_iff, dist_symm_normed_cone_structure n, dist_symm_normed_cone_structure n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, (dist_zero_characterization hx).1, (dist_zero_characterization hn).1]
  linarith

theorem smul_commute_orthogonal_pair_lattice_steps_2 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : (c • x).is_unit_dilation (c * A) = c • x.is_unit_dilation A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [restrict_step_eq_ite, smul_step_eq_step_div hc, smul_step_eq_step_div hc, restrict_step_eq_ite]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem dist_bound_via_steps {R η : ℝ} (hR : 0 ≤ R) (hx : bounded_support_step x R) (hy : bounded_support_step y R)
    (h : ∀ a, join_meet_val_diff (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (symmetric_rel_nonneg _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (joint_step_measure x y) := (pair_fst_integrable x y).sub (pair_snd_integrable x y)
  have pair_snd_has_int_bound : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (joint_step_measure x y) := (pair_snd_integrable x y).sub (pair_fst_integrable x y)
  have swap : ∫ p, max (p.2 - p.1) 0 ∂joint_step_measure x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← integral_max_copair_equals_rel_integral, pair_measure_swap x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂joint_step_measure x y = ∫ a, join_meet_val_diff (x.step a) (y.step a) := by
    simp only [symmetric_rel_decomposition]
    rw [integral_add (integrable_rel_of_steps x y) (integrable_rel_of_steps y x), ← swap, ← integral_max_copair_equals_rel_integral,
      ← integral_add int.pos_part pair_snd_has_int_bound.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, join_meet_val_diff (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => symmetric_rel_nonneg _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), dist_self_eq_zero_modular_lattice_metric]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), dist_self_eq_zero_modular_lattice_metric]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((dist_squared_bound_by_copair_integral hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem dist_bound_via_truncation_orthogonal_pair_lattice_steps_2 {η : ℝ} (h : ∀ a, join_meet_val_diff (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.is_unit_dilation A) + dist y (y.is_unit_dilation A) + 2 * A * √η := by
  have of_target : dist (x.is_unit_dilation A) (y.is_unit_dilation A) ≤ 2 * A * √η :=
    dist_bound_via_steps A.2 (truncation_has_bounded_support x A) (truncation_has_bounded_support y A) fun a => by
      rw [restrict_step_eq_ite, restrict_step_eq_ite]
      split_ifs
      exacts [(dist_self_eq_zero_modular_lattice_metric _).trans_le ((symmetric_rel_nonneg _ _).trans (h a)), h a,
        (dist_self_eq_zero_modular_lattice_metric _).trans_le ((symmetric_rel_nonneg _ _).trans (h a))]
  linarith [dist_triangle4 x (x.is_unit_dilation A) (y.is_unit_dilation A) y, dist_comm y (y.is_unit_dilation A)]

theorem dist_truncation_invariant_orthogonal_pair_lattice_steps {L' : Type*} [valued_complete_lattice L'] {y : step_function_structure_entropy_decomposition_determinant L'} (h : x.C_measure_equals = y.C_measure_equals) (A : ℝ≥0) :
    dist x (x.is_unit_dilation A) = dist y (y.is_unit_dilation A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, clamp_operator_dist_sq, clamp_operator_dist_sq, h]

section Map
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (frame_derivative_formula : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem norm_inequality_step {V : step_function_structure_entropy_decomposition_determinant L} (h : inner_product_form (ball_map f frame_derivative_formula ht V) (ball_map f frame_derivative_formula ht y) ≤ inner_product_form V y) (a : ℝ) :
    inner_product_form (is_unit_of_is_unit_submodule (f (V.step a))) (ball_map f frame_derivative_formula ht y) = inner_product_form (is_unit_of_is_unit_submodule (V.step a)) y := by
  rw [← map_step_eq_apply f frame_derivative_formula ht, pairing_step_integral, pairing_step_integral, eq_when_dist_reversed f frame_derivative_formula ht h]

theorem norm_preservation_trivial_steps {V : step_function_structure_entropy_decomposition_determinant L} (h : inner_product_form (ball_map f frame_derivative_formula ht V) (ball_map f frame_derivative_formula ht y) ≤ inner_product_form V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    inner_product_form (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = inner_product_form x y := by
  rw [bilinear_form_integral_formula, bilinear_form_integral_formula x y, map_mean_preserved]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [map_step_eq_apply, e]
  · rw [ht, step_fun_top_equals_const_one, step_fun_top_equals_const_one, pairing_const_left, pairing_const_left, map_mean_preserved]
  · rw [map_bot_is_bot_orthogonal_pair_lattice_steps f frame_derivative_formula, step_fun_bot_equals_zero, step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2, inner_zero_right_normed_cone_structure_2]
  · exact norm_inequality_step f frame_derivative_formula ht h b
end Map

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
