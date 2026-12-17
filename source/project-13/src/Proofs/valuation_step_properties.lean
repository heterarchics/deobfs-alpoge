import Proofs.submodular_modular_symbol
import Proofs.step_function_components
import Proofs.orthogonal_pair_projection

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace valuation_soft_clip_norm

theorem b_trivial_submodule_zero (A : masking_structure) (q : Nat.Primes) (n : A.X q) : A.B.prime_eval_at_point q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq, (A.prime_subgroup q).lattice_map_bot_is_bot, ring_like_structure_on_relation.limit_of_bottom_is_zero n.pt.2]

theorem b_top_submodule_zero_on_kernel (A : masking_structure) (q : Nat.Primes) {n : A.X q} (hn : (A.prime_subgroup q).atom_2 n = 0) :
    A.B.prime_eval_at_point q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ring_like_structure_on_relation.limit_of_full_space (ι := Unit) n.pt.2
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at top
  rw [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq, (A.prime_subgroup q).matrix_sub_top_eq_pow, top]
  exact mul_eq_zero_of_right _ hn

theorem integral_identity_under_vanishing (A : masking_structure) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite)
    {n : A.X q}
    (hn : (A.prime_subgroup q).atom_2 n = 0) : (A.prime_subgroup q).b y n = ∫ c, A.B.prime_eval_at_point q (y.step c) n := by
  simp only [(A.prime_subgroup q).bilinear_form_integral_representation y hy n hn, witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq]

theorem truncation_of_constant (A : masking_structure) (a c : ℝ) (k : ℝ≥0) :
    measure_minkowski_constructions.parameter_conditions.epsilon_index a k (step_function_structure_entropy_decomposition_determinant.const c : A.M.F) = step_function_structure_entropy_decomposition_determinant.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [measure_minkowski_constructions.parameter_conditions.lower_step_evaluation, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem norm_nonincreasing_under_transformation (A : masking_structure) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    norm_from_origin (measure_minkowski_constructions.parameter_conditions.epsilon_index a k y).shift_by_neg_mean ≤ norm_from_origin y.shift_by_neg_mean := by
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have center : dist y (step_function_structure_entropy_decomposition_determinant.const (step_function_structure_entropy_decomposition_determinant.step_mean y)) = norm_from_origin y.shift_by_neg_mean := by
    have e := step_function_structure_entropy_decomposition_determinant.dist_const_sq_decomposition_orthogonal_pair_lattice_steps_2 hm y (step_function_structure_entropy_decomposition_determinant.step_mean y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1 e
  calc norm_from_origin (measure_minkowski_constructions.parameter_conditions.epsilon_index a k y).shift_by_neg_mean
      ≤ dist (measure_minkowski_constructions.parameter_conditions.epsilon_index a k y) (step_function_structure_entropy_decomposition_determinant.const
          (max (min (step_function_structure_entropy_decomposition_determinant.step_mean y) a) (step_function_structure_entropy_decomposition_determinant.step_mean y + -(k : ℝ)))) :=
        step_function_structure_entropy_decomposition_determinant.proj_norm_le_dist_const_orthogonal_pair_lattice_steps_2 hm _ _
    _ = dist (measure_minkowski_constructions.parameter_conditions.epsilon_index a k y) (measure_minkowski_constructions.parameter_conditions.epsilon_index a k (step_function_structure_entropy_decomposition_determinant.const (step_function_structure_entropy_decomposition_determinant.step_mean y) : A.M.F)) := by
        rw [truncation_of_constant]
    _ ≤ dist y (step_function_structure_entropy_decomposition_determinant.const (step_function_structure_entropy_decomposition_determinant.step_mean y)) := measure_minkowski_constructions.parameter_conditions.shift_is_nonexpansive_step_function_components _ _
    _ = norm_from_origin y.shift_by_neg_mean := center

end valuation_soft_clip_norm

open valuation_soft_clip_norm in
theorem split_implies_step_function_properties (split : matrix_valuation_lattice_height.step_integral_decomposition) : step_function_properties_bilinear_form_box_bounds := by
  intro A q n y R L a hn hfin almost_every hL
  have card_zmod_prime : A.finite_step_range_condition (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) :=
      hfin.is_unit_step_domination measure_minkowski_constructions.parameter_conditions.shift_refines_y
  have h_split_result_3 := split A y R almost_every a L (fun S => A.degree_2 S) A.annihilator_bot_is_zero A.degree_top_eq_zero_height_and_prime_bounds_2
  have solve_linear_system_for_f := split A y R almost_every a L (fun S => A.B.prime_eval_at_point q S n) (b_trivial_submodule_zero A q n) (b_top_submodule_zero_on_kernel A q hn)
  have h_pairing_sum_nonpos : ∑ i ∈ Finset.Ioc a (a + L), A.degree_2 (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.nonpositive_on (hfin.2 _)
  refine ⟨⟨card_zmod_prime, measure_minkowski_constructions.parameter_conditions.preserves_property_step_function_components a L almost_every, ?_⟩, norm_nonincreasing_under_transformation A _ _ y, ?_, ?_⟩
  · simp only [masking_structure.D]
    linarith
  · intro P
    ext1
    funext c
    rw [masking_structure.proj_step_commutes, measure_minkowski_constructions.parameter_conditions.lower_step_evaluation, measure_minkowski_constructions.parameter_conditions.lower_step_evaluation]
    split_ifs <;> rfl
  · obtain ⟨l, hl, uniform_valuation_bound_valuation_bound_construction⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => A.submodule_e q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have sum_le_card_nsmul_2 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => A.submodule_e q n (y.step (j : ℝ))) _ uniform_valuation_bound_valuation_bound_construction
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at sum_le_card_nsmul_2
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.submodule_e q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.degree_2 (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.prime_eval_at_point q (y.step (i : ℝ)) n := by
      simp only [masking_structure.submodule_e, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.prime_eval_at_point q (y.step c) n) =
        Real.log q * (∫ c, A.B.prime_eval_at_point q ((measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.prime_eval_at_point q (y.step (i : ℝ)) n := by
      rw [solve_linear_system_for_f, mul_add]
    simp only [masking_structure.dual_weighted_def, masking_structure.D]
    rw [integral_identity_under_vanishing A q card_zmod_prime.1 hn, integral_identity_under_vanishing A q hfin.1 hn]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
