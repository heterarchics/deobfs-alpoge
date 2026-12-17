import Proofs.padic_height_step_bounds
import Proofs.step_function_components
import Proofs.bounded_step_function_props
import Proofs.permutation_matrix_submodule_eval
import Proofs.projection_orth_decomp

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

theorem finset_Ioc_additivity (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

theorem sum_Ioc_shift (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

theorem step_of_truncation_formula {A : matroid_structure_entropy_decomposition_determinant_3} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [measure_minkowski_constructions.parameter_conditions.step_formula]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem integral_step_truncation_decomposition {A : matroid_structure_entropy_decomposition_determinant_3} {y : A.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have is_step_fn : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (R + L + a.natAbs) := hy.Le_antitone (by omega)
  have hrM : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (measure_minkowski_constructions.parameter_conditions.third_element_preserves_condition a L hy).Le_antitone (by omega)
  have hyI := is_step_fn.integral_equals_finite_sum χ h₀ h₁
  have h_integral_chi : ∫ c, χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_equals_finite_sum χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI h_integral_chi
  have r_nonneg : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have l_pos : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high h_intro_36
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 := Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.scaled_component_has.high _ hj', h₀]
    have hyS := finset_Ioc_additivity (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have h_additivity := finset_Ioc_additivity (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have finset_ioc_additivity := finset_Ioc_additivity (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := finset_Ioc_additivity (fun i => χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have h_approx_cond_3 := sum_Ioc_shift (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [step_of_truncation_formula, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [step_of_truncation_formula, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|), χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a]) (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) h_integral_chi).symm

theorem truncation_of_constant {A : matroid_structure_entropy_decomposition_determinant_3} (a c : ℝ) (k : ℝ≥0) :
    measure_minkowski_constructions.parameter_conditions.def_complement_element a k (step_function_structure_entropy_decomposition_determinant.const c : A.M.F) = step_function_structure_entropy_decomposition_determinant.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [measure_minkowski_constructions.parameter_conditions.step_formula, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem holds_group_action_invariance : polynomial_pairing := by
  intro A d q n y R L a hn hfin almost_every hL
  have card_zmod_prime : A.finite_step_range_condition (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) := hfin.of_step_refinement measure_minkowski_constructions.parameter_conditions.mid_satisfies_relation
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.mass
  have h_split_result_2 := integral_step_truncation_decomposition almost_every a L (fun S => d.deg S) d.algebraic_independence_from_number_field d.degree_top_eq_zero_height_and_prime_bounds_2
  have solve_linear_system_for_f := integral_step_truncation_decomposition almost_every a L (fun S => A.prime_eval_at_point q S n) (b_trivial_submodule_zero q n) (valuation_annihilator_element_zero q hn)
  have h_pairing_sum_nonpos : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨card_zmod_prime, measure_minkowski_constructions.parameter_conditions.third_element_preserves_condition a L almost_every, ?_, ?_, ?_, ?_⟩
  · simp only [entropy_structure.D]
    linarith
  · have center : dist y (step_function_structure_entropy_decomposition_determinant.const (step_function_structure_entropy_decomposition_determinant.step_mean y)) = p_adic_norm_formula y.is_rat_of := by
      have e := step_function_structure_entropy_decomposition_determinant.dist_const_sq_decomposition_orthogonal_pair_lattice_steps_3 hm y (step_function_structure_entropy_decomposition_determinant.step_mean y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 e
    calc p_adic_norm_formula (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).is_rat_of
        ≤ dist (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y)
            (step_function_structure_entropy_decomposition_determinant.const (max (min (step_function_structure_entropy_decomposition_determinant.step_mean y) (a : ℝ)) (step_function_structure_entropy_decomposition_determinant.step_mean y + -((L : ℝ≥0) : ℝ)))) :=
          step_function_structure_entropy_decomposition_determinant.proj_norm_le_dist_const_orthogonal_pair_lattice_steps_3 hm _ _
      _ = dist (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y)
            (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) (step_function_structure_entropy_decomposition_determinant.const (step_function_structure_entropy_decomposition_determinant.step_mean y) : A.M.F)) := by rw [truncation_of_constant]
      _ ≤ dist y (step_function_structure_entropy_decomposition_determinant.const (step_function_structure_entropy_decomposition_determinant.step_mean y)) := measure_minkowski_constructions.parameter_conditions.shift_is_lipschitz _ _
      _ = p_adic_norm_formula y.is_rat_of := center
  · intro P
    ext1
    funext c
    rw [matroid_structure_entropy_decomposition_determinant_3.red_step_commutes, measure_minkowski_constructions.parameter_conditions.step_formula, measure_minkowski_constructions.parameter_conditions.step_formula]
    split_ifs <;> rfl
  · obtain ⟨c, hc, exists_integral_point_in_submodule⟩ := (Finset.Ioc a (a + L)).exists_max_image (fun j : ℤ => epsilon_lift d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have sum_le_card_nsmul_2 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L)) (fun j : ℤ => epsilon_lift d q n (y.step (j : ℝ))) _ exists_integral_point_in_submodule
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at sum_le_card_nsmul_2
    have expand : ∑ i ∈ Finset.Ioc a (a + L), epsilon_lift d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.prime_eval_at_point q (y.step (i : ℝ)) n := by
      simp only [epsilon_lift, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.prime_eval_at_point q (y.step c) n) =
        Real.log q * (∫ c, A.prime_eval_at_point q ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.prime_eval_at_point q (y.step (i : ℝ)) n := by
      rw [solve_linear_system_for_f, mul_add]
    simp only [dual_weighted_def, entropy_structure.D]
    rw [eval_integral_formula q card_zmod_prime.1 hn, eval_integral_formula q hfin.1 hn]
    linarith

end bounded_height_framework.E.global_zeta_properties
