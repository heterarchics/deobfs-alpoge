import Proofs.submodular_summability_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
open entropy_decomposition_determinant normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem finset_Ioc_additivity (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_Ioc_shift (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem step_of_truncation_formula {A : masking_structure} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [measure_minkowski_constructions.parameter_conditions.step_formula]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem integral_step_decomposition_holds : integral_step_decomposition_matrix_valuation_lattice_height := by
  intro A y R hy a L χ h₀ h₁
  have is_step_fn : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (R + L + a.natAbs) := hy.Le_antitone (by omega)
  have hrM : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (measure_minkowski_constructions.parameter_conditions.third_element_preserves_condition a L hy).Le_antitone (by omega)
  have hyI := is_step_fn.integral_equals_finite_sum χ h₀ h₁
  have h_integral_chi : ∫ c, χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_equals_finite_sum χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI h_integral_chi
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

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
