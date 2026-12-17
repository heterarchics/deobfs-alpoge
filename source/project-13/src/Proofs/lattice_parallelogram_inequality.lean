import Proofs.submodular_modular_symbol

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
open entropy_decomposition_determinant normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem finset_Ioc_split (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_Ioc_shift (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem step_of_truncation_formula {A : masking_structure} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [measure_minkowski_constructions.parameter_conditions.lower_step_evaluation]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem step_integral_decomposition_holds : step_integral_decomposition := by
  intro A y R hy a L χ h₀ h₁
  have is_step_fn : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (R + L + a.natAbs) := hy.weight_dominate (by omega)
  have hrM : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (measure_minkowski_constructions.parameter_conditions.preserves_property_step_function_components a L hy).weight_dominate (by omega)
  have hyI := is_step_fn.integral_discretization χ h₀ h₁
  have h_integral_chi : ∫ c, χ ((measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_discretization χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI h_integral_chi
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high h_intro_11
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exists_bounded.high _ hj', h₀]
    have hyS := finset_Ioc_split (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have h_additivity := finset_Ioc_split (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have finset_ioc_additivity := finset_Ioc_split (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := finset_Ioc_split (fun i =>
        χ ((measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have h_approx_cond_2 := sum_Ioc_shift (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [step_of_truncation_formula, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [step_of_truncation_formula, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) h_integral_chi).symm

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace prime_log_sum_nonneg_2

theorem prime_log_sum_nonneg (A : masking_structure) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.sup_relation_real ℓ S T) : 0 ≤ A.B.prime_excluded_weighted_sum_group_action_invariance q S T := by
  have h' : Real.log q * A.B.sup_relation_real q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.sup_relation_real ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold witt_vector_structure_algebraic_number_theory_minkowski.prime_excluded_weighted_sum_group_action_invariance witt_vector_structure_algebraic_number_theory_minkowski.ultrafilter_weighted_prime_log_sum
  linarith

end prime_log_sum_nonneg_2

theorem main_result_under_conditions (deg : matrix_valuation_lattice_height.submodular_like_inequality) (summable : matrix_valuation_lattice_height.summable_log_times_b)
    (submodular_ineq_b : matrix_valuation_lattice_height.submodular_inequality_b) : modular_inequality_sub_sup_bilinear_form_box_bounds := by
  intro A q n S T hS hT
  refine ⟨prime_log_sum_nonneg_2.prime_log_sum_nonneg A q (summable A S T hS hT), ?_⟩
  have total_coeff_degree := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (submodular_ineq_b A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold masking_structure.submodule_e witt_vector_structure_algebraic_number_theory_minkowski.prime_excluded_weighted_sum_group_action_invariance
  linarith [hb, total_coeff_degree]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

end

end
