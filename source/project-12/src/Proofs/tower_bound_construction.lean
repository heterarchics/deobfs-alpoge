module

public import Proofs.algebraic_independence_bounding_2

public section

namespace bounded_height_framework.V.algebraic_independence_bounding
open NumberField

namespace tower_bound_monotonicity

theorem monotone_in_parameters_tower_bound_construction {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : number_field_smoothness d ι κ n s k J₀ Q) (left_kernel_of_one_minus_eps : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : number_field_smoothness d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  exact h F hd J z ρ u g τ γ M ((Nat.cast_le.2 left_kernel_of_one_minus_eps).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a), (h4 i).2.2⟩) h5 reduction_coordinate_height_dichotomy h7

theorem construction_tower_bound_construction (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) : valuation_structure_valuation_core_properties (tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold tower_bound_function_algebraic_independence_bounding
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem lower_bound_tower_bound_construction (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (k : ℕ) :
    (B (combined_degree_bound_bounded_height_framework k) + 1) * (combined_degree_bound_bounded_height_framework k + 1) ≤ tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework k := by
  unfold tower_bound_function_algebraic_independence_bounding
  exact (Finset.single_le_sum (f := fun j => (B (combined_degree_bound_bounded_height_framework j) + 1) * (combined_degree_bound_bounded_height_framework j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

end tower_bound_monotonicity

open tower_bound_monotonicity in
theorem instance_algebraic_independence_bounding : tower_bound_monotonicity := by
  intro B combined_degree_bound_bounded_height_framework hB hO
  refine ⟨construction_tower_bound_construction B combined_degree_bound_bounded_height_framework, ?_⟩
  intro d ι κ _ _ n s k h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  have hk : k * k ≤ combined_degree_bound_bounded_height_framework k := by simpa [sq] using hO.1 k
  have degree_le_x : k ≤ k * k := Nat.le_mul_self k
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (combined_degree_bound_bounded_height_framework k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hk)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hk)
    (by simp only [Fintype.card_unit]; omega) h4 (by omega) (by omega)
  have hT := lower_bound_tower_bound_construction B combined_degree_bound_bounded_height_framework k
  have left_kernel_of_one_minus_eps : B (combined_degree_bound_bounded_height_framework k) ≤ tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework k := le_trans (by nlinarith) hT
  have hQ : (B (combined_degree_bound_bounded_height_framework k) + 1) * combined_degree_bound_bounded_height_framework k ≤ tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework k :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hT
  exact monotone_in_parameters_tower_bound_construction (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy (hC.mono left_kernel_of_one_minus_eps le_rfl)) le_rfl hQ

end bounded_height_framework.V.algebraic_independence_bounding
