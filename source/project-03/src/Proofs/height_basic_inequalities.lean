module
public import Proofs.height_lattice_reduction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem mahler_measure_ge_one {n : ℕ} (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ height_product_height_and_lattice_definitions x := by
  unfold height_product_height_and_lattice_definitions
  have hI : ∀ w : InfinitePlace K, 1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w x := fun w => by
    unfold infinite_place_sup_norm_height_and_lattice_definitions
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) i₀ (by rw [h1, map_one])
  have hF : ∀ v : FinitePlace K, 1 ≤ finite_place_sup_norm v x := fun v => by
    unfold finite_place_sup_norm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) i₀ (by rw [h1, map_one])
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

theorem nonneg_quantity {n : ℕ} (α : Fin n → K) : 0 ≤ height_with_unity_prepended α := by
  unfold height_with_unity_prepended degree_weight_finsupp
  exact div_nonneg (Real.log_nonneg (mahler_measure_ge_one _ 0 (by simp))) (Nat.cast_nonneg _)

theorem log_discriminant_nonneg_height_bound_system : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem one_le_integer_vector_quantity {n : ℕ} (x : Fin n → ℤ) (hx : x ≠ 0) : 1 ≤ sup_norm_integer_vector x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    have h : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    rw [← Int.cast_abs]
    exact_mod_cast h
  unfold sup_norm_integer_vector
  exact le_ciSup_of_le (Finite.bddAbove_range fun i => |(x i : ℝ)|) i h1

theorem height_basic_inequalities_hold : height_basic_inequalities :=
  ⟨fun F _ _ _ α => ⟨nonneg_quantity α, by
      unfold height_bound_alpha
      linarith [log_discriminant_nonneg_height_bound_system (K := F)]⟩,
    fun _ x hx => one_le_integer_vector_quantity x hx⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
