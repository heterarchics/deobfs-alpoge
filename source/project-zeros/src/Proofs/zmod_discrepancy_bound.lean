module

public import Proofs.zmod_lift_equidistribution
public import Proofs.modular_shift_approximation

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {Φ : Type} {r : ℕ}

theorem binomial_matrix_coefficient_bound {r : ℕ} {u : ℤ} (hu : |u| ≤ 2) (i l : Fin (r + 1)) :
    |binomial_lower_triangular_matrix r u i l| ≤ 3 ^ r := by
  have h2 : (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) ≤ 3 ^ (l : ℕ) := by
    by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℕ) ≤ l
    · have hs := add_pow (2 : ℕ) 1 (l : ℕ)
      simp only [one_pow, mul_one, Nat.cast_id] at hs
      have hm : (l : ℕ) - i ∈ Finset.range ((l : ℕ) + 1) := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun m => 2 ^ m * (l : ℕ).choose m) (fun _ _ => Nat.zero_le _) hm
      rw [Nat.choose_symm zero_set_degree_bound_degree_bounds_and_linear_dependence] at this
      calc (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) = 2 ^ ((l : ℕ) - i) * (l : ℕ).choose i := by ring
        _ ≤ _ := this
        _ = 3 ^ (l : ℕ) := by rw [← hs]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp zero_set_degree_bound_degree_bounds_and_linear_dependence)]
  have h3 : 3 ^ (l : ℕ) ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp l.isLt)
  simp only [binomial_lower_triangular_matrix]
  rw [abs_mul, abs_pow, Nat.abs_cast]
  calc ((l : ℕ).choose i : ℤ) * |u| ^ ((l : ℕ) - i) ≤ ((l : ℕ).choose i : ℤ) * 2 ^ ((l : ℕ) - i) := by
        gcongr
    _ ≤ 3 ^ r := by exact_mod_cast h2.trans h3

theorem weighted_sum_bound_measure_discrepancy_and_crt_bounds {r : ℕ} (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2) (x : Fin (r + 1) → ℤ)
    (b : Fin (r + 1) → ℝ) (hx : ∀ l, 0 ≤ x l ∧ (x l : ℝ) ≤ b l) (l : Fin (r + 1)) :
    |(filter_transform v x l : ℝ)| ≤ 3 ^ r * ∑ l', b l' := by
  have hb : ∀ l', 0 ≤ b l' := fun l' => le_trans (by exact_mod_cast (hx l').1) (hx l').2
  cases v with
  | none =>
    simp only [filter_transform, Function.comp_apply]
    rw [abs_of_nonneg (by exact_mod_cast (hx _).1)]
    calc (x (Fin.rev l) : ℝ) ≤ b (Fin.rev l) := (hx _).2
      _ ≤ ∑ l', b l' := Finset.single_le_sum (fun l' _ => hb l') (Finset.mem_univ _)
      _ ≤ 3 ^ r * ∑ l', b l' :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun l' _ => hb l') (one_le_pow₀ (by norm_num))
  | some u =>
    simp only [filter_transform, binomial_power_matrix, Matrix.mulVec, dotProduct]
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    calc |∑ l', ((binomial_lower_triangular_matrix r u l l' : ℤ) : ℝ) * x l'| ≤ ∑ l', |((binomial_lower_triangular_matrix r u l l' : ℤ) : ℝ) * x l'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l', 3 ^ r * b l' := Finset.sum_le_sum fun l' _ => by
          rw [abs_mul, abs_of_nonneg (a := (x l' : ℝ)) (by exact_mod_cast (hx l').1)]
          have ht : |((binomial_lower_triangular_matrix r u l l' : ℤ) : ℝ)| ≤ 3 ^ r := by exact_mod_cast binomial_matrix_coefficient_bound (boolean_component_weight u rfl) l l'
          exact mul_le_mul ht (hx l').2 (by exact_mod_cast (hx l').1) (by positivity)
      _ = 3 ^ r * ∑ l', b l' := by rw [Finset.mul_sum]

theorem option_int_apply_is_additive (v : option_int_type) (x y : Φ × Fin (r + 1) → ℤ) :
    apply_sieve_equidistribution v (x + y) = apply_sieve_equidistribution v x + apply_sieve_equidistribution v y := by
  funext p
  cases v <;> simp [apply_sieve_equidistribution, filter_transform, binomial_power_matrix, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem outer_measure_monotonicity_measure_discrepancy_and_crt_bounds {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem outer_measure_subadditivity_measure_discrepancy_and_crt_bounds {ι : Type} [Fintype ι] (E : ι → product_finite_type → Prop) :
    probability_x (fun ω => ∃ i, E i ω) ≤ ∑ i, probability_x (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold probability_x
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem measure_union_bound_measure_discrepancy_and_crt_bounds (A B : product_finite_type → Prop) : probability_x (fun ω => A ω ∨ B ω) ≤ probability_x A + probability_x B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem zmod_shift_discrepancy_bound {N : ℕ} [NeZero N] {X : product_finite_type → ZMod N} {V : product_finite_type → ℤ} (hX : uniform_random_variable X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    probability_x (fun ω => (((X ω + ((V ω : ℤ) : ZMod N)).val : ℕ) : ℤ) ≠ ((X ω).val : ℤ) + V ω) ≤ b / N :=
  entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.exceptional_set_degree_bound hX hi hb

end spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds
