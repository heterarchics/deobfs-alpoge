module
public import Proofs.evaluation_subspace_matrix
public import Proofs.complete_metric_smul_module
public import Proofs.joint_measure_shifts

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

namespace dyadic_partition_bounds

theorem dyadic_partition_of_interval (f : ℕ → ℝ) (ν : ℕ) :
    ∑ i ∈ Finset.range ν, ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)), f a =
      ∑ a ∈ Finset.Ioc 1 (2 ^ ν), f a := by
  induction ν with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact Finset.sum_Ioc_consecutive f Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))

theorem truncated_shift_bound_by_t_squared (t : ℝ) (N : ℕ) :
    ∑ a ∈ Finset.Ioc 1 N, (if (a : ℝ) - 1 < t then (a : ℝ) - 1 else 0) ≤ t ^ 2 := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [Finset.sum_eq_zero]
    · positivity
    · intro a ha
      have h1 : (1 : ℝ) < a := by exact_mod_cast (Finset.mem_Ioc.1 ha).1
      rw [if_neg (by linarith)]
  · rw [← Finset.sum_filter]
    set S := (Finset.Ioc 1 N).filter (fun a : ℕ => (a : ℝ) - 1 < t) with hS
    have hsub : S ⊆ Finset.Ioc 1 (⌊t⌋₊ + 1) := by
      intro a ha
      rw [hS, Finset.mem_filter, Finset.mem_Ioc] at ha
      rw [Finset.mem_Ioc]
      have imaginary_part_inequality : 1 < a := ha.1.1
      refine ⟨imaginary_part_inequality, ?_⟩
      have h2 : ((a - 1 : ℕ) : ℝ) < t := by
        rw [Nat.cast_sub imaginary_part_inequality.le]
        simpa using ha.2
      have h3 : a - 1 ≤ ⌊t⌋₊ := Nat.le_floor h2.le
      omega
    have hcard : (S.card : ℝ) ≤ t := by
      have h4 : S.card ≤ ⌊t⌋₊ := by
        have h5 := Finset.card_le_card hsub
        simpa using h5
      calc (S.card : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast h4
        _ ≤ t := Nat.floor_le ht
    calc ∑ a ∈ S, ((a : ℝ) - 1) ≤ ∑ _a ∈ S, t := by
          apply Finset.sum_le_sum
          intro a ha
          rw [hS, Finset.mem_filter] at ha
          exact ha.2.le
      _ = S.card * t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ t * t := mul_le_mul_of_nonneg_right hcard ht
      _ = t ^ 2 := by ring

theorem dyadic_indicator_bound (x : ℝ) (i a : ℕ) (ha : 2 ^ i < a) :
    (2 : ℝ) ^ i * ((Set.Ici (a : ℝ)).indicator 1 x + (Set.Iio (1 - (a : ℝ))).indicator 1 x) ≤
      if (a : ℝ) - 1 < |x| then (a : ℝ) - 1 else 0 := by
  have h_coeff_eq_5 : 2 ^ i + 1 ≤ a := ha
  have h1 : (2 : ℝ) ^ i + 1 ≤ a := by exact_mod_cast h_coeff_eq_5
  have h0 : (0 : ℝ) < 2 ^ i := by positivity
  have hax := le_abs_self x
  have hnx := neg_le_abs x
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iio, Pi.one_apply]
  split_ifs <;> (try simp only [add_zero, zero_add, mul_one, mul_zero]) <;> linarith

theorem dyadic_indicator_sum_bound (ν : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        ((Set.Ici (a : ℝ)).indicator 1 x + (Set.Iio (1 - (a : ℝ))).indicator 1 x) ≤ 4 * x ^ 2 := by
  calc _ ≤ ∑ i ∈ Finset.range ν, ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
          (if (a : ℝ) - 1 < |x| then (a : ℝ) - 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro a ha
        exact dyadic_indicator_bound x i a (Finset.mem_Ioc.1 ha).1
    _ = ∑ a ∈ Finset.Ioc (1 : ℕ) (2 ^ ν), (if (a : ℝ) - 1 < |x| then (a : ℝ) - 1 else 0) :=
        dyadic_partition_of_interval (fun a : ℕ => if (a : ℝ) - 1 < |x| then (a : ℝ) - 1 else 0) ν
    _ ≤ |x| ^ 2 := truncated_shift_bound_by_t_squared _ _
    _ ≤ 4 * x ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg x]

end dyadic_partition_bounds

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem dyadic_step_function_bound (y : h.W.M.F) (hy : h.finite_step_range_condition y) (ν : ℕ) :
    ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        (finite_strict_complete_distance.is_pow_of_succ (y.step (a : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ (y.step (1 - (a : ℝ)))) ≤ 4 * norm_from_origin y ^ 2 := by
  have e1 : ∀ b : ℝ, ∫ x, (Set.Ici b).indicator (1 : ℝ → ℝ) x ∂y.pushforward_measure = finite_strict_complete_distance.is_pow_of_succ (y.step b) := by
    intro b
    have bounded_rational_projection_from_linear_map : ∫ x, (Set.Ici b).indicator (1 : ℝ → ℝ) x ∂y.pushforward_measure = y.pushforward_measure.real (Set.Ici b) :=
      (integral_indicator_one measurableSet_Ici).trans rfl
    rw [bounded_rational_projection_from_linear_map, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, entropy_decomposition_determinant.finite_strict_complete_distance.val_unfold]
  have e2 : ∀ b : ℝ, ∫ x, (Set.Iio b).indicator (1 : ℝ → ℝ) x ∂y.pushforward_measure = 1 - finite_strict_complete_distance.is_pow_of_succ (y.step b) := by
    intro b
    have bounded_rational_projection_from_linear_map : ∫ x, (Set.Iio b).indicator (1 : ℝ → ℝ) x ∂y.pushforward_measure = y.pushforward_measure.real (Set.Iio b) :=
      (integral_indicator_one measurableSet_Iio).trans rfl
    have bounded_height_and_index_main_implication := entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.real_iio_eq_total_minus_step y b
    have nonzero_weight_existence_main_implication_chains_2 : entropy_decomposition_determinant.top_val (h.W.M.Sub Unit) = 1 := entropy_decomposition_determinant.finite_strict_complete_distance.val_eq_M_val.trans h.W.mass
    have h_weight := entropy_decomposition_determinant.finite_strict_complete_distance.val_unfold (y.step b)
    rw [bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_weight]
  have hI1 : ∀ a : ℕ, Integrable (fun x => (Set.Ici (a : ℝ)).indicator (1 : ℝ → ℝ) x) y.pushforward_measure :=
    fun a => (integrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hI2 : ∀ a : ℕ, Integrable (fun x => (Set.Iio (1 - (a : ℝ))).indicator (1 : ℝ → ℝ) x) y.pushforward_measure :=
    fun a => (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hint : ∀ a : ℕ, Integrable (fun x => (Set.Ici (a : ℝ)).indicator (1 : ℝ → ℝ) x +
      (Set.Iio (1 - (a : ℝ))).indicator 1 x) y.pushforward_measure := fun a => (hI1 a).add (hI2 a)
  have hg : Integrable (fun x => ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i *
      ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        ((Set.Ici (a : ℝ)).indicator 1 x + (Set.Iio (1 - (a : ℝ))).indicator 1 x)) y.pushforward_measure :=
    integrable_finset_sum _ fun i _ => (integrable_finset_sum _ fun a _ => hint a).const_mul _
  have hsum : (∫ x, (∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        ((Set.Ici (a : ℝ)).indicator 1 x + (Set.Iio (1 - (a : ℝ))).indicator 1 x)) ∂y.pushforward_measure) =
      ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
        (finite_strict_complete_distance.is_pow_of_succ (y.step (a : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ (y.step (1 - (a : ℝ)))) := by
    rw [integral_finset_sum _ fun i _ => (integrable_finset_sum _ fun a _ => hint a).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finset_sum _ fun a _ => hint a]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_add (hI1 a) (hI2 a), e1, e2]
    ring
  have hsq : Integrable (fun x : ℝ => 4 * x ^ 2) y.pushforward_measure :=
    (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.identity_memLp_two y).integrable_sq.const_mul 4
  rw [← hsum, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.second_moment_as_integral y, ← integral_const_mul]
  exact integral_mono hg hsq fun x => dyadic_partition_bounds.dyadic_indicator_sum_bound ν x

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
