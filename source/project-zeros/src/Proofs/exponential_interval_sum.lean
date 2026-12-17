module

public import Proofs.slice_truncation_counting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section data_structure_indexed_norm_entropy_fiber

namespace exponential_interval

theorem sum_range_mul_two_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

theorem sum_E_formula (r : ℕ) : ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i = 0 := by
  have h2 := sum_range_mul_two_eq (r + 1)
  simp only [cone_evaluation_bounds.density_x]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (r : ℝ) / 2 - (i : ℝ)) (r + 1),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast at h2 ⊢
  linear_combination (-1 / 2 : ℝ) * h2

theorem sum_clamp_identity (D : ℕ) (x : ℝ) :
    ∑ α ∈ Finset.range D, min 1 (max (x - α) 0) = min (D : ℝ) (max x 0) := by
  induction D generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    exact (min_eq_left (le_max_right _ _)).symm
  | succ D ih =>
    have e : ∀ α ∈ Finset.range D,
        min 1 (max (x - ((α + 1 : ℕ) : ℝ)) 0) = min 1 (max (x - 1 - α) 0) := by
      intro α _
      congr 2
      push_cast
      ring
    rw [Finset.sum_range_succ', Finset.sum_congr rfl e, ih]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    push_cast
    simp only [sub_zero, min_def, max_def]
    split_ifs <;> linarith

def pairing_map (h η : ℝ) (k : ℤ) : Set ℝ := Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))

theorem exp_interval_membership_iff {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    μ ∈ pairing_map h η k ↔ ⌈Real.log (μ / h) / η⌉ = k + 1 := by
  have hq : 0 < μ / h := div_pos hμ hh
  rw [pairing_map, Set.mem_Ioc, Int.ceil_eq_iff, lt_div_iff₀ hη, div_le_iff₀ hη, Real.lt_log_iff_exp_lt hq,
    Real.log_le_iff_le_exp hq, lt_div_iff₀ hh, div_le_iff₀ hh]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩

theorem eval_as_indicator_sum (P : grid_function_type) {h η β₀ μ : ℝ} (hh : 0 < h) (hη : 0 < η) (j : ℕ)
    (hμ : μ ∈ Set.Ioc h (h * Real.exp β₀)) :
    (grid_function_type.iterative_join P h η j μ : ℝ) / h =
      ∑ k ∈ Finset.Ico 0 ⌈β₀ / η⌉, (pairing_map h η k).indicator (fun _ => (P j k : ℝ) / h) μ := by
  obtain ⟨hμ1, d_pow_ineq⟩ := hμ
  have hμ0 : 0 < μ := hh.trans hμ1
  have hq : 0 < μ / h := div_pos hμ0 hh
  have nonvanishing_log_representation : 0 < Real.log (μ / h) := Real.log_pos ((one_lt_div hh).mpr hμ1)
  have h_logb_mul_log : Real.log (μ / h) ≤ β₀ := by
    rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh, mul_comm]; exact d_pow_ineq
  set k₀ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk₀
  have hmem : μ ∈ pairing_map h η k₀ := by rw [exp_interval_membership_iff hh hη hμ0]; ring
  have k0_in_ico : k₀ ∈ Finset.Ico 0 ⌈β₀ / η⌉ := by
    rw [Finset.mem_Ico]
    constructor
    · have : 0 < ⌈Real.log (μ / h) / η⌉ := Int.ceil_pos.mpr (div_pos nonvanishing_log_representation hη)
      omega
    · have : ⌈Real.log (μ / h) / η⌉ ≤ ⌈β₀ / η⌉ :=
        Int.ceil_le_ceil (div_le_div_of_nonneg_right h_logb_mul_log hη.le)
      omega
  rw [Finset.sum_eq_single k₀, Set.indicator_of_mem hmem]
  · simp only [grid_function_type.iterative_join, if_pos hμ0, hk₀]
  · intro k _ hk
    apply Set.indicator_of_notMem
    rw [exp_interval_membership_iff hh hη hμ0]
    omega
  · intro h'; exact absurd k0_in_ico h'

theorem coordinate_map_is_integral {h η β₀ : ℝ} (hh : 0 < h) (hη : 0 < η) (k : ℤ) (hk : 0 ≤ k)
    (diophantine_approximation_property_holds_integral_extension_auto : (k + 1) * η ≤ β₀) (c : ℝ) :
    ∫ μ in Set.Ioc h (h * Real.exp β₀), (pairing_map h η k).indicator (fun _ => c) μ =
      c * (h * Real.exp ((k + 1) * η) - h * Real.exp (k * η)) := by
  have hsub : pairing_map h η k ⊆ Set.Ioc h (h * Real.exp β₀) := by
    apply Set.Ioc_subset_Ioc
    · have : (1 : ℝ) ≤ Real.exp (k * η) :=
        Real.one_le_exp (mul_nonneg (by exact_mod_cast hk) hη.le)
      nlinarith
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr diophantine_approximation_property_holds_integral_extension_auto) hh.le
  have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
  rw [integral_indicator (by exact measurableSet_Ioc), Measure.restrict_restrict (by exact measurableSet_Ioc),
    Set.inter_eq_left.mpr hsub, setIntegral_const, pairing_map, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hle), smul_eq_mul, mul_comm]

end exponential_interval

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem sum_equality_under_support_bound (r : ℕ) (hh : 0 < h) (β : Fin N × Fin k × Fin M)
    (hsupp : ∀ j μ, weight_function_for_triple f h η β j μ ≠ 0 → μ ≤ 3 * h) (j : ℕ) (μ : ℝ) :
    ∑ i : Fin (r + 1), combined_weight_element_with_hbar (n := k) f h η r h β i j μ = ∑ i : Fin (r + 1), quaternion_lie_algebra_lift (n := k) f h η r β i j μ := by
  by_cases hb : weight_function_for_triple f h η β j μ = 0
  · simp [combined_weight_element_with_hbar, quaternion_lie_algebra_lift, weight_function_adjusted, weight_function_linear, hb]
  have hμ0 : 0 < μ := by
    by_contra hμ
    exact hb (by simp [weight_function_for_triple, grid_function_type.iterative_join, hμ])
  have h_supp := hsupp j μ hb
  have height_eq_one_when_in_ring : 0 ≤ 2 * μ / (3 * h) := by positivity
  have height_of_pair_u_one : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hnn : ∀ i : Fin (r + 1), (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i).toNNReal : ℝ) =
      (r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i := by
    intro i
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    apply Real.coe_toNNReal
    simp only [cone_evaluation_bounds.density_x]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - 2 * μ / (3 * h) by linarith) (sub_nonneg.mpr hi),
      mul_nonneg height_eq_one_when_in_ring kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  have hsub : ∀ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = (r : ℝ) - i := fun i => by
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
  have e1 : ∀ i : Fin (r + 1), (r : ℝ) - i = (r : ℝ) / 2 + cone_evaluation_bounds.density_x r i := fun i => by
    simp only [cone_evaluation_bounds.density_x]; ring
  apply NNReal.eq
  simp only [combined_weight_element_with_hbar, quaternion_lie_algebra_lift, weight_function_adjusted, weight_function_linear, NNReal.coe_sum, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hnn,
    hsub, e1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm]
  congr 1
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, exponential_interval.sum_E_formula,
    zero_mul, mul_zero]

theorem slice_sum_identity {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (a : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) (ha : (a j μ : ℝ) ≤ Θ) :
    ∑ α ∈ Finset.range D, (slice D Θ a α j μ : ℝ) = D * a j μ / Θ := by
  have hx0 : 0 ≤ (D : ℝ) * a j μ / Θ := by positivity
  have hxD : (D : ℝ) * a j μ / Θ ≤ D := by
    rw [div_le_iff₀ hΘ]; exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg D)
  have e : ∀ α ∈ Finset.range D,
      ((slice D Θ a α j μ : ℝ≥0) : ℝ) = min 1 (max ((D : ℝ) * a j μ / Θ - α) 0) := by
    intro α _
    simp only [slice, NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal']
  rw [Finset.sum_congr rfl e, exponential_interval.sum_clamp_identity, max_eq_left hx0, min_eq_right hxD]

theorem eval_reduction_to_weighted_exponential_sum (P : grid_function_type) (hh : 0 < h) (hη : 0 < η) (hβ₀ : 0 < β₀) (n : ℕ)
    (hP : ∀ j k', P j k' ≠ 0 → 0 ≤ k' ∧ (k' + 1) * η ≤ β₀) :
    integrated_slice_sum (grid_function_type.iterative_join P h η) h β₀ n = grid_function_type.wt P η n 0 (ceil_beta_over_eta β₀ η) := by
  unfold integrated_slice_sum grid_function_type.wt ceil_beta_over_eta
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint : ∀ k ∈ Finset.Ico (0 : ℤ) ⌈β₀ / η⌉,
      Integrable ((exponential_interval.pairing_map h η k).indicator fun _ => (P j k : ℝ) / h)
        (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun k _ =>
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator
      (by exact measurableSet_Ioc)
  rw [setIntegral_congr_fun (by exact measurableSet_Ioc) fun μ hμ =>
      exponential_interval.eval_as_indicator_sum P hh hη j hμ, integral_finset_sum _ hint]
  refine Finset.sum_congr rfl fun k' _ => ?_
  by_cases hk : P j k' = 0
  · simp [hk]
  obtain ⟨transition_matrix_existence, diophantine_approximation_property_holds_integral_extension_auto⟩ := hP j k' hk
  have h_pow_mul_bound : ((k' : ℝ) + 1) * η ≤ β₀ := by exact_mod_cast diophantine_approximation_property_holds_integral_extension_auto
  rw [exponential_interval.coordinate_map_is_integral hh hη k' transition_matrix_existence h_pow_mul_bound]
  field_simp

end data_structure_indexed_norm_entropy_fiber

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
