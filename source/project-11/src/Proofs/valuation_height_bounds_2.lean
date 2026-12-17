import Proofs.weil_height_norm_bounds
import Proofs.house_bound_infinite_places
import Proofs.index_type_convenience

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open _root_.NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem log_house_mul_le (x y : 𝓞 F) : bounded_height_framework.height_bound_monomial_system.log_house (x * y) ≤ bounded_height_framework.height_bound_monomial_system.log_house x + bounded_height_framework.height_bound_monomial_system.log_house y := by
  rw [bounded_height_framework.height_bound_monomial_system.log_house, bounded_height_framework.height_bound_monomial_system.log_house, bounded_height_framework.height_bound_monomial_system.log_house, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · push_cast
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem valuation_add_ultrametric (x y : 𝓞 F) : bounded_height_framework.height_bound_monomial_system.log_house (x + y) ≤ max (bounded_height_framework.height_bound_monomial_system.log_house x) (bounded_height_framework.height_bound_monomial_system.log_house y) + 1 := by
  wlog hxy : house (x : F) ≤ house (y : F) generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (not_le.1 hxy).le
  have h : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := by
    have := le_max_left 1 (house (y : F))
    refine max_le (by linarith) ?_
    push_cast
    linarith [house_add_le (x : F) y, le_max_right 1 (house (y : F))]
  calc bounded_height_framework.height_bound_monomial_system.log_house (x + y) ≤ Real.log (2 * max 1 (house (y : F))) :=
        Real.log_le_log (by positivity) h
    _ = Real.log 2 + bounded_height_framework.height_bound_monomial_system.log_house y := Real.log_mul two_ne_zero (by positivity)
    _ ≤ max (bounded_height_framework.height_bound_monomial_system.log_house x) (bounded_height_framework.height_bound_monomial_system.log_house y) + 1 :=
        by linarith [le_max_right (bounded_height_framework.height_bound_monomial_system.log_house x) (bounded_height_framework.height_bound_monomial_system.log_house y), Real.log_two_lt_d9]

theorem valuation_neg_symmetric_weil_height_bounds (x : 𝓞 F) : bounded_height_framework.height_bound_monomial_system.log_house (-x) = bounded_height_framework.height_bound_monomial_system.log_house x := by
  simp [bounded_height_framework.height_bound_monomial_system.log_house, house]

theorem valuation_quotient_bound_weil_height_bounds (x y : 𝓞 F) (hy : y ≠ 0) :
    bounded_height_framework.height_bound_monomial_system.log_house x ≤ bounded_height_framework.height_bound_monomial_system.log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * bounded_height_framework.height_bound_monomial_system.log_house y := by
  set M := max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)
  have hN : 1 ≤ ‖Algebra.norm ℚ (y : F)‖ := by
    rw [← Algebra.coe_norm_int]
    simpa [Int.norm_eq_abs] using power_basis_discriminant.algebraic_integer_norm_at_least_one hy
  have hM : house (x : F) ≤ M := by
    refine power_basis_discriminant.house_bound_by_ring_hom_image _ (by positivity) fun σ => ?_
    calc ‖σ x‖ ≤ ‖σ x‖ * (‖σ y‖ * house (y : F) ^ (finrank ℚ F - 1)) :=
          le_mul_of_one_le_right (norm_nonneg _) (hN.trans (norm_norm_le_norm_mul_house_pow _ σ))
      _ = ‖σ ((x * y : 𝓞 F) : F)‖ * house (y : F) ^ (finrank ℚ F - 1) := by
          push_cast
          rw [map_mul, norm_mul, mul_assoc]
      _ ≤ M := mul_le_mul ((norm_embedding_le_house _ σ).trans (le_max_right _ _))
          (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _) (pow_nonneg (house_nonneg _) _)
          (by positivity)
  rw [bounded_height_framework.height_bound_monomial_system.log_house, bounded_height_framework.height_bound_monomial_system.log_house, bounded_height_framework.height_bound_monomial_system.log_house, ← Nat.cast_pred finrank_pos, ← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))) hM)

theorem height_one_eq_zero_weil_height_bounds : bounded_height_framework.height_bound_monomial_system.log_house (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [bounded_height_framework.height_bound_monomial_system.log_house, h]

theorem log_house_pow_le (x : 𝓞 F) (k : ℕ) : bounded_height_framework.height_bound_monomial_system.log_house (x ^ k) ≤ k * bounded_height_framework.height_bound_monomial_system.log_house x := by
  rw [bounded_height_framework.height_bound_monomial_system.log_house, bounded_height_framework.height_bound_monomial_system.log_house, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [house_pow]
  exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _

theorem height_prod_le_sum_weil_height_bounds {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    bounded_height_framework.height_bound_monomial_system.log_house (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * bounded_height_framework.height_bound_monomial_system.log_house (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, height_one_eq_zero_weil_height_bounds]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [log_house_mul_le (u a ^ k a) (∏ j ∈ s, u j ^ k j), log_house_pow_le (u a) (k a)]

theorem height_bound_from_places_weil_height_bounds (x : 𝓞 F) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : bounded_height_framework.height_bound_monomial_system.log_house x ≤ s := by
  rw [bounded_height_framework.height_bound_monomial_system.log_house, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs)
    (power_basis_discriminant.house_bound_by_infinite_places_power_basis_discriminant _ _ (Real.exp_pos s).le h)

theorem log_place_le_height (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ bounded_height_framework.height_bound_monomial_system.log_house x :=
  Real.log_le_log (w.pos_iff.2 (by exact_mod_cast hx))
    ((power_basis_discriminant.place_le_house_height_and_lattice_definitions w _).trans (le_max_right _ _))

theorem sum_mult_log_eq_weil_height (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = log_abs_norm_weil_height_bounds x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [log_abs_norm_weil_height_bounds, ← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs,
    ← InfinitePlace.prod_eq_abs_norm, Real.log_prod fun w _ => pow_ne_zero _ (w.pos_iff.2 hx').ne']
  simp [Real.log_pow]

theorem weil_height_bounds (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ log_abs_norm_weil_height_bounds x ∧ log_abs_norm_weil_height_bounds x ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.log_house x := by
  refine ⟨Real.log_nonneg (power_basis_discriminant.algebraic_integer_norm_at_least_one hx), ?_⟩
  rw [← sum_mult_log_eq_weil_height x hx, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (log_place_le_height x hx w) (Nat.cast_nonneg _)

theorem weil_height_eq_abs_norm (x : 𝓞 F) :
    log_abs_norm_weil_height_bounds x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [log_abs_norm_weil_height_bounds, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem weil_height_mul (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) :
    log_abs_norm_weil_height_bounds (x * y) = log_abs_norm_weil_height_bounds x + log_abs_norm_weil_height_bounds y := by
  have h1 := power_basis_discriminant.algebraic_integer_norm_at_least_one hx
  have h2 := power_basis_discriminant.algebraic_integer_norm_at_least_one hy
  rw [log_abs_norm_weil_height_bounds, map_mul, Int.cast_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
    log_abs_norm_weil_height_bounds, log_abs_norm_weil_height_bounds]

theorem weil_height_prod {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    log_abs_norm_weil_height_bounds (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * log_abs_norm_weil_height_bounds (u j) := by
  have h j := power_basis_discriminant.algebraic_integer_norm_at_least_one (hu j)
  simp only [log_abs_norm_weil_height_bounds, map_prod, map_pow, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  rw [Real.log_prod fun j _ => by have := h j; positivity]
  simp [Real.log_pow]

theorem height_int_coe (n : ℤ) : bounded_height_framework.height_bound_monomial_system.log_house (n : 𝓞 F) = bounded_height_framework.negation_vector n := by
  simp [bounded_height_framework.height_bound_monomial_system.log_house, bounded_height_framework.negation_vector, house_intCast]

theorem weil_height_int (n : ℤ) : log_abs_norm_weil_height_bounds (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  rw [log_abs_norm_weil_height_bounds, ← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

theorem abs_log_eq_log_abs (n : ℤ) (hn : n ≠ 0) : bounded_height_framework.negation_vector n = Real.log |(n : ℝ)| := by
  rw [bounded_height_framework.negation_vector, max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem log_abs_le_height (n : ℤ) : Real.log |(n : ℝ)| ≤ bounded_height_framework.negation_vector n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [bounded_height_framework.negation_vector]
  · rw [abs_log_eq_log_abs n hn]

theorem p_adic_val_pow_le_mul (x : ℤ) (k : ℕ) : bounded_height_framework.negation_vector (x ^ k) ≤ k * bounded_height_framework.negation_vector x := by
  rw [bounded_height_framework.negation_vector, bounded_height_framework.negation_vector, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

end multivariate_polynomial_homogeneous.weil_height_bounds_2
