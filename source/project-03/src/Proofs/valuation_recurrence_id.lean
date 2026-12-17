module
public import Proofs.valuation_threshold_function
public import Proofs.valuation_shift_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial
open scoped WithZero
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] [CharP K p]

open Classical in
def conditional_zero_or_g_valuation_function (x n g : K) : place_type_measure_minkowski_constructions k K → K := fun P => if P.1 x ≤ 1 ∧ P.1 n = 1 then 0 else g

theorem identity_linear_recurrence_and_polynomial_bounds {x : K} (hx : dual_separation_condition k x) {a b n m : k[X]} (hab : a * n + b * m = 1) {g : K}
    {N : ℕ} (hN : N ≤ 3 * p) (hg : ∀ P : place_type_measure_minkowski_constructions k K, P.1 x ≤ 1 → P.1 (g * aeval x n ^ N * aeval x m ^ p) ≤ 1) :
    eval_finite_support_sum k x (conditional_zero_or_g_valuation_function x (aeval x n) g) = eval_finite_support_sum k x (indicator_threshold_function x (aeval x (a * n) ^ (3 * p) * g)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K, ψ = aeval x (a * n) ^ (3 * p) := ⟨_, rfl⟩
  rw [← hψ]
  obtain ⟨α, hα⟩ : ∃ α : place_type_measure_minkowski_constructions k K → K, ∀ P, α P = conditional_zero_or_g_valuation_function x (aeval x n) g P - indicator_threshold_function (k := k) x (ψ * g) P + ψ * g - g :=
    ⟨_, fun _ => rfl⟩
  have hab' : aeval x a * aeval x n + aeval x b * aeval x m = 1 := by simpa using congrArg (aeval x) hab
  have hfin : ∀ P : place_type_measure_minkowski_constructions k K, P.1 x ≤ 1 → P.1 (α P) ≤ 1 := by
    intro P hP
    have integer_primitive := hg P hP
    have hn1 := valuation_polynomial_eval_bound_valuation_derivation_degree P hP n
    by_cases hn : P.1 (aeval x n) = 1
    · have h1 : aeval x (a * n) = 1 - aeval x b * aeval x m := by
        rw [map_mul]; exact eq_sub_of_add_eq hab'
      have h3 : ψ = (1 - (aeval x b * aeval x m) ^ p) ^ 3 := by
        rw [hψ, mul_comm 3 p, pow_mul, h1, sub_pow_char, one_pow]
      have e : α P = aeval x (-(b ^ p * (3 - 3 * (b * m) ^ p + (b * m) ^ p * (b * m) ^ p))) *
          (g * aeval x m ^ p) := by
        rw [hα]
        simp only [conditional_zero_or_g_valuation_function, indicator_threshold_function, hP, hn, and_self, ↓reduceIte, map_neg, map_mul, map_sub, map_add, map_pow,
          map_ofNat]
        linear_combination g * h3
      have h_vec_mul_zero_2 : P.1 (g * aeval x m ^ p) ≤ 1 := by
        simpa only [map_mul, map_pow, hn, one_pow, mul_one] using integer_primitive
      rw [e, map_mul]
      exact mul_le_one' (valuation_polynomial_eval_bound_valuation_derivation_degree P hP _) h_vec_mul_zero_2
    · have hlt : P.1 (aeval x n) < 1 := lt_of_le_of_ne hn1 hn
      have hAN : P.1 (aeval x (a * n)) < 1 := by
        rw [map_mul, map_mul]
        calc P.1 (aeval x a) * P.1 (aeval x n) ≤ 1 * P.1 (aeval x n) :=
              mul_le_mul_left (valuation_polynomial_eval_bound_valuation_derivation_degree P hP a) _
          _ < 1 := by rwa [one_mul]
      have b_mul_m_eq_one : P.1 (aeval x b * aeval x m) = 1 := by
        have : aeval x b * aeval x m = 1 - aeval x (a * n) := by rw [map_mul]; linear_combination hab'
        rw [this]
        exact Valuation.map_one_sub_of_lt _ hAN
      have house_pow_le_pow_house : aeval x n ^ (3 * p) = aeval x n ^ (3 * p - N) * aeval x n ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hN]
      have key : ψ * g * (aeval x b * aeval x m) ^ p =
          aeval x (a ^ (3 * p) * n ^ (3 * p - N) * b ^ p) * (g * aeval x n ^ N * aeval x m ^ p) := by
        simp only [hψ, map_mul, map_pow, mul_pow, house_pow_le_pow_house]
        ring
      have e : α P = ψ * g := by
        rw [hα]
        simp only [conditional_zero_or_g_valuation_function, indicator_threshold_function, hP, hn, and_false, ↓reduceIte]
        ring
      have boolean_component_weight : P.1 (ψ * g) = P.1 (ψ * g * (aeval x b * aeval x m) ^ p) := by
        rw [map_mul P.1 (ψ * g), map_pow, b_mul_m_eq_one, one_pow, mul_one]
      rw [e, boolean_component_weight, key, map_mul]
      exact mul_le_one' (valuation_polynomial_eval_bound_valuation_derivation_degree P hP _) integer_primitive
  have norm_bound_2 : α ∈ bounded_functional_submodule (finsupp_valuation k x) := by
    intro P
    by_cases hP : P.1 x ≤ 1
    · refine (hfin P hP).trans ?_
      have h := valuation_bound_transformed hx P hP
      rwa [differential_at_tangent_vector_of_unit hx, map_one] at h
    · have h0 : α P = 0 := by
        rw [hα]
        simp [conditional_zero_or_g_valuation_function, indicator_threshold_function, hP]
      simp [h0]
  have h_witness_1 : α ∈ valuation_module k K := ⟨_, norm_bound_2⟩
  have hi := indicator_threshold_membership (k := k) x (ψ * g)
  have hsplit : conditional_zero_or_g_valuation_function x (aeval x n) g = (α + indicator_threshold_function (k := k) x (ψ * g) + fun _ => g) - fun _ => ψ * g := by
    funext P
    simp only [Pi.add_apply, Pi.sub_apply, hα]
    ring
  rw [hsplit, derivation_sub_linear_recurrence_and_polynomial_bounds hx (add_mem (add_mem h_witness_1 hi) (constant_function_bounded _)) (constant_function_bounded _),
    eval_additive_on_bounded hx (add_mem h_witness_1 hi) (constant_function_bounded _), eval_additive_on_bounded hx h_witness_1 hi, derivation_vanishes_on_kernel_linear_recurrence_and_polynomial_bounds hx norm_bound_2,
    derivation_const_zero_linear_recurrence_and_polynomial_bounds hx, derivation_const_zero_linear_recurrence_and_polynomial_bounds hx]
  ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
