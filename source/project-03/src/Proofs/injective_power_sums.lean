import Proofs.unique_decomposition_cubic
import Proofs.ramsey_height_bound
import Proofs.coprime_zero_sum
import Proofs.finite_place_coprime
import Proofs.uniform_height_composition

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions bounded_height_framework.E.hydra_growth_complexity_bounds

def injective_power_sum_property (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

theorem bounded_triple_implies_property {A : ℕ → ℕ → ℕ → ℕ} (hA : computable_bound_family A) {B : ℕ} (hB : ∀ n ≤ 3, A n 1 0 ≤ B) : sum_zero_integer_bound B := by
  intro r x hr hsum norm_sq_le_bound hg i
  obtain ⟨n, rfl, two, three⟩ : ∃ n, r = n + 1 ∧ 2 ≤ n ∧ n ≤ 3 := ⟨r - 1, by omega, by omega, by omega⟩
  have h := ramsey_property_upper_bound hA integer_coprime_height_bound_instance degenerate_case_coprime_zero_sum_implies_unit
    n 0 two x hsum hg norm_sq_le_bound i
  have hR : ((diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (∏ j, x j).natAbs : ℕ) : ℝ) = ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  have one : (1 : ℝ) ≤ ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.2 (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have four : n.choose 2 + 1 ≤ 4 := Nat.succ_le_succ (Nat.choose_le_choose 2 three)
  exact h.trans (mul_le_mul (Real.exp_le_exp.2 (Nat.cast_le.2 (hB n three))) (pow_le_pow_right₀ one four)
    (by positivity) (Real.exp_pos _).le)

theorem double_exponential_inequality_bivariate_transcendence_valuation {u v : ℕ} (two : 2 ≤ u) (lt : u + 1 ≤ v) : 24 + 2 * 2 ^ 2 ^ u < 2 ^ 2 ^ v := by
  have h₁ : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos two
  have h₂ : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right two_pos lt
  have h₃ : 2 ^ 4 ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right two_pos h₁
  have h₄ : 2 ^ (2 ^ u + 2) ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at h₄
  omega

theorem iterate_pow_two_eq_bivariate_transcendence_valuation (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = diophantine_approximation_height_bounds.sub_fin_succ h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, diophantine_approximation_height_bounds.sub_fin_succ]

theorem injective_property_for_large_z (z : ℕ) (hz : 421 ≤ z) : injective_power_sum_property z := fun n odd le => by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 400 + 1 := ⟨z - 401, by omega⟩
  refine diophantine_main_result_instance (2 ^ 2 ^ diophantine_approximation_height_bounds.sub_fin_succ 4 (y + 400)) (bounded_triple_implies_property (transformed_array_property uniform_height_bound_via_composition
    sum_zero_vector_height_bound_height_and_lattice_definitions_2 height_drop_coordinate_bound_main discriminant_log_identity_main_result main_theorem_instance)
      fun m hm => growth_bound_monotonicity.nested_level4_400_bound (by omega) (by omega) (by omega)) n odd ?_
  rw [iterate_pow_two_eq_bivariate_transcendence_valuation, diophantine_approximation_height_bounds.sub_fin_succ, diophantine_approximation_height_bounds.sub_fin_succ] at le
  exact (double_exponential_inequality_bivariate_transcendence_valuation (le_trans (by omega) (iterate_increasing 4 (y + 400))) (iterated_exp_superadditive 4 (y + 400) 1)).trans_le le

theorem injective_property_at_421 : injective_power_sum_property 421 := injective_property_for_large_z 421 le_rfl

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
