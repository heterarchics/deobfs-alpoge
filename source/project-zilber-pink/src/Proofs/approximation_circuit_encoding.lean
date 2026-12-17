module
public import Proofs.circuit_approximation_scheme
import Proofs.valuation_approx_existence

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem existence_of_approximation_circuit_complexity_encoding_3 (h : dyadic_decomposition_complexity_conjecture) (x : ℕ) : ∃ n₀ β K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C → 32 * (x + 1) * (C + β) ≤ C' →
    n₀ * (C + C') ^ 3 ≤ n → ∃ φ, sign_type_approximability x K C C' β n φ := by
  obtain ⟨n₁, β, hR⟩ := h (6 * (x + 1)) (by positivity)
  obtain ⟨b₀, hb₀⟩ := @polynomial_dominated_by_exponential Val.multiplicative_map_preserves_nilpotent (12 * (x + 1) * β) 1
  refine ⟨n₁ + 6 * (x + 1) * (b₀ + 11), β, 8 * (48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) + 6 * (x + 1),
    by positivity, fun C C' n hC hC' hn => ?_⟩
  have spectrum_map_comp_3 : 1 ≤ C' := le_trans (by nlinarith) hC'
  have h_poly_ineq_2 : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hn₀ : (n₁ + 6 * (x + 1) * (b₀ + 11)) ≤ n := le_trans (Nat.le_mul_of_pos_right _ h_poly_ineq_2) hn
  obtain ⟨B, hG, hB⟩ := exists_spec_from_predicate (I := fun y : Fin 4 → Fin (2 ^ n) => y 0 = y 2 ∧ y 1 = y 3)
    (hR C C' n hC spectrum_map_comp_3 (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hn)) (by rw [add_mul])
  have hr : 0 < 6 * (x + 1) := by positivity
  have hb : b₀ + 11 ≤ n / (6 * (x + 1)) := (Nat.le_div_iff_mul_le hr).2 (by nlinarith)
  have hlt := Nat.lt_mul_div_succ n hr
  have squared_norm_bound_2 : n ≤ 12 * (x + 1) * (n / (6 * (x + 1))) := by
    have := Nat.mul_le_mul_left (6 * (x + 1)) (show n / (6 * (x + 1)) + 1 ≤ 2 * (n / (6 * (x + 1))) by omega)
    linarith
  have beta_prime_bound : β * n ≤ 12 * (x + 1) * β * (n / (6 * (x + 1))) :=
    (Nat.mul_le_mul_left β squared_norm_bound_2).trans_eq (by ring)
  have h2 := hb₀ (n / (6 * (x + 1))) (by omega)
  rw [pow_one] at h2
  refine state_machine_mono.existence_of_structured_function hG hB hC hC' (by omega) (Nat.mul_div_le n _) ?_ rfl
  simp only [cartan_matrix_condition, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, Fintype.card_prod]
  rw [pow_add]
  omega

end
end entropy_decomposition_determinant.circuit_complexity_encoding
