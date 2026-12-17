module

public import Proofs.bounded_approximation_arrays_6

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop}


private lemma key_algebraic_inequality_bounded_approximation_arrays {x d r c t : ℕ} {Ψ Φ w_field_2 : ℝ} (hr : 0 < r) (hx : x ≤ w_field_2) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * w_field_2 ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have e : (x : ℝ) * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) =
      2 * (x * d * Ψ) + (d * r * c : ℕ) * x ^ 2 := by
    push_cast; field_simp; ring
  have := mul_le_mul (Nat.cast_le.2 ht) (pow_le_pow_left₀ x.cast_nonneg hx 2) (by positivity)
    (by positivity)
  rw [e]; linarith

lemma existence_of_new_parameter (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ c', ∀ (𝒜 : augmented_filter_structure) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), efficient_domain_existence 𝒜 c nR N (perm_cond_apply π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 →
    efficient_domain_existence 𝒜 c' nR (N + 6 * B) (perm_cond_apply fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hc⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, approximation_step_frobenius_approximation_convergence, V, h1, hV, h2, h3, h4, h5⟩ := h
  refine (hc 𝒜 X X R Λ (perm_cond_apply π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) approximation_step_frobenius_approximation_convergence V hV
    (action_map_injective π) (fun k _ o => (h3 k o).map fun m => (m, (false, true), cl k)) (by simpa using h2)
    (fun k _ => h4 k) hK (fun ω hω => by simpa using sum_le_sqrt_bound (n := fun k o => n k o ω) (h5 ω hω) hB)
    (fun ω hω => ?_)).mono le_rfl h1 le_rfl le_rfl le_rfl
  simp only [tangent_cone_condition.step_filtration_upper, Fintype.sum_unique, Bool.false_eq_true, ↓reduceIte, ← sum_div]
  exact div_le_div_of_nonneg_right (h5 ω hω) r.cast_nonneg

lemma existence_of_bound_t (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, inductive_step_property_bounded_approximation_arrays hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hc⟩ := existence_of_new_parameter D hr c
  refine ⟨c' + 6 + card D * r * c', fun 𝒜 nR N K param_b_n_k_product s B w_field_2 Φ _ _ _ sd hΦ h => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_witness_18, ⟨Y, _, e, h_distance_bound_3, comm⟩, state, energy_functional⟩ := h
  have H := hc 𝒜 X π nR N K B Ψ state ((Nat.mul_le_mul_right _ (by omega)).trans_lt sd.load)
    (energy_functional.trans hΦ)
  refine integer_matrix_properties.mono ⟨X, _, ‹_›, fun k => π k.1, _, h_witness_18, ⟨Y, _, e, h_distance_bound_3, fun k => comm k.1⟩, H, ?_⟩
    (by omega) (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right B (by omega)) N)
    (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_left param_b_n_k_product (by omega))
    (one_mul w_field_2).ge le_rfl
  simpa [Fintype.card_sigma] using
    key_algebraic_inequality_bounded_approximation_arrays hr h_witness_18 energy_functional (Nat.le_add_left _ (c' + 6))

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
