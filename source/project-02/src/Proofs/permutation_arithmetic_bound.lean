module

public import Proofs.bounded_approximation_arrays_3

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop}

private lemma arithmetic_bound_inequality_bounded_approximation_arrays {x d r c t : ℕ} {Ψ Φ w_field : ℝ} (hr : 0 < r) (hx : x ≤ w_field) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * w_field ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have ht' : (d * r * c : ℝ) ≤ t := by exact_mod_cast ht
  calc x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) = 2 * (x * d * Ψ) + d * r * c * x ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 2 * Φ + t * w_field ^ 2 := by gcongr

lemma permutation_setup_step (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ c', ∀ (𝒜 : augmented_filter_structure) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), efficient_domain_existence 𝒜 c nR N (perm_cond_apply π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → efficient_domain_existence 𝒜 c' nR (N + 6 * B) (perm_cond_apply fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, approximation_step_frobenius_approximation_convergence, V, frobenius_convergence, ref, state, witness_extension, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (perm_cond_apply π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) approximation_step_frobenius_approximation_convergence V ref (perm_cond_injective _)
    (fun k _ o => (witness_extension k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl frobenius_convergence le_rfl le_rfl le_rfl
  · simpa using mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [bounded_by_m.v_aux] using sq ω hω

lemma exists_parameter_for_hypothesis (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, inductive_step_condition_bounded_approximation_arrays hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := permutation_setup_step D hr c
  obtain ⟨t, h1, reduction_coordinate_height_dichotomy, hd⟩ : ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D * r * c' ≤ t :=
    ⟨c' + 6 + card D * r * c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K param_b_n_k_product s B w_field Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_witness_39, ⟨Y, _, e, h_distance_bound_2, comm⟩, state, energy_functional⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, h_distance_bound_2.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.feasibility_load_bound h1) (energy_functional.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have card_sigma_fin : card (Σ _ : D, Fin r) = card D * r := by simp
  rw [card_sigma_fin]
  exact arithmetic_bound_inequality_bounded_approximation_arrays hr h_witness_39 energy_functional hd

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
