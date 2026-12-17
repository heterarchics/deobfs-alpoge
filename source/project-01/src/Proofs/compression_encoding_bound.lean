module

public import Proofs.power_two_div_bound
public import Proofs.permutation_collision
import Proofs.solver_encoding_rename
import Proofs.permutation_match_search
import Proofs.witness_complexity_bound

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil_list

theorem existence_of_compression_scheme : ∃ c, ∀ (J kappa_abs_sum Kv : Type) [Fintype J] [Fintype kappa_abs_sum] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option kappa_abs_sum → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : kappa_abs_sum → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      is_pi_partial_homeomorph (c * q ^ 2 * card J * (card kappa_abs_sum + card Kv + 1)) fun x : Bool × J × Option kappa_abs_sum ⊕ J ⊕ Bool × J × Kv → F =>
        is_unit_of_is_unit_submodule ((∀ a, x (.inr (.inl a)) = is_unit_of_is_unit_submodule (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := main_existence_theorem_circuit_complexity_encoding_4

theorem existence_of_injective_encoding_scheme : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (bool_vec T × Fin B × Fin π → Fin b → F) → bool_vec T × Fin B × Fin π → bool_vec T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | fin_function_fin_equiv_combinatorics (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, fin_function_fin_equiv_combinatorics (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → fin_function_fin_equiv_combinatorics (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (bool_vec T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → weight_data,
        expressible_by_small_shifted_circuit (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : bool_vec T × Fin B × Fin π | fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : bool_vec T × Fin B × Fin π, fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = is_unit_of_is_unit_submodule (∀ g p v, x g (.inr (.inr p, v)) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) :=
  let ⟨_, h⟩ := existence_of_compression_scheme
  surjective_valuation_structure.main_protocol_correctness h

theorem counting_bound_with_sigma_equiv {T' l T : ℕ} (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (Q : Type) [Fintype Q] (S : bool_vec l → Prop) :
    expressible_by_small_shifted_circuit_single (1000 * (l + 1) * 2 ^ l * card Q) T fun x : bool_vec T → bool_vec l × Q ⊕ Q × {j // S j} → F =>
      is_unit_of_is_unit_submodule (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := witness_bound_additive_equiv ε Q S

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
