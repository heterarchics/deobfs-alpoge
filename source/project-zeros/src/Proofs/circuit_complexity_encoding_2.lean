module
public import Proofs.compressed_representation_bound
public import Proofs.permutation_multilinear_decomp
import Proofs.solver_encoding_rename
import Proofs.permutation_match_search
import Proofs.monotone_sumset_filtration

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.sub_base_case

theorem main_existence_theorem_circuit_complexity_encoding_7 : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (bool_vec T × Fin B × Fin π → Fin b → F) → bool_vec T × Fin B × Fin π → bool_vec T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | fin_function_fin_equiv_combinatorics (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, fin_function_fin_equiv_combinatorics (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → fin_function_fin_equiv_combinatorics (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (bool_vec T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → valuation_and_derivative_properties,
        expressible_by_small_shifted_circuit (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : bool_vec T × Fin B × Fin π | fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : bool_vec T × Fin B × Fin π, fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = of_submodule (∀ g p v, x g (.inr (.inr p, v)) = quotient_shifted_product (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c₁, h⟩ := main_existence_theorem_circuit_complexity_encoding_8
  exact theory_with_continuous_lub.main_existence_theorem_solver_encoding_properties_3 (c₁ := c₁) h

theorem additive_equivariance_property {T' l T : ℕ} (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (Q : Type) [Fintype Q] (S : bool_vec l → Prop) :
    expressible_by_small_shifted_circuit_single (1000 * (l + 1) * 2 ^ l * card Q) T fun x : bool_vec T → bool_vec l × Q ⊕ Q × {j // S j} → F =>
      of_submodule (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  exact monotone_equivariant_swap ε Q S

end
end entropy_decomposition_determinant.circuit_complexity_encoding
