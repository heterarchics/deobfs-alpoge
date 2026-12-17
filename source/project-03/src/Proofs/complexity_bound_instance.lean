module

public import Proofs.box_factorization_property
public import Proofs.permutation_collision
public import Proofs.sign_involution_complexity
public import Proofs.poly_circuit_encoding
import Proofs.subdomain_valuation_hom
import Proofs.state_consistency_construction
import Proofs.column_complexity_bound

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

theorem coloring_exists (J coproduct_type Kg : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kg] (σ η : ℕ) (left_kernel_of_one_minus_eps : card J ≤ 2 ^ σ) (hη : η ≤ σ) :
    ∃ col : (J × ((Bool ⊕ coproduct_type) ⊕ Kg) → F) → J × Fin η → F,
      transcendental_extension_class_valuation_derivation_degree (10 ^ 12 * card J * (card coproduct_type + card Kg + σ + 1) ^ 5) col ∧ ∀ c, mf_truncation (fun j k => c (j, .inl k)) →
        (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η :=
  let ⟨col, multivariate_eval, h⟩ := galois_l_function.iterate_preserves (coproduct_type := coproduct_type) (Kg := Kg) left_kernel_of_one_minus_eps η
  ⟨col, galois_l_function.bounded_function_mono multivariate_eval (galois_l_function.complexity_bound_polynomial hη), h⟩

theorem recursive_complexity_bound_instance (T η : ℕ) (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv]
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ (2 * η)) :
    factorization_property_circuit_complexity_encoding (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card coproduct_type + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card coproduct_type + η + 1)) (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
      (product_with_bool_split (Q := Q × Bool × bool_vec η) (J := Fin 3 × bool_vec η) (coproduct_type := Fin η) (Kv := Kv)) :=
  multilinear_valuation_construction.main_complexity_bound_multilinear_valuation_construction_2 coloring_exists T η Q J coproduct_type Kv left_kernel_of_one_minus_eps

theorem complexity_bound_with_exponential_growth (T N : ℕ) (J coproduct_type Kv : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (left_kernel_of_one_minus_eps : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card coproduct_type + T) ^ 8 ≤ 2 ^ T) :
    factorization_property_circuit_complexity_encoding (100 * N * (card Kv + (card coproduct_type + T) ^ 12)) (N * (card coproduct_type + T) ^ 10) (100 * N * (card Kv + card coproduct_type + T))
      (product_no_Q_index (T := T) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
      (product_with_bool_split (Q := Fin 3) (J := Fin (16 * N)) (coproduct_type := Fin T) (Kv := Kv)) :=
  multilinear_valuation_construction.main_bound_with_card coloring_exists T N J coproduct_type Kv hT left_kernel_of_one_minus_eps h1 h2

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
