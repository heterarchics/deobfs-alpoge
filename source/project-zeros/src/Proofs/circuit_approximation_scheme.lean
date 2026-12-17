module

public import Proofs.binary_expansion_specification
public import Proofs.circuit_complexity_encoding_10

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

abbrev index_pair_type_circuit_complexity_encoding (x w : ℕ) := Fin x × Fin w
def branch_index_selector (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def recursive_evaluation_scheme {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w → F) → valuation_and_derivative_properties)
    (G : Bool → (Fin 4 × index_pair_type_circuit_complexity_encoding x w → F) → valuation_and_derivative_properties) (X : Fin 4 × index_pair_type_circuit_complexity_encoding x w → F) (s : optional_bool) : valuation_and_derivative_properties :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → index_pair_type_circuit_complexity_encoding (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (branch_index_selector v p.1) p.2))) fun b => G b X

def gowers_sphere_energy_bounds [Val] (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ index_pair_type_circuit_complexity_encoding x w ⊕ Bool × index_pair_type_circuit_complexity_encoding (x + 1) w → F) → valuation_and_derivative_properties)
    (G : Bool → (Fin 4 × index_pair_type_circuit_complexity_encoding x w → F) → valuation_and_derivative_properties), (∀ c v, expressible_by_small_circuit s (A c v)) ∧ (∀ b, expressible_by_small_circuit s (G b)) ∧
    (∀ c v y, support_in_range i (i + 1) (A c v y) ∧ norm_from_origin D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, norm_from_origin D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, smoothness_data_structure D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (recursive_evaluation_scheme A G X)

def parameter_tuple_construction (K x C C' β w : ℕ) : parameter_tuple_circuit_complexity_encoding := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * is_pow_of_succ w⟩

def sign_type_approximability (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.compatibility_condition_extension_data_boundedness i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → gowers_sphere_energy_bounds D i (parameter_tuple_construction K x C C' β w) x' w (K * w * is_pow_of_succ w)

end
end entropy_decomposition_determinant.circuit_complexity_encoding
