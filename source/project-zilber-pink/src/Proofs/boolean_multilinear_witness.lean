module

public import Proofs.approximation_circuit_encoding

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
variable [Val]

def boolean_component_spec {R : Type} (a : Bool ⊕ R → F) (s : optional_bool) : Prop := ∀ c, a (.inl c) = lift_equiv (s = some c)
def boolean_component_weight {R : Type} (a : Bool ⊕ R → F) : ℕ := wt fun c => a (.inl c)

def complex_witness_predicate (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x x' w s : ℕ) : Prop :=
  ∃ A : Bool → (((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × structure_factorization_bound x' w → F) → p_adic_condition,
  (∀ b, expressible_by_small_circuit s (A b)) ∧ (∀ b y, central_idempotent_structure i (i + 1) (A b y) ∧ p_adic_norm_formula D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ boolean_component_weight a ≤ 1) ∧
  (∀ y : Bool × Bool × structure_factorization_bound x' w → F, principal_element_conditions D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, lift_equiv (boolean_component_spec a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, involutive_structure (fun q : Bool × Bool × structure_factorization_bound x' w => q.2.1) (2 * (x' * w) + 4 * w - wt a * w + (2 * x + 2) * w * boolean_component_weight a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

abbrev approx_condition_A (x w : ℕ) := Bool × Σ c : Fin (x + 2), structure_factorization_bound c w
def multilinear_computation_existence (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x w s : ℕ) : Prop :=
  ∃ A : Bool → ((((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
    (structure_factorization_bound x w ⊕ approx_condition_A x w) ⊕ Bool × structure_factorization_bound x w → F) → p_adic_condition,
  (∀ b, expressible_by_small_circuit s (A b)) ∧ (∀ b y, central_idempotent_structure i (i + 1) (A b y) ∧ p_adic_norm_formula D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ boolean_component_weight a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * boolean_component_weight a) ∧
  (∀ (y : Bool → structure_factorization_bound x w → F) t, principal_element_conditions D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, lift_equiv (boolean_component_spec a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, involutive_structure (Sum.elim (fun q : Bool × (structure_factorization_bound x w ⊕ approx_condition_A x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × structure_factorization_bound x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))

end
end entropy_decomposition_determinant.circuit_complexity_encoding
