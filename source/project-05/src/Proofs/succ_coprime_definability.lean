module
public import Proofs.vojta_height_conjectures
public import Mathlib.ModelTheory.Definability

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

inductive signature_functions : ℕ → Type
  | succ : signature_functions 1

inductive signature_relations : ℕ → Type
  | coprime : signature_relations 2

def succ_coprime_language : FirstOrder.Language where
  Functions := signature_functions
  Relations := signature_relations

instance nat_succ_coprime_structure : succ_coprime_language.Structure ℕ where
  funMap := fun {n} f v => match n, f, v with
    | _, signature_functions.succ, v => v 0 + 1
  RelMap := fun {n} r v => match n, r, v with
    | _, signature_relations.coprime, v => Nat.Coprime (v 0) (v 1)

def add_mul_definable : Prop :=
  (∅ : Set ℕ).Definable succ_coprime_language {v : Fin 3 → ℕ | v 0 + v 1 = v 2} ∧
    (∅ : Set ℕ).Definable succ_coprime_language {v : Fin 3 → ℕ | v 0 * v 1 = v 2}

def definability_from_shift_injectivity : Prop :=
  (∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, radical_diophantine_approximation_height_bounds (x + i) = radical_diophantine_approximation_height_bounds (y + i)) → x = y) →
    add_mul_definable

def factorial_product_decomposition_finite : Prop :=
  {n : ℕ | ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) ∧ (l.map Nat.factorial).prod = n.factorial}.Finite

def implies_factorial_product_finite : Prop := polynomial_value_lower_bound → factorial_product_decomposition_finite

end valuation_height_bounds_4
