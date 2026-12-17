module

public import Proofs.tensor_table_approximation_bounds

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.circuit_complexity_encoding

abbrev zmod_two := ZMod 2

def auxiliary_data_structure_algebraic_number_theory_minkowski {X : Type} (a : X → ℤ) (good_function_structure_probabilistic_independence_bounds : (X → ℤ) → Prop) (J lo hi acc z : ℕ) : Prop :=
  ∃ (t : Fin J → X → ℤ) (h : Fin J → ℤ) (E Z : X → ℤ), (∀ j, good_function_structure_probabilistic_independence_bounds (t j) ∧ -(lo : ℤ) ≤ h j ∧ h j < hi) ∧
    ∀ x, (a x : ℚ) = ∑ j, (2 : ℚ) ^ h j * t j x + E x / (2 : ℚ) ^ lo + (2 : ℚ) ^ hi * Z x ∧
      |(E x : ℚ) / (2 : ℚ) ^ lo| ≤ 1 / 2 ^ acc ∧ |Z x| ≤ 2 ^ z

def tensor_sign_decomposition_2 {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] {augmented_label : V → Type}
    (en : P → Bool → V) (ld : P → ℕ) (t : (∀ v, augmented_label v) → ℤ) : Prop :=
  ∃ A : ∀ v, augmented_label v → ((p : P) → Fin (2 ^ ld p)) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y : (p : P) → Fin (2 ^ ld p), ∏ v, (A v (x v) y : ℤ)

def cycle_depth_indicator : Fin 4 → Bool → Fin 4 :=
  ![fun b => cond b 1 0, fun b => cond b 3 2, fun b => cond b 3 0, fun b => cond b 2 1]

def dyadic_decomposition_complexity_conjecture : Prop :=
  ∀ ρ : ℕ, 0 < ρ → ∃ n₀ β : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
    auxiliary_data_structure_algebraic_number_theory_minkowski (quadruple_equality_indicator n) (fun t => ∃ p ≤ n, tensor_sign_decomposition_2 (augmented_label := fun _ => Fin (2 ^ n)) cycle_depth_indicator ![p, p, n - p, n - p] t)
      (2 ^ (n / ρ)) ((C + β) * n) (C' * n) (C * n) (β * n)

def spanning_set_decomposition_conjecture : Prop :=
  ∃ K : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (D : ℕ) (g : Fin D → Fin k → zmod_two) (β ld : ℕ), 0 < D ∧ D ^ ν ≤ 2 ^ k ∧ D ≤ β ∧
    Submodule.span zmod_two (Set.range g) = ⊤ ∧ ld * D ≤ K * β ∧
    ∃ n₀ b : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∀ π : Equiv.Perm (Fin k → zmod_two),
      auxiliary_data_structure_algebraic_number_theory_minkowski (X := (Fin k → zmod_two) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (tensor_sign_decomposition_2 (P := (Fin k → zmod_two) × Fin D) (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
        ((C + C' + b) * n) ((C + b) * n) (C' * n) (C * n) (b * n)

end entropy_decomposition_determinant.circuit_complexity_encoding
