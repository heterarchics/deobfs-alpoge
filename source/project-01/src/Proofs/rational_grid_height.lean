import Proofs.height_and_valuation_defs

namespace rational_grid_height_bounds

open Finset Height MvPolynomial number_theory_heights Module

def ev {A R : Type} [Zero A] [Semiring R] (c : A → R) (g : List (List A)) (x y : R) : R :=
  ∑ j ∈ range g.length, ∑ i ∈ range (g.getD j []).length, c ((g.getD j []).getD i 0) * x ^ i * y ^ j

def rational_grid (B : ℕ) : Finset ℚ := (range (2 * B + 1) ×ˢ range B).image fun z => (z.1 - B) / (z.2 + 1)

def rational_zeros_of_polynomial (B : ℕ) (g : List (List ℤ)) : Finset (ℚ × ℚ) :=
  (rational_grid B ×ˢ rational_grid B).filter fun P => ev Int.cast g P.1 P.2 = 0

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def matrix_of_D_r_w (v : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := ∑ i, v i • (T i).map Int.cast

def box (B : ℕ) : Finset (Fin n → ℚ) := Fintype.piFinset fun _ =>
  rational_grid (n.factorial * (n * ((∑ i, ∑ j, ∑ k, (T i j k).natAbs) + B ^ 2) ^ 2) ^ n * B)

def morphism_group (B : ℕ) (g : List (List (Fin n → ℚ))) : Finset ((Fin n → ℚ) × (Fin n → ℚ)) :=
  (box T B ×ˢ box T B).filter fun P => ev (matrix_of_D_r_w T) g (matrix_of_D_r_w T P.1) (matrix_of_D_r_w T P.2) = 0

def compatible_shift_sequences : Prop :=
  (∀ (B : ℕ) (g : List (List ℤ)), (∀ x y : ℚ, aeval ![x, y] (local_factor_poly g) = 0 → mulHeight₁ x ≤ B ∧ mulHeight₁ y ≤ B) →
    ∀ x y : ℚ, (x, y) ∈ rational_zeros_of_polynomial B g ↔ aeval ![x, y] (local_factor_poly g) = 0) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (b : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ),
    (∀ i j, b i * b j = ∑ k, T i k j • b k) → ∀ (B : ℕ) (g : List (List (Fin n → ℚ))) (G : MvPolynomial (Fin 2) K),
      G = local_factor_poly (g.map fun r => r.map fun v => ∑ i, v i • b i) →
      (∀ x y : K, eval ![x, y] G = 0 → mulHeight₁ x ≤ B ∧ mulHeight₁ y ≤ B) →
        ∀ u v, (u, v) ∈ morphism_group T B g ↔ eval ![∑ i, u i • b i, ∑ i, v i • b i] G = 0) ∧
  ∀ (K : Type) [Field K] [NumberField K], ∃ (n : ℕ) (b : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ),
    ∀ i j, b i * b j = ∑ k, T i k j • b k

end rational_grid_height_bounds
