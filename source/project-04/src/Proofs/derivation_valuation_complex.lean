import Mathlib

noncomputable section
namespace bounded_height_framework.derivation_valuation_complex
open Classical

abbrev Γ := WithZero (Multiplicative (ℝ ×ₗ ℤ))

def log_cubed_bound (γ : Γ) : ℝ := if h : γ = 0 then 0 else (ofLex (Multiplicative.toAdd (WithZero.unzero h))).1
def valuation_int_part (γ : Γ) : ℤ := if h : γ = 0 then 0 else -(ofLex (Multiplicative.toAdd (WithZero.unzero h))).2

variable (p : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F]

structure approximation_sequence {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w p * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w p * (w g * w h)
  prime : w (δ p - p) ≤ w p * w p

structure complex_structure_derivation_valuation_complex (D : Derivation K F F) where
  kronecker_delta_index : Valuation F Γ
  δ0 : F → F
  Dir : Type
  w : Dir → Valuation F Γ
  δ : Dir → F → F
  small : kronecker_delta_index p < 1
  valuation_int_zero : ∀ g, valuation_int_part (kronecker_delta_index g) = 0
  size : ∀ d g, log_cubed_bound (w d g) = log_cubed_bound (kronecker_delta_index g)
  const : ∀ d (c : K), valuation_int_part (w d (algebraMap K F c)) = 0
  scale : ∀ g, ∃ c : K, kronecker_delta_index g = kronecker_delta_index (algebraMap K F c)
  value : ∀ d g, w d g ≤ 1 → ∃ c : K, w d (g - algebraMap K F c) < 1
  fin : ∀ g, {d | valuation_int_part (w d g) ≠ 0}.Finite
  sum : ∀ g, ∑ᶠ d, valuation_int_part (w d g) = 0
  regular : ∀ g, (∀ d, w d g ≤ 1) → ∃ c : K, kronecker_delta_index (g - algebraMap K F c) < 1
  alpha_idempotent_on_projection : approximation_sequence p kronecker_delta_index δ0
  ap : ∀ d, approximation_sequence p (w d) (δ d)
  compat : ∀ d, ∃ φ : F, ∀ g, kronecker_delta_index (δ d g - δ0 g - φ * D g) ≤ kronecker_delta_index p * kronecker_delta_index g

variable {p K F} {D : Derivation K F F}

def complex_structure_derivation_valuation_complex.number_field_p_adic_transfer (S : complex_structure_derivation_valuation_complex p K F D) : Prop :=
  ∃ s : F, (∀ P : Polynomial K, S.kronecker_delta_index (Polynomial.aeval s P) =
      P.support.sup fun n => S.kronecker_delta_index (algebraMap K F (P.coeff n))) ∧
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial K, S.kronecker_delta_index (g - Polynomial.aeval s P / Polynomial.aeval s Q) < S.kronecker_delta_index g

def complex_structure_derivation_valuation_complex.independent_pair_structure (S : complex_structure_derivation_valuation_complex p K F D) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ 0 ≤ valuation_int_part (S.w d g)

def complex_structure_derivation_valuation_complex.punctured_disk_root_topology (S : complex_structure_derivation_valuation_complex p K F D) (pseudo_rank_sum : Set F) (n : ℤ) (d : S.Dir) : Prop :=
  ∃ u : Valuation F Γ, (∀ g, log_cubed_bound (u g) = 0) ∧ (∀ c : K, valuation_int_part (u (algebraMap K F c)) = 0) ∧
    (∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (u g) → n ≤ valuation_int_part (u (D g))) ∧ n - 1 ≤ valuation_int_part (u (D g)) - valuation_int_part (u g)) ∧
    (∀ g, u (S.δ d g) ≤ u g) ∧
    ∀ g ∈ pseudo_rank_sum, valuation_int_part (S.w d g) = valuation_int_part (u g) ∧ (S.w d g ≤ 1 → u g ≤ 1)

variable (p K F D)

structure Complex (base : Set F) (pseudo_rank_sum : (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → complex_structure_derivation_valuation_complex p K F D
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ (S x).independent_pair_structure base d ∨
    ∃ n : ℤ, 0 ≤ n ∧ (S x).punctured_disk_root_topology (pseudo_rank_sum ((S x).δ d)) n d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ pseudo_rank_sum ((S e.1).δ e.2), valuation_int_part ((S e'.1).w e'.2 g) = -valuation_int_part ((S e.1).w e.2 g) ∧
      log_cubed_bound ((S e'.1).w e'.2 g) = log_cubed_bound ((S e.1).w e.2 g) - len * valuation_int_part ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x

variable {p K F D}

structure Complex.complex_height_structure {base : Set F} {pseudo_rank_sum : (F → F) → Set F} (C : Complex p K F D base pseudo_rank_sum)
    (R : Subalgebra K F) where
  up : ∀ x, (C.S x).Dir
  height : C.V → ℕ
  bounded_degree_polynomial_representation_height_integrality_etal : ∀ x, (C.S x).number_field_p_adic_transfer
  top : (C.S C.root).punctured_disk_root_topology (pseudo_rank_sum ((C.S C.root).δ (up C.root))) 2 (up C.root)
  parent : ∀ x, x ≠ C.root → ∃ y d, d ≠ up y ∧ C.Edge ⟨x, up x⟩ ⟨y, d⟩ ∧ height x < height y
  child : ∀ x d e', d ≠ up x → C.Edge ⟨x, d⟩ e' → e'.2 = up e'.1 ∧ height e'.1 < height x
  no_self_loop : ∀ x e', C.Edge ⟨x, up x⟩ e' → e'.2 ≠ up e'.1
  poly : ∀ x, ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ0 g ∈ R ∧
    ∀ d, (C.S x).δ d g ∈ R ∧ (d ≠ up x → 0 ≤ valuation_int_part ((C.S x).w d g))

def bounded_integer_span_derivation_valuation_complex (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ g = ∏ i, L.get i ^ e i}

def padic_logarithm_existence_derivation_valuation_complex_2 : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ l : PadicAlgCl p → PadicAlgCl p,
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖

def main_theorems_and_valuation_conditions : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∃ D : Derivation (PadicAlgCl p) (RatFunc (PadicAlgCl p)) (RatFunc (PadicAlgCl p)), D RatFunc.X = 1 ∧
  ∀ (base : Set (RatFunc (PadicAlgCl p))) (pseudo_rank_sum : (_ → _) → Set (RatFunc (PadicAlgCl p))),
    base.Finite → (∀ δ, (pseudo_rank_sum δ).Finite) →
    ∃ C : Complex p (PadicAlgCl p) (RatFunc (PadicAlgCl p)) D base pseudo_rank_sum,
      Nonempty (C.complex_height_structure (Algebra.adjoin (PadicAlgCl p) {RatFunc.X}))

def arith_definability_transfer : Prop := padic_logarithm_existence_derivation_valuation_complex_2 → main_theorems_and_valuation_conditions

def valuation_sum_pow_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (w : Valuation F Γ) (δ : F → F) (n : ℕ) (a : Fin n → F), Odd p → w p < 1 → approximation_sequence p w δ →
  ∑ i, a i ^ p = 0 →
  w (∑ i, a i ^ (p - 1) * δ (a i) - (∑ i, a i) ^ p / p) ≤ w p * (Finset.univ.sup fun i => w (a i)) ^ p

def valuation_single_element_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] (w : Valuation F Γ)
  (δ : F → F) (s : F), Odd p → w p < 1 → approximation_sequence p w δ → w s < 1 →
  w (δ (1 + (s - 1) ^ p) / p - (s - 1) ^ (p - 1) * δ s - (1 + (s - 1) ^ p - s ^ p) / p) ≤
    max (w (1 + (s - 1) ^ p)) (w p * w s)

def combined_valuation_bounds_derivation_valuation_complex : Prop := valuation_sum_pow_bound ∧ valuation_single_element_bound

end bounded_height_framework.derivation_valuation_complex
