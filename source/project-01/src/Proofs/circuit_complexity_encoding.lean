module

public import Proofs.dyadic_decomposition_conjecture

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
noncomputable section

abbrev bounded_poly_property := ℕ →₀ ℤ
abbrev weight_data := AddMonoidAlgebra ℤ bounded_poly_property

def mono (i : ℕ) (p : SignType × ℤ) : weight_data := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def coeff_bounded_by_X_pow (e : bounded_poly_property) : weight_data := AddMonoidAlgebra.single e 1

def step_integral (e : bounded_poly_property) : ℤ := e.sum fun _ a => a
def edge_length (e : bounded_poly_property) : ℕ := e.sum fun _ a => a.natAbs

def hermitian_norm (D : ℕ) (w : weight_data) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((edge_length e : ℝ) / D)

def support_in_range (lo hi : ℕ) (w : weight_data) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def eval_predicate (P : bounded_poly_property → Prop) (w : weight_data) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-step_integral e) else 0
def ev (w : weight_data) : ℚ := eval_predicate (fun _ => True) w

def partial_sum_bound_circuit_complexity_encoding (H : ℕ → ℕ) (i : ℕ) (e : bounded_poly_property) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def eval_with_bound (H : ℕ → ℕ) (i : ℕ) (w : weight_data) : ℚ := eval_predicate (partial_sum_bound_circuit_complexity_encoding H i) w

def approx_mod_integer (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def equiv_modulo_i (i : ℕ) (g' g : weight_data) : Prop :=
  ∀ P : bounded_poly_property → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, eval_predicate P (L * g') = eval_predicate P (L * g)

def dyadic_rational (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure parameter_tuple_circuit_complexity_encoding where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev optional_bool := Option Bool

open Classical in
structure derivation_on_polynomial_ring (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (I : Prop) (g : optional_bool → weight_data) : Prop where
  poly_range_in_domain : ∀ s, support_in_range i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : dyadic_rational (-p.b) (ev (g (some false)))
  div : dyadic_rational p.ζ (ev (g (some true)))
  norm : ∀ s, hermitian_norm D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  D_positive : 0 < D

def Frame.Flat (dual_basis_structure_galois_valuation_descent : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ dual_basis_structure_galois_valuation_descent.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → dual_basis_structure_galois_valuation_descent.H j = h
lemma Frame.Flat.sub_2 {dual_basis_structure_galois_valuation_descent : Frame} {i i' h j j' : ℕ} (H : dual_basis_structure_galois_valuation_descent.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    dual_basis_structure_galois_valuation_descent.Flat j j' h := by
  obtain ⟨a, b, c⟩ := H
  refine ⟨by omega, ?_, fun k p q => c k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | l
  exacts [b, (c _ (by omega) (by omega)).le]

def parameter_tuple_circuit_complexity_encoding.tendsto_cubic_bound (p : parameter_tuple_circuit_complexity_encoding) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def tensor_rank {X Y : Type} (n : ℝ) (T : X → Y → weight_data) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → weight_data) (B : M → Y → weight_data), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
