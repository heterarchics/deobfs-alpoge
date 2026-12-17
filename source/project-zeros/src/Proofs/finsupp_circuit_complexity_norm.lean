module
public import Proofs.dyadic_decomposition_conjecture

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.circuit_complexity_encoding
noncomputable section

abbrev search_witness := ℕ →₀ ℤ
abbrev valuation_and_derivative_properties := AddMonoidAlgebra ℤ search_witness

def mono (i : ℕ) (p : SignType × ℤ) : valuation_and_derivative_properties := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def single_element_monomial (e : search_witness) : valuation_and_derivative_properties := AddMonoidAlgebra.single e 1

def step_integral (e : search_witness) : ℤ := e.sum fun _ a => a
def edge_length (e : search_witness) : ℕ := e.sum fun _ a => a.natAbs

def norm_from_origin (D : ℕ) (w : valuation_and_derivative_properties) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((edge_length e : ℝ) / D)

def support_in_range (lo hi : ℕ) (w : valuation_and_derivative_properties) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def eval_predicate (P : search_witness → Prop) (w : valuation_and_derivative_properties) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-step_integral e) else 0
def ev (w : valuation_and_derivative_properties) : ℚ := eval_predicate (fun _ => True) w

def index_in_range (H : ℕ → ℕ) (i : ℕ) (e : search_witness) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def phi_from_scaled (H : ℕ → ℕ) (i : ℕ) (w : valuation_and_derivative_properties) : ℚ := eval_predicate (index_in_range H i) w

def approx_mod_integer (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def equiv_modulo_i (i : ℕ) (g' g : valuation_and_derivative_properties) : Prop :=
  ∀ P : search_witness → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, eval_predicate P (L * g') = eval_predicate P (L * g)

def dyadic_rational (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure parameter_tuple_circuit_complexity_encoding where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev optional_bool := Option Bool

open Classical in
structure smoothness_data_structure (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (I : Prop) (g : optional_bool → valuation_and_derivative_properties) : Prop where
  bounded_complexity_in_range : ∀ s, support_in_range i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : dyadic_rational (-p.b) (ev (g (some false)))
  div : dyadic_rational p.ζ (ev (g (some true)))
  norm : ∀ s, norm_from_origin D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  D_positive : 0 < D

def Frame.Flat (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → dual_pair_condition_orthogonal_partial_sums_bilinear_forms.H j = h
lemma Frame.Flat.comp_2 {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {i i' h j j' : ℕ} (H : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat j j' h := by
  obtain ⟨hi, hH, hw⟩ := H
  refine ⟨by omega, ?_, fun k hk hk' => hw k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | hlt
  · exact hH
  · exact (hw (j - 1) (by omega) (by omega)).le

def parameter_tuple_circuit_complexity_encoding.parameter_constraints_modular_lift_approximations (p : parameter_tuple_circuit_complexity_encoding) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def tensor_rank {X Y : Type} (n : ℝ) (T : X → Y → valuation_and_derivative_properties) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → valuation_and_derivative_properties) (B : M → Y → valuation_and_derivative_properties), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end entropy_decomposition_determinant.circuit_complexity_encoding
