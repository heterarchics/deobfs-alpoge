module
public import Proofs.dyadic_decomposition_conjecture

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.circuit_complexity_encoding
noncomputable section

abbrev root_system_parameters := ℕ →₀ ℤ
abbrev p_adic_condition := AddMonoidAlgebra ℤ root_system_parameters

def mono (i : ℕ) (p : SignType × ℤ) : p_adic_condition := AddMonoidAlgebra.single (Finsupp.single i p.2) (p.1 : ℤ)
def single_element_monomial (e : root_system_parameters) : p_adic_condition := AddMonoidAlgebra.single e 1

def step_integral (e : root_system_parameters) : ℤ := e.sum fun _ a => a
def level_bound (e : root_system_parameters) : ℕ := e.sum fun _ a => a.natAbs

def p_adic_norm_formula (D : ℕ) (w : p_adic_condition) : ℝ := w.coeff.sum fun e a => |(a : ℝ)| * 2 ^ ((level_bound e : ℝ) / D)

def central_idempotent_structure (lo hi : ℕ) (w : p_adic_condition) : Prop := ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, lo ≤ j ∧ j < hi

open Classical in
def eval_predicate (P : root_system_parameters → Prop) (w : p_adic_condition) : ℚ := w.coeff.sum fun e a => if P e then a * (2 : ℚ) ^ (-step_integral e) else 0
def ev (w : p_adic_condition) : ℚ := eval_predicate (fun _ => True) w

def partial_sum_bound_circuit_complexity_encoding (H : ℕ → ℕ) (i : ℕ) (e : root_system_parameters) : Prop :=
  ∀ j < i, 0 < ∑ k ∈ range (j + 1), e k ∧ ∑ k ∈ range (j + 1), e k ≤ H j
def phi_from_scaled (H : ℕ → ℕ) (i : ℕ) (w : p_adic_condition) : ℚ := eval_predicate (partial_sum_bound_circuit_complexity_encoding H i) w

def approx_mod_integer (ε a b : ℚ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

def equiv_modulo_i (i : ℕ) (g' g : p_adic_condition) : Prop :=
  ∀ P : root_system_parameters → Prop, (∀ e h, P (e + Finsupp.single i h) ↔ P e) → ∀ L, eval_predicate P (L * g') = eval_predicate P (L * g)

def dyadic_rational (k : ℤ) (q : ℚ) : Prop := ∃ z : ℤ, q = 2 ^ k * z

structure parameter_tuple_circuit_complexity_encoding where
  e : ℕ
  b : ℕ
  ζ : ℕ
  m : ℕ

abbrev optional_bool := Option Bool

open Classical in
structure principal_element_conditions (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (I : Prop) (g : optional_bool → p_adic_condition) : Prop where
  term_soudpy : ∀ s, central_idempotent_structure i (i + 1) (g s)
  sum : ∑ s, ev (g s) = if I then 1 else 0
  small : |ev (g (some false))| ≤ 1 / 2 ^ p.e
  pole : dyadic_rational (-p.b) (ev (g (some false)))
  div : dyadic_rational p.ζ (ev (g (some true)))
  norm : ∀ s, p_adic_norm_formula D (g s) ≤ 2 ^ p.m

structure Frame where
  H : ℕ → ℕ
  D : ℕ
  s : ℕ
  Δ : ℕ
  D_positive : 0 < D

def Frame.Flat (period_domain_seminorm_axiom_bundle : Frame) (i i' h : ℕ) : Prop :=
  1 ≤ i ∧ period_domain_seminorm_axiom_bundle.H (i - 1) ≤ h ∧ ∀ j, i ≤ j → j < i' → period_domain_seminorm_axiom_bundle.H j = h
lemma Frame.Flat.sub_2 {period_domain_seminorm_axiom_bundle : Frame} {i i' h j j' : ℕ} (H : period_domain_seminorm_axiom_bundle.Flat i i' h) (h1 : i ≤ j) (h2 : j ≤ i') (h3 : j' ≤ i') :
    period_domain_seminorm_axiom_bundle.Flat j j' h := by
  obtain ⟨hi, hH, hw⟩ := H
  refine ⟨by omega, ?_, fun k hk hk' => hw k (by omega) (by omega)⟩
  rcases h1.eq_or_lt with rfl | hlt
  · exact hH
  · exact (hw (j - 1) (by omega) (by omega)).le

def parameter_tuple_circuit_complexity_encoding.parameter_constraints_modular_lift_approximations (p : parameter_tuple_circuit_complexity_encoding) (h u σ : ℕ) : Prop := h + 2 * u ≤ p.e * σ ∧ h + p.b * u ≤ p.ζ * σ

def tensor_rank {X Y : Type} (n : ℝ) (T : X → Y → p_adic_condition) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (A : M → X → p_adic_condition) (B : M → Y → p_adic_condition), (Fintype.card M : ℝ) ≤ n ∧
    ∀ x y, T x y = ∑ m, A m x * B m y

end
end entropy_decomposition_determinant.circuit_complexity_encoding
