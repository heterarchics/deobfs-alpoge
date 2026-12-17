module
public import Auxiliary.mv_polynomial_coeff_congr

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

def mv_polynomial_weight_bounded {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (N : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, Finsupp.weight w a ≤ N

def mv_polynomial_weight_lower_bound {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (s : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∀ a ∈ P.support, s ≤ Finsupp.weight w a

structure step_function_structure_entropy_decomposition_determinant (S : Type*) [CommRing S] where
  F : ℤ → AddSubgroup S
  one : (1 : S) ∈ F 0
  mul : ∀ {x y : ℤ} {a b : S}, a ∈ F x → b ∈ F y → a * b ∈ F (x + y)

abbrev V (n : ℕ) := Fin n × ℕ

def weight_value (p : ℕ) {n : ℕ} (v : V n) : ℕ := p ^ v.2
def weight_value_at (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i then p ^ v.2 else 0
def rotated_exponential (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i ∧ v.2 ≠ 0 then p ^ v.2 else 0
def w_is_grade_zero {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v = (i, 0) then 1 else 0
def weight_times_exponent (p : ℕ) {n : ℕ} (v : V n) : ℕ := (v.2 + 1) * p ^ v.2
def weight_with_prime_power (p : ℕ) {n : ℕ} (v : V n) : ℕ := if v.2 = 0 then 1 else v.2 * p ^ v.2
def pair_to_nat_index {n : ℕ} (v : V n) : ℕ := v.2 * n + v.1

section Witt
variable (p : ℕ) [Fact p.Prime] {n : ℕ}

def coeff_in_filter_scaled {p : ℕ} {S : Type*} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)

def coeff_in_filter_shifted {p : ℕ} {S : Type*} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + j) * (p : ℤ) ^ j)

def teichm_ller_lift (R : Type*) [CommRing R] (i : Fin n) : WittVector p (MvPolynomial (V n) R) :=
  WittVector.mk p fun j => X (i, j)

def ev {p : ℕ} (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (z : Fin n → WittVector p S) : MvPolynomial (V n) k →ₐ[k] S :=
  aeval fun v => (z v.1).coeff v.2

def ring_hom_agreement_on_vanishing_elements (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S] :
    WittVector p k →+* WittVector p S := WittVector.map (algebraMap k S)

def multiplicative_action_instance {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    Fin n → WittVector p S := (B.map (ring_hom_agreement_on_vanishing_elements p k S)).mulVec z

def trivial_intertwining_iff_identity {S : Type*} [CommRing S] (y : ℕ → S) : WittVector p S :=
  WittVector.mk p fun j => if j = 0 then 1 else y j

def p_adic_lift_bound {S : Type*} [CommRing S] (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector p S :=
  WittVector.teichmuller p (y (i, 0)) * trivial_intertwining_iff_identity p (fun j => y (i0, j)) ^ e i *
    (if i = i0 then 1 else trivial_intertwining_iff_identity p fun j => y (i, j))

def trans {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] (z : Fin n → WittVector p k) :
    MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k :=
  ev k fun i => ring_hom_agreement_on_vanishing_elements p k _ (z i) + teichm_ller_lift p k i

def shift (k : Type*) [CommRing k] (i : Fin n) :
    MvPolynomial (V n) k →ₐ[k] (MvPolynomial (V n) k)[X] :=
  ev k fun i' => WittVector.map Polynomial.C (teichm_ller_lift p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0

structure bounded_pole_structure {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {β : Type*}
    (B' : β → Matrix (Fin n) (Fin n) (WittVector p k)) (m μ₁ μ₂ T : ℕ)
    (P : MvPolynomial (V n) k) : Prop where
  ne : P ≠ 0
  supp : P ∈ supported k {v : V n | v.2 ≤ m}
  deg : mv_polynomial_weight_bounded (weight_value p) (n * μ₂) P
  up : ∀ b i, mv_polynomial_weight_bounded (weight_value_at p i) μ₂ (ev k (multiplicative_action_instance (B' b) (teichm_ller_lift p k)) P)
  lo : ∀ b e i0 i, mv_polynomial_weight_lower_bound (w_is_grade_zero i) μ₁
    (ev k (multiplicative_action_instance (B' b) (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k))) P)
  pole : ∀ b e i0, mv_polynomial_weight_bounded (rotated_exponential p i0) (μ₂ + 2 * T * ∑ i, e i)
    (ev k (multiplicative_action_instance (B' b) (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k))) P)
end Witt

section Abstract
variable {σ α k : Type*} [CommRing k]

def principal_element_conditions (rk : σ → ℕ) (τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  ∀ v, τ (X v) - X v ∈ supported k {u | rk u < rk v}

structure good_shift_structure (w rk : σ → ℕ) (T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) : Prop where
  weight_positive : ∀ v, 0 < w v
  enumeration_index_injective : Function.Injective rk
  zero : ∀ i P, (T i P).coeff 0 = P
  hom : ∀ i v a, ∀ c ∈ ((T i (X v)).coeff a).support, Finsupp.weight w c + a = w v
  supp : ∀ i v a, (T i (X v)).coeff a ∈ supported k {u | rk u ≤ rk v}
  ker : ∀ F, Irreducible F → ∃ i, (T i F).coeff 1 ≠ 0

def pairwise_orthogonality (T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X])
    (τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) : Prop :=
  ∀ i P a, τ ((T i P).coeff a) = (T i (τ P)).coeff a
end Abstract

section Count
abbrev spanning_communicator_condition (n m : ℕ) := Fin n × Fin (m + 1) → ℕ

def spanning_communicator_condition.wt {n m : ℕ} (w : V n → ℕ) (a : spanning_communicator_condition n m) : ℕ := ∑ v, a v * w (v.1, v.2.val)

open Classical in
def lift_sum_formula {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) (A : spanning_communicator_condition n m → Prop) : ℝ≥0∞ :=
  ∑' a : spanning_communicator_condition n m, if A a then x ^ a.wt w else 0
end Count

end valuation_weight_filtration
