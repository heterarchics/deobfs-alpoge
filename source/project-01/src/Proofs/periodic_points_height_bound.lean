module
public import Proofs.periodic_points_height_2
public import Proofs.adelic_transcendence_setup
public import Proofs.diophantine_approximation_witt

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.periodic_points_height_bound
open Module MvPolynomial Filter Height Real
open bounded_height_framework_2.V (pointed_stalk_hom)
open bounded_height_framework_2.V.adelic_transcendence_setup (ultrafilter_limit_field_structure weighted_norm_adelic_transcendence_setup adelic_ring_exists)

abbrev surjective_valuation_structure : Type := Option Nat.Primes

def chain_and_tails_property (y : surjective_valuation_structure → ℝ) (C : ℝ) : Prop := (Function.support y).Finite ∧ ∑ᶠ w, |y w| ≤ C ∧
  ∑ᶠ (q : Nat.Primes) (_ : y (some q) ≠ 0), log (q : ℕ) ≤ C
def determinant_exp_sum {r t : ℕ} (y : Fin t → surjective_valuation_structure → ℝ) (B : Fin r → Fin t → ℚ) : ℝ := ∑ᶠ w, log (⨆ s : Fin r ↪ Fin t,
  weighted_norm_adelic_transcendence_setup w (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y (s e) w))
def mv_poly_eval_sup {t : ℕ} (y : Fin t → surjective_valuation_structure → ℝ) (w : surjective_valuation_structure) (Λ : MvPolynomial (Fin t) ℚ) : ℝ :=
  ⨆ m : Λ.support, weighted_norm_adelic_transcendence_setup w (Λ.coeff m) * exp (∑ b, m.1 b * y b w)
def derivation_independence_property {t : ℕ} (y : Fin t → surjective_valuation_structure → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (T : ℕ) (H e : ℝ) : Prop :=
  ∀ T' ≤ T, ∀ Λ : Finset (Fin t) → MvPolynomial (Fin t) ℚ,
    (∀ s, (Λ s).IsHomogeneous T' ∧ (∀ m, logHeight₁ ((Λ s).coeff m) ≤ H) ∧ ∀ u ∈ Ω, eval u (Λ s) = eval u (Λ ∅)) →
    (∃ u ∈ E, eval u (Λ ∅) ≠ 0) → ∀ σ : surjective_valuation_structure → Finset (Fin t), -(T' * e) ≤ ∑ᶠ w, log (mv_poly_eval_sup y w (Λ (σ w)))
def linear_independence_bound_periodic_points_height_bound {t : ℕ} (y : Fin t → surjective_valuation_structure → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (e : ℝ) : Prop :=
  ∃ (r : ℕ) (B : Fin r → Fin t → ℚ), LinearIndependent ℚ B ∧ E ≤ Submodule.span ℚ (Set.range B) ∧
    (∀ a, B a ∈ Ω) ∧ determinant_exp_sum y B ≤ e
def minkowski_lattice_approximation : Prop := ∀ (t : ℕ) (C : ℝ), ∀ δ > (0 : ℝ), ∃ (T : ℕ) (H J₀ : ℝ), ∀ J ≥ J₀, ∀ ε ≥ (0 : ℝ),
  ∀ (y : Fin t → surjective_valuation_structure → ℝ) (E : Submodule ℚ (Fin t → ℚ)) (G : Set (Fin t → ℚ)),
    (∀ b, chain_and_tails_property (y b) (C * J) ∧ ∑ᶠ w, y b w ≤ ε * J) → (∀ u ∈ G, ∀ b, logHeight₁ (u b) ≤ C * J) →
    E ≤ Submodule.span ℚ G → derivation_independence_property y E (Submodule.span ℚ G) T (H * J) (ε * J) →
      linear_independence_bound_periodic_points_height_bound y E (Submodule.span ℚ G) ((δ + 3 * t ^ 2 * ε) * J)

structure ultrafilter_limit_structure_reduction_valuation_roth : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : ultrafilter_limit_field_structure U J fun _ => ℚ

def ultrafilter_limit_structure_reduction_valuation_roth.divisibility_condition_construction_data (𝒮 : ultrafilter_limit_structure_reduction_valuation_roth) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ)) (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def ultrafilter_limit_structure_reduction_valuation_roth.singular_locus (𝒮 : ultrafilter_limit_structure_reduction_valuation_roth) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ) (w : surjective_valuation_structure) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (g a)))

def polynomial_approximation_property_periodic_points_height_bound : Prop := ∀ (𝒮 : ultrafilter_limit_structure_reduction_valuation_roth) (γ φ : Type) [Fintype γ] [Fintype φ] (g : γ → 𝒮.𝔸.L)
  (V : φ → Finset (γ → ℚ)) (C : ℕ), (∀ a, g a ≠ 0) →
  (∀ p : ℕ, p.Prime → C < p → ∃ (m : ℕ) (A : Fin m → MvPolynomial γ ℤ) (R : Fin m → φ → MvPolynomial γ ℤ),
    (∀ j, (A j).totalDegree ≤ C * p) ∧
    (∀ j c, ∀ ν ∈ (R j c).support, ∃ η ∈ convexHull ℚ (V c : Set (γ → ℚ)), ∀ a, |(ν a : ℚ) - p * η a| ≤ C) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [CharP S p] (z : pointed_stalk_hom 𝒮.𝔸.L S), (∀ a, g a ∈ z.A ∧ (g a)⁻¹ ∈ z.A) →
      ∀ c, (∀ j c', aeval (fun a => z.val (g a)) (R j c - R j c') = 0) ∧
        aeval (fun a => z.val (g a)) (∑ j, A j * R j c) = 1) →
  ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ σ : surjective_valuation_structure → φ,
    -(ε * 𝒮.J i) ≤ ∑ᶠ w, 𝒮.singular_locus g (V (σ w)) i w

structure System extends ultrafilter_limit_structure_reduction_valuation_roth where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  E_element_sum_zero : ∀ j x, toultrafilter_limit_structure_reduction_valuation_roth.divisibility_condition_construction_data (P (j + 1)) x → toultrafilter_limit_structure_reduction_valuation_roth.divisibility_condition_construction_data (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toultrafilter_limit_structure_reduction_valuation_roth.divisibility_condition_construction_data (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  finite_rank_spanning_set : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  unit_ratio_nonvanishing : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
abbrev finsupp_zmod_p : Type := Fin (𝒯.M + 1) → 𝒯.𝔸.L
abbrev Poly : Type := MvPolynomial (Fin (𝒯.M + 1)) 𝒯.𝔸.L
def good_hypothesis (S : Set 𝒯.𝔸.L) (x : 𝒯.finsupp_zmod_p) : Prop := (∀ j, 𝒯.toultrafilter_limit_structure_reduction_valuation_roth.divisibility_condition_construction_data (𝒯.P j) x) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in 𝒯.U, ∑ᶠ q : Nat.Primes, |log (⨆ a, weighted_norm_adelic_transcendence_setup (some q) (𝒯.𝔸.val i (x a)))| ≤ ε * 𝒯.J i) ∧
  ∀ g : 𝒯.Poly, (∀ m, g.coeff m ∈ Subfield.closure S) → eval x g = 0 → g ∈ 𝒯.I
def sequential_good_point (S : Set 𝒯.𝔸.L) (x : ℕ → 𝒯.finsupp_zmod_p) : Prop := ∀ b, 𝒯.good_hypothesis (S ∪ {y | ∃ b' < b, ∃ a, y = x b' a}) (x b)
def derivation_commutator_formula (x : ℕ → 𝒯.finsupp_zmod_p) (s : Fin (𝒯.M + 1) → ℕ) : 𝒯.𝔸.L := (Matrix.of fun a e => x (s a) e).det
def eval_variable_type (i : ℕ) (Δ : 𝒯.Poly) (k : ℕ) (x : ℕ → 𝒯.finsupp_zmod_p) (t : ℕ) : Submodule ℚ (Fin t → ℚ) := Submodule.span ℚ
  {u | ∃ m : Fin (𝒯.M + 1) →₀ ℕ, m.degree = k ∧ u = fun b : Fin t => 𝒯.𝔸.val i (eval (x b) (Δ * monomial m 1))}
def galois_prime_series_summability (Q : ∀ t : ℕ, (ℕ → Fin t → surjective_valuation_structure → ℝ) → (ℕ → Submodule ℚ (Fin t → ℚ)) →
    (ℕ → Submodule ℚ (Fin t → ℚ)) → ℝ → Prop) : Prop :=
  ∃ (Δ : 𝒯.Poly) (c : ℕ) (S : Set 𝒯.𝔸.L), Δ.IsHomogeneous c ∧ Δ ∉ 𝒯.I ∧ S.Countable ∧ ∀ x, 𝒯.sequential_good_point S x →
    ∃ C : ℕ → ℝ, ∀ ε > (0 : ℝ), ∃ v g : ℕ → ℕ → surjective_valuation_structure → ℝ,
      (∀ b, ∀ᶠ i in 𝒯.U, chain_and_tails_property (v i b) (C b * 𝒯.J i) ∧ chain_and_tails_property (g i b) (C b * 𝒯.J i) ∧
        ∑ᶠ w, v i b w ≤ ε * 𝒯.J i ∧ ∑ᶠ w, g i b w ≤ ε * 𝒯.J i) ∧
      ∀ t k : ℕ, Q t (fun i b w => v i b w + k * g i b w) (fun i => 𝒯.eval_variable_type i Δ k x t)
        (fun i => 𝒯.eval_variable_type i 1 (k + c) x t) ((k + 1) * ε)
end System

def bounded_ideal_membership_degree : Prop := ∀ (𝒯 : System) (S : Set 𝒯.𝔸.L), S.Countable →
  (∀ P' : ℕ → Set (Fin (𝒯.M + 1) → ℚ), (∀ i, ∀ y ∈ P' i, ∀ c : ℚ, c ≠ 0 → c • y ∈ P' i) →
    (∀ j g, (∀ x, 𝒯.toultrafilter_limit_structure_reduction_valuation_roth.divisibility_condition_construction_data (fun i => 𝒯.P j i ∩ P' i) x → eval x g = 0) → g ∈ 𝒯.I) →
      ∃ x, 𝒯.good_hypothesis S x ∧ 𝒯.toultrafilter_limit_structure_reduction_valuation_roth.divisibility_condition_construction_data P' x) ∧
  ∀ x, 𝒯.good_hypothesis (S ∪ {y | ∃ l m, y = (𝒯.f l).coeff m}) x → ∃ c : 𝒯.𝔸.L, 𝒯.good_hypothesis S (c • lift 𝒯.f x)
def greedy_marginal_property : Prop := ∀ 𝒯 : System, 𝒯.galois_prime_series_summability fun _ y E Ω e => ∀ (T : ℕ) (H : ℝ), ∀ᶠ i in 𝒯.U,
  derivation_independence_property (y i) (E i) (Ω i) T (H * 𝒯.J i) (e * 𝒯.J i)
def stewart_theorem_identity : Prop := ∀ 𝒯 : System, 𝒯.galois_prime_series_summability fun t y E Ω e => ∀ᶠ i in 𝒯.U,
  linear_independence_bound_periodic_points_height_bound (y i) (E i) (Ω i) ((1 + 3 * t ^ 2) * e * 𝒯.J i)
def is_universal_admissible : Prop := ∀ 𝒯 : System, ∃ S : Set 𝒯.𝔸.L, S.Countable ∧ ∀ x, 𝒯.sequential_good_point S x →
  ∀ s₁ s₂ s₃ s₄ : Fin (𝒯.M + 1) → ℕ,
    Finset.univ.val.map s₁ + Finset.univ.val.map s₂ = Finset.univ.val.map s₃ + Finset.univ.val.map s₄ →
      𝒯.𝔸.height_bound_algebraic_independence (𝒯.derivation_commutator_formula x s₁ * 𝒯.derivation_commutator_formula x s₂ / (𝒯.derivation_commutator_formula x s₃ * 𝒯.derivation_commutator_formula x s₄))

def trivial_system_implies_polynomial_approximation : Prop := (bounded_height_framework_2.V.implies_approximation_for_degree fun _ => True) → polynomial_approximation_property_periodic_points_height_bound
def escape_chain : Prop := minkowski_lattice_approximation → greedy_marginal_property → stewart_theorem_identity
def implication_chain_with_contraction : Prop := stewart_theorem_identity → is_universal_admissible
def main_implication_chain_three_sieve_bilinear_intersection_axioms : Prop := adelic_ring_exists → bounded_ideal_membership_degree → is_universal_admissible → bounded_periodic_points_finite_set 1

end bounded_height_framework_2.periodic_points_height_bound
