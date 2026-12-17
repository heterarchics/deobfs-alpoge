module
public import Proofs.symmetric_matrix_determinant_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype Matrix

def jacobian_det_condition {κ μ S : Type} [Fintype κ] [DecidableEq κ] [CommRing S] (r : ℕ) (rel : μ → MvPolynomial κ ℤ) (z : κ → S)
    (P : S → Prop) : Prop := ∃ (B : Finset κ) (e : B → μ), B.card + r = card κ ∧
  P (Matrix.of fun i j : B => aeval z (pderiv (j : κ) (rel (e i)))).det

def prime_ideal_derivations : Prop := ∀ (K κ μ σ : Type) [Field K] [CharZero K] [Fintype κ] [DecidableEq κ] [Fintype σ]
  (z : κ → K) (t : σ → κ) (rel : μ → MvPolynomial κ ℤ) (q : Ideal (MvPolynomial κ ℚ)) (f : MvPolynomial σ ℚ),
  AlgebraicIndependent ℚ (z ∘ t) → (∀ k, IsIntegral (bounded_integral_presentation.adjoin_range_bounded_integral_presentation (z ∘ t)) (z k)) →
  IsIntegrallyClosed (bounded_integral_presentation.adjoin_range_bounded_integral_presentation z) →
  RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) → q.IsPrime →
  RingHom.ker (aeval (R := ℚ) z) ≤ q → Prime f → q.comap (rename t) = Ideal.span {f} →
    jacobian_det_condition (card σ) rel (X : κ → MvPolynomial κ ℚ) (· ∉ q)

def derivation_frobenius_formula : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Fintype κ] (P : MvPolynomial κ ℤ), ∃ Q : MvPolynomial κ ℤ,
  ∀ (H S : Type) [CommRing H] [CommRing S] (x : H →+* S) (δ : H → S) (z : κ → H), (p : S) = 0 →
    descent_data_frobenius_lifting.p_derivative_structure p x 1 δ → δ (aeval z P) = aeval (x ∘ z) Q + ∑ l, aeval (x ∘ z) (pderiv l P) ^ p * δ (z l)

def valuation_ring_derivation_extension_admissible_structure_main_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (H S κ μ σ : Type) [CommRing H] [Field S] [CharP S p] [Fintype κ]
  [DecidableEq κ] [Fintype σ] (O : ValuationSubring S) (x : H →+* S) (z : κ → H) (t : σ → κ)
  (rel : μ → MvPolynomial κ ℤ), (∀ i, aeval z (rel i) = 0) → (∀ k, x (z k) ∈ O) →
  jacobian_det_condition (card σ) rel (x ∘ z) (O.valuation · = 1) →
  (∀ ξ : σ → S, ∃ δ, descent_data_frobenius_lifting.p_derivative_structure p x 1 δ ∧ ∀ j, δ (z (t j)) = ξ j) →
    ∃ δ, descent_data_frobenius_lifting.p_derivative_structure p x 1 δ ∧ ∀ k, δ (z k) ∈ O

def valuation_subring_divisibility : Prop := ∀ (A : Type) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  (F q : Polynomial A) (Δ : A) (N : ℕ), F.Monic → Δ ≠ 0 → Polynomial.C Δ ∈ Ideal.span {F, F.derivative} →
  (∀ (S : Type) [Field S] (i : A →+* S) (O : ValuationSubring S) (f : A) (y : S), Function.Injective i → Prime f →
    f ∣ Δ → (∀ a, i a ∈ O ∧ (O.valuation (i a) < 1 ↔ f ∣ a)) → F.eval₂ i y = 0 → q.eval₂ i y / i Δ ^ N ∈ O) →
  Polynomial.C (Δ ^ N) ∣ (F.derivative * q) %ₘ F

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Field K] [CharZero K]

def weighted_product_term (ρ : ℕ) (θ : α → ι) (u : β → ι) {S : Type} [CommRing S] (x : Option ι → S) (q : β × α × α) : S :=
  x none * x (u q.1) * x (θ q.2.1) ^ ρ * x (θ q.2.2)

structure hilbert_irreducibility_data (s ρ : ℕ) (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  Δ : MvPolynomial (Fin (n + 2)) ℤ
  num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  N : ℕ
  coeff_invert_map : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  base : Fin (n + 2) → Fin N
  product : β × α × α → Fin N
  rel : ℕ → MvPolynomial (Fin N) ℤ
  res : MvPolynomial (Fin (n + 1)) ℤ
  off : MvPolynomial ι ℤ
  size : n + wt + lead ≤ s ∧ bounded_univariate_poly_of_mv s F ∧ main_estimates_and_descent s Δ ∧ (∀ o, bounded_univariate_poly_of_mv s (num o)) ∧
    (∀ j q, (ℓ j q).natAbs ≤ s) ∧ main_estimates_and_descent s res ∧ main_estimates_and_descent s off
  ne_zero : 0 < wt ∧ 0 < lead ∧ Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 ∧ res ≠ 0 ∧ aeval w off ≠ 0
  monic : F.Monic ∧ ∀ k, (eqn k).Monic
  homogeneous : Δ.IsHomogeneous Δ.totalDegree ∧
    (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) ∧
    ∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * wt = Δ.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d
  separable : Polynomial.C Δ ∈ Ideal.span {F, F.derivative}
  point : ∃ i j, ∀ (S : Type) [CommRing S] (t : Fin (n + 2) → S) (y : S) (D : Sˣ), aeval t Δ = D →
    F.eval₂ (aeval t).toRingHom y = 0 → let x := fun o => D⁻¹.1 * (num o).eval₂ (aeval t).toRingHom y
    let z := fun k => D⁻¹.1 * (coeff_invert_map k).eval₂ (aeval t).toRingHom y
    val_in_adjoin w (x ∘ some) ∧ IsUnit (x none * x (u i) * x (v j)) ∧ (∀ j, t j = ∑ q, ℓ j q * weighted_product_term ρ θ u x q) ∧
      z ∘ base = t ∧ (∀ q, z (product q) = lead * weighted_product_term ρ θ u x q) ∧ (∀ i, aeval z (rel i) = 0) ∧
      ∀ k, (eqn k).eval₂ (aeval t).toRingHom (z k) = 0
  smooth : ∀ (k : Type) [Field k] (z : Fin N → k), (∀ i, aeval z (rel i) = 0) → aeval (z ∘ base) Δ = 0 →
    aeval (z ∘ base ∘ Fin.succ) res ≠ 0 → jacobian_det_condition (n + 2) rel z (· ≠ 0)
  surjective_cover : ∀ (L : Type) [Field L] (x : ι → L), val_in_adjoin w x → aeval x off ≠ 0 → ∃ (t : Fin (n + 2) → L) (y : L),
    aeval t Δ ≠ 0 ∧ F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x

def hilbert_irreducibility_data.subalgebra_extension_existence {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : hilbert_irreducibility_data s ρ w θ u v n)
    (b p₀ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (d m : ℕ) (z : Fin d → ι → entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (i : β),
  (∀ j, val_in_adjoin w (z j)) → ∃ c : MvPolynomial ι (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ j, aeval (z j) c ≠ 0) ∧ ∀ j a,
    ∃ P : MvPolynomial (Option (Fin (n + 2))) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      P.IsWeightedHomogeneous (fun o => o.elim π.wt fun _ => 1) ((p + b) * m + (π.F.natDegree - 1) * π.wt) ∧
      ∀ (S : Type) [CommRing S] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (t : Fin (n + 2) → S) (y : S) (D : Sˣ),
        aeval t π.Δ = D → π.F.eval₂ (aeval t).toRingHom y = 0 →
        let x := fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y
        aeval (fun o : Option _ => o.elim y t) P = π.F.derivative.eval₂ (aeval t).toRingHom y *
          (aeval (x ∘ some) c * (x (v j) * x (θ a)) ^ p * x (u i) ^ b * x none ^ (p + b)) ^ m

def main_irreducibility_hypothesis : Prop := ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s s' ρ b n : ℕ)
  (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (π : hilbert_irreducibility_data s' ρ w θ u v n), (∃ a, w (θ a) = 1) →
    polynomial_approximation_property_admissible_structure_main_existence s ρ b w θ u v → π.subalgebra_extension_existence b (s + 2 ^ s')

variable (G : ℕ → ℕ)

def existence_of_hilbert_data : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (s ρ : ℕ) (ι α β γ : Type) [Fintype ι] [Fintype α] [Fintype β]
  [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (v : γ → ι) (T : E.τ → α), E.good_tuple_structure_truncated_gauge_approximation s w →
  card α + card β + ρ ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
    ∃ n, Nonempty (hilbert_irreducibility_data (G s) ρ w θ u v n)

def frobenius_formula_implies_valuation_ring_extension : Prop := derivation_frobenius_formula → valuation_ring_derivation_extension_admissible_structure_main_existence
def etale_lift_valuation_closing : Prop := valuation_ring_derivation_extension_admissible_structure_main_existence → valuation_subring_divisibility → main_irreducibility_hypothesis
def transcendence_cone_existence : Prop := prime_ideal_derivations → ∀ G G', level_relation 1 G G' → combined_conclusion_height_bound_roth_theorem G → existence_of_hilbert_data G'
def fourth_implication : Prop := main_irreducibility_hypothesis → ∀ G G', Lift G G' → combined_conclusion_height_bound_roth_theorem G → growth_bound_G_of_sum G → existence_of_hilbert_data G →
  weighted_homogenization_evaluation G'

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
