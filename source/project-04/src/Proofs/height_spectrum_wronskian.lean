module
public import Proofs.power_sum_injectivity

@[expose] public section

namespace valuation_height_bounds_4.derivation_fraction_ring_extension

open diophantine_approximation_height_bounds MvPolynomial NumberField Height IsDedekindDomain Module

def positive_fraction_sum_one_no_zero_subsum {m : ℕ} (x : Fin m → ℚ) : Prop :=
  ∑ i, x i = 1 ∧ ∀ T : Finset (Fin m), T.Nonempty → ∑ i ∈ T, x i ≠ 0

noncomputable def height_one_spectrum_sum_derivation_fraction_ring_extension {m : ℕ} (y : Fin (m + 1) → ℚ) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ))
    (_ : ∃ b, v.valuation ℚ (∏ c, y c) < v.valuation ℚ (y b) ^ (m + 1)),
    Real.log (Ideal.absNorm v.asIdeal)

def height_bounded_by_spectrum {m : ℕ} (s : Set (Fin m → ℚ)) : Prop :=
  ∃ κ c : ℝ, 0 ≤ κ ∧ ∀ x ∈ s, positive_fraction_sum_one_no_zero_subsum x →
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
      κ * height_one_spectrum_sum_derivation_fraction_ring_extension (Fin.cons 1 x : Fin (m + 1) → ℚ) + c

noncomputable def wronskian_determinant_wronskian_derivations {K : Type} [Field K] [CharZero K] {r m : ℕ}
    (D : Fin r → Derivation ℚ K K) (y : Fin m → K) (I : Fin r → Fin m) : K :=
  (Matrix.of fun i k => D k (y (I i)) / y (I i)).det

noncomputable def adjoin_ratio_field {K : Type} [Field K] [CharZero K] {ι : Type} (f : ι → K) :
    IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range fun p : ι × ι => f p.1 / f p.2)

def surjective_quotient_presentation {m : ℕ} (P : Ideal (MvPolynomial (Fin m) ℚ)) {K : Type} [Field K]
    [CharZero K] (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K) : Prop :=
  RingHom.ker ψ = P ∧ ∀ z : K, ∃ a b, ψ b ≠ 0 ∧ z = ψ a / ψ b

def generic_nonvanishing_principle : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (k : Type) [Field k] (valuation_ring_structure : Type)
    (ev : valuation_ring_structure → R →+* k) (B : Set valuation_ring_structure → Prop), B ∅ → (∀ s t, s ⊆ t → B t → B s) →
    (∀ s t, B s → B t → B (s ∪ t)) →
    (∀ P : Ideal R, P.IsPrime → ∃ G ∉ P, B {x | (∀ p ∈ P, ev x p = 0) ∧ ev x G ≠ 0}) →
    B Set.univ

def height_bound_union_closed : Prop :=
  ∀ (m : ℕ) (s t : Set (Fin m → ℚ)), height_bounded_by_spectrum s → height_bounded_by_spectrum t → height_bounded_by_spectrum (s ∪ t)

def zero_sum_integer_height : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), 1 ≤ m → ∑ i, a i = 0 → no_proper_subsum_zero a →
    a 0 ≠ 0 ∧ positive_fraction_sum_one_no_zero_subsum fun j => -(a j.succ : ℚ) / a 0

def log_coefficient_height_bound : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), a 0 ≠ 0 → Finset.univ.gcd a = 1 → ∀ i,
    Real.log |(a i : ℝ)| ≤ logHeight (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ)

def spectrum_product_bound : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), (∀ i, a i ≠ 0) →
    height_one_spectrum_sum_derivation_fraction_ring_extension (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ) ≤
      Real.log (radical_diophantine_approximation_height_bounds (∏ i, a i).natAbs)

def prime_ideal_quotient_field_exists_derivation_fraction_ring_extension : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K),
      surjective_quotient_presentation P ψ

def variables_generate_field : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), surjective_quotient_presentation P ψ →
    IntermediateField.adjoin ℚ (Set.range fun j => ψ (X j)) = ⊤

def finite_subalgebra_evaluation : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), surjective_quotient_presentation P ψ →
    ∀ A : Subalgebra ℚ K, A.FG → ∃ G ∉ P, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
      eval x G ≠ 0 → ∃ φ : A →ₐ[ℚ] ℚ, ∀ p (hp : ψ p ∈ A), φ ⟨ψ p, hp⟩ = eval x p

def common_denominator_presentation : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), surjective_quotient_presentation P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K), ∃ (num : ι → MvPolynomial (Fin m) ℚ)
      (den : MvPolynomial (Fin m) ℚ), den ∉ P ∧ ∀ i, ψ (num i) = f i * ψ den

def pair_spectrum_equality : Prop :=
  ∀ (Q : Pair) (y : Fin (Q.M + 1) → ℚ), (∀ j, Q.g j = ∏ c, X c) → (∀ j, Q.deg j = Q.M + 1) →
    Nonempty (Fin Q.r) → Q.defect_sum y = height_one_spectrum_sum_derivation_fraction_ring_extension y

def pair_wronskian_nonvanishing_derivation_fraction_ring_extension : Prop :=
  ∀ (Q : Pair), (∀ j, Q.g j = ∏ c, X c) → ∀ w : Fin Q.n → Fin (Q.M + 1),
    Q.decomposition_property 1 0 (Q.determinant_ratio fun i => Q.x (w i))

def main_log_height_bound : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), surjective_quotient_presentation P ψ → (∀ j, X j ∉ P) →
    ∀ (r : ℕ) (shift_deriv : Basis (Fin r) K (Derivation ℚ K K))
      (num : (Fin r → Fin m) → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ),
      den ∉ P → (∀ I, ψ (num I) = wronskian_determinant_wronskian_derivations shift_deriv (fun j => ψ (X j)) I * ψ den) →
      ∀ ε > (0 : ℝ), ∃ G ∉ P, ∃ C : ℝ, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
        eval x G ≠ 0 → logHeight (fun I => eval x (num I)) ≤
          height_one_spectrum_sum_derivation_fraction_ring_extension (Fin.cons 1 x : Fin (m + 1) → ℚ) +
            ε * logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) + C

def main_bound_implication_derivation_fraction_ring_extension : Prop := uniform_linear_growth_bound → main_log_height_bound

def main_result_from_prerequisites : Prop :=
  variables_generate_field → finite_subalgebra_evaluation → pair_spectrum_equality → pair_wronskian_nonvanishing_derivation_fraction_ring_extension →
    main_bound_implication_derivation_fraction_ring_extension

def derivation_vanishes_on_adjoin_derivation_fraction_ring_extension_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (s : Set K), (∀ a ∈ s, D a = 0) →
    ∀ z ∈ IntermediateField.adjoin ℚ s, D z = 0

def finite_dimensional_derivations : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → FiniteDimensional K (Derivation ℚ K K)

def adjoin_implies_finite_derivations : Prop :=
  derivation_vanishes_on_adjoin_derivation_fraction_ring_extension_3 → finite_dimensional_derivations

def linear_independent_submatrix_det_derivation_fraction_ring_extension : Prop :=
  ∀ (K : Type) [Field K] (m r : ℕ) (M : Matrix (Fin m) (Fin r) K), LinearIndependent K M.transpose →
    ∃ I : Fin r → Fin m, (M.submatrix I id).det ≠ 0

def derivation_wronskian_nonzero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (shift_deriv : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → (∀ j, y j ≠ 0) →
    ∃ I : Fin r → Fin m, wronskian_determinant_wronskian_derivations shift_deriv y I ≠ 0 ∧ ∃ del : Basis (Fin r) K (Derivation ℚ K K),
      ∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0

def derivation_properties_implication : Prop :=
  derivation_vanishes_on_adjoin_derivation_fraction_ring_extension_3 → linear_independent_submatrix_det_derivation_fraction_ring_extension → derivation_wronskian_nonzero

def derivation_log_derivative_ratio_derivation_fraction_ring_extension : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (shift_deriv : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K) (I : Fin r → Fin m) (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) →
    wronskian_determinant_wronskian_derivations shift_deriv y I ≠ 0 → (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) →
    ∀ k j, del k (y j) / y j = wronskian_determinant_wronskian_derivations shift_deriv y (Function.update I k j) / wronskian_determinant_wronskian_derivations shift_deriv y I

def dual_derivations_commute : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K) (I : Fin r → Fin m)
    (del : Basis (Fin r) K (Derivation ℚ K K)), (∀ j, y j ≠ 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∀ k k', ⁅del k, del k'⁆ = 0

def derivation_extends_to_fraction_ring_derivation_fraction_ring_extension_3 : Prop :=
  ∀ (E A L : Type) [Field E] [CommRing A] [IsDomain A] [Algebra E A] [Field L] [Algebra A L]
    [Algebra E L] [IsScalarTower E A L] [IsFractionRing A L] (D : Derivation E A A),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap A L a) = algebraMap A L (D a)

def derivation_extends_finite_extension : Prop :=
  ∀ (E F L : Type) [Field E] [Field F] [Field L] [CharZero F] [Algebra E F] [Algebra F L]
    [Algebra E L] [IsScalarTower E F L] [FiniteDimensional F L] (D : Derivation E F F),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap F L a) = algebraMap F L (D a)

def nonalgebraic_subfield_has_nonvanishing_derivation : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → ∀ E : IntermediateField ℚ K,
      ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ e ∈ E, D e = 0

def extension_properties_implication : Prop :=
  derivation_extends_to_fraction_ring_derivation_fraction_ring_extension_3 → derivation_extends_finite_extension → nonalgebraic_subfield_has_nonvanishing_derivation

def commuting_derivations_log_derivative_identity : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) → (∀ k k', ⁅del k, del k'⁆ = 0) →
    ∀ c c' : Fin r → K, (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      (∀ k j, ∑ i, c' i * del i (del k (y j) / y j) = 0) →
      ∀ k j, ∑ i, (∑ i', c' i' * del i' (c i)) * del i (del k (y j) / y j) = 0

def derivation_invariant_submodule_property : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (del : Fin r → Derivation ℚ K K)
    (W : Submodule K (Fin r → K)), W ≠ ⊥ →
    (∀ c ∈ W, ∀ c' ∈ W, (fun i => ∑ i', c' i' * del i' (c i)) ∈ W) →
    ∃ c ∈ W, (∃ k, c k = 1) ∧ ∀ i, ∑ i', c i' * del i' (c i) = 0

def power_sum_vanishing_property : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (m : ℕ) (w z : Fin m → K),
    (∀ t : ℕ, 1 ≤ t → ∑ j, w j ^ t * z j = 0) →
    ∀ v : K, v ≠ 0 → ∑ j ∈ Finset.univ.filter (fun j => w j = v), z j = 0

def commuting_derivations_eigenvector_property : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K) (I : Fin r → Fin m), (∀ j, y j ≠ 0) →
    (∀ k k', ⁅del k, del k'⁆ = 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∑ j, y j = 1 →
    ∀ c : Fin r → K, c ≠ 0 → (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      ∃ T : Finset (Fin m), T.Nonempty ∧ ∑ j ∈ T, y j = 0

def main_implication_chain_1_derivation_fraction_ring_extension : Prop :=
  commuting_derivations_log_derivative_identity → derivation_invariant_submodule_property → power_sum_vanishing_property → commuting_derivations_eigenvector_property

def basis_algebraicity_property : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (shift_deriv : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → ∑ j, y j = 1 →
    (∀ T : Finset (Fin m), T.Nonempty → ∑ j ∈ T, y j ≠ 0) →
    (∃ I, wronskian_determinant_wronskian_derivations shift_deriv y I ≠ 0) ∧ Algebra.IsAlgebraic (adjoin_ratio_field (wronskian_determinant_wronskian_derivations shift_deriv y)) K

def main_implication_chain_2_derivation_fraction_ring_extension : Prop :=
  derivation_wronskian_nonzero → derivation_log_derivative_ratio_derivation_fraction_ring_extension → dual_derivations_commute → nonalgebraic_subfield_has_nonvanishing_derivation → commuting_derivations_eigenvector_property →
    basis_algebraicity_property

def homogeneous_polynomial_approximation_property : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι),
    f i₀ ≠ 0 → Algebra.IsAlgebraic (adjoin_ratio_field f) K → ∀ z : K,
      ∃ (e d : ℕ) (A : Fin (d + 1) → MvPolynomial ι ℚ), (∀ t, (A t).IsHomogeneous e) ∧
        ∑ t, aeval f (A t) * z ^ (t : ℕ) = 0 ∧ aeval f (A (Fin.last d)) ≠ 0

def log_height_polynomial_bound_derivation_fraction_ring_extension : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℚ) (z : ℚ), c (Fin.last d) ≠ 0 →
    ∑ t, c t * z ^ (t : ℕ) = 0 → logHeight₁ z ≤ logHeight c

def log_height_cons_bound_derivation_fraction_ring_extension : Prop :=
  ∀ (m : ℕ) (x : Fin m → ℚ),
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤ ∑ j, logHeight₁ (x j)

def submeanish_property : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), surjective_quotient_presentation P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι), f i₀ ≠ 0 →
      Algebra.IsAlgebraic (adjoin_ratio_field f) K →
      ∀ (num : ι → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ), den ∉ P →
        (∀ i, ψ (num i) = f i * ψ den) → ∃ (e : ℕ) (C : ℝ), ∃ G ∉ P, ∀ x : Fin m → ℚ,
          (∀ p ∈ P, eval x p = 0) → eval x G ≠ 0 →
            logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
              e * logHeight (fun i => eval x (num i)) + C

def finite_place_valuation_bounds : Prop := homogeneous_polynomial_approximation_property → log_height_polynomial_bound_derivation_fraction_ring_extension → log_height_cons_bound_derivation_fraction_ring_extension → submeanish_property

def height_lower_bound : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ G ∉ P, height_bounded_by_spectrum {x | (∀ p ∈ P, eval x p = 0) ∧ eval x G ≠ 0}

def main_implication_chain_2_height_bound_conjecture_chain_2 : Prop := uniform_linear_growth_bound → height_lower_bound

def main_implication_chain_5_derivation_fraction_ring_extension : Prop :=
  prime_ideal_quotient_field_exists_derivation_fraction_ring_extension → variables_generate_field → finite_dimensional_derivations →
    basis_algebraicity_property → common_denominator_presentation → main_bound_implication_derivation_fraction_ring_extension → submeanish_property → main_implication_chain_2_height_bound_conjecture_chain_2

def main_implication_chain_6_derivation_fraction_ring_extension : Prop :=
  generic_nonvanishing_principle → height_bound_union_closed → zero_sum_integer_height → log_coefficient_height_bound → spectrum_product_bound →
    main_implication_chain_2_height_bound_conjecture_chain_2 → implies_exists_bounded_coefficient

end valuation_height_bounds_4.derivation_fraction_ring_extension
