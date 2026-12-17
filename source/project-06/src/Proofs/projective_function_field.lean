module
public import Proofs.diophantine_approx_bound_4

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial

structure projective_scheme_data (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] projective_scheme_data.isPrime

namespace projective_scheme_data

variable {k : Type} [Field k] (V : projective_scheme_data k)

abbrev homogeneous_fraction_ring : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def single_entry_row (i : Fin (V.M + 1)) : V.homogeneous_fraction_ring :=
  algebraMap _ V.homogeneous_fraction_ring (Ideal.Quotient.mk V.ideal (X i))

noncomputable def function_field_adjoin : IntermediateField k V.homogeneous_fraction_ring :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.single_entry_row i / V.single_entry_row j}

def is_common_zero_point {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def has_nullstellary_property (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.is_common_zero_point x → aeval x G = 0

instance [CharZero k] : CharZero V.function_field_adjoin :=
  charZero_of_injective_algebraMap (algebraMap k V.function_field_adjoin).injective

end projective_scheme_data

structure auxiliary_polynomial_system_height_bound_transcendence (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_eq_top : IntermediateField.adjoin k (Set.range x) = ⊤

namespace auxiliary_polynomial_system_height_bound_transcendence

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : auxiliary_polynomial_system_height_bound_transcendence k K)

def adjoin_subalgebra (b : Fin (Y.M + 1)) : Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b)

def stalk_image_subring (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.adjoin_subalgebra b)) : Set K :=
  {y | ∃ s : Y.adjoin_subalgebra b, s ∉ q.asIdeal ∧ (s : K) * y ∈ Y.adjoin_subalgebra b}

def all_localizations_regular : Prop :=
  ∀ b (q : PrimeSpectrum (Y.adjoin_subalgebra b)), IsRegularLocalRing (Localization.AtPrime q.asIdeal)

def kaehler_differential_finitely_generated_n (n : ℕ) : Prop :=
  Y.all_localizations_regular ∧ ∀ b (q : PrimeSpectrum (Y.adjoin_subalgebra b)), ∃ y : Fin n → K,
    (∀ i, y i ∈ Y.stalk_image_subring b q) ∧ ∀ z ∈ Y.stalk_image_subring b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ Y.stalk_image_subring b q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end auxiliary_polynomial_system_height_bound_transcendence

section height_bound_specialization

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def subalgebra_localization_denominators (A : Subalgebra k K) (q : PrimeSpectrum A) : Set K :=
  {y | ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A}

def smooth_affine_conditions_n (n : ℕ) (A : Subalgebra k K) : Prop :=
  A.FG ∧ (∀ y : K, ∃ a s : K, a ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = a / s) ∧
    (∀ q : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime q.asIdeal)) ∧
      ∀ q : PrimeSpectrum A, ∃ y : Fin n → K, (∀ i, y i ∈ subalgebra_localization_denominators A q) ∧
        ∀ z ∈ subalgebra_localization_denominators A q, ∃ c : Fin n → K, (∀ i, c i ∈ subalgebra_localization_denominators A q) ∧
          KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)

end height_bound_specialization

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def kaehler_differential_wedge (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev tensor_exterior_power (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def is_expressible_over_set (n m : ℕ) (S : Set K) (ω : tensor_exterior_power k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k n (z a e) : tensor_exterior_power k K n m)

variable (K) in
def has_transcendence_basis (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def is_special_valuation_subring (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def is_proportional_family (n m : ℕ) (ω : Fin (n + 1) → tensor_exterior_power k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def satisfies_global_condition (n : ℕ) : Prop :=
  has_transcendence_basis k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → tensor_exterior_power k K n m), is_proportional_family k n m ω ∧
    ∀ i (O : ValuationSubring K), is_special_valuation_subring k n O → is_expressible_over_set k n m (O : Set K) (ω i)

variable {k} in
def auxiliary_polynomial_system_height_bound_transcendence.satisfies_local_condition (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (n : ℕ) : Prop :=
  has_transcendence_basis k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → tensor_exterior_power k K n m), is_proportional_family k n m ω ∧
    ∀ i b (q : PrimeSpectrum (Y.adjoin_subalgebra b)), is_expressible_over_set k n m (Y.stalk_image_subring b q) (ω i)

end bounded_height_framework.V.extended_scheme_height_properties
