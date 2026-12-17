module
public import Proofs.projective_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial Module diophantine_approximation_height_bounds

def property_v_valuation_ring_extension : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : projective_scheme_data k) (n : ℕ), 0 < n →
    satisfies_global_condition k V.function_field_adjoin n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.has_nullstellary_property F

def property_v_subring_extension : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : projective_scheme_data k) (n : ℕ), 0 < n →
    ∀ Y : auxiliary_polynomial_system_height_bound_transcendence k V.function_field_adjoin, Y.satisfies_local_condition n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.has_nullstellary_property F

def property_v_valuation_subring_cover (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  has_transcendence_basis k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → tensor_exterior_power k K n m), is_proportional_family k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      is_expressible_over_set k n m (O : Set K) (ω i)

def property_v_valuation_subring_cover_extension : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : projective_scheme_data k) (n : ℕ), 0 < n →
    property_v_valuation_subring_cover k V.function_field_adjoin n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.has_nullstellary_property F

def property_v_finite_subalgebra_cover : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ), has_transcendence_basis k K n →
    Nonempty (auxiliary_polynomial_system_height_bound_transcendence k K) → ∃ (J : ℕ) (A : Fin J → Subalgebra k K), (∀ j, smooth_affine_conditions_n n (A j)) ∧
      ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, ∀ a ∈ A j, (a : K) ∈ O

def property_v_rational_descent : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    has_transcendence_basis k K n → has_transcendence_basis ℚ K n

def property_v_derivations_basis_kahler_differential_scheme_theory_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), has_transcendence_basis ℚ K n →
    Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def property_v_evaluation_determinant : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n m : ℕ)
    (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)), ∃ ev : tensor_exterior_power k K n m →ₗ[K] K,
      Function.Injective ev ∧ ∀ z : Fin m → Fin n → K,
        ev (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k n (z e)) =
          ∏ e, (Matrix.of fun i j => shift_deriv j (z e i)).det

def property_v_pair_membership : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : P.K), (∀ b q, ∃ (t : ℕ) (c : Fin t → P.K)
    (z : Fin t → Fin m → Fin P.n → P.K), (∀ a, P.not_in_prime_condition b q (c a)) ∧
      (∀ a e i, P.not_in_prime_condition b q (z a e i)) ∧
        f = ∑ a, c a * ∏ e, (Matrix.of fun i j => P.shift_deriv j (z a e i)).det) →
    P.decomposition_property m 0 f

def property_v_empty_hom_set : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
    (Y : auxiliary_polynomial_system_height_bound_transcendence k K), 0 < n → Y.satisfies_local_condition n → ∀ (F : Type) [Field F] [NumberField F],
      ∃ A : Subalgebra ℚ K, A.FG ∧ IsEmpty (A →ₐ[ℚ] F)

def property_v_main_implication : Prop :=
  algebraic_independent_lower_bound → property_v_rational_descent → property_v_derivations_basis_kahler_differential_scheme_theory_2 → property_v_evaluation_determinant → property_v_pair_membership →
    property_v_empty_hom_set

def fg_subalgebra_empty_hom_implies_property : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : projective_scheme_data k) (F : Type) [Field F]
    [NumberField F] [Algebra k F] (A : Subalgebra ℚ V.function_field_adjoin), A.FG →
      IsEmpty (A →ₐ[ℚ] F) → V.has_nullstellary_property F

def nonempty_kahler_differential_scheme_theory_2 : Prop :=
  ∀ (k : Type) [Field k] (V : projective_scheme_data k), Nonempty (auxiliary_polynomial_system_height_bound_transcendence k V.function_field_adjoin)

def valuation_subring_covering_finitely_generated : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Nonempty (auxiliary_polynomial_system_height_bound_transcendence k K) → ∀ (J : ℕ)
    (A : Fin J → Subalgebra k K), (∀ j, (A j).FG) →
      (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
        ∃ j, ∀ a ∈ A j, (a : K) ∈ O) →
      ∃ Y : auxiliary_polynomial_system_height_bound_transcendence k K, ∀ b (q : PrimeSpectrum (Y.adjoin_subalgebra b)),
        ∃ j, ∃ p : PrimeSpectrum (A j), subalgebra_localization_denominators (A j) p ⊆ Y.stalk_image_subring b q

def differential_form_localization_property : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m r : ℕ) (ω : Fin r → tensor_exterior_power k K n m),
    Nonempty (auxiliary_polynomial_system_height_bound_transcendence k K) →
      (∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
        is_expressible_over_set k n m (O : Set K) (ω i)) →
      ∃ Y : auxiliary_polynomial_system_height_bound_transcendence k K, ∀ i b (q : PrimeSpectrum (Y.adjoin_subalgebra b)),
        is_expressible_over_set k n m (Y.stalk_image_subring b q) (ω i)

def regular_local_rings_implies_integrally_closed : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A],
    (∀ P : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime P.asIdeal)) →
      IsIntegrallyClosed A

def height_one_valuation_membership : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    smooth_affine_conditions_n n A → ∀ (q : PrimeSpectrum A) (y : K),
      (∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 → y ∈ subalgebra_localization_denominators A p) → y ∈ subalgebra_localization_denominators A q

def integrally_closed_implies_height_one_valuation_kahler_differential_scheme_theory_2 : Prop := regular_local_rings_implies_integrally_closed → height_one_valuation_membership

def height_one_prime_is_valuation_subring : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    smooth_affine_conditions_n n A → has_transcendence_basis k K n → ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      ∃ O : ValuationSubring K, is_special_valuation_subring k n O ∧ (O : Set K) = subalgebra_localization_denominators A p

def differential_form_spanning_localization_kahler_differential_scheme_theory_2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K)
    (q : PrimeSpectrum A) (y : Fin n → K), (∀ i, y i ∈ subalgebra_localization_denominators A q) →
      (∀ z ∈ subalgebra_localization_denominators A q, ∃ c : Fin n → K, (∀ i, c i ∈ subalgebra_localization_denominators A q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)) →
      ∀ p : PrimeSpectrum A, p ≤ q → ∀ ω : tensor_exterior_power k K n m,
        is_expressible_over_set k n m (subalgebra_localization_denominators A p) ω → ∃ h ∈ subalgebra_localization_denominators A p,
          ω = h • (PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k n y : tensor_exterior_power k K n m)

def differential_form_universal_condition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (ω : tensor_exterior_power k K n m),
    is_expressible_over_set k n m Set.univ ω

def differential_form_valuation_to_prime_transfer : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K),
    smooth_affine_conditions_n n A → has_transcendence_basis k K n → ∀ ω : tensor_exterior_power k K n m,
      (∀ O : ValuationSubring K, is_special_valuation_subring k n O → is_expressible_over_set k n m (O : Set K) ω) →
        ∀ q : PrimeSpectrum A, is_expressible_over_set k n m (subalgebra_localization_denominators A q) ω

def combined_implication_differential_forms : Prop :=
  height_one_valuation_membership → height_one_prime_is_valuation_subring → differential_form_spanning_localization_kahler_differential_scheme_theory_2 → differential_form_universal_condition →
    differential_form_valuation_to_prime_transfer

def property_implies_kahler_differential_scheme_theory : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (Y : auxiliary_polynomial_system_height_bound_transcendence k K),
    Y.satisfies_local_condition n → satisfies_global_condition k K n

def exists_with_property_one : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (Y : auxiliary_polynomial_system_height_bound_transcendence ℚ K), Y.satisfies_local_condition 1

def trivial_valuation_no_property : Prop :=
  ∀ V : projective_scheme_data ℚ, V.M = 1 → V.ideal = ⊥ → ¬ V.has_nullstellary_property ℚ

end bounded_height_framework.V.extended_scheme_height_properties
