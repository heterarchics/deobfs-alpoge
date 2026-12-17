module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

def valuation_bound_property_valuation_wronskian_derivation_main (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] (b : ι → K) (e : ℕ) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∀ B, 1 ≤ B → (∀ i, O.valuation (b i) ≤ B) →
    O.valuation f ≤ B ^ e

def adic_valuation_degree_bound : Prop := ∀ (k K ι : Type) [Field k] [Field K] [Algebra k K] [Finite ι] (n : ℕ) (τ : Fin n → K)
  (b : ι → K), IsTranscendenceBasis k τ → ∃ (q : MvPolynomial (Fin n) k) (c : ℕ), q ≠ 0 ∧
    ∀ i, valuation_bound_property_valuation_wronskian_derivation_main k τ c (MvPolynomial.aeval τ q * b i)

def alg_indep_inversion_adjoin : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n e : ℕ) (τ : Fin n → K) (f : K),
  AlgebraicIndependent k τ → valuation_bound_property_valuation_wronskian_derivation_main k τ e f → ∃ Q : MvPolynomial (Fin n) k, (∀ i, Q.degreeOf i ≤ e) ∧
    (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) = MvPolynomial.aeval τ Q

def linear_independence_bound_valuation_wronskian_derivation_main : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (b : ι → K), IsTranscendenceBasis k τ → (⊤ : IntermediateField k K).FG → ∃ C : ℕ,
    ∀ (e N : ℕ) (f : Fin N → K), LinearIndependent k f → (∀ j, valuation_bound_property_valuation_wronskian_derivation_main k b e (f j)) → N ≤ C * (e + 1) ^ n

def property_existence : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (ι : Type) [Finite ι]
  (D : ι → V.divisor_data), ∃ (q s : ℕ) (𝒜 : V.extended_polynomial_valuation_conditions q s), (∀ i, ∃ x, x ∈ (𝒜.U i).1) ∧
    ∀ a i, ∃ f, (D a).ratio_regular_on_affine (𝒜.U i) f

def ampleness_implies_effective_property : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (A : V.divisor_data), A.adjoin_is_algebraic_valuation_implication_chain_2 →
  ∃ m σ, A.auxiliary_sequence_condition m σ

def adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (ι : Type) (t : ι → V.K) (f : V.K),
  f ∈ Algebra.adjoin k (Set.range t) → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F)
    (w : valuation_subring_data_reduced_basis_valuation F), (∀ j, formally_rational_at_point P.pt (t j)) → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) →
      formally_rational_at_point P.pt f ∧ w.norm (P.gen_element_of_index_schanuel_main_existence f) ≤ w.bound N'

def affine_open_covering_property : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens) (W : V.X → V.X.Opens),
  (∃ x, x ∈ U.1) → (∀ x, x ∈ W x) → ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K),
    (∀ a, ∀ y ∈ U.1, formally_rational_at_point y (g a) ∧ formally_rational_at_point y (c a) ∧ (regular_and_invertible y (g a) → y ∈ W (x a))) ∧
    ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → formally_rational_at_point y f) →
      ∃ e : ℕ, ∀ y ∈ U.1, formally_rational_at_point y (g a ^ e * f)

def log_bounded_on_divisor_complement : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (D : V.divisor_data) (l : V.real_valued_invariant)
  (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), D.bounded_height_function l → D.ratio_regular_on_affine U f →
  affine_open_spanning U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F),
    P.pt ∈ U.1 → P.pt ∉ D.singular_locus → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) →
      |l F P w + Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence f))| ≤ Real.log (w.bound N')

def support_finiteness_on_divisor_complement : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (D : V.divisor_data) (l : V.real_valued_invariant),
  D.bounded_height_function l → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ D.singular_locus →
    (l F P).support.Finite

def proper_closed_generic_point_regularity : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k),
  (∀ Φ : Set V.K, Φ.Finite → 0 ∉ Φ → ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, regular_and_invertible x f) ∧
  (∀ D : V.divisor_data, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.singular_locus ⊆ Z) ∧
  ∀ (ι : Type) [Finite ι] (Z : ι → Closeds V.X), (∀ i, Z i ≠ ⊤) → ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z'

def place_restriction_ramification : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (valuation_subring_data_reduced_basis_valuation k)), ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (T : Finset (valuation_subring_data_reduced_basis_valuation F)), (∀ w ∈ T, ∃ v ∈ S, w.place_compatible v) →
    ∑ w ∈ T, w.cone_height ≤ C * finrank k F

def implication_a_to_c : Prop := adic_valuation_degree_bound → alg_indep_inversion_adjoin → linear_independence_bound_valuation_wronskian_derivation_main
def implication_to_covering : Prop := primitive_element_exists_kahler_differential_scheme_theory_2 → affine_open_ring_hom → germ_units → kaehler_differential_span_on_affine_open → property_existence
def transcendence_basis_filtration_degree : Prop := linear_independence_bound_valuation_wronskian_derivation_main → property_existence → dual_basis_prop → valuation_subring_point_existence → ampleness_implies_effective_property
def finite_place_norm_bound : Prop := main_hypotheses_bundle_main_approximation_theorem → adjoin_element_norm_bound_valuation_wronskian_derivation_main_2
def implication_single_b : Prop := main_hypotheses_bundle_main_approximation_theorem → adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 → affine_open_covering_property → log_bounded_on_divisor_complement
def implication_single_c : Prop := main_hypotheses_bundle_main_approximation_theorem → support_finiteness_on_divisor_complement
def place_conductor_norm_2 : Prop := main_hypotheses_bundle_main_approximation_theorem → place_restriction_ramification
def height_norm_convergence_estimate : Prop := main_hypotheses_bundle_main_approximation_theorem → property_existence → ampleness_implies_effective_property → dual_basis_prop → module_rank_equals_dimension → derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 →
  adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 → log_bounded_on_divisor_complement → proper_closed_generic_point_regularity → ∀ G₀, simplified_dichotomy G₀ → ∀ G,
    (estimate_with_error_G G → height_bound_with_degree_valuation_wronskian_derivation_main_2) ∧ (estimate_multiplicative_error G → height_bound_with_log_discriminant_valuation_wronskian_derivation_main_2)
def height_bound_norm_decomposition : Prop := main_hypotheses_bundle_main_approximation_theorem → support_finiteness_on_divisor_complement → proper_closed_generic_point_regularity → place_restriction_ramification →
  (height_bound_with_degree_valuation_wronskian_derivation_main_2 → height_bound_with_sum_divisor_valuation_wronskian_derivation_main_2 ∧ height_bound_pair_of_divisors_valuation_wronskian_derivation_main_2) ∧ (height_bound_with_log_discriminant_valuation_wronskian_derivation_main_2 → height_bound_universal)

end bounded_height_framework.distance_completeness
