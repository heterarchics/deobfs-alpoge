module
public import Proofs.place_norm_weight_bound
public import Proofs.kahler_derivations_basis

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry NumberField Module IsLocalRing bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

def iterated_derivation {S R ι : Type} [CommRing S] [CommRing R] [Algebra S R] (δ : ι → Derivation S R R) (L : List ι) (h : R) :
    R := L.foldr (fun i x => δ i x) h

def wronskian_bracket {S R : Type} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (δ : Fin n → Derivation S R R) (u : Fin n → R) :
    R := (Matrix.of fun i j => δ j (u i)).det

def compactness_condition {K : Type} [Field K] (O : ValuationSubring K) {A : Type} [CommRing A] [IsLocalRing A] (ρ : A →+* K) :
    Prop := (∀ a, ρ a ∈ O) ∧ ∀ a ∈ maximalIdeal A, O.valuation (ρ a) < 1

def rationals_and_elements_in_valuation_subring {K ι : Type} [Field K] (O : ValuationSubring K) (t : ι → K) : Prop :=
  (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def product_ideal_valuation_bounds : Prop := ∀ (R Γ : Type) [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (r : ℕ)
  (δ : Fin r → Derivation ℤ R R) (z : Fin r → R) (h : R), (∀ a, v a ≤ 1) → (∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) →
  IsUnit (wronskian_bracket δ z) → Associated h (∏ i, z i) → ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (wronskian_bracket δ fun m => iterated_derivation δ (L m) h) ≠ 0 ∧
      ∏ m, v (iterated_derivation δ (L m) h) ≤ v h * v (wronskian_bracket δ fun m => iterated_derivation δ (L m) h)

def derivation_square_zero_extension : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Algebra.FormallySmooth A R]
  (d : Derivation ℤ A A), ∃ δ : Derivation ℤ R R, ∀ a, δ (algebraMap A R a) = algebraMap A R (d a)

def adic_completion_derivation : Prop := ∀ (R : Type) [CommRing R] (I : Ideal R) (d : Derivation ℤ R R),
  ∃ δ : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R), ∀ a, δ (algebraMap R _ a) = algebraMap R _ (d a)

def prime_ideal_tensor_containment : Prop := ∀ (A R K : Type) [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [Module.Flat A R] [IsLocalHom (algebraMap A R)] [Field K] (ρ : A →+* K) (O : ValuationSubring K), compactness_condition O ρ →
    ∃ (L : Type) (_ : Field L) (O' : ValuationSubring L) (ι : K →+* L) (ρ' : R →+* L),
      ρ'.comp (algebraMap A R) = ι.comp ρ ∧ compactness_condition O' ρ' ∧ O'.comap ι = O

def wronskian_injective_selection : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (n r : ℕ) (δ : Fin n → Derivation ℤ R R)
  (p : Fin n → R) (z : Fin r → R), Ideal.span (Set.range p) = maximalIdeal R → IsUnit (wronskian_bracket δ p) →
    minimal_generators_mod_sq z → ∃ l : Fin r ↪ Fin n, IsUnit (wronskian_bracket (δ ∘ l) z)

def valuation_wronskian_bound_main_valuation_wronskian_derivation_main : Prop := ∀ (A K : Type) [CommRing A] [IsLocalRing A] [Field K] (ρ : A →+* K) (O : ValuationSubring K)
  (n : ℕ) (d : Fin n → Derivation ℤ A A) (y p : Fin n → A) (h : A), compactness_condition O ρ →
  (∀ i l, d l (y i) = if i = l then 1 else 0) → Ideal.span (Set.range p) = maximalIdeal A → IsUnit (wronskian_bracket d p) →
  ρ h ≠ 0 → formally_smooth_adic_condition h → ∃ u : Fin n → A,
    (∀ i, (∃ l, u i = y l) ∨ ∃ L : List (Fin n), L.length < n ∧ u i = iterated_derivation d L h) ∧ ρ (wronskian_bracket d u) ≠ 0 ∧
      ∏ i, O.valuation (ρ (u i)) ≤ O.valuation (ρ h) * O.valuation (ρ (wronskian_bracket d u))

def derivation_witness_decomposition : Prop := product_ideal_valuation_bounds → derivation_square_zero_extension → adic_completion_derivation → prime_ideal_tensor_containment → wronskian_injective_selection →
  valuation_wronskian_bound_main_valuation_wronskian_derivation_main

def valuation_subring_point_existence : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (O : ValuationSubring V.K),
  (∀ c : k, algebraMap k V.K c ∈ O) → ∃ x : V.X, ∀ f, formally_rational_at_point x f → f ∈ O

def germ_units : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens) (x : V.X) (f : V.K),
  x ∈ U.1 → formally_rational_at_point x f → ∃ a b : V.K, (∀ y ∈ U.1, formally_rational_at_point y a ∧ formally_rational_at_point y b) ∧ regular_and_invertible x b ∧ b * f = a

def affine_open_ring_hom : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens), (∃ x, x ∈ U.1) →
  ∃ (s : ℕ) (t : Fin s → V.K), valuation_structure_polynomial_separation_degree U t

def valuation_subring_construction_2 : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, formally_rational_at_point x f) → f ∈ O) → ∃ x ∈ U.1, IsClosed ({x} : Set V.X) ∧
    ∃ O' ≤ O, compactness_condition O' (algebraMap (V.X.presheaf.stalk x) V.K)

def kaehler_differential_span_on_affine_open : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens) (s : ℕ) (t : Fin s → V.K)
  (x : V.X), valuation_structure_polynomial_separation_degree U t → x ∈ U.1 → ∃ I : Fin V.dim → Fin s,
    LinearIndependent V.K (fun l => KaehlerDifferential.D k V.K (t (I l))) ∧ ∀ f, formally_rational_at_point x f →
      ∃ c : Fin V.dim → V.K, (∀ l, formally_rational_at_point x (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (t (I l))

def local_ring_kahler_differentials : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (x : V.X),
  IsClosed ({x} : Set V.X) → ∃ p : Fin V.dim → V.X.presheaf.stalk x, Ideal.span (Set.range p) = maximalIdeal _ ∧
    ∀ f, formally_rational_at_point x f → ∃ c : Fin V.dim → V.K, (∀ l, formally_rational_at_point x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (algebraMap _ V.K (p l))

def module_rank_equals_dimension : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k), Module.rank V.K Ω[V.K⁄k] = V.dim

def derivation_basis_and_valuation_bound : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K D : V.divisor_data) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ h : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → valuation_structure_polynomial_separation_degree U t → K.good_kahler_form ω → K.ratio_regular_on_affine U κ → D.stalk_condition_at_closed_points →
  D.ratio_regular_on_affine U h → rationals_and_elements_in_valuation_subring O t → ∃ (I : Fin V.dim → Fin s) (d : Fin V.dim → Derivation k V.K V.K)
    (u : Fin V.dim → V.K), (∀ i l, d l (t (I i)) = if i = l then 1 else 0) ∧ (∃ c ∈ O, κ⁻¹ • ω = c • max_minors_matrix (t ∘ I)) ∧
      (∀ i, (∃ l, u i = t l) ∨ ∃ L : List (Fin V.dim), L.length < V.dim ∧ u i = iterated_derivation d L h) ∧
        1 ≤ O.valuation (h * wronskian_bracket d u / ∏ i, u i)

def form_wedge_decomposition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K : V.divisor_data) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → valuation_structure_polynomial_separation_degree U t → K.good_kahler_form ω → K.ratio_regular_on_affine U κ → rationals_and_elements_in_valuation_subring O t →
    ∃ I : Fin V.dim → Fin s, ∃ c ∈ O, κ⁻¹ • ω = c • max_minors_matrix (t ∘ I)

def main_theorem_full : Prop := valuation_wronskian_bound_main_valuation_wronskian_derivation_main → valuation_subring_construction_2 → kaehler_differential_span_on_affine_open → local_ring_kahler_differentials → module_rank_equals_dimension →
  exterior_power_kahler_relation → derivation_basis_and_valuation_bound

def main_theorem_simplified : Prop := valuation_subring_construction_2 → kaehler_differential_span_on_affine_open → exterior_power_kahler_relation → form_wedge_decomposition

def matrix_actions_and_derivations : Prop := germ_units → kaehler_differential_span_on_affine_open

end bounded_height_framework.distance_completeness
