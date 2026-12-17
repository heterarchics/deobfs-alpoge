import Proofs.laurent_series_valuation_4

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical
open Polynomial

def divisor_data.derivation_negativity_degree {k F : Type} [Field k] [Field F] [Algebra k F] (D : divisor_data k F) : ℤ :=
  D.sum fun _ n => max 0 (-n)

def FieldIsomorphism.alg_equiv_to_composite_equiv {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] (σ : E ≃ₐ[F] E) : FieldIsomorphism k E E where
  σ := σ.toRingEquiv
  τ := RingEquiv.refl k
  comm c := by
    simp only [AlgEquiv.coe_ringEquiv, RingEquiv.refl_apply]
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]

def linearly_disjoint_extension (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F']
    [IsScalarTower k F F'] : Prop :=
  IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ ∧
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))

def valuation_multiplicative_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (a b : F), a ≠ 0 → b ≠ 0 → P.to_fin_conversion (a * b) = P.to_fin_conversion a + P.to_fin_conversion b

def valuation_additive_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) (a b : F), P.upper_tail_sup n a → P.upper_tail_sup n b → P.upper_tail_sup n (a + b)

def valuation_trivial_on_base_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (c : k), c ≠ 0 → P.to_fin_conversion (algebraMap k F c) = 0

def valuation_ring_characterization_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (a : F), a ∈ P.R ↔ P.upper_tail_sup 0 a

def valuation_surjective_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F), ∃ z : F, P.to_fin_conversion z = 1

def valuation_residue_approximation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (a : F), P.upper_tail_sup 0 a → P.upper_tail_sup 1 (a - algebraMap k F (P.val a))

def valuation_finite_support : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (a : F), a ≠ 0 → {P : valuation_subring_data_reduced_basis_valuation k F | P.to_fin_conversion a ≠ 0}.Finite

def valuation_separation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (a : F), a ≠ 0 → (property_closed_under_division k a).degree_2 = 0

def valuation_ring_implies_base : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (a : F), (∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup 0 a) → ∃ c : k, a = algebraMap k F c

def infinitely_many_valuations : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F],
  Infinite (valuation_subring_data_reduced_basis_valuation k F)

def valuation_degree_formula_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) →
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
    (property_closed_under_division k x).derivation_negativity_degree = (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def exists_derivation_unit_value : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) → ∃ D : Derivation k F F, D x = 1

def derivation_scaling_by_unit_value : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (D D' : Derivation k F F) (x : F), D x = 1 → D' = D' x • D

def valuation_ring_finite_dimensional : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (E : divisor_data k F), FiniteDimensional k (bounded_element_submodule k E)

def valuation_ring_membership_char : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (E : divisor_data k F) (f : F), f ∈ bounded_element_submodule k E ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(E P)) f

def linear_dimension_growth : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (E : divisor_data k F),
    (Module.finrank k (bounded_element_submodule k E) : ℤ) - Module.finrank k (bounded_element_submodule k (Φ.K - E)) = E.degree_2 + 1 - genus_2 k F

def frame_canonical_rank_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F), Φ.K.degree_2 = 2 * (genus_2 k F : ℤ) - 2

def rational_function_frame_genus_zero : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  alg_closed_char_zero_with_transcendental_ext k (RatFunc k) ∧ genus_2 k (RatFunc k) = 0

def rational_function_place_structure : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  (∀ P : valuation_subring_data_reduced_basis_valuation k (RatFunc k),
    (∃ a : k, P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∨ P.to_fin_conversion RatFunc.X = -1) ∧
  (∀ a : k, ∃! P : valuation_subring_data_reduced_basis_valuation k (RatFunc k), P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∧
  (∃! P : valuation_subring_data_reduced_basis_valuation k (RatFunc k), P.to_fin_conversion RatFunc.X = -1)

def uniformizer_embedding_laurent : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (z : F), P.to_fin_conversion z = 1 →
    ∃ φ : F →ₐ[k] LaurentSeries k, (∀ f, φ f = P.transition_sum_vanishes z f) ∧
      φ z = HahnSeries.single (1 : ℤ) (1 : k)

def coefficient_nonvanishing_at_order : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F), P.to_fin_conversion z = 1 → f ≠ 0 →
    (∀ i < P.to_fin_conversion f, P.basis_enum z i f = 0) ∧ P.basis_enum z (P.to_fin_conversion f) f ≠ 0

def partial_sum_coefficient_recovery : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (z f g : F) (m N : ℤ) (c : ℤ → k), P.to_fin_conversion z = 1 → P.upper_tail_sup 0 g → m ≤ N →
    f = (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g →
    (∀ i < m, P.basis_enum z i f = 0) ∧ ∀ i ∈ Finset.Ico m N, P.basis_enum z i f = c i

def derivation_coefficient_formula_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (z : F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    P.to_fin_conversion z = 1 → (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ((∀ f ∈ P.R, a f ∈ P.R) ↔ a z ∈ P.R) ∧
    ∀ (f : F) (i : ℤ), P.basis_enum z i (a f) = b (P.basis_enum z i f) +
      ∑ j ∈ Finset.Icc (P.to_fin_conversion (a z)) (i + 1 - P.to_fin_conversion f),
        P.basis_enum z j (a z) * ((i - j + 1 : ℤ) : k) * P.basis_enum z (i - j + 1) f

def residue_independence_of_uniformizer : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (z z' f : F), P.to_fin_conversion z = 1 → P.to_fin_conversion z' = 1 →
    P.basis_enum z (-1) (f / Φ.D z) = P.basis_enum z' (-1) (f / Φ.D z')

def frame_residue_transformation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ Ψ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (f : F), Φ.residue_map_abbrev P f = Ψ.residue_map_abbrev P (f * Ψ.D Φ.x)

def residue_sum_zero : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (f : F), ∃ S : Finset (valuation_subring_data_reduced_basis_valuation k F),
    (∀ P ∉ S, Φ.residue_map_abbrev P f = 0) ∧ ∑ P ∈ S, Φ.residue_map_abbrev P f = 0

def residue_logarithmic_derivative : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (g : F), g ≠ 0 → Φ.residue_map_abbrev P (Φ.D g / g) = (P.to_fin_conversion g : k)

def valuation_implication_chain : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (E : divisor_data k F) (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (h : valuation_subring_data_reduced_basis_valuation k F → F),
    (∃ f : F, (∀ P ∈ S, P.upper_tail_sup (-(E P)) (f - h P)) ∧ ∀ P ∉ S, P.upper_tail_sup (-(E P)) f) ↔
      ∀ q ∈ Φ.R 1 (-E), ∑ P ∈ S, Φ.residue_map_abbrev P (h P * q) = 0

def weak_approximation_existence : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (h : valuation_subring_data_reduced_basis_valuation k F → F) (n : valuation_subring_data_reduced_basis_valuation k F → ℤ),
    ∃ f : F, ∀ P ∈ S, P.upper_tail_sup (n P) (f - h P)

def approximation_with_one_extra_regular : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (Q : valuation_subring_data_reduced_basis_valuation k F) (h : valuation_subring_data_reduced_basis_valuation k F → F) (n : valuation_subring_data_reduced_basis_valuation k F → ℤ), Q ∉ S →
    ∃ f : F, (∀ P ∈ S, P.upper_tail_sup (n P) (f - h P)) ∧ ∀ P ∉ S, P ≠ Q → P.upper_tail_sup 0 f

def place_splitting_sum_equals_degree : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E]
  (P : valuation_subring_data_reduced_basis_valuation k F), ∃ S : Finset (valuation_subring_data_reduced_basis_valuation k E), (∀ Q, Q.restrict_2 F = P ↔ Q ∈ S) ∧
    ∑ Q ∈ S, Q.restricted_degree F = Module.finrank F E

def valuation_compatibility_with_extension : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E]
  (Q : valuation_subring_data_reduced_basis_valuation k E) (f : F), f ≠ 0 → Q.to_fin_conversion (algebraMap F E f) = Q.restricted_degree F * (Q.restrict_2 F).to_fin_conversion f

def limit_closure_of_admissible : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E],
  ∃ S : Finset (valuation_subring_data_reduced_basis_valuation k E), (∀ Q ∉ S, Q.restricted_degree F = 1) ∧
    2 * (genus_2 k E : ℤ) - 2 = Module.finrank F E * (2 * (genus_2 k F : ℤ) - 2) +
      ∑ Q ∈ S, ((Q.restricted_degree F : ℤ) - 1)

def norm_decomposes_as_sum_of_valuations : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E]
  (P : valuation_subring_data_reduced_basis_valuation k F) (f : E), f ≠ 0 → ∃ S : Finset (valuation_subring_data_reduced_basis_valuation k E), (∀ Q, Q.restrict_2 F = P ↔ Q ∈ S) ∧
    P.to_fin_conversion (Algebra.norm F f) = ∑ Q ∈ S, Q.to_fin_conversion f

def charpoly_factors_as_product_over_extended_places : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F]
  [alg_closed_char_zero_with_transcendental_ext k E] (P : valuation_subring_data_reduced_basis_valuation k F) (f : E), (∀ Q : valuation_subring_data_reduced_basis_valuation k E, Q.restrict_2 F = P → Q.upper_tail_sup 0 f) →
    ∃ S : Finset (valuation_subring_data_reduced_basis_valuation k E), (∀ Q, Q.restrict_2 F = P ↔ Q ∈ S) ∧
      (∀ i, P.upper_tail_sup 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.restricted_degree F

def galois_transitivity_on_places : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E] (Q Q' : valuation_subring_data_reduced_basis_valuation k E), Q.restrict_2 F = Q'.restrict_2 F →
    ∃ σ : E ≃ₐ[F] E, Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ) = Q'

def galois_stabilizer_cardinality_and_ratio_uniqueness : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k E] (Q : valuation_subring_data_reduced_basis_valuation k E) (z : E), Q.to_fin_conversion z = 1 →
    Nat.card {σ : E ≃ₐ[F] E // Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ) = Q} = Q.restricted_degree F ∧
    ∀ σ τ : E ≃ₐ[F] E, Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ) = Q →
      Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv τ) = Q → Q.val (σ z / z) = Q.val (τ z / z) → σ = τ

def integral_closure_membership_via_valuations_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (f g : F), (∀ c : k, f ≠ algebraMap k F c) →
    (g ∈ integralClosure (Algebra.adjoin k {f}) F ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup 0 f → P.upper_tail_sup 0 g)

def frame_data_structure_transcendence_main_implications : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (A B : divisor_data k F) (s t u v : F), s ∈ bounded_element_submodule k A → t ∈ bounded_element_submodule k A → s ≠ 0 → t ≠ 0 →
    (∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion s + A P = 0 ∨ P.to_fin_conversion t + A P = 0) →
    u ∈ bounded_element_submodule k B → v ∈ bounded_element_submodule k B → s * u + t * v = 0 →
    ∃ w ∈ bounded_element_submodule k (B - A), u = t * w ∧ v = -(s * w)

def ratio_of_frame_elements_generates_full_field : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (n : ℤ), (n = 2 ∧ 3 ≤ genus_2 k F) ∨ (n = 3 ∧ 2 ≤ genus_2 k F) →
    IntermediateField.adjoin k {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'} = ⊤

def existence_of_compatible_extension_to_alg_closed : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (k' : Type) [Field k'] [Algebra k k'] [IsAlgClosed k'],
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra k' F') (_ : Algebra F F')
    (_ : IsScalarTower k k' F') (_ : IsScalarTower k F F'), alg_closed_char_zero_with_transcendental_ext k' F' ∧ linearly_disjoint_extension k F k' F'

def tensor_product_self_is_domain : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F],
  IsDomain (TensorProduct k F F)

def transfer_principle_reduced_basis_valuation (Stmt : ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'], Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'],
    alg_closed_char_zero_with_transcendental_ext k F → alg_closed_char_zero_with_transcendental_ext k' F' → linearly_disjoint_extension k F k' F' → Stmt k F k' F'

def base_field_invariance : Prop := transfer_principle_reduced_basis_valuation fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  genus_2 k' F' = genus_2 k F

def place_correspondence : Prop := transfer_principle_reduced_basis_valuation fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ P' : valuation_subring_data_reduced_basis_valuation k' F', (∃ P : valuation_subring_data_reduced_basis_valuation k F, P'.R.comap (algebraMap F F') = P.R ∧
      ∀ f : F, P'.to_fin_conversion (algebraMap F F' f) = P.to_fin_conversion f) ∨
    ∀ f : F, P'.upper_tail_sup 0 (algebraMap F F' f)) ∧
  ∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃! P' : valuation_subring_data_reduced_basis_valuation k' F', P'.R.comap (algebraMap F F') = P.R

def finrank_preservation : Prop := transfer_principle_reduced_basis_valuation fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  ∀ (E : divisor_data k F) (E' : divisor_data k' F'),
    (∀ (P : valuation_subring_data_reduced_basis_valuation k F) (P' : valuation_subring_data_reduced_basis_valuation k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P) →
    (∀ P' : valuation_subring_data_reduced_basis_valuation k' F', (∀ P : valuation_subring_data_reduced_basis_valuation k F, P'.R.comap (algebraMap F F') ≠ P.R) → E' P' = 0) →
    Module.finrank k' (bounded_element_submodule k' E') = Module.finrank k (bounded_element_submodule k E)

def derivation_extension_reduced_basis_valuation : Prop := transfer_principle_reduced_basis_valuation fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ D : Derivation k F F, ∃ D' : Derivation k' F' F',
      ∀ f, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
  ∀ (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    (∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) →
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c)

def frame_place_compatibility : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [alg_closed_char_zero_with_transcendental_ext k F] (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F) (f : F),
    (P.map_3 φ).to_fin_conversion (φ.σ f) = P.to_fin_conversion f ∧ (P.map_3 φ).val (φ.σ f) = φ.τ (P.val f)

def frame_preserves_structure : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [alg_closed_char_zero_with_transcendental_ext k F], FieldIsomorphism k F F' → alg_closed_char_zero_with_transcendental_ext k F' ∧ genus_2 k F' = genus_2 k F


def frame_K_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (z : F), P.to_fin_conversion z = 1 → Φ.K P = -P.to_fin_conversion (Φ.D z)

def scalar_tower_preserves_structure : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F],
  alg_closed_char_zero_with_transcendental_ext k E

def intermediate_field_structure : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (L : IntermediateField k F), L ≠ ⊥ → alg_closed_char_zero_with_transcendental_ext k L ∧ FiniteDimensional L F

def frame_map_linearity : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (f g : F) (c : k),
    Φ.residue_map_abbrev P (f + g) = Φ.residue_map_abbrev P f + Φ.residue_map_abbrev P g ∧ Φ.residue_map_abbrev P (algebraMap k F c * f) = c * Φ.residue_map_abbrev P f

def frame_vanishing : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (f : F), P.upper_tail_sup (-(Φ.K P)) f → Φ.residue_map_abbrev P f = 0

def frame_evaluation_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F), P.to_fin_conversion z = 1 → P.upper_tail_sup (-(Φ.K P) - 1) f →
    Φ.residue_map_abbrev P f = P.val (f * z / Φ.D z)

def negative_degree_trivial_module : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (E : divisor_data k F), E.degree_2 < 0 → bounded_element_submodule k E = ⊥

def finrank_degree_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (E : divisor_data k F), 2 * (genus_2 k F : ℤ) - 2 < E.degree_2 →
    (Module.finrank k (bounded_element_submodule k E) : ℤ) = E.degree_2 + 1 - genus_2 k F

def rank_decrease_by_one : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (E : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F), 2 * (genus_2 k F : ℤ) ≤ E.degree_2 →
    Module.finrank k (bounded_element_submodule k (E - Finsupp.single P 1)) + 1 = Module.finrank k (bounded_element_submodule k E)

def rank_upper_bound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (E : divisor_data k F), 0 ≤ E.degree_2 → (Module.finrank k (bounded_element_submodule k E) : ℤ) ≤ E.degree_2 + 1

def separating_element_exists_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P Q : valuation_subring_data_reduced_basis_valuation k F), genus_2 k F = 0 → P ≠ Q →
    ∃ x : F, P.to_fin_conversion x = 1 ∧ Q.to_fin_conversion x = -1 ∧ (∀ R : valuation_subring_data_reduced_basis_valuation k F, R ≠ P → R ≠ Q → R.to_fin_conversion x = 0) ∧
      IntermediateField.adjoin k {x} = ⊤

def module_generation_property_reduced_basis_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (A B : divisor_data k F) (s t : F), s ∈ bounded_element_submodule k A → t ∈ bounded_element_submodule k A → s ≠ 0 → t ≠ 0 →
    (∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion s + A P = 0 ∨ P.to_fin_conversion t + A P = 0) →
    2 * (genus_2 k F : ℤ) - 2 < (B - A).degree_2 →
    ∀ f ∈ bounded_element_submodule k (A + B), ∃ u ∈ bounded_element_submodule k B, ∃ v ∈ bounded_element_submodule k B, f = s * u + t * v

def derivation_extension_compatibility_reduced_basis_valuation : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [alg_closed_char_zero_with_transcendental_ext k F]
  [alg_closed_char_zero_with_transcendental_ext k E] (D : divisor_data k F) (D' : divisor_data k E),
    (∀ Q : valuation_subring_data_reduced_basis_valuation k E, D' Q = (Q.restricted_degree F : ℤ) * D (Q.restrict_2 F)) →
    ∀ f : F, algebraMap F E f ∈ bounded_element_submodule k D' ↔ f ∈ bounded_element_submodule k D

def unique_derivation_extension_char_zero : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
  [Algebra.IsAlgebraic K L] (a : Derivation ℤ K K),
    ∃! A : Derivation ℤ L L, ∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)

def derivation_extension_transcendental_reduced_basis_valuation : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x : L),
  Transcendental K x → IntermediateField.adjoin K {x} = ⊤ →
    ∀ (a : Derivation ℤ K K) (y : L), ∃ A : Derivation ℤ L L,
      (∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)) ∧ A x = y

structure conjecture_bundle_reduced_basis_valuation : Prop where
  valuation_log_index_multiplicative_height_valuation_decompositio : valuation_multiplicative_reduced_basis_valuation
  multiplicative_to_additive_valuation : valuation_additive_reduced_basis_valuation
  trivial_on_base : valuation_trivial_on_base_reduced_basis_valuation
  valuation_ring_char : valuation_ring_characterization_reduced_basis_valuation
  h_val_surjective : valuation_surjective_reduced_basis_valuation
  val_residue_approx : valuation_residue_approximation
  valuation_finite_support_3 : valuation_finite_support
  valuation_sep : valuation_separation
  valuation_ring_implies_base_2 : valuation_ring_implies_base
  infinitely_many_valuations_2 : infinitely_many_valuations
  derivation_negativity_degree : valuation_degree_formula_reduced_basis_valuation
  exists_derivation_unit : exists_derivation_unit_value
  derivation_scaling_value : derivation_scaling_by_unit_value
  h_finite_dim_7 : valuation_ring_finite_dimensional
  valuation_ring_membership : valuation_ring_membership_char
  linear_dim_growth : linear_dimension_growth
  rank_formula_3 : frame_canonical_rank_formula
  rational_genus_zero : rational_function_frame_genus_zero
  rational_place : rational_function_place_structure
  uniformizer_embedding_laurent_2 : uniformizer_embedding_laurent
  coeff_nonvanishing : coefficient_nonvanishing_at_order
  partial_sum_coeff_recovery : partial_sum_coefficient_recovery
  h_derivation_coeff_formula : derivation_coefficient_formula_reduced_basis_valuation
  residue_independence : residue_independence_of_uniformizer
  residue_frame : frame_residue_transformation
  residue_sum_zero_2 : residue_sum_zero
  residue_log_deriv : residue_logarithmic_derivative
  dual_height_monotonicity_statement : valuation_implication_chain
  weak_approximation : weak_approximation_existence
  approx_one_extra_reg : approximation_with_one_extra_regular
  place_split_sum_eq_deg : place_splitting_sum_equals_degree
  valuation_compat_ext : valuation_compatibility_with_extension
  valuation_conductor_inequality : limit_closure_of_admissible
  norm_decomp_sum_val : norm_decomposes_as_sum_of_valuations
  charpoly_product_over_places : charpoly_factors_as_product_over_extended_places
  galois_transitivity : galois_transitivity_on_places
  inertia : galois_stabilizer_cardinality_and_ratio_uniqueness
  integral_closure_membership_2 : integral_closure_membership_via_valuations_reduced_basis_valuation
  onepoint_action : frame_data_structure_transcendence_main_implications
  frame_ratio_gen_field : ratio_of_frame_elements_generates_full_field
  alg_closed_ext : existence_of_compatible_extension_to_alg_closed
  tensor_domain_section : tensor_product_self_is_domain
  base_field_invariance_2 : base_field_invariance
  place_correspondence_2 : place_correspondence
  finrank_preserved : finrank_preservation
  derivation_ext_reduced : derivation_extension_reduced_basis_valuation
  frame_place_compat : frame_place_compatibility
  frame_preserves : frame_preserves_structure
  frame_k_formula : frame_K_formula
  scalar_tower_preserves_2 : scalar_tower_preserves_structure
  intermediate_field : intermediate_field_structure
  h_frame_map_linearity : frame_map_linearity
  frame_vanishing_2 : frame_vanishing
  frame_eval_formula : frame_evaluation_formula
  neg_degree_trivial : negative_degree_trivial_module
  finrank_degree : finrank_degree_formula
  rank_decrease : rank_decrease_by_one
  rank_upper_bound_2 : rank_upper_bound
  separating_element_exists : separating_element_exists_reduced_basis_valuation
  module_gen_prop : module_generation_property_reduced_basis_valuation
  reduced_basis_compat : derivation_extension_compatibility_reduced_basis_valuation
  unique_derivation_ext : unique_derivation_extension_char_zero
  transcendental_reduced_basis : derivation_extension_transcendental_reduced_basis_valuation

end bounded_height_framework.reduced_basis_valuation
