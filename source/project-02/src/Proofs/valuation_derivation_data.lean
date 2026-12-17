import Proofs.valuation_ring_axiom_levels

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter Height KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

theorem pole_instance : verification_structure_A := extended_curve_data.pole_instance derivation_interpolation_data.seq_elem smooth_proper_integral_curve.main_construction

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n₁ n₂ n₃ n₄ : ℕ}

abbrev is_fixed (U : ValuationSubring L) : Prop := ∀ q : ℚ, (q : L) ∈ U

def Le (b : Set L) (k k' : ℕ) (l : L) (A : Fin n₁ → L) (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) : Prop :=
  ∃ j i', ∀ i j', ∃ G ∈ b, l * (A i ^ k' * B' j' ^ k) = G * (B j ^ k' * A' i' ^ k)

def sequence_growth_bounds (U : ValuationSubring L) (k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) (γ : L) : Prop := γ ≠ 0 ∧ ∃ i j,
  (∀ i', U.valuation (A i') ≤ U.valuation (A i)) ∧ (∀ j', U.valuation (B j') ≤ U.valuation (B j)) ∧
    U.valuation (A i) = U.valuation γ ^ k * U.valuation (B j)

def reduction_data_structure_perturbed_var_map_bounds (O : ValuationSubring L) (A : Fin n₁ → L) (a : Fin n₁ → K) : Prop :=
  a ≠ 0 ∧ ∃ μ, ∀ i, O.valuation (μ * A i - algebraMap K L (a i)) < 1

def witt_congruence_pair {X : Scheme.{0}} [IsIntegral X] (q : Spec (.of L) ⟶ X) (U : ValuationSubring L) (y : X) : Prop :=
  derivative_region q ⤳ y ∧ ∀ f ∈ stalk_image_subring y, ∃ z ∈ U, stalk_eval_at_point q f z

structure derivation_data_structure (Φ : presentation_data_field_extension_valuation) (d : Derivation K L L) : Type where
  q : Spec (.of L) ⟶ Φ.X
  p : Spec (.of K) ⟶ Φ.X
  A : Fin Φ.ν → L
  B : Fin Φ.ν' → L
  base : q ≫ Φ.π = spec (algebraMap K L) ≫ p ≫ Φ.π
  smooth : Φ.slope_condition (derivative_region q)
  off : derivative_region q ∉ Set.range Φ.z
  a_ne_zero : A ≠ 0
  nonzero_condition_2 : B ≠ 0
  cross : ∀ (u f g : Φ.K) f' a b i j, D (Base Φ.π) Φ.K f = g • Φ.θ → stalk_eval_at_point q f f' → stalk_eval_at_point q (u * Φ.s i) a →
    stalk_eval_at_point q (u * g ^ Φ.k * Φ.r j) b → A i * b = d f' ^ Φ.k * a * B j

variable {Φ Φ' : presentation_data_field_extension_valuation} {d : Derivation K L L} (S : derivation_data_structure Φ d)

abbrev derivation_data_structure.has_nat_size (U : ValuationSubring L) (γ : L) : Prop := sequence_growth_bounds U Φ.k S.A S.B γ

abbrev derivation_data_structure.Le (S' : derivation_data_structure Φ' d) (b : Set L) : Prop := ultraproduct_valuation_hierarchy.Le b Φ.k Φ'.k 1 S.A S.B S'.A S'.B

def derivation_data_structure.specializes_from_closed_point (γ : Φ.X → L) : Prop := ∀ y, derivative_region S.q ⤳ y → γ y ≠ 0 ∧
  (∀ z, derivative_region S.q ⤳ z → stalk_eval_at_point S.q (Φ.log_of_bounded y / Φ.log_of_bounded z) (γ y / γ z)) ∧ (∀ f e f' e', Φ.power_condition (Φ.log_of_bounded y) f e →
    stalk_eval_at_point S.q f f' → stalk_eval_at_point S.q e e' → d f' ^ Φ.k = (e' * γ y) ^ Φ.k) ∧ ∃ T : Finset Φ.K, (∀ f ∈ T, f ∈ stalk_image_subring y) ∧
      ∀ U, (∀ f ∈ T, ∃ z ∈ U, stalk_eval_at_point S.q f z) → S.has_nat_size U (γ y)

def height_ratio_existence (Φ : presentation_data_field_extension_valuation) (p : Spec (.of K) ⟶ Φ.X) (w : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (σ : E →+* K) (a : Fin Φ.ν → E) (b : Fin Φ.ν' → E), nonvanishing_at_points p Φ.s (σ ∘ a) ∧ nonvanishing_at_points p Φ.r (σ ∘ b) ∧
    w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

end

def universal_derivation_property_ultraproduct_valuation_hierarchy (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : presentation_data_field_extension_valuation} {d : Derivation K L L},
    derivation_data_structure Φ d → Prop) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (Φ : presentation_data_field_extension_valuation)
  (d : Derivation K L L) (S : derivation_data_structure Φ d), P S

def ultraproduct_limit_property (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → Prop) : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type) [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K Ω : Type)
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω), ultraproduct_ring_homomorphism 𝒰 e →
    ultraproduct_ring_homomorphism 𝒰 ℓ → (∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) → P 𝒰 e ℓ

def model_bounded : Prop := ∀ (L : Type) [Field L] (U : ValuationSubring L) (n₁ n₂ k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) γ,
  0 < k → B ≠ 0 → sequence_growth_bounds U k A B γ → (∀ γ', sequence_growth_bounds U k A B γ' → U.valuation γ = U.valuation γ') ∧
    ∀ (n₃ n₄ k' : ℕ) (A' : Fin n₃ → L) (B' : Fin n₄ → L) γ', 0 < k' → B' ≠ 0 → sequence_growth_bounds U k' A' B' γ' →
      (Le U k k' 1 A B A' B' ↔ U.valuation γ ≤ U.valuation γ')

def measure_minkowski_constructions : Prop := ∀ (k k' : ℕ) (N : ℕ+), 0 < k → 0 < k' → ∃ c : ℝ, ∀ (K E E' : Type) [Field K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Field E] [NumberField E] [Field E'] [NumberField E'] (σ : E →+* K) (σ' : E' →+* K)
  (n₁ n₂ n₃ n₄ : ℕ) (a : Fin n₁ → E) (b : Fin n₂ → E) (a' : Fin n₃ → E') (b' : Fin n₄ → E') (l : K), a ≠ 0 → b ≠ 0 →
  a' ≠ 0 → b' ≠ 0 → l ≠ 0 → (∀ β, norm_structure_extended_scheme_height_properties β → Le (β N) k k' l (σ ∘ a) (σ ∘ b) (σ' ∘ a') (σ' ∘ b')) →
    (logHeight a - logHeight b) / (k * finrank ℚ E) ≤ (logHeight a' - logHeight b') / (k' * finrank ℚ E') + c

def main_estimate_property : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n₁ n₂ n₃ n₄ k k' : ℕ) (N : ℕ+) (A : Fin n₁ → L)
  (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) (a b a' b' : _ → K), ∀ O ∈ nonempty_extension_existence_valuation_ideal_multiplicative_properties K L, reduction_data_structure_perturbed_var_map_bounds O A a →
  reduction_data_structure_perturbed_var_map_bounds O B b → reduction_data_structure_perturbed_var_map_bounds O A' a' → reduction_data_structure_perturbed_var_map_bounds O B' b' → Le O k k' 1 A B A' B' → Le O k' k 1 A' B' A B →
  (∀ β, norm_structure_extended_scheme_height_properties β → Le (β N) k k' 1 A B A' B') → ∃ l ≠ 0, ∀ β, norm_structure_extended_scheme_height_properties β → Le (β N) k k' l a b a' b'

def valuation_membership_via_transcendence : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ (U : ValuationSubring L) (s : Finset L) (F : L), weighted_homogeneous_support_condition W U →
  (∀ x ∈ s, x ∈ U) → (∃ x ∈ s, Transcendental K x) → (∀ O, Over K O → (∀ x ∈ s, x ∈ O) → F ∈ O) →
  (∀ V : lifted_valuation L W, (∀ x ∈ s, x ∈ V.V) → ∀ x ∈ s, row_op_closed_property K V.V x → F ∈ V.V) → F ∈ U

def special_inverse_set : Prop := universal_derivation_property_ultraproduct_valuation_hierarchy fun {K L} _ _ _ {Φ _} S => ∀ W : ValuationSubring K, is_fixed W → ∃ τ : Φ.T,
  ∀ U : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ U) → ∃ y, witt_congruence_pair S.q U y ∧ Φ.π y ⤳ τ ∧ (weighted_homogeneous_support_condition W U → Φ.π y = τ)

def good_element_structure_derivation_valuation_approximation : Prop := universal_derivation_property_ultraproduct_valuation_hierarchy fun S => ∃ γ, S.specializes_from_closed_point γ

def high_rank_index_type : Prop := universal_derivation_property_ultraproduct_valuation_hierarchy fun {K L} _ _ _ {_ _} S => ∀ (W : ValuationSubring K) (U : ValuationSubring L), is_fixed W →
  weighted_homogeneous_support_condition W U → ∃ j > 0, ∃ η γ, S.has_nat_size U γ ∧ U.valuation η = U.valuation γ ^ j ∧ ∀ U' : ValuationSubring L,
    (∀ a ∈ W, algebraMap K L a ∈ U') → ∃ γ', S.has_nat_size U' γ' ∧ U'.valuation η ≤ U'.valuation γ' ^ j

def cone_bound_implication_chain : Prop := universal_derivation_property_ultraproduct_valuation_hierarchy fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, is_fixed U →
  ∃ γ v, S.has_nat_size U γ ∧ U.valuation γ ≤ U.valuation (d v / v)

def genus_bound_with_ratios : Prop := universal_derivation_property_ultraproduct_valuation_hierarchy fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, is_fixed U → ∃ (s : Finset L) (γ : L),
  (∀ x ∈ s, x ∈ U) ∧ (∃ x ∈ s, d x ≠ 0) ∧ ∀ U' : ValuationSubring L, is_fixed U' → (∀ x ∈ s, x ∈ U') →
    S.has_nat_size U' γ ∧ ∀ x ∈ s, U'.valuation (d x) ≤ U'.valuation γ

def submodule_weight_bounds : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (Φ Φ' : presentation_data_field_extension_valuation) (d : Derivation K L L) (S : derivation_data_structure Φ d) (S' : derivation_data_structure Φ' d),
  (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ U : ValuationSubring L, is_fixed U → S.Le S' U

def ultraproduct_algebraic_closure : Prop := ∀ (𝒰 : Ultrafilter ℕ) (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K), ultraproduct_ring_homomorphism 𝒰 e → (∀ k, IsAlgClosed (E k)) → IsAlgClosed K

def derivation_lift_to_limit : Prop := ultraproduct_limit_property fun _ {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ d : ∀ k, Derivation (E k) (L k) (L k),
  ∃ δ : Derivation K Ω Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k)

def derivation_solution_lifting : Prop := ultraproduct_limit_property fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ (Φ : presentation_data_field_extension_valuation)
  (d : ∀ k, Derivation (E k) (L k) (L k)) (δ : Derivation K Ω Ω) (S : ∀ k, derivation_data_structure Φ (d k)),
  (∀ w, δ (ℓ w) = ℓ fun k => d k (w k)) → ∃ S' : derivation_data_structure Φ δ, ultrafilter_limit_point 𝒰 ℓ (fun k => (S k).q) S'.q ∧
    (∀ i, S'.A i = ℓ fun k => (S k).A i) ∧ ∀ j, S'.B j = ℓ fun k => (S k).B j

def entropy_structure : Prop := ∀ (Φ : presentation_data_field_extension_valuation) (y : Φ.X), Φ.slope_condition y → ∃ (O : Φ.X.Opens) (u : Φ.K) (N : ℕ), y ∈ O ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (d : Derivation K L L) (S : derivation_data_structure Φ d), derivative_region S.q ∈ O →
    ∃ x, stalk_eval_at_point S.q u x ∧ d x ≠ 0 ∧ (adjoin K (specialization_set S.q) = ⊤ → FiniteDimensional K⟮x⟯ L ∧ finrank K⟮x⟯ L ≤ N) ∧
      ∃ s : Finset L, specialization_set S.q ⊆ adjoin K (s : Set L) ∧ ∀ z ∈ s, IsAlgebraic K⟮x⟯ z

def derivation_factorization_through_transcendental : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (δ : Derivation K Ω Ω) (x : Ω),
  δ x ≠ 0 → Transcendental K x ∧ ∀ s : Finset Ω, (∀ z ∈ s, IsAlgebraic K⟮x⟯ z) → ∃ (L : IntermediateField K Ω)
    (d : Derivation K L L), valuation_derivation_degree.V.transcendence_cone_data K L ∧ (s : Set Ω) ⊆ L ∧ ∀ z : L, δ z = δ x * d z

def dual_extension_main_theorem : Prop := universal_derivation_property_ultraproduct_valuation_hierarchy fun {K Ω} _ _ _ {Φ δ} S => ∀ (L : IntermediateField K Ω) (d : Derivation K L L) (μ : Ω),
  specialization_set S.q ⊆ L → (∀ z : L, δ z = μ * d z) → ∃ (S' : derivation_data_structure Φ d) (ν : Ω), ν ≠ 0 ∧
    (∀ i, S.A i = μ ^ Φ.k * ν * S'.A i) ∧ ∀ j, S.B j = ν * S'.B j

def valuation_subring_limit_membership : Prop := ultraproduct_limit_property fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => (∀ k, IsAlgClosed (E k)) → IsAlgClosed K →
  ∀ M : IntermediateField K Ω, valuation_derivation_degree.V.transcendence_cone_data K M → ∀ O : ValuationSubring M, Over K O → ∃ P : ∀ k, ValuationSubring (L k),
    (∀ k, Over (E k) (P k)) ∧ ∀ (z : M) w, z = ℓ w → (∀ᶠ k in 𝒰, w k ∈ P k) → z ∈ O

def bounded_height_number_field_structure : Prop := ∀ Φ Φ' : presentation_data_field_extension_valuation, ∃ N : ℕ+, ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L]
  [Algebra K L] (d : Derivation K L L) (S : derivation_data_structure Φ d) (S' : derivation_data_structure Φ' d), adjoin K (specialization_set S.q) = ⊤ →
  adjoin K (specialization_set S'.q) = ⊤ → (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ β, norm_structure_extended_scheme_height_properties β → S.Le S' (β N)

def good_configuration_one_point_action_gl_transform : Prop := ∀ (Φ : presentation_data_field_extension_valuation) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ) (C : smooth_proper_integral_curve K) (p : C.X ⟶ P.C.X) (x : C.pointed_stalk_hom),
  Φ.height_ratio_via_pullback Φ.s Φ.r Φ.k m P w → scheme_pullback_condition p → p x.sequence_term = P.x.sequence_term → ∃ (t : _) (i : C.X ⟶ Φ.X),
    IsPullback i C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = p ⁻¹' P.Δ ∧ height_ratio_existence Φ (x.1 ≫ i) w

def derivation_valuation_bound_existence : Prop := ∀ (Φ : presentation_data_field_extension_valuation) (K : Type) [Field K] [CharZero K] (φ : Φ.pullback_context K) (x : φ.C.pointed_stalk_hom)
  (d : Derivation K φ.C.field φ.C.field), d ≠ 0 → φ.i x.sequence_term ∉ Set.range Φ.z → ∃ S : derivation_data_structure Φ d, S.q = φ.q ∧
    ∀ (z : φ.C.X) (O : ValuationSubring φ.C.field), O.toSubring = stalk_image_subring z → ∃ κ, ∃ a ∈ O, S.has_nat_size O (κ / a) ∧
      (∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) ∧ (∃ f ∈ O, O.valuation (d f) = O.valuation κ) ∧
      (O.valuation a < 1 → O.valuation (d a) = O.valuation κ) ∧ (O.valuation a < 1 ↔ φ.i z ∈ Set.range Φ.z)

def derivation_structure_coefficient_conditions : Prop := ∀ (Φ : presentation_data_field_extension_valuation) (K : Type) [Field K] [CharZero K] (φ : Φ.pullback_context K) (x : φ.C.pointed_stalk_hom)
  (d : Derivation K φ.C.field φ.C.field) (S : derivation_data_structure Φ d) (O : ValuationSubring φ.C.field) a b, S.q = φ.q →
  O.toSubring = stalk_image_subring x.sequence_term → nonvanishing_at_points (x.1 ≫ φ.i) Φ.s a → nonvanishing_at_points (x.1 ≫ φ.i) Φ.r b →
    reduction_data_structure_perturbed_var_map_bounds O S.A a ∧ reduction_data_structure_perturbed_var_map_bounds O S.B b

def weighted_family : Prop := smooth_proper_integral_curve.height_comparison_between_forms

structure condition_level_1_ultraproduct_valuation_hierarchy : Prop extends condition_level_9_with_descend

structure condition_level_2_ultraproduct_valuation_hierarchy : Prop extends condition_level_1_ultraproduct_valuation_hierarchy where
  model_bounded_3 : ultraproduct_valuation_hierarchy.model_bounded

structure condition_level_3_ultraproduct_valuation_hierarchy : Prop extends condition_level_2_ultraproduct_valuation_hierarchy where
  measure_minkowski_2 : ultraproduct_valuation_hierarchy.measure_minkowski_constructions

structure condition_level_4_ultraproduct_valuation_hierarchy : Prop extends condition_level_3_ultraproduct_valuation_hierarchy where
  main_estimate_prop : ultraproduct_valuation_hierarchy.main_estimate_property

structure condition_level_5_ultraproduct_valuation_hierarchy : Prop extends condition_level_4_ultraproduct_valuation_hierarchy where
  valuation_membership_2 : ultraproduct_valuation_hierarchy.valuation_membership_via_transcendence

structure condition_level_6_ultraproduct_valuation_hierarchy : Prop extends condition_level_5_ultraproduct_valuation_hierarchy where
  special_inverse_2 : ultraproduct_valuation_hierarchy.special_inverse_set

structure condition_level_7 : Prop extends condition_level_6_ultraproduct_valuation_hierarchy where
  span_cone_pairing : ultraproduct_valuation_hierarchy.good_element_structure_derivation_valuation_approximation

structure condition_level_8_ultraproduct_valuation_hierarchy : Prop extends condition_level_7 where
  bounded_set_height_condition : ultraproduct_valuation_hierarchy.high_rank_index_type

structure condition_level_9 : Prop extends condition_level_8_ultraproduct_valuation_hierarchy where
  integral_element_valuation_bound_valuation_bound_substitution : ultraproduct_valuation_hierarchy.cone_bound_implication_chain

structure prop_level_11_valuation_approximation_hierarchy_2 : Prop extends condition_level_9 where
  valuation_bound_8 : ultraproduct_valuation_hierarchy.genus_bound_with_ratios

structure level1_prop_with_derivation_discriminant : Prop extends prop_level_11_valuation_approximation_hierarchy_2 where
  submodule_weight_bounds_2 : ultraproduct_valuation_hierarchy.submodule_weight_bounds

structure level2_prop_with_ultraproduct_algebraic_closure : Prop extends level1_prop_with_derivation_discriminant where
  ultraprod_alg_closure : ultraproduct_valuation_hierarchy.ultraproduct_algebraic_closure

structure level3_prop_with_derivation_lift_to_limit : Prop extends level2_prop_with_ultraproduct_algebraic_closure where
  derivation_lift : ultraproduct_valuation_hierarchy.derivation_lift_to_limit

structure level4_prop_with_derivation_solution_lifting : Prop extends level3_prop_with_derivation_lift_to_limit where
  derivation_solution_lift : ultraproduct_valuation_hierarchy.derivation_solution_lifting

structure level5_prop_structure : Prop extends level4_prop_with_derivation_solution_lifting where
  entropy_structure_2 : ultraproduct_valuation_hierarchy.entropy_structure

structure level6_prop_structure : Prop extends level5_prop_structure where
  h_factor : ultraproduct_valuation_hierarchy.derivation_factorization_through_transcendental

structure level7_prop_structure : Prop extends level6_prop_structure where
  dual_extension : ultraproduct_valuation_hierarchy.dual_extension_main_theorem

structure prop_level_18 : Prop extends level7_prop_structure where
  valuation_subring_limit_membership_2 : ultraproduct_valuation_hierarchy.valuation_subring_limit_membership

structure level9_prop_structure : Prop extends prop_level_18 where
  h_bounded_height_7 : ultraproduct_valuation_hierarchy.bounded_height_number_field_structure

structure level10_prop_structure : Prop extends level9_prop_structure where
  good_config_one_point_action : ultraproduct_valuation_hierarchy.good_configuration_one_point_action_gl_transform

structure level11_prop_structure : Prop extends level10_prop_structure where
  derivation_bound_4 : ultraproduct_valuation_hierarchy.derivation_valuation_bound_existence

structure level12_prop_structure : Prop extends level11_prop_structure where
  derivation_coefficient_conditions : ultraproduct_valuation_hierarchy.derivation_structure_coefficient_conditions

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
