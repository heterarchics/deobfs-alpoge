import Proofs.galois_height_extension
import Proofs.spec_valuation_integral_scheme

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

set_option linter.unusedVariables false

structure scheme_data_bundle : Prop where
  feasible_set_def : hypothesis_bundle_cocycle_weight_difference
  centre : smooth_proper_integral_curve.special_inverse_set
  sections : divisor_class_properties
  dvr_faltings_data : dvr_uniformizer_and_faltings
  smooth_dim1_prop : smooth_rel_dim1_property
  dedekind_valuation_local_props : curve_valuation_bijection
  field_morphism_lift : intermediate_field_morphism_lifting
  lindelof_match : lindelof_matches_concrete_definition
  lindelof_scaling : lindelof_scaling_identity
  powers : power_lift_condition
  subring_membership_2 : valuation_subring_membership_via_derivation
  separating_polynomial_def : conjecture_main_properties
  standard : transcendental_valuation_structure
  dedekind_val_props_2 : dedekind_valuation_properties
  pushout_preserves : pushout_preserves_transcendence_and_degree
  join_field_ranges : number_field_compositum
  rank : derivation_interpolation_data.frobenius_energy_measure
  cramer : derivation_interpolation_data.cramer_rule_determinant
  resultant_jacobian_embedding : derivation_interpolation_data.coordinate_ring_property
  delta_image_ideal_2 : derivation_interpolation_data.delta_image_ideal_properties

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def weighted_homogeneous_support_condition (W : ValuationSubring K) : Prop := ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ O

structure affine_chart_data_scheme_theoretic_main (B : Subalgebra O K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType O B
  fraction_ring_representation : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)
  upper_range_set_is_closed : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, smooth_proper_integral_curve.Over F W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : O, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, smooth_proper_integral_curve.Over F W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def divisibility_at_point (h : Fin n → K) : Prop :=
  ∀ W, weighted_homogeneous_support_condition O W → (∀ b ∈ B (ch W), d b / θ (ch W) ∈ W.nonunits) → h (ch W) ∈ W.nonunits

structure atlas_condition (ν : ℕ) : Prop where
  patch : ∀ i, affine_chart_data_scheme_theoretic_main O d (B i) (θ i)
  cover : ∀ W, weighted_homogeneous_support_condition O W → (B (ch W) : Set K) ⊆ W
  count : ∀ h : Fin (ν + 1) → Fin n → K, (∀ k i, h k i ∈ B i) →
    ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ divisibility_at_point O d B θ ch (∑ k, a k • h k)

def is_wth_power_form (w : ℕ) (φ : K) : Prop :=
  ∀ W : ValuationSubring K, smooth_proper_integral_curve.Over F W → ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ w

def dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (w : ℕ) {N : ℕ} (G : Fin N → K) : Prop := LinearIndependent F G ∧
  (∀ φ, is_wth_power_form d w φ ↔ φ ∈ Submodule.span F (.range G)) ∧
    ∀ a : Fin N → F, (∀ j, a j ∈ O) ↔ ∀ i, (∑ j, a j • G j) / θ i ^ w ∈ B i

end

def holds_for_all_nontrivial_derivations (p : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ValuationSubring F),
    Derivation F K K → Prop) : Prop := holds_for_all_number_field_extensions_field_extension_valuation fun F K _ _ _ _ => ∀ (O : ValuationSubring F) (d : Derivation F K K),
  O ≠ ⊤ → d ≠ 0 → p O d

def holds_for_all_frame_extensions (p : ∀ {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F dual_algebraic_closure_Q]
    [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] (_ : Frame dual_algebraic_closure_Q K), Derivation F K₀ K₀ → Prop) : Prop :=
  holds_for_all_number_field_extensions_field_extension_valuation fun F K₀ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra F dual_algebraic_closure_Q] [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K]
    [IsScalarTower F K₀ K] [IsScalarTower F dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (X : Frame dual_algebraic_closure_Q K) (d : Derivation F K₀ K₀),
    adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤ → X.x ∈ Set.range (algebraMap K₀ K) →
    (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) → p X d

def dvr_residue_field_finite : Prop := ∀ (F : Type) [Field F] [NumberField F] (O : ValuationSubring F), O ≠ ⊤ →
  IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O)

def derivation_valuation_subring_element : Prop := ∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] (δ : Derivation A B B)
  (φ : B →+* K), Algebra.FiniteType A B → derivation_formally_unramified δ → (∃ b, φ (δ b) ≠ 0) → Function.Injective φ →
    ∀ W : ValuationSubring K, (∀ b, φ b ∈ W) → ∃ u, φ u ≠ 0 ∧ φ (δ u) ≠ 0 ∧ φ u / φ (δ u) ∈ W

def nonzero_derivation_nonvanishing_prime : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  derivation_is_jacobian δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime], Algebra.FormallySmooth A (Localization.AtPrime p) → ∃ b, δ b ∉ p

def bounded_embeddings_linear_dependence_scheme_theoretic_main_2 : Prop := ∀ (κ Y : Type) [Field κ] [PerfectField κ] (k : Y → Type) [∀ y, Field (k y)]
  [∀ y, Algebra κ (k y)] (ν : ℕ), (∀ (Ω : Type) [Field Ω] [Algebra κ Ω], ENat.card (Σ y, k y →ₐ[κ] Ω) ≤ ν) →
    ∀ h : Fin (ν + 1) → ∀ y, k y, ¬LinearIndependent κ h

def norm_degree_bound : Prop := holds_for_all_nontrivial_derivations fun {F K} _ _ _ _ O d => ∀ B θ, affine_chart_data_scheme_theoretic_main O d B θ →
  (∃ W : ValuationSubring K, weighted_homogeneous_support_condition O W ∧ (B : Set K) ⊆ W) →
  ∀ (N : ℕ) (h : Fin N → K), LinearIndependent F h → ∃ c : F, c ≠ 0 ∧ ∀ a : Fin N → F, ∑ j, a j • h j ∈ B →
    ∀ j, c * a j ∈ O

def padic_integrality : Prop := holds_for_all_nontrivial_derivations fun {F K} _ _ _ _ O d => ∀ (n ν : ℕ) (B : Fin n → _) θ ch, atlas_condition O d B θ ch ν →
  ∀ (w N : ℕ) (e : Fin N → K), LinearIndependent F e → (∀ φ, is_wth_power_form d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ G : Fin N → K, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G

def eigenbasis_span_condition : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (N ν : ℕ) (Λ : Submodule O (Fin N → O)),
  (∀ h : Fin (ν + 1) → Fin N → O, ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ ∑ k, a k • h k ∈ Λ) →
    ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧ ∀ j : Fin N, ν ≤ j → γ j ∈ Λ

def valuation_subring_from_radical_ideal : Prop := ∀ (K : Type) [Field K] (B : Subring K) (π : B) (p : Ideal B), IsNoetherianRing B →
  IsFractionRing B K → π ≠ 0 → (Ideal.span {π}).IsRadical → p ∈ (Ideal.span {π}).minimalPrimes →
    ∃ W : ValuationSubring K, (∀ f, f ∈ W ↔ ∃ a s : B, s ∉ p ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ W.nonunits ↔ a ∈ p) ∧
      (∀ f : K, f ≠ 0 → ∃ k : ℤ, W.valuation (f / (π : K) ^ k) = 1) ∧ IsCoatom W

def ring_like_structure_on_relation : Prop := holds_for_all_nontrivial_derivations fun {_ K} _ _ _ _ O d => ∀ B θ, affine_chart_data_scheme_theoretic_main O d B θ → ∃ T : Finset (ValuationSubring K),
  ∀ W ∉ T, weighted_homogeneous_support_condition O W → (B : Set K) ⊆ W → ∀ b ∈ B, ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits

def pullback_context : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F) [IsDiscreteValuationRing O]
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (section_ring_hom t a) = algebraMap F C.field a) ∧ (∀ x f, e f ∈ stalk_image_subring x ↔ f ∈ stalk_image_subring (i x)) ∧
      ∀ y, (∀ a : O, (section_ring_hom t a)⁻¹ ∈ stalk_image_subring y) → y ∈ Set.range i

def affine_open_algebra_construction : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [LocallyOfFiniteType t]
  (i : C.X ⟶ 𝒳) (e : 𝒳.functionField ≃+* C.field) (U : 𝒳.Opens), GeometricallyReduced t →
  (∀ a : O, e (section_ring_hom t a) = algebraMap F C.field a) → (∀ x f, e f ∈ stalk_image_subring x ↔ f ∈ stalk_image_subring (i x)) →
  (∀ y, (∀ a : O, (section_ring_hom t a)⁻¹ ∈ stalk_image_subring y) → y ∈ Set.range i) → IsAffineOpen U → genericPoint 𝒳 ∈ U →
    ∃ B : Subalgebra O C.field, (B : Set C.field) = e '' degree_submodule U ∧ Algebra.FiniteType O B ∧
      IsFractionRing B C.field ∧ (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) ∧
      (∀ h, (∀ W : ValuationSubring C.field, smooth_proper_integral_curve.Over F W → (B : Set C.field) ⊆ W → h ∈ W) →
        ∃ c : O, c ≠ 0 ∧ c • h ∈ B) ∧ ∀ W : ValuationSubring C.field, smooth_proper_integral_curve.Over F W → (B : Set C.field) ⊆ W →
          ∀ z ∈ W, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ W ∧ s * z ∈ B

def finite_derivation_data : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (section_ring_hom t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, derivation_condition_on_open t U θ → ∃ B θ', affine_chart_data_scheme_theoretic_main O d B θ' ∧ (B : Set C.field) = e '' degree_submodule U ∧
        ∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ degree_submodule U, regular_and_invertible y (e.symm (d (e b) / θ'))

def chart_data_matrix_quadratic_forms : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F) (ν : ℕ)
  (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → exists_bounded_formally_smooth_model C O ν →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), atlas_condition O d B θ ch ν

def zero_length_chain_from_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F), O ≠ ⊤ →
  C.has_smooth_proper_model O → exists_bounded_formally_smooth_model C O 0

def transcendental_derivation_structure : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (t : C.field), Transcendental F t →
  ∃ d : Derivation F C.field C.field, d t = 1 ∧ (∀ u, D F _ u = d u • D F _ t) ∧
    (∀ (m : ℕ) φ, φ • omega_tprod F m (D F _ t) ∈ C.submodule_infimum_outside_set ∅ m ↔ is_wth_power_form d m φ) ∧ (∀ φ, φ • D F _ t ∈ C.triple_from_pair ↔ is_wth_power_form d 1 φ) ∧
    ∀ (m : ℕ) φ v, valuation_subring_condition_field_extension_valuation (φ • omega_tprod F m (D F _ t)) v → ∀ W : ValuationSubring C.field,
      (∀ a, algebraMap F _ a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def galois_automorphisms_alg_closure : Prop := holds_for_all_frame_extensions fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => (∃ ρ : (dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) →* (K ≃+* K),
    (∀ γ c, ρ γ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (γ c)) ∧ ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a) ∧
  (∀ φ : K, (∀ j : K ≃+* K, (∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) → j φ = φ) →
    φ ∈ Set.range (algebraMap K₀ K)) ∧
  ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → LinearIndependent dual_algebraic_closure_Q (algebraMap K₀ K ∘ e)

def frame_membership_condition : Prop := holds_for_all_frame_extensions fun {_ K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (w : ℕ) φ,
  is_wth_power_form d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0

def frame_span_and_basis_condition : Prop := holds_for_all_frame_extensions fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ w : ℕ,
  X.R w 0 = Submodule.span dual_algebraic_closure_Q (algebraMap K₀ K '' {φ | is_wth_power_form d w φ}) ∧ finrank dual_algebraic_closure_Q (X.R 1 0) = genus_2 dual_algebraic_closure_Q K ∧
    (2 ≤ w → 2 ≤ genus_2 dual_algebraic_closure_Q K → ∃ e : Fin (dim (genus_2 dual_algebraic_closure_Q K) w) → K₀, LinearIndependent F e ∧
      ∀ φ, is_wth_power_form d w φ ↔ φ ∈ Submodule.span F (.range e))

def valuation_subring_extension_scheme_theoretic_main : Prop := ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] (K' : Subfield K) (W : ValuationSubring K')
  (v : AbsoluteValue dual_algebraic_closure_Q ℝ), adjoin dual_algebraic_closure_Q (K' : Set K) = ⊤ → IsNonarchimedean v →
  (∀ a h, (⟨algebraMap dual_algebraic_closure_Q K a, h⟩ : K') ∈ W ↔ v a ≤ 1) → ∃ V, valuation_subring_iff_abs_val_le_one V v ∧ ∀ f : K', (f : K) ∈ V ↔ f ∈ W

def frame_divisibility_bound : Prop := holds_for_all_frame_extensions fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F) (n : ℕ) (B : Fin n → _) θ,
  O ≠ ⊤ → (∀ i, affine_chart_data_scheme_theoretic_main O d (B i) (θ i)) → ∀ (w N : ℕ) (G : Fin N → K₀), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G →
  ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, (∀ a : F, v (up a) ≤ 1 ↔ a ∈ O) → ∀ (a : Fin N → dual_algebraic_closure_Q) (U : Finset K), (∀ j, v (a j) ≤ 1) →
    (∃ j, v (a j) = 1) → ∃ V, valuation_subring_iff_abs_val_le_one V v ∧ ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • algebraMap K₀ K (G j) ∈ V

def frame_transfer_condition : Prop := holds_for_all_frame_extensions fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : integral_data F K n') (l : FinitePlace F)
  (O : ValuationSubring F) (n ν : ℕ) (B : Fin n → _) θ ch, 2 ≤ genus_2 dual_algebraic_closure_Q K → (∀ a, a ∈ O ↔ l a ≤ 1) →
  (∀ y, C.is_fixed F y ↔ y ∈ Set.range (algebraMap K₀ K)) → atlas_condition O d B θ ch ν → special_place_condition C X (genus_2 dual_algebraic_closure_Q K) l ν

def frame_integral_bound : Prop := holds_for_all_frame_extensions fun {F K₀ K} _ _ _ _ _ _ _ _ X _ => ∀ (σ : dual_algebraic_closure_Q →+* ℂ) (m i : ℕ) (φ t : K₀)
  (q p : Polynomial dual_algebraic_closure_Q), 2 ≤ m → 0 < i → algebraMap K₀ K t = X.x → Polynomial.aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) p =
    Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      lindelof_integral (σ.comp (algebraMap F dual_algebraic_closure_Q)) m φ t

def frame_integral_criterion : Prop := holds_for_all_frame_extensions fun {E K₁ K} _ _ _ _ _ _ _ _ X _ => ∀ (F : Type) [Field F] [Algebra F dual_algebraic_closure_Q] (n : ℕ)
  (C : integral_data F K n) (σ : dual_algebraic_closure_Q →+* ℂ) (m : ℕ) (φ t : K₁), 2 ≤ m → algebraMap K₁ K t = X.x →
  (∀ y, C.is_fixed F y → y ∈ Set.range (algebraMap K₁ K)) → lindelof_integral (σ.comp (algebraMap E dual_algebraic_closure_Q)) m φ t ≤ 1 →
    trace_integral_bound C X σ m (algebraMap K₁ K φ)

def frame_height_bound_existence : Prop := holds_for_all_frame_extensions fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (z : Fin 2 → K₀)
  (G : MvPolynomial (Fin 2) F), quadratic_extension_data n z G →
  ∃ C : integral_data F K n, finrank ℚ F * C.H ≤ sum_log_height_coefficients G ∧ 0 ≤ C.H ∧ (∀ y, C.is_fixed F y ↔ y ∈ Set.range (algebraMap K₀ K)) ∧
    ∀ (E : Type) [Field E] [Algebra E dual_algebraic_closure_Q], ∀ y ∈ Subfield.closure
      (Set.range (algebraMap K₀ K) ∪ Set.range fun a : E => algebraMap dual_algebraic_closure_Q K (up a)), C.is_fixed E y

def transcendental_derivative_proportionality : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : smooth_proper_integral_curve E) (m : ℕ) (t t' : C.field), 0 < m →
  Transcendental E t → Transcendental E t' → ∃ c : C.field, c ≠ 0 ∧ ∀ s,
    s • omega_tprod E m (D E _ t) = (s * c) • omega_tprod E m (D E _ t') ∧ ∀ σ, C.top_val σ m s t = lindelof_integral σ m (s * c) t'

def dynamical_system_data : Prop := ∀ (F E K₀ K₁ : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K₀] [Field K₁]
  [Algebra F E] [Algebra F K₀] [Algebra E K₁] (i : K₀ →+* K₁) (t : K₀) (d₀ : Derivation F K₀ K₀)
  (d₁ : Derivation E K₁ K₁), purely_transcendental F K₀ → purely_transcendental E K₁ →
  (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) → adjoin E (Set.range i) = ⊤ → d₀ t = 1 →
  d₁ (i t) = 1 → ∃ (K : Type) (_ : Field K) (_ : Algebra F dual_algebraic_closure_Q) (_ : Algebra E dual_algebraic_closure_Q) (_ : Algebra dual_algebraic_closure_Q K)
    (_ : Algebra K₀ K) (_ : Algebra K₁ K) (_ : Algebra F K) (_ : Algebra E K) (_ : IsScalarTower F K₀ K)
    (_ : IsScalarTower F dual_algebraic_closure_Q K) (_ : IsScalarTower E K₁ K) (_ : IsScalarTower E dual_algebraic_closure_Q K) (_ : alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K)
    (X : Frame dual_algebraic_closure_Q K), (∀ a : F, up (algebraMap F E a) = up a) ∧ (∀ a, algebraMap K₁ K (i a) = algebraMap K₀ K a) ∧
      adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤ ∧ X.x = algebraMap K₀ K t ∧
      (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d₀ a)) ∧ ∀ a, X.D (algebraMap K₁ K a) = algebraMap K₁ K (d₁ a)

def scheme_valuation_factorization_proposition : Prop := dvr_residue_field_finite
def scheme_data_implies_valuation_subring_element : Prop := scheme_data_bundle → derivation_valuation_subring_element
def scheme_data_implies_nonvanishing_prime : Prop := scheme_data_bundle → nonzero_derivation_nonvanishing_prime
def scheme_bounded_embeddings_linear_dependence : Prop := bounded_embeddings_linear_dependence_scheme_theoretic_main_2
def height_house_integral : Prop := scheme_data_bundle → dvr_residue_field_finite → norm_degree_bound
def prop_a1_implication_chain : Prop := dvr_residue_field_finite → norm_degree_bound → padic_integrality
def scheme_eigenbasis_span_condition : Prop := eigenbasis_span_condition
def scheme_infinite_set_ideal_approximation : Prop := valuation_subring_from_radical_ideal
def scheme_prop_c : Prop := dvr_residue_field_finite → valuation_subring_from_radical_ideal → ring_like_structure_on_relation
def lattice_axioms_implies_separating_functionals : Prop := pullback_context
def scheme_prop_e : Prop := scheme_data_bundle → affine_open_algebra_construction
def scheme_prop_f : Prop := scheme_data_bundle → dvr_residue_field_finite → derivation_valuation_subring_element → nonzero_derivation_nonvanishing_prime → pullback_context → affine_open_algebra_construction → finite_derivation_data
def scheme_prop_g : Prop := scheme_data_bundle → dvr_residue_field_finite → bounded_embeddings_linear_dependence_scheme_theoretic_main_2 → finite_derivation_data → chart_data_matrix_quadratic_forms
def scheme_prop_h : Prop := scheme_data_bundle → dvr_residue_field_finite → zero_length_chain_from_property
def scheme_prop_i : Prop := scheme_data_bundle → transcendental_derivation_structure
def scheme_prop_j : Prop := scheme_data_bundle → galois_automorphisms_alg_closure
def scheme_prop_k : Prop := conjecture_bundle_reduced_basis_valuation → scheme_data_bundle → frame_membership_condition
def scheme_prop_l : Prop := conjecture_bundle_reduced_basis_valuation → galois_automorphisms_alg_closure → frame_membership_condition → frame_span_and_basis_condition
def scheme_prop_m_valuation_subring_extension : Prop := valuation_subring_extension_scheme_theoretic_main
def scheme_prop_n : Prop := dvr_residue_field_finite → valuation_subring_from_radical_ideal → galois_automorphisms_alg_closure → valuation_subring_extension_scheme_theoretic_main → frame_divisibility_bound
def scheme_prop_o : Prop := dvr_residue_field_finite → padic_integrality → eigenbasis_span_condition → ring_like_structure_on_relation → frame_span_and_basis_condition → frame_divisibility_bound → frame_transfer_condition
def scheme_prop_p_2 : Prop := scheme_data_bundle → frame_integral_bound
def scheme_prop_a_frame_integral_criterion : Prop := conjecture_bundle_reduced_basis_valuation → scheme_data_bundle → frame_integral_bound → frame_integral_criterion
def scheme_prop_b_galois_to_frame_height : Prop := galois_automorphisms_alg_closure → frame_height_bound_existence
def scheme_prop_c_scheme_to_transcendental_derivative : Prop := scheme_data_bundle → transcendental_derivative_proportionality
def lattice_axioms_implies_hyperfilter_extension : Prop := conjecture_bundle_reduced_basis_valuation → scheme_data_bundle → dynamical_system_data
def weight_exponent_support_bounds : Prop := scheme_data_bundle → chart_data_matrix_quadratic_forms → zero_length_chain_from_property → transcendental_derivation_structure → galois_automorphisms_alg_closure → frame_span_and_basis_condition → frame_transfer_condition → frame_integral_criterion → frame_height_bound_existence →
  transcendental_derivative_proportionality → dynamical_system_data → (∀ g, 2 ≤ g → uniform_height_bound_conjecture_field_extension_valuation g) → main_height_bound_scheme_height_bounds → mordell_weil_main_estimate_scheme_height_bounds_3

end bounded_height_framework.scheme_height_bounds.Scheme
