module
public import Proofs.valuation_comap_extension
public import Proofs.locally_quasi_finite_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain smooth_frame_approximation_height_bounds Dual Matrix
open scoped NNReal ENNReal

def prime_avoids_spec_image {K Ω : Type} [Field K] [Field Ω] {A : geometrically_integral_proper_over_spec K} {i : K →+* Ω} (P : A.morphism_group i)
    (χ : A.functionField_abelian_scheme_morphisms →+* Ω) : Prop := (Additive.toMul P).left =
  Spec.map (CommRingCat.ofHom χ) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)

def exists_prime_avoiding_iterated_hom {K : Type} [Field K] (A : geometrically_integral_proper_over_spec K) (n : ℕ) (φ : A.functionField_abelian_scheme_morphisms →ₐ[K] A.functionField_abelian_scheme_morphisms) : Prop :=
  ∃ P : A.morphism_group (algebraMap K A.functionField_abelian_scheme_morphisms), prime_avoids_spec_image P (RingHom.id _) ∧ prime_avoids_spec_image (n • P) (φ : _ →+* _)

def splitting_condition_valuation_independence_main_theorems {K F : Type} [Field K] [Field F] [Algebra dual_algebraic_closure_Q F] (A : geometrically_integral_proper_over_spec K) (a : K →+* dual_algebraic_closure_Q)
    (ψ : A.functionField_abelian_scheme_morphisms →+* F) (g : ℕ) : Prop :=
  (∃ (Φ : Type) (_ : Field Φ) (_ : Algebra dual_algebraic_closure_Q Φ) (i₁ i₂ μ : F →ₐ[dual_algebraic_closure_Q] Φ)
    (P Q : A.morphism_group ((algebraMap dual_algebraic_closure_Q Φ).comp a)) (φ : Φ) (x : Fin (g + g) → Φ), dual_algebra_compatibility i₁ i₂ ∧ preserves_linear_independence_valuation_independence_main_theorems μ i₂ ∧
    prime_avoids_spec_image P ((i₁ : F →+* Φ).comp ψ) ∧ prime_avoids_spec_image Q ((i₂ : F →+* Φ).comp ψ) ∧
    prime_avoids_spec_image (P + Q) ((μ : F →+* Φ).comp ψ) ∧ dual_height_scaling_characterization φ x) ∧
  ∃ (ι : F →ₐ[dual_algebraic_closure_Q] F) (P : A.morphism_group ((algebraMap dual_algebraic_closure_Q F).comp a)), prime_avoids_spec_image P ψ ∧
    prime_avoids_spec_image (-P) ((ι : F →+* F).comp ψ)

def additive_point_functor.group_action_scaling_property {K F : Type} [Field K] [Field F] [Algebra dual_algebraic_closure_Q F] (G : additive_point_functor F) (A : geometrically_integral_proper_over_spec K)
    (ψ : A.functionField_abelian_scheme_morphisms →+* F) : Prop := ∀ (n : ℕ) φ (ν : F →ₐ[dual_algebraic_closure_Q] F), exists_prime_avoiding_iterated_hom A n φ → (∀ y, ν (ψ y) = ψ (φ y)) →
  G.pt ν = n • G.pt (AlgHom.id dual_algebraic_closure_Q F)

structure specialization_data_valuation_independence_main_theorems [Algebra dual_algebraic_closure_Q ℂ] {K E F : Type} [Field K] [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F]
    {g M : ℕ} {A : geometrically_integral_proper_over_spec K} {a : K →+* dual_algebraic_closure_Q} (u : (Fin g → ℂ) →+ A.morphism_group ((algebraMap dual_algebraic_closure_Q ℂ).comp a))
    (τ : Matrix (Fin g) (Fin g) ℂ) (x : derivation_rank_kernel_structure g M → E) (ψ : A.functionField_abelian_scheme_morphisms →+* F) (j : F →ₐ[dual_algebraic_closure_Q] E) :
    Prop where
  closure : proper_flat_pullback_cover_structure a ψ
  back : Nonempty (E →ₐ[dual_algebraic_closure_Q] F)
  point : ∀ z ev, theta_evaluation_condition τ x z ev → prime_avoids_spec_image (u z) (((ev.comp j : F →ₐ[dual_algebraic_closure_Q] ℂ) : F →+* ℂ).comp ψ)

def prime_extension_uniqueness : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] (A : geometrically_integral_proper_over_spec K) (i : K →+* Ω),
  (∀ χ : A.functionField_abelian_scheme_morphisms →+* Ω, χ.comp (algebraMap K _) = i → ∃! P : A.morphism_group i, prime_avoids_spec_image P χ) ∧
  (∀ (P : A.morphism_group i) χ, prime_avoids_spec_image P χ → χ.comp (algebraMap K _) = i ∧ ∀ χ', prime_avoids_spec_image P χ' → χ' = χ) ∧
  (∀ P : A.morphism_group i, (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ χ, prime_avoids_spec_image P χ) ∧
  ∀ (Ω' : Type) [Field Ω'] (l : Ω →+* Ω') (i' : K →+* Ω') (h : l.comp i = i'), Function.Injective (A.morphism_group_map l h) ∧
    ∀ (P : A.morphism_group i) χ, prime_avoids_spec_image P χ → prime_avoids_spec_image (A.morphism_group_map l h P) (l.comp χ)

def injective_map_has_periodic_point : Prop := ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X]
  [T0Space X] [Nonempty X] (f : X → X), Continuous f → topologicalKrullDim X < ⊤ → (∀ x y, x ⤳ y → f x = f y → x = y) →
    ∃ (x : X) (m : ℕ), 0 < m ∧ f^[m] x = x ∧ ∀ y, y ⤳ x → y = x

def spec_stalk_naturality : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : geometrically_integral_proper_over_spec K) (𝒩 : smooth_model_structure A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (z : 𝒩.left), (𝒩.hom z).asIdeal = w.asIdeal →
  (∀ y, y ⤳ z → 𝒩.hom y = 𝒩.hom z → y = z) → ∃ O : Subalgebra (𝓞 K) A.functionField_abelian_scheme_morphisms, 𝒩.germ_image_set z = O ∧
    is_adic_ring_condition K O ∧ ∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1

def iterated_avoidance_with_valuation : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : geometrically_integral_proper_over_spec K) (𝒩 : smooth_model_structure A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → locally_quasi_finite_condition 𝒩 → ∃ (z : 𝒩.left) (O : Subalgebra (𝓞 K) A.functionField_abelian_scheme_morphisms)
    (m : ℕ) (φ : A.functionField_abelian_scheme_morphisms →ₐ[K] A.functionField_abelian_scheme_morphisms), 0 < m ∧ 𝒩.germ_image_set z = O ∧ is_adic_ring_condition K O ∧
      (∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1) ∧ exists_prime_avoiding_iterated_hom A (n ^ m) φ ∧ ∀ x, φ x ∈ O ↔ x ∈ O

def valuation_approximation_property_valuation_independence_main_theorems : Prop := number_field_forall fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : ultrametric_data) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (v : Valuation F ℝ≥0), s.good_bound_structure_ackermann_iterate_bounds_3 a w → triple_valuation_structure w O T → dual_algebraic_independent_finite_adjoin L T →
    (∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c) → (∀ x, x ∈ O ↔ v (ψ x) ≤ 1) → dual_place_compatibility s v ∧ base_change_fiber_data v (ψ ∘ T)

def automorphism_valuation_fixed_point : Prop := number_field_forall fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : ultrametric_data) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (φ : K →ₐ[L] K), s.good_bound_structure_ackermann_iterate_bounds_3 a w → triple_valuation_structure w O T → dual_algebraic_independent_finite_adjoin L T → (∀ x, φ x ∈ O ↔ x ∈ O) →
    ∃ (ν : F →ₐ[dual_algebraic_closure_Q] F) (v : Valuation F ℝ≥0) (j : ℕ), (∀ y, ν (ψ y) = ψ (φ y)) ∧ 0 < j ∧ edge_point v (ν ^ j) = v ∧
      dual_place_compatibility s v ∧ base_change_fiber_data v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def is_convex_comb_tag : Prop := torsion_implies_property_scheme fun g M _ τ E _ _ x => ∀ (K : Type) [Field K] [NumberField K]
  (A : geometrically_integral_proper_over_spec K) (a : K →+* dual_algebraic_closure_Q) (m : ℕ) u, dense_kernel_structure A a τ m u → m ∣ M →
    ∃ (F : Type) (_ : Field F) (_ : Algebra dual_algebraic_closure_Q F) (ψ : A.functionField_abelian_scheme_morphisms →+* F) (j : F →ₐ[dual_algebraic_closure_Q] E),
      specialization_data_valuation_independence_main_theorems (g := g) u τ x ψ j

def block_matrix_property_preserved : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), is_admissible_theta τ →
  is_admissible_theta (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ))

def field_extension_with_embeddings : Prop := torsion_implies_property_scheme fun g _ _ _ E _ _ _ => 0 < g → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra dual_algebraic_closure_Q Φ)
  (i₁ i₂ : E →ₐ[dual_algebraic_closure_Q] Φ) (φ : Φ) (x : Fin (g + g) → Φ), dual_algebra_compatibility i₁ i₂ ∧ dual_height_scaling_characterization φ x

def prop_congruence_to_bound : Prop := torsion_implies_property_scheme fun g _ _ τ E _ _ x => ∀ (K F : Type) [Field K] [NumberField K] [Field F]
  [Algebra dual_algebraic_closure_Q F] (A : geometrically_integral_proper_over_spec K) (a : K →+* dual_algebraic_closure_Q) u (ψ : A.functionField_abelian_scheme_morphisms →+* F) (j : F →ₐ[dual_algebraic_closure_Q] E), 0 < g →
    specialization_data_valuation_independence_main_theorems (a := a) u τ x ψ j → splitting_condition_valuation_independence_main_theorems A a ψ g

def prop_bound_to_galois_point : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra dual_algebraic_closure_Q F] (A : geometrically_integral_proper_over_spec K) (a : K →+* dual_algebraic_closure_Q)
  (ψ : A.functionField_abelian_scheme_morphisms →+* F) (g : ℕ), proper_flat_pullback_cover_structure a ψ → splitting_condition_valuation_independence_main_theorems A a ψ g → ∃ G : additive_point_functor F, G.group_action_scaling_property A ψ

def quotient_map_properties : Prop := universal_quantifier_over_fields fun F _ _ G _ g => ∀ (φ : F) (x : Fin g → F) (Φ : Type) [Field Φ] [Algebra dual_algebraic_closure_Q Φ]
  (i₁ i₂ : F →ₐ[dual_algebraic_closure_Q] Φ) (φ' : Φ) (x' : Fin (g + g) → Φ), is_integral_over_adjoin φ x → dual_algebra_compatibility i₁ i₂ → dual_height_scaling_characterization φ' x' →
    G.nondegenerate_pairing_condition φ x

def prop_forall_dimension (P : ∀ (K : IntermediateField ℚ dual_algebraic_closure_Q) [NumberField K] (A : geometrically_integral_proper_over_spec K),
    transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ dual_algebraic_closure_Q) [NumberField K] (A : geometrically_integral_proper_over_spec K) m, m.place_good_condition → P K A m

def extends_concentration_data : Prop := prop_forall_dimension fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra dual_algebraic_closure_Q F)
  (ψ : A.functionField_abelian_scheme_morphisms →+* F) (G : additive_point_functor F), proper_flat_pullback_cover_structure (algebraMap K dual_algebraic_closure_Q) ψ ∧
    lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.nondegenerate_pairing_condition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.group_action_scaling_property A ψ

def prop_height_bound_alternative : Prop := ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (s : ultrametric_data) (g : ℕ) (φ : F) (x : Fin g → F),
  (∀ v t, dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t → differential_form_generated_by dual_algebraic_closure_Q {y | v y ≤ 1} (eval_2 dual_algebraic_closure_Q φ x) → t ≤ 1) ∧
  (lattice_matrix_approximation φ x → ∃ n : ℕ, 0 < n ∧ ∀ s' : ultrametric_data, s'.v n * dual_supremum_level s' φ x ≤ 1)

def weak_weight_structure {K F : Type} [Field K] [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} (a : K →+* dual_algebraic_closure_Q) (𝔞 : Set K) (φ : F)
    (x : Fin g → F) : Prop := ∀ c ∈ 𝔞, ∀ s : ultrametric_data, s.v (a c) * dual_supremum_level s φ x ≤ 1

def prop_dim_wise_ideal_bound : Prop := prop_forall_dimension fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra dual_algebraic_closure_Q F)
  (ψ : A.functionField_abelian_scheme_morphisms →+* F), proper_flat_pullback_cover_structure (algebraMap K dual_algebraic_closure_Q) ψ ∧ lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ 𝒩 : smooth_model_structure A (𝓞 K), locally_quasi_finite_condition 𝒩 ∨ IsProper 𝒩.hom → weak_weight_structure (algebraMap K dual_algebraic_closure_Q)
      (𝒩.coeff_submodule (m.canonical_kahler_generator K A.functionField_abelian_scheme_morphisms)) (ψ m.coeff) fun j => ψ (m.coord j)

def integrality_criterion_valuation : Prop := number_field_forall fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g),
  lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) → ∃ c ∈ integral_form_conductor_set L (𝓞 L) (m.canonical_kahler_generator L K), c ≠ 0

def prop_ideal_height_to_bound : Prop := number_field_forall fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g)
  (𝔞 : Submodule (𝓞 L) L) (H : ℝ), 𝔞 ≠ ⊥ → weak_weight_structure a 𝔞 (ψ m.coeff) (fun j => ψ (m.coord j)) → height_bound_property_smooth_frame_approximation_height_bounds m H →
    height_bound_condition_smooth_frame_approximation_height_bounds m (𝔞 : Set L) H

def prop_bound_to_height_condition : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g)
  (𝔞 : Set L) (H : ℝ), nonzero_conductor_element m → (∃ c ∈ integral_form_conductor_set L (𝓞 L) (m.canonical_kahler_generator L K), c ≠ 0) →
    integral_form_conductor_set L (𝓞 L) (m.canonical_kahler_generator L K) ⊆ 𝔞 → height_bound_condition_smooth_frame_approximation_height_bounds m 𝔞 H → height_bound_property_smooth_frame_approximation_height_bounds m H

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
