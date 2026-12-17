import Proofs.theta_series_quadratic_forms

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace F
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (integral_nullstellensatz : Set A → Prop)
def ring_like_structure_on_relation (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
def is_irreducible_component_matrix_quadratic_form_bounds (W : Set A) : Prop :=
  ring_like_structure_on_relation X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chainable_subsets (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chainable_subsets X 𝓕 W)
def negative_inner_sum (W : Set A) : ℤ := (sInf {n | ∃ S, integral_nullstellensatz S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def is_maximal_by_defect (V W : Set A) : Prop := is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 W' → W ⊂ W' → W' ⊆ V → negative_inner_sum X 𝓕 integral_nullstellensatz W < negative_inner_sum X 𝓕 integral_nullstellensatz W'
def defect_condition (S V W : Set A) : Prop :=
  ∃ T, integral_nullstellensatz T ∧ T ⊆ S ∧ Maximal (fun Y => is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def finite_witness_set : Prop := ∀ V, is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 V → {W | is_maximal_by_defect X 𝓕 integral_nullstellensatz V W}.Finite
def finite_critical_cover_matrix_quadratic_form_bounds : Prop :=
  ∀ S V, integral_nullstellensatz S → is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, defect_condition X 𝓕 integral_nullstellensatz S V Q) ∧ ∀ W, defect_condition X 𝓕 integral_nullstellensatz S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def least_witness_exists : Prop := (∀ S, integral_nullstellensatz S → is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 S) ∧
  ∀ W, is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 W → ∃ S, IsLeast {S | integral_nullstellensatz S ∧ W ⊆ S} S
structure filter_structure_irreducible_component_dimension_3 : Prop where
  empty : ring_like_structure_on_relation X 𝓕 ∅
  union : ∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation X 𝓕 (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, ring_like_structure_on_relation X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  bdd : BddAbove (chainable_subsets X 𝓕 X)
structure simulation (R : A → A → Prop) : Prop where
  mem : ∀ τ τ', R τ τ' → τ ∈ X ∧ τ' ∈ X
  left : ∀ τ ∈ X, ∃ τ', R τ τ'
  right : ∀ τ' ∈ X, ∃ τ, R τ τ'
  fwd : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
  bwd : ∀ f' ∈ 𝓕, ∃ f ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
def mapped_sub (R : A → A → Prop) (W : Set A) : Set A := {τ' | ∃ τ ∈ W, R τ τ'}
def saturation_2 {G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}
end

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def homogeneous_poly_eval_set_irreducible_component_dimension_3 (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}
abbrev teichmuller_rep_eval : Set (A → ℂ) := homogeneous_poly_eval_set_irreducible_component_dimension_3 θ Set.univ
structure generating_tuple_data (𝒯 : Finset (Finset κ)) : Prop where
  ne : ∀ τ ∈ X, θ τ ≠ 0
  finset_sum_zf : ∀ τ ∈ X, ∃ T ∈ 𝒯, ∏ i ∈ T, θ τ i ≠ 0
  image : ∀ x : κ → ℂ, x ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) →
      ∃ τ ∈ X, sieve_parameter_conditions (θ τ) x
def onepoint_embedding_zmodp_to_k (c₀ : κ) (τ : A) (c : κ) : ℂ := θ τ c / θ τ c₀
def vanishing_ideal_of_normalized (c₀ : κ) (W : Set A) : Ideal (MvPolynomial κ ℂ) := vanishingIdeal ℂ (onepoint_embedding_zmodp_to_k θ c₀ '' {τ ∈ W | θ τ c₀ ≠ 0})
def common_zero_set_of_ideal (P : Ideal (MvPolynomial κ ℂ)) : Set A :=
  {τ ∈ X | ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0}
def implies_loc (K : Set ℂ) (p : A) : Set A := {τ ∈ X | ∀ f ∈ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K, f p = 0 → f τ = 0}
def homogeneous_span_condition (K : Set ℂ) (W : Set A) : Prop := ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
  (∀ τ ∈ W, eval (θ τ) P = 0) → P ∈ Submodule.span ℂ
    {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧ ∀ τ ∈ W, eval (θ τ) Q = 0}
def frobenius_data_unitary_approximation_setup (σ : ℂ ≃+* ℂ) (p p' : A) : Prop := p ∈ X ∧ p' ∈ X ∧ sieve_parameter_conditions (fun i => σ (θ p i)) (θ p')
def level_relation (sp : A → Set A) (V : Set A) (p : A) : Prop := ∃ W, is_irreducible_component_matrix_quadratic_form_bounds X (teichmuller_rep_eval θ) W ∧ p ∈ W ∧ W ⊆ V ∧
  1 ≤ dim X (teichmuller_rep_eval θ) W ∧ ∀ τ ∈ W, dim X (teichmuller_rep_eval θ) (sp τ) ≤ dim X (teichmuller_rep_eval θ) (sp p) + dim X (teichmuller_rep_eval θ) W
end
def algebraic_closure_subfield_irreducible_component_dimension_3 : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def bounded_field_degree {κ : Type} (E : Subfield ℂ) (d : ℕ) (x : κ → ℂ) : Prop :=
  ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ Module.finrank E L ≤ d ∧ ∀ c₀ c, x c / x c₀ ∈ L
def faithful_variable_substitution {κ : Type} {r : ℕ} (P : Ideal (MvPolynomial κ ℂ)) (j : Fin r → κ) : Prop :=
  ∀ R : MvPolynomial (Fin r) ℂ, rename j R ∈ P → R = 0
def max_faithful_substitution_rank {κ : Type} (P : Ideal (MvPolynomial κ ℂ)) : ℕ := sSup {r | ∃ j : Fin r → κ, faithful_variable_substitution P j}
def coefficient_vanishing_ideal {κ : Type} (K : Set ℂ) (x : κ → ℂ) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span {P | (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}
section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (integral_nullstellensatz : Set A → Prop) (sp : A → Set A) (low_rank_decomposition_circuit_complexity_encoding_3 : Set A → ℕ → Prop)
structure Spec (ζ : ℂ) : Prop where
  top : integral_nullstellensatz X
  sub : ∀ S, integral_nullstellensatz S → is_irreducible_component_matrix_quadratic_form_bounds X (teichmuller_rep_eval θ) S ∧ homogeneous_span_condition θ algebraic_closure_subfield_irreducible_component_dimension_3 S
  least : ∀ p ∈ X, IsLeast {S | integral_nullstellensatz S ∧ p ∈ S} (sp p)
  gal_action_on_points : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ X, ∃ p', frobenius_data_unitary_approximation_setup X θ σ p p' ∧ dim X (teichmuller_rep_eval θ) (sp p') = dim X (teichmuller_rep_eval θ) (sp p)
  fin : ∀ N, {S | integral_nullstellensatz S ∧ low_rank_decomposition_circuit_complexity_encoding_3 S N}.Finite
def polynomial_bounded_degree_condition (E : Subfield ℂ) : Prop :=
  ∃ c k : ℕ, ∀ d : ℕ, ∀ p ∈ X, bounded_field_degree E d (θ p) → ∃ N ≤ c * d ^ k, low_rank_decomposition_circuit_complexity_encoding_3 (sp p) N
def orbit_height_growth : Prop := ∀ V, ring_like_structure_on_relation X (teichmuller_rep_eval θ) V → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (r T : ℕ) (S : Finset A), 1 ≤ T →
  (∀ p ∈ S, p ∈ V ∧ dim X (teichmuller_rep_eval θ) (sp p) = r ∧ ∃ N ≤ T, low_rank_decomposition_circuit_complexity_encoding_3 (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, sieve_parameter_conditions (θ p) (θ q) → p = q) → C * (T : ℝ) ^ ε < S.card → ∃ p ∈ S, level_relation X θ sp V p
end

theorem eq_under_morphism_irreducible_component_dimension_3_2 (𝓕 : Set (tree_truncation_data g → ℂ)) : matrix_quadratic_form_bounds.ring_like_structure_on_relation 𝓕 = ring_like_structure_on_relation (set_of_positive_definite_symmetric g) 𝓕 := rfl
theorem eq_under_morphism_irreducible_component_dimension_3_3 (𝓕 : Set (tree_truncation_data g → ℂ)) : matrix_quadratic_form_bounds.is_irreducible_component_matrix_quadratic_form_bounds 𝓕 = is_irreducible_component_matrix_quadratic_form_bounds (set_of_positive_definite_symmetric g) 𝓕 := rfl
theorem eq_under_morphism_irreducible_component_dimension_3_4 (𝓕 : Set (tree_truncation_data g → ℂ)) : matrix_quadratic_form_bounds.chainable_subsets 𝓕 = chainable_subsets (set_of_positive_definite_symmetric g) 𝓕 := rfl
theorem dim_eq_under_morphism (𝓕 : Set (tree_truncation_data g → ℂ)) : matrix_quadratic_form_bounds.dim 𝓕 = dim (set_of_positive_definite_symmetric g) 𝓕 := rfl
theorem eq_under_morphism_irreducible_component_dimension_3_5 (𝓕 : Set (tree_truncation_data g → ℂ)) (Γ : Subgroup (multiplicative_submultiplicative g)) :
    matrix_quadratic_form_bounds.finite_witness_set 𝓕 Γ = finite_witness_set (set_of_positive_definite_symmetric g) 𝓕 (schneider_transcendence_height Γ) := rfl
theorem eq_under_morphism_irreducible_component_dimension_3_6 (𝓕 : Set (tree_truncation_data g → ℂ)) (Γ : Subgroup (multiplicative_submultiplicative g)) :
    matrix_quadratic_form_bounds.finite_critical_cover_matrix_quadratic_form_bounds 𝓕 Γ = finite_critical_cover_matrix_quadratic_form_bounds (set_of_positive_definite_symmetric g) 𝓕 (schneider_transcendence_height Γ) := rfl
theorem eq_composition_irreducible_component_dimension_3 (M : ℕ) : (unrestricted_homogeneous_eval_set M : Set (tree_truncation_data g → ℂ)) = teichmuller_rep_eval (rational_theta_series M) := rfl
theorem group_action_image_eq_comap_instance (Γ : Subgroup (multiplicative_submultiplicative g)) : orbit_action Γ = saturation_2 (fun γ : multiplicative_submultiplicative g => base_tag_true γ.1) Γ := rfl
theorem invariant_ring_degree_compatibility (E : Subfield ℂ) (M d : ℕ) (τ : tree_truncation_data g) : matrix_quadratic_form_bounds.bounded_field_degree E M d τ = bounded_field_degree E d (rational_theta_series M τ) := rfl

def nonzero_divisor_lifting_property : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] [IsDomain R] [Algebra B R] [Algebra.FiniteType B R],
  Function.Injective (algebraMap B R) → ∀ h : R, h ≠ 0 → ∃ D : B, D ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
      ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ∀ b, ψ (algebraMap B R b) = φ b
def smoothness_of_lifted_maps : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime →
  (∀ r, r ≤ max_faithful_substitution_rank P ↔ ∃ j : Fin r → κ, faithful_variable_substitution P j) ∧ max_faithful_substitution_rank P ≤ Fintype.card κ ∧
  (∀ P', P'.IsPrime → P < P' → max_faithful_substitution_rank P' < max_faithful_substitution_rank P) ∧
  ∀ h ∉ P, ∀ r, max_faithful_substitution_rank P = r + 1 → ∃ P', P'.IsPrime ∧ P < P' ∧ h ∉ P' ∧ max_faithful_substitution_rank P' = r
def vanishing_ideal_properties : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ),
  (IsAlgClosed K → (coefficient_vanishing_ideal K x).IsPrime) ∧
  (∀ Q ∈ coefficient_vanishing_ideal K x, ∀ k, Q.IsHomogeneous k → Q ∈ Submodule.span ℂ
    {P : MvPolynomial κ ℂ | P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}) ∧
  ∀ (r : ℕ) (j : Fin r → κ), faithful_variable_substitution (coefficient_vanishing_ideal K x) j ↔ AlgebraicIndependent K (x ∘ j)
def countable_subfield_automorphism_extension : Prop := ∀ L : Subfield ℂ, Countable L →
  (∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) ∧ ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t
def countable_subfield_galois_property_irreducible_component_dimension_3 : Prop := ∀ E : Subfield ℂ, Countable E →
  (∀ (r : ℕ) (b t : Fin r → ℂ), AlgebraicIndependent E b → AlgebraicIndependent E t →
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i) ∧
  (∀ x : ℂ, {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable → IsAlgebraic E x) ∧
  ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → (∀ c₀ c, IsAlgebraic E (x c / x c₀)) →
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧ (∀ i, bounded_field_degree E d fun c => σ i (x c)) ∧
      bounded_field_degree E d x ∧ ∀ i i', sieve_parameter_conditions (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i'
def nullstellensatz_over_countable_field : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (K : Set ℂ), P.IsPrime → K.Countable →
  ∃ x ∈ zeroLocus ℂ P, ∀ Q : MvPolynomial κ ℂ, (∀ m, Q.coeff m ∈ K) → eval x Q = 0 → Q ∈ P
def bounded_degree_nonvanishing_point : Prop := ∀ s : Finset ℂ, ∃ e : ℕ, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (c₀ : κ) (d : ℕ)
  (G : MvPolynomial κ ℂ), x c₀ = 1 → bounded_field_degree (Subfield.closure (s : Set ℂ)) d x → (∀ m, G.coeff m ∈ algebraic_closure_subfield_irreducible_component_dimension_3) →
    eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (coefficient_vanishing_ideal algebraic_closure_subfield_irreducible_component_dimension_3 x), eval x' G ≠ 0 ∧ bounded_field_degree ⊥ (e * d) x'

def height_bound_implications : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)), filter_structure_irreducible_component_dimension_3 X 𝓕 →
  (∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation X 𝓕 (Y ∩ Z)) ∧
  (∀ W, ring_like_structure_on_relation X 𝓕 W → {Y | Maximal (fun Y => is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
    W = ⋃₀ {Y | Maximal (fun Y => is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 Y ∧ Y ⊆ W) Y}) ∧
  (∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, ring_like_structure_on_relation X 𝓕 Y) → ring_like_structure_on_relation X 𝓕 (⋃₀ 𝒞) ∧
    ∀ W, is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) ∧
  (∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W') ∧
  ∀ W, is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 W → IsGreatest (chainable_subsets X 𝓕 W) (dim X 𝓕 W) ∧
    ∀ W', is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 W' → W ⊂ W' → dim X 𝓕 W < dim X 𝓕 W'
def integral_closure_trace : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (integral_nullstellensatz : Set A → Prop),
  filter_structure_irreducible_component_dimension_3 X 𝓕 → least_witness_exists X 𝓕 integral_nullstellensatz → finite_witness_set X 𝓕 integral_nullstellensatz → finite_critical_cover_matrix_quadratic_form_bounds X 𝓕 integral_nullstellensatz
def lie_algebra_padic_definitions : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (R : A → A → Prop), simulation X 𝓕 R →
  simulation X 𝓕 (flip R) ∧ ∀ W, ring_like_structure_on_relation X 𝓕 W → ring_like_structure_on_relation X 𝓕 (mapped_sub R W) ∧ (∀ τ τ', R τ τ' → (τ ∈ W ↔ τ' ∈ mapped_sub R W)) ∧
    mapped_sub (flip R) (mapped_sub R W) = W ∧ (is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 W → is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 (mapped_sub R W)) ∧
    chainable_subsets X 𝓕 (mapped_sub R W) = chainable_subsets X 𝓕 W
def group_action_dimension_transfer_irreducible_component_dimension_3 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (integral_nullstellensatz nullstellensatz_hyp : Set A → Prop), filter_structure_irreducible_component_dimension_3 X 𝓕 →
  (∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)) →
  (∀ W, ring_like_structure_on_relation X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, ring_like_structure_on_relation X 𝓕 (a γ '' W)) →
  (∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ saturation_2 a Γ W = W) →
  (∀ S, integral_nullstellensatz S → ∀ γ ∈ Γ, integral_nullstellensatz (a γ '' S)) → (∀ S', nullstellensatz_hyp S' ↔ ∃ S, integral_nullstellensatz S ∧ S' = saturation_2 a Γ S) → least_witness_exists X 𝓕 integral_nullstellensatz →
  filter_structure_irreducible_component_dimension_3 X 𝓕' ∧ (∀ W, is_irreducible_component_matrix_quadratic_form_bounds X 𝓕 W → is_irreducible_component_matrix_quadratic_form_bounds X 𝓕' (saturation_2 a Γ W)) ∧ chainable_subsets X 𝓕' X = chainable_subsets X 𝓕 X ∧
    least_witness_exists X 𝓕' nullstellensatz_hyp ∧ (finite_witness_set X 𝓕 integral_nullstellensatz → finite_witness_set X 𝓕' nullstellensatz_hyp)

def clifford_algebra_identities : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, generating_tuple_data X θ 𝒯 →
  (∀ Y ⊆ X, Y.Nonempty → (∀ f ∈ teichmuller_rep_eval θ, ∀ f' ∈ teichmuller_rep_eval θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) →
    is_irreducible_component_matrix_quadratic_form_bounds X (teichmuller_rep_eval θ) {τ ∈ X | ∀ f ∈ teichmuller_rep_eval θ, (∀ y ∈ Y, f y = 0) → f τ = 0}) ∧ ∀ c₀,
  (∀ W, is_irreducible_component_matrix_quadratic_form_bounds X (teichmuller_rep_eval θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → (vanishing_ideal_of_normalized θ c₀ W).IsPrime ∧ common_zero_set_of_ideal X θ (vanishing_ideal_of_normalized θ c₀ W) = W ∧
    ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ vanishing_ideal_of_normalized θ c₀ W) ∧
  ∀ P : Ideal (MvPolynomial κ ℂ), vanishing_ideal_of_normalized θ c₀ X ≤ P →
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) → ∃ τ ∈ common_zero_set_of_ideal X θ P, θ τ c₀ ≠ 0 ∧ onepoint_embedding_zmodp_to_k θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      is_irreducible_component_matrix_quadratic_form_bounds X (teichmuller_rep_eval θ) (common_zero_set_of_ideal X θ P) ∧ vanishing_ideal_of_normalized θ c₀ (common_zero_set_of_ideal X θ P) = P)
def dimension_equals_height : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, generating_tuple_data X θ 𝒯 → filter_structure_irreducible_component_dimension_3 X (teichmuller_rep_eval θ) ∧
  ∀ W c₀, is_irreducible_component_matrix_quadratic_form_bounds X (teichmuller_rep_eval θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → dim X (teichmuller_rep_eval θ) W = max_faithful_substitution_rank (vanishing_ideal_of_normalized θ c₀ W)
def valuation_bounds : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ),
  (∀ W, ring_like_structure_on_relation X (teichmuller_rep_eval θ) W → (∃ s : Finset ℂ, ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ (Subfield.closure (s : Set ℂ))) W) ∧
    (∀ K, homogeneous_span_condition θ K W → ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) W) ∧
    ∀ E : Finset A, (∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) → ∃ f ∈ teichmuller_rep_eval θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0) ∧
  ∀ (K : Subfield ℂ) (W Y : Set A), Y ⊆ W → (∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, onepoint_embedding_zmodp_to_k θ c₀ τ c ∈ K) →
    (∀ f ∈ teichmuller_rep_eval θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) → homogeneous_span_condition θ K W
def lie_adjoint_and_bilinear_forms : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, generating_tuple_data X θ 𝒯 →
  (∀ (W : Set A) (K : Set ℂ), is_irreducible_component_matrix_quadratic_form_bounds X (teichmuller_rep_eval θ) W → K.Countable → ∃ p ∈ W, W ⊆ implies_loc X θ K p) ∧
  (homogeneous_span_condition θ algebraic_closure_subfield_irreducible_component_dimension_3 X → ∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, is_irreducible_component_matrix_quadratic_form_bounds X (teichmuller_rep_eval θ) (implies_loc X θ K p) ∧
    ∀ c₀, θ p c₀ ≠ 0 → vanishing_ideal_of_normalized θ c₀ (implies_loc X θ K p) = coefficient_vanishing_ideal K (onepoint_embedding_zmodp_to_k θ c₀ p) ∧
      ∀ r, r ≤ dim X (teichmuller_rep_eval θ) (implies_loc X θ K p) ↔ ∃ j : Fin r → κ, AlgebraicIndependent K (onepoint_embedding_zmodp_to_k θ c₀ p ∘ j))
def gaussian_sum_period_domain : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ,
  generating_tuple_data X θ 𝒯 → Spec X θ integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ → least_witness_exists X (teichmuller_rep_eval θ) integral_nullstellensatz ∧
  (∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, implies_loc X θ K p ⊆ sp p ∧ ∀ W, p ∈ W → W ⊆ implies_loc X θ K p →
    negative_inner_sum X (teichmuller_rep_eval θ) integral_nullstellensatz W = dim X (teichmuller_rep_eval θ) (sp p) - dim X (teichmuller_rep_eval θ) W) ∧
  ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → simulation X (teichmuller_rep_eval θ) (frobenius_data_unitary_approximation_setup X θ σ) ∧ ∀ p p', frobenius_data_unitary_approximation_setup X θ σ p p' →
    dim X (teichmuller_rep_eval θ) (sp p') = dim X (teichmuller_rep_eval θ) (sp p) ∧ ∀ K : Set ℂ, (∀ y ∈ K, σ y = y) →
      implies_loc X θ K p' = implies_loc X θ K p ∧ ∀ V, ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V →
        (p ∈ V ↔ p' ∈ V) ∧ (level_relation X θ sp V p' → level_relation X θ sp V p)
def local_invariant_smooth : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ,
  generating_tuple_data X θ 𝒯 → Spec X θ integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ → polynomial_bounded_degree_condition X θ sp low_rank_decomposition_circuit_complexity_encoding_3 ⊥ →
    ∀ s : Finset ℂ, polynomial_bounded_degree_condition X θ sp low_rank_decomposition_circuit_complexity_encoding_3 (Subfield.closure (s : Set ℂ))
def almost_finite_zeros : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ,
  generating_tuple_data X θ 𝒯 → Spec X θ integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ → orbit_height_growth X θ sp low_rank_decomposition_circuit_complexity_encoding_3 → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  polynomial_bounded_degree_condition X θ sp low_rank_decomposition_circuit_complexity_encoding_3 E → ∀ V, ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E) V →
    {S | ∃ p ∈ V, (∀ c₀ c, IsAlgebraic E (onepoint_embedding_zmodp_to_k θ c₀ p c)) ∧ ¬ level_relation X θ sp V p ∧ S = sp p}.Finite
def intermediate_field_discriminant_bounds : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ,
  generating_tuple_data X θ 𝒯 → Spec X θ integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ → ∀ K : Subfield ℂ, Countable K → IsAlgClosed K →
  ∀ V, ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V → ∀ p ∈ X, is_maximal_by_defect X (teichmuller_rep_eval θ) integral_nullstellensatz V (implies_loc X θ K p) →
  ∀ (c₀ : κ) (j : Fin (dim X (teichmuller_rep_eval θ) (implies_loc X θ K p)) → κ), θ p c₀ ≠ 0 → AlgebraicIndependent K (onepoint_embedding_zmodp_to_k θ c₀ p ∘ j) →
    ¬ level_relation X θ sp {τ ∈ V | ∀ i, θ τ (j i) = onepoint_embedding_zmodp_to_k θ c₀ p (j i) * θ τ c₀} p
def axiom_main_conclusion : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ,
  generating_tuple_data X θ 𝒯 → Spec X θ integral_nullstellensatz sp low_rank_decomposition_circuit_complexity_encoding_3 ζ → polynomial_bounded_degree_condition X θ sp low_rank_decomposition_circuit_complexity_encoding_3 ⊥ → orbit_height_growth X θ sp low_rank_decomposition_circuit_complexity_encoding_3 → finite_witness_set X (teichmuller_rep_eval θ) integral_nullstellensatz
end F

end matrix_quadratic_form_bounds
