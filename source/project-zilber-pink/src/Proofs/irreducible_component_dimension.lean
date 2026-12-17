import Proofs.theta_series_quadratic_forms_5

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace F
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (is_toric_image_set : Set A → Prop)
def ring_like_structure_on_relation (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
def is_irreducible_component_irreducible_component_dimension_3 (W : Set A) : Prop :=
  ring_like_structure_on_relation X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def irreducible_chain_indices (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (irreducible_chain_indices X 𝓕 W)
def codimension_irreducible_component_dimension_3 (W : Set A) : ℤ := (sInf {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def is_maximal_irreducible_in (V W : Set A) : Prop := is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W' → W ⊂ W' → W' ⊆ V → codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W < codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W'
def defect_condition (S V W : Set A) : Prop :=
  ∃ T, is_toric_image_set T ∧ T ⊆ S ∧ Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def finite_witness_set : Prop := ∀ V, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → {W | is_maximal_irreducible_in X 𝓕 is_toric_image_set V W}.Finite
def finite_cover_exists_irreducible_component_dimension_3 : Prop :=
  ∀ S V, is_toric_image_set S → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, defect_condition X 𝓕 is_toric_image_set S V Q) ∧ ∀ W, defect_condition X 𝓕 is_toric_image_set S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def least_witness_exists : Prop := (∀ S, is_toric_image_set S → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S) ∧
  ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → ∃ S, IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S
structure filter_structure_irreducible_component_dimension_3 : Prop where
  empty : ring_like_structure_on_relation X 𝓕 ∅
  union : ∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation X 𝓕 (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, ring_like_structure_on_relation X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  bdd : BddAbove (irreducible_chain_indices X 𝓕 X)
structure relation_structure (R : A → A → Prop) : Prop where
  mem : ∀ τ τ', R τ τ' → τ ∈ X ∧ τ' ∈ X
  left : ∀ τ ∈ X, ∃ τ', R τ τ'
  right : ∀ τ' ∈ X, ∃ τ, R τ τ'
  fwd : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
  bwd : ∀ f' ∈ 𝓕, ∃ f ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
def g_S_bound (R : A → A → Prop) (W : Set A) : Set A := {τ' | ∃ τ ∈ W, R τ τ'}
def theta_image_set {G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}
end

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def homogeneous_poly_eval_set_irreducible_component_dimension_3 (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}
abbrev theta_specialization : Set (A → ℂ) := homogeneous_poly_eval_set_irreducible_component_dimension_3 θ Set.univ
structure presentation_data_descent_data_frobenius_lifting (𝒯 : Finset (Finset κ)) : Prop where
  ne : ∀ τ ∈ X, θ τ ≠ 0
  Z_F_family : ∀ τ ∈ X, ∃ T ∈ 𝒯, ∏ i ∈ T, θ τ i ≠ 0
  image : ∀ x : κ → ℂ, x ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) →
      ∃ τ ∈ X, valid_params_probabilistic_independence_bounds (θ τ) x
def proportional_entries_from (c₀ : κ) (τ : A) (c : κ) : ℂ := θ τ c / θ τ c₀
def affine_substitution (c₀ : κ) (W : Set A) : Ideal (MvPolynomial κ ℂ) := vanishingIdeal ℂ (proportional_entries_from θ c₀ '' {τ ∈ W | θ τ c₀ ≠ 0})
def integer_bounded_by_99 (P : Ideal (MvPolynomial κ ℂ)) : Set A :=
  {τ ∈ X | ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0}
def unit_avoidance_subset (K : Set ℂ) (p : A) : Set A := {τ ∈ X | ∀ f ∈ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K, f p = 0 → f τ = 0}
def homogeneous_span_condition (K : Set ℂ) (W : Set A) : Prop := ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
  (∀ τ ∈ W, eval (θ τ) P = 0) → P ∈ Submodule.span ℂ
    {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧ ∀ τ ∈ W, eval (θ τ) Q = 0}
def filtered_module_data (σ : ℂ ≃+* ℂ) (p p' : A) : Prop := p ∈ X ∧ p' ∈ X ∧ valid_params_probabilistic_independence_bounds (fun i => σ (θ p i)) (θ p')
def level_relation (sp : A → Set A) (V : Set A) (p : A) : Prop := ∃ W, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W ∧ p ∈ W ∧ W ⊆ V ∧
  1 ≤ dim X (theta_specialization θ) W ∧ ∀ τ ∈ W, dim X (theta_specialization θ) (sp τ) ≤ dim X (theta_specialization θ) (sp p) + dim X (theta_specialization θ) W
end
def algebraic_closure_Q_in_C : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def bounded_field_degree {κ : Type} (E : Subfield ℂ) (d : ℕ) (x : κ → ℂ) : Prop :=
  ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ Module.finrank E L ≤ d ∧ ∀ c₀ c, x c / x c₀ ∈ L
def faithful_variable_substitution {κ : Type} {r : ℕ} (P : Ideal (MvPolynomial κ ℂ)) (j : Fin r → κ) : Prop :=
  ∀ R : MvPolynomial (Fin r) ℂ, rename j R ∈ P → R = 0
def trivial_implication_to {κ : Type} (P : Ideal (MvPolynomial κ ℂ)) : ℕ := sSup {r | ∃ j : Fin r → κ, faithful_variable_substitution P j}
def coefficient_vanishing_ideal {κ : Type} (K : Set ℂ) (x : κ → ℂ) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span {P | (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}
section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (is_toric_image_set : Set A → Prop) (sp : A → Set A) (bound_predicate : Set A → ℕ → Prop)
structure Spec (ζ : ℂ) : Prop where
  top : is_toric_image_set X
  sub : ∀ S, is_toric_image_set S → is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) S ∧ homogeneous_span_condition θ algebraic_closure_Q_in_C S
  least : ∀ p ∈ X, IsLeast {S | is_toric_image_set S ∧ p ∈ S} (sp p)
  p_adic_main_theorem : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ X, ∃ p', filtered_module_data X θ σ p p' ∧ dim X (theta_specialization θ) (sp p') = dim X (theta_specialization θ) (sp p)
  fin : ∀ N, {S | is_toric_image_set S ∧ bound_predicate S N}.Finite
def polynomial_bounded_degree_condition (E : Subfield ℂ) : Prop :=
  ∃ c k : ℕ, ∀ d : ℕ, ∀ p ∈ X, bounded_field_degree E d (θ p) → ∃ N ≤ c * d ^ k, bound_predicate (sp p) N
def orbit_height_growth : Prop := ∀ V, ring_like_structure_on_relation X (theta_specialization θ) V → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (r T : ℕ) (S : Finset A), 1 ≤ T →
  (∀ p ∈ S, p ∈ V ∧ dim X (theta_specialization θ) (sp p) = r ∧ ∃ N ≤ T, bound_predicate (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, valid_params_probabilistic_independence_bounds (θ p) (θ q) → p = q) → C * (T : ℝ) ^ ε < S.card → ∃ p ∈ S, level_relation X θ sp V p
end

theorem eq_f_theta_series_lie_algebra_2 (𝓕 : Set (triplet_structure g → ℂ)) : matrix_quadratic_form_bounds.ring_like_structure_on_relation 𝓕 = ring_like_structure_on_relation (symm_implies g) 𝓕 := rfl
theorem eq_under_morphism_irreducible_component_dimension_3_3 (𝓕 : Set (triplet_structure g → ℂ)) : matrix_quadratic_form_bounds.is_irreducible_component_irreducible_component_dimension_3 𝓕 = is_irreducible_component_irreducible_component_dimension_3 (symm_implies g) 𝓕 := rfl
theorem admissible_map_preserves_measure (𝓕 : Set (triplet_structure g → ℂ)) : matrix_quadratic_form_bounds.irreducible_chain_indices 𝓕 = irreducible_chain_indices (symm_implies g) 𝓕 := rfl
theorem dim_eq_under_morphism (𝓕 : Set (triplet_structure g → ℂ)) : matrix_quadratic_form_bounds.dim 𝓕 = dim (symm_implies g) 𝓕 := rfl
theorem eq_f_theta_series_lie_algebra_3 (𝓕 : Set (triplet_structure g → ℂ)) (Γ : Subgroup (multiplicative_submultiplicative g)) :
    matrix_quadratic_form_bounds.finite_witness_set 𝓕 Γ = finite_witness_set (symm_implies g) 𝓕 (schneider_transcendence_height Γ) := rfl
theorem eq_f_theta_series_lie_algebra_4 (𝓕 : Set (triplet_structure g → ℂ)) (Γ : Subgroup (multiplicative_submultiplicative g)) :
    matrix_quadratic_form_bounds.finite_cover_exists_irreducible_component_dimension_3 𝓕 Γ = finite_cover_exists_irreducible_component_dimension_3 (symm_implies g) 𝓕 (schneider_transcendence_height Γ) := rfl
theorem eq_composition_irreducible_component_dimension_3 (M : ℕ) : (unrestricted_homogeneous_eval_set M : Set (triplet_structure g → ℂ)) = theta_specialization (rational_theta_series M) := rfl
theorem closure_eq_invariant_set (Γ : Subgroup (multiplicative_submultiplicative g)) : jet_universe_contains_special_set Γ = theta_image_set (fun γ : multiplicative_submultiplicative g => multiplicative_action_instance γ.1) Γ := rfl
theorem invariant_ring_degree_compatibility (E : Subfield ℂ) (M d : ℕ) (τ : triplet_structure g) : matrix_quadratic_form_bounds.bounded_field_degree E M d τ = bounded_field_degree E d (rational_theta_series M τ) := rfl

def sl2_decomposition_existence : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] [IsDomain R] [Algebra B R] [Algebra.FiniteType B R],
  Function.Injective (algebraMap B R) → ∀ h : R, h ≠ 0 → ∃ D : B, D ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
      ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ∀ b, ψ (algebraMap B R b) = φ b
def adjoin_range_T : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime →
  (∀ r, r ≤ trivial_implication_to P ↔ ∃ j : Fin r → κ, faithful_variable_substitution P j) ∧ trivial_implication_to P ≤ Fintype.card κ ∧
  (∀ P', P'.IsPrime → P < P' → trivial_implication_to P' < trivial_implication_to P) ∧
  ∀ h ∉ P, ∀ r, trivial_implication_to P = r + 1 → ∃ P', P'.IsPrime ∧ P < P' ∧ h ∉ P' ∧ trivial_implication_to P' = r
def poly_q : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ),
  (IsAlgClosed K → (coefficient_vanishing_ideal K x).IsPrime) ∧
  (∀ Q ∈ coefficient_vanishing_ideal K x, ∀ k, Q.IsHomogeneous k → Q ∈ Submodule.span ℂ
    {P : MvPolynomial κ ℂ | P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}) ∧
  ∀ (r : ℕ) (j : Fin r → κ), faithful_variable_substitution (coefficient_vanishing_ideal K x) j ↔ AlgebraicIndependent K (x ∘ j)
def structural_axioms : Prop := ∀ L : Subfield ℂ, Countable L →
  (∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) ∧ ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t
def countable_subfield_galois_property_irreducible_component_dimension_3 : Prop := ∀ E : Subfield ℂ, Countable E →
  (∀ (r : ℕ) (b t : Fin r → ℂ), AlgebraicIndependent E b → AlgebraicIndependent E t →
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i) ∧
  (∀ x : ℂ, {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable → IsAlgebraic E x) ∧
  ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → (∀ c₀ c, IsAlgebraic E (x c / x c₀)) →
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧ (∀ i, bounded_field_degree E d fun c => σ i (x c)) ∧
      bounded_field_degree E d x ∧ ∀ i i', valid_params_probabilistic_independence_bounds (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i'
def nullstellensatz_over_countable_field : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (K : Set ℂ), P.IsPrime → K.Countable →
  ∃ x ∈ zeroLocus ℂ P, ∀ Q : MvPolynomial κ ℂ, (∀ m, Q.coeff m ∈ K) → eval x Q = 0 → Q ∈ P
def bounded_degree_nonvanishing_point : Prop := ∀ s : Finset ℂ, ∃ e : ℕ, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (c₀ : κ) (d : ℕ)
  (G : MvPolynomial κ ℂ), x c₀ = 1 → bounded_field_degree (Subfield.closure (s : Set ℂ)) d x → (∀ m, G.coeff m ∈ algebraic_closure_Q_in_C) →
    eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (coefficient_vanishing_ideal algebraic_closure_Q_in_C x), eval x' G ≠ 0 ∧ bounded_field_degree ⊥ (e * d) x'

def height_bound_implications : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)), filter_structure_irreducible_component_dimension_3 X 𝓕 →
  (∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation X 𝓕 (Y ∩ Z)) ∧
  (∀ W, ring_like_structure_on_relation X 𝓕 W → {Y | Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
    W = ⋃₀ {Y | Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ W) Y}) ∧
  (∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, ring_like_structure_on_relation X 𝓕 Y) → ring_like_structure_on_relation X 𝓕 (⋃₀ 𝒞) ∧
    ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) ∧
  (∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W') ∧
  ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → IsGreatest (irreducible_chain_indices X 𝓕 W) (dim X 𝓕 W) ∧
    ∀ W', is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W' → W ⊂ W' → dim X 𝓕 W < dim X 𝓕 W'
def range_el_three_inr : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (is_toric_image_set : Set A → Prop),
  filter_structure_irreducible_component_dimension_3 X 𝓕 → least_witness_exists X 𝓕 is_toric_image_set → finite_witness_set X 𝓕 is_toric_image_set → finite_cover_exists_irreducible_component_dimension_3 X 𝓕 is_toric_image_set
def lie_algebra_padic_definitions : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (R : A → A → Prop), relation_structure X 𝓕 R →
  relation_structure X 𝓕 (flip R) ∧ ∀ W, ring_like_structure_on_relation X 𝓕 W → ring_like_structure_on_relation X 𝓕 (g_S_bound R W) ∧ (∀ τ τ', R τ τ' → (τ ∈ W ↔ τ' ∈ g_S_bound R W)) ∧
    g_S_bound (flip R) (g_S_bound R W) = W ∧ (is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 (g_S_bound R W)) ∧
    irreducible_chain_indices X 𝓕 (g_S_bound R W) = irreducible_chain_indices X 𝓕 W
def group_action_dimension_transfer_irreducible_component_dimension_3 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (is_toric_image_set nullstellensatz_hyp : Set A → Prop), filter_structure_irreducible_component_dimension_3 X 𝓕 →
  (∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)) →
  (∀ W, ring_like_structure_on_relation X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, ring_like_structure_on_relation X 𝓕 (a γ '' W)) →
  (∀ W, ring_like_structure_on_relation X 𝓕' W ↔ ring_like_structure_on_relation X 𝓕 W ∧ theta_image_set a Γ W = W) →
  (∀ S, is_toric_image_set S → ∀ γ ∈ Γ, is_toric_image_set (a γ '' S)) → (∀ S', nullstellensatz_hyp S' ↔ ∃ S, is_toric_image_set S ∧ S' = theta_image_set a Γ S) → least_witness_exists X 𝓕 is_toric_image_set →
  filter_structure_irreducible_component_dimension_3 X 𝓕' ∧ (∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → is_irreducible_component_irreducible_component_dimension_3 X 𝓕' (theta_image_set a Γ W)) ∧ irreducible_chain_indices X 𝓕' X = irreducible_chain_indices X 𝓕 X ∧
    least_witness_exists X 𝓕' nullstellensatz_hyp ∧ (finite_witness_set X 𝓕 is_toric_image_set → finite_witness_set X 𝓕' nullstellensatz_hyp)

def subharmonic_constancy : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, presentation_data_descent_data_frobenius_lifting X θ 𝒯 →
  (∀ Y ⊆ X, Y.Nonempty → (∀ f ∈ theta_specialization θ, ∀ f' ∈ theta_specialization θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) →
    is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) {τ ∈ X | ∀ f ∈ theta_specialization θ, (∀ y ∈ Y, f y = 0) → f τ = 0}) ∧ ∀ c₀,
  (∀ W, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → (affine_substitution θ c₀ W).IsPrime ∧ integer_bounded_by_99 X θ (affine_substitution θ c₀ W) = W ∧
    ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ affine_substitution θ c₀ W) ∧
  ∀ P : Ideal (MvPolynomial κ ℂ), affine_substitution θ c₀ X ≤ P →
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) → ∃ τ ∈ integer_bounded_by_99 X θ P, θ τ c₀ ≠ 0 ∧ proportional_entries_from θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (integer_bounded_by_99 X θ P) ∧ affine_substitution θ c₀ (integer_bounded_by_99 X θ P) = P)
def domain_regular_axiom : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, presentation_data_descent_data_frobenius_lifting X θ 𝒯 → filter_structure_irreducible_component_dimension_3 X (theta_specialization θ) ∧
  ∀ W c₀, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → dim X (theta_specialization θ) W = trivial_implication_to (affine_substitution θ c₀ W)
def base_case_prop : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ),
  (∀ W, ring_like_structure_on_relation X (theta_specialization θ) W → (∃ s : Finset ℂ, ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ (Subfield.closure (s : Set ℂ))) W) ∧
    (∀ K, homogeneous_span_condition θ K W → ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) W) ∧
    ∀ E : Finset A, (∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) → ∃ f ∈ theta_specialization θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0) ∧
  ∀ (K : Subfield ℂ) (W Y : Set A), Y ⊆ W → (∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, proportional_entries_from θ c₀ τ c ∈ K) →
    (∀ f ∈ theta_specialization θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) → homogeneous_span_condition θ K W
def lie_adjoint_and_bilinear_forms : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, presentation_data_descent_data_frobenius_lifting X θ 𝒯 →
  (∀ (W : Set A) (K : Set ℂ), is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W → K.Countable → ∃ p ∈ W, W ⊆ unit_avoidance_subset X θ K p) ∧
  (homogeneous_span_condition θ algebraic_closure_Q_in_C X → ∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (unit_avoidance_subset X θ K p) ∧
    ∀ c₀, θ p c₀ ≠ 0 → affine_substitution θ c₀ (unit_avoidance_subset X θ K p) = coefficient_vanishing_ideal K (proportional_entries_from θ c₀ p) ∧
      ∀ r, r ≤ dim X (theta_specialization θ) (unit_avoidance_subset X θ K p) ↔ ∃ j : Fin r → κ, AlgebraicIndependent K (proportional_entries_from θ c₀ p ∘ j))
def gaussian_sum_period_domain : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp bound_predicate ζ,
  presentation_data_descent_data_frobenius_lifting X θ 𝒯 → Spec X θ is_toric_image_set sp bound_predicate ζ → least_witness_exists X (theta_specialization θ) is_toric_image_set ∧
  (∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, unit_avoidance_subset X θ K p ⊆ sp p ∧ ∀ W, p ∈ W → W ⊆ unit_avoidance_subset X θ K p →
    codimension_irreducible_component_dimension_3 X (theta_specialization θ) is_toric_image_set W = dim X (theta_specialization θ) (sp p) - dim X (theta_specialization θ) W) ∧
  ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → relation_structure X (theta_specialization θ) (filtered_module_data X θ σ) ∧ ∀ p p', filtered_module_data X θ σ p p' →
    dim X (theta_specialization θ) (sp p') = dim X (theta_specialization θ) (sp p) ∧ ∀ K : Set ℂ, (∀ y ∈ K, σ y = y) →
      unit_avoidance_subset X θ K p' = unit_avoidance_subset X θ K p ∧ ∀ V, ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V →
        (p ∈ V ↔ p' ∈ V) ∧ (level_relation X θ sp V p' → level_relation X θ sp V p)
def least_value_vanishing : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp bound_predicate ζ,
  presentation_data_descent_data_frobenius_lifting X θ 𝒯 → Spec X θ is_toric_image_set sp bound_predicate ζ → polynomial_bounded_degree_condition X θ sp bound_predicate ⊥ →
    ∀ s : Finset ℂ, polynomial_bounded_degree_condition X θ sp bound_predicate (Subfield.closure (s : Set ℂ))
def almost_finite_zeros : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp bound_predicate ζ,
  presentation_data_descent_data_frobenius_lifting X θ 𝒯 → Spec X θ is_toric_image_set sp bound_predicate ζ → orbit_height_growth X θ sp bound_predicate → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  polynomial_bounded_degree_condition X θ sp bound_predicate E → ∀ V, ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E) V →
    {S | ∃ p ∈ V, (∀ c₀ c, IsAlgebraic E (proportional_entries_from θ c₀ p c)) ∧ ¬ level_relation X θ sp V p ∧ S = sp p}.Finite
def main_quantitative_result : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp bound_predicate ζ,
  presentation_data_descent_data_frobenius_lifting X θ 𝒯 → Spec X θ is_toric_image_set sp bound_predicate ζ → ∀ K : Subfield ℂ, Countable K → IsAlgClosed K →
  ∀ V, ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V → ∀ p ∈ X, is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V (unit_avoidance_subset X θ K p) →
  ∀ (c₀ : κ) (j : Fin (dim X (theta_specialization θ) (unit_avoidance_subset X θ K p)) → κ), θ p c₀ ≠ 0 → AlgebraicIndependent K (proportional_entries_from θ c₀ p ∘ j) →
    ¬ level_relation X θ sp {τ ∈ V | ∀ i, θ τ (j i) = proportional_entries_from θ c₀ p (j i) * θ τ c₀} p
def axiom_main_conclusion : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp bound_predicate ζ,
  presentation_data_descent_data_frobenius_lifting X θ 𝒯 → Spec X θ is_toric_image_set sp bound_predicate ζ → polynomial_bounded_degree_condition X θ sp bound_predicate ⊥ → orbit_height_growth X θ sp bound_predicate → finite_witness_set X (theta_specialization θ) is_toric_image_set
end F

end matrix_quadratic_form_bounds
