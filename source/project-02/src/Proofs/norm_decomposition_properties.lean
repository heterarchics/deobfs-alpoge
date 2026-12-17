import Proofs.valuation_divisor_equivalence

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def subadditive_monotone_functional : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (S : Finset Y),
  admissible_norm (fun b : ring_hom_data L t => norm_closure b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
  ∀ (b : ring_hom_data L t), ∀ φ ∈ Submodule.span Ω (S : Set Y), ∀ r, norm_closure b.1 (S : Set Y) φ ≤ r ↔
    ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ r) ∧ φ = ∑ s ∈ S, c s • s

def prime_sum_bounded_measurable : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : ring_hom_data L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (f : Y →ₗ[Ω] Y) (S : Finset Y), admissible_norm ν U → ∃ (ν' : ring_hom_data L t → Y → ℝ≥0) (U' : Submodule Ω Y),
    admissible_norm ν' U' ∧ (∀ φ ∈ U, f φ ∈ U' ∧ ∀ b, ν' b (f φ) ≤ ν b φ) ∧ adjoin_simple_condition ν' U' (S : Set Y) ∧
    ∀ b, ∀ ψ ∈ U', ν' b ψ ≤ 1 → ∃ φ ∈ U, ν b φ ≤ 1 ∧ ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ 1) ∧ ψ = f φ + ∑ s ∈ S, c s • s

def unique_delta_existence : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (J : Type) [Fintype J] (l : J → ring_hom_data L t → ℝ≥0), (∀ j, has_nat_size (l j)) →
  admissible_norm (const_map_witt_vector_valuation_filtration_2 l) (⊤ : Submodule Ω (J → Ω)) ∧ volume_of_submodule (const_map_witt_vector_valuation_filtration_2 l) (⊤ : Submodule Ω (J → Ω)) = -∑ j, step_mean fun b => neg_log (l j b)

def rank_decomposition_property : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : ring_hom_data L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (u : Y →ₗ[Ω] Y), admissible_norm ν U → ∃ (w_measure ν₂ : ring_hom_data L t → Y → ℝ≥0) (U₀ U₂ : Submodule Ω Y),
    admissible_norm w_measure U₀ ∧ admissible_norm ν₂ U₂ ∧ finrank Ω U₀ + finrank Ω U₂ = 2 * finrank Ω U ∧
    volume_of_submodule w_measure U₀ + volume_of_submodule ν₂ U₂ = 2 * volume_of_submodule ν U ∧
    (∀ b, ∀ φ ∈ U₀, w_measure b φ ≤ 1 → φ ∈ U ∧ ν b φ ≤ 1 ∧ u φ ∈ U ∧ ν b (u φ) ≤ 1) ∧
    ∀ b, ∀ φ ∈ U₂, ν₂ b φ ≤ 1 → ∃ ψ ∈ U, ∃ χ ∈ U, ν b ψ ≤ 1 ∧ ν b χ ≤ 1 ∧ φ = ψ + u χ

def flag_decomposition_property : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (Y Y' ι : Type) [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] [Fintype ι] [LinearOrder ι] (ν : ring_hom_data L t → Y → ℝ≥0) (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y'),
  admissible_norm ν U → (∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) → ∃ (ν' : ι → ring_hom_data L t → Y' → ℝ≥0) (U' : ι → Submodule Ω Y'),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ volume_of_submodule ν U = ∑ i, volume_of_submodule (ν' i) (U' i) ∧ ∀ i, admissible_norm (ν' i) (U' i) ∧
    (∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ∀ b, ∀ a ∈ U' i, ∃ φ ∈ U, (∀ j, i < j → p j φ = 0) ∧ p i φ = a ∧ ν b φ = ν' i b a

def positivity_and_nonvanishing_property : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ φ : ring_hom_data L t → ℝ, finite_dg_structure φ → 0 < step_mean φ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ neg_log (b.1 a) + φ b

def valuation_subring_bounded_property : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ V : ValuationSubring Ω, (∀ c : L, algebraMap L Ω c ∈ V) →
  ∃ b : ring_hom_data L t, ∀ a, b.1 a ≤ 1 → a ∈ V

def basis_element_not_in_span : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (ι : Type) [Fintype ι],
  (∀ Q : Finset (ι → L), 0 ∉ Q → ∃ l : ι → L, ∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
  (∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (a : ι → Y), a ≠ 0 → ∃ z : ι → L, z ≠ 0 ∧ ∀ l : ι → L, l ⬝ᵥ z ≠ 0 →
    ∑ i, algebraMap L Ω (l i) • a i ≠ 0) ∧ ∀ (a : ι → Ω) (l₀ : ι → L), ∑ i, algebraMap L Ω (l₀ i) * a i ≠ 0 →
    generic_valuation_property (fun b : ring_hom_data L t => b.1 (∑ i, algebraMap L Ω (l₀ i) * a i) = Finset.univ.sup fun i => b.1 (a i)) ∧
    ∃ Q : Finset (ι → L), 0 ∉ Q ∧ ∀ l₁ : ι → L, (∀ z ∈ Q, l₁ ⬝ᵥ z ≠ 0) → ∀ p : ring_hom_data L t → Prop, generic_valuation_property p →
      {c : L | ∃ b, ¬p b ∧
        b.1 (∑ i, algebraMap L Ω (l₀ i + c * l₁ i) * a i) ≠ Finset.univ.sup fun i => b.1 (a i)}.Finite

def existence_of_nonzero_valuation_element : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t _ => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y]
  (Λ : ValuationSubring K → Set Y) (ν : ring_hom_data L t → Y → ℝ≥0) (U : Submodule Ω Y), bounded_to_subring Λ ν U → 0 < volume_of_submodule ν U →
    ∃ φ : Y, φ ≠ 0 ∧ ∀ V, Over L Ω V → φ ∈ Λ V

def field_element_factorization_property : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ x => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K]
  [IsScalarTower Ω F K] (y : F), algebraMap F K y = x → ∀ T : Finset F, finset_nontrivial T → ∃ (l : List F) (R : Finset F),
    list_not_in_image Ω l ∧ finset_nontrivial R ∧ equivalent_characters L Ω (list_norm_sum K l) (norm_of_finset K T + norm_of_finset K R)

def matrix_split_data : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => ∀ D : lattice_integral_closure K, norm_decomposition L Ω K D

def Sub : Prop := universal_quantifier_wrapper_scheme_height_bounds fun _ _ K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W), ∃ (G' : Finset W) (S : Finset K), finset_nontrivial S ∧ ∀ V γ w,
    w ∈ mem_3 V γ (G' : Set W) ↔ w ∈ A ∧ w ∈ mem_3 V (γ * weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V) (G : Set W)

def unique_extension_property_valuation_module_main_theorems : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w : W),
  (Submodule.span K (G : Set W) = ⊤ → w ∉ A → ∃ M, matrix_reduction_step L Ω G A w M) ∧ 
    ∀ M w' M', matrix_reduction_step L Ω G A w M → matrix_reduction_step L Ω G A w' M' → A ⊔ K ∙ w = A ⊔ K ∙ w' → linear_constraints L Ω M M'

def predicate_implication_from_base (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (p : ∀ (W σ : Type)
    [AddCommGroup W] [Module K W] [Fintype σ], monomial_order_type σ → Finset W → Basis σ K W → (σ → lattice_integral_closure K) → Prop) : Prop :=
  ∀ (W σ : Type) [AddCommGroup W] [Module K W] [Fintype σ] (o : monomial_order_type σ) (G : Finset W) (e : Basis σ K W)
    (M : σ → lattice_integral_closure K), chain_of_boxes L Ω o G e M → p W σ o G e M

def regularity_lift_condition : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => predicate_implication_from_base L Ω K fun W σ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∃ w : σ → W, (∀ i, w i ∈ mem_3 V 1 (G : Set W) ∧ (∀ j, monomial_order_lt_single o i j → e.repr (w i) j = 0) ∧
    V.valuation (e.repr (w i) i) = weight_function_sieve_bilinear_intersection_axioms (M i) V) ∧ ∀ g ∈ mem_3 V 1 (G : Set W), ∃ c : σ → K, (∀ i, c i ∈ V) ∧
      g = ∑ i, c i • w i

def weight_below_after_subtracting_monomial : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => predicate_implication_from_base L Ω K fun _ _ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∀ m D φ, invariant_point_nearby G e m D V φ → ∀ α, (∀ β, α ≺[o] β → φ.coeff β = 0) →
    V.valuation (φ.coeff α) ≤ weight_function_sieve_bilinear_intersection_axioms (mono M α + D) V

def delta_function_structure : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => predicate_implication_from_base L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  chain_of_boxes L Ω o' G e M' → equivalent_characters L Ω (∑ i, M i) (∑ i, M' i)

def multiset_symmetric_sum_identity : Prop := ∀ (σ : Type) [Fintype σ] (m : ℕ) (I : Finset (σ →₀ ℕ)), (∀ α, α ∈ I ↔ ∑ i, α i = m) →
  ∀ (b : σ → σ → ℝ) (ρ : ℝ), ρ = Fintype.card σ → ρ * (ρ + 1) * ∑ α ∈ I, ∑ i, ∑ j, α i * α j * b i j =
    I.card * (m * (m + ρ) * ∑ i, b i i + m * (m - 1) * ∑ i, ∑ j, b i j)

def degree_bound_existence_valuation_module_main_theorems : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W), ∃ R : lattice_integral_closure K, ∀ (σ : Type) [Fintype σ] (e : Basis σ K W) m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → invariant_point_nearby G e m D V φ) → algebraic_independence_bounding L Ω (D + (m : ℚ) • R)

def epi_spec_lifting_property : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : monomial_order_type (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, chain_of_boxes L Ω o G e M → ∀ m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → invariant_point_nearby G e m D V φ) → ∃ (w : Fin m → W) (N : Fin m → lattice_integral_closure K),
      (∀ i, matrix_reduction_step L Ω G ⊥ (w i) (N i)) ∧ algebraic_independence_bounding L Ω (∑ i, N i + D)

def l_function_analytic : Prop := ∀ ρ : ℕ, (∃ o : monomial_order_type (Fin ρ), ∀ i j, monomial_order_lt_single o i j ↔ i < j) ∧
  ∃ o : monomial_order_type (Fin ρ), ∀ i j, monomial_order_lt_single o i j ↔ j < i

def abelian_data : Prop := universal_quantifier_wrapper_scheme_height_bounds fun _ Ω K _ _ _ _ _ _ x => ∀ S : Finset K, ∃ F : IntermediateField Ω K,
  alg_closed_char_zero_with_transcendental_ext Ω F ∧ x ∈ F ∧ ∀ s ∈ S, s ∈ F

def order_prop_single : Prop := Base → unique_delta_existence → subadditive_monotone_functional
def base_and_condition_implies_result : Prop := Base → subadditive_monotone_functional → prime_sum_bounded_measurable
def prop_imp_chain_b : Prop := Base → unique_delta_existence
def base_implies_rank_decomposition : Prop := Base → rank_decomposition_property
def base_implies_flag_decomposition : Prop := Base → flag_decomposition_property
def base_implies_positivity_and_nonvanishing : Prop := Base → positivity_and_nonvanishing_property
def base_implies_valuation_subring_bounded_valuation_module_main_theorems_3 : Prop := Base → valuation_subring_bounded_property
def ring_homomorphism_extension_prop : Prop := Base → basis_element_not_in_span
def base_and_props_implies_prop_g : Prop := Base → positivity_and_nonvanishing_property → valuation_subring_bounded_property → existence_of_nonzero_valuation_element
def field_element_factorization_alias : Prop := field_element_factorization_property
def prop_j_implication : Prop := matrix_split_data
def active_vertex_implies_extending_reduced_basis : Prop := Sub
def sub_implies_unique_extension : Prop := Sub → unique_extension_property_valuation_module_main_theorems
def prop_alias_c : Prop := regularity_lift_condition
def prop_a_implies_prop_d : Prop := regularity_lift_condition → weight_below_after_subtracting_monomial
def prop_a_implies_prop_e : Prop := regularity_lift_condition → delta_function_structure
def multiset_symmetric_sum_identity_alias : Prop := multiset_symmetric_sum_identity
def degree_bound_existence_alias : Prop := degree_bound_existence_valuation_module_main_theorems
def prop_full_chain_to_conclusion : Prop := unique_extension_property_valuation_module_main_theorems → regularity_lift_condition → epi_spec_lifting_property
def val_prop_3 : Prop := l_function_analytic
def splitting_field_implication : Prop := Base → abelian_data

end bounded_height_framework.scheme_height_bounds.integral_element_structure
