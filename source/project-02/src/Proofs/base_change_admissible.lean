import Proofs.adic_height_growth_bound
import Proofs.jacobian_chart_compatibility
import Proofs.discriminant_conductor_bound

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
open adelic_structure
open integral_covering_and_lifting.coefficient_bundle (pair_with_step_bound)

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : Subalgebra F F⸨X⸩}

def compatible_field_extension {A' : Subalgebra L L⸨X⸩} (j : A →+* A') : Prop :=
  (∀ f, (j f).1 = f.1.map (algebraMap F L)) ∧ Submodule.span L (Set.range j) = ⊤

def is_admissible_data_valuation_base_change (g : ℕ) (w : AbsoluteValue F ℝ) (ι : A →ₐ[F] F⸨X⸩) (μ : F) {O : Subring F} (B : Subalgebra O A) : Prop :=
  local_chart_compatibility g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧ (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧
    Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def is_separated_by_valuation {R : Type} [CommRing R] [Algebra F R] {n : ℕ} (χ : Fin n → R →ₐ[F] L) (B : Set R) (v : L → ℝ) : Prop :=
  ∀ i, (∀ f ∈ B, v (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, v (χ i f - χ j f) = 1
end

def structure_embedding : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (A : Subalgebra F F⸨X⸩),
  (∃ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), compatible_field_extension j) ∧ ∀ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'),
    compatible_field_extension j → (∀ (ι : Type) (b : ι → A), LinearIndependent F b → LinearIndependent L (j ∘ b)) ∧
      ∀ (T : Type) [CommRing T] [Algebra L T] (φ : A →+* T),
        (∀ c, φ (algebraMap F A c) = algebraMap L T (algebraMap F L c)) → ∃ φ' : A' →ₐ[L] T, ∀ f, φ' (j f) = φ f

def base_change_preserves_property_g : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), compatible_field_extension j → smooth_subalgebra_with_pole_count g A → smooth_subalgebra_with_pole_count g A'

def base_change_preserves_admissible_data : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A') (w : FinitePlace F) (v : FinitePlace L) ι μ
  (O : Subring F) (B : Subalgebra O A), 0 < g → compatible_field_extension j → smooth_subalgebra_with_pole_count g A → v ∈ gen_set_at_j L {w} →
  is_admissible_data_valuation_base_change g w.1 ι μ B → ∃ (ι' : A' →ₐ[L] L⸨X⸩) (O' : Subring L) (B' : Subalgebra O' A'),
    is_admissible_data_valuation_base_change g v.1 ι' (algebraMap F L μ) B' ∧ (B' : Set A') = Submodule.span O' (j '' B)

def quotient_finite_over_base : Prop := ∀ (F : Type) [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (I : Ideal A), smooth_subalgebra_with_pole_count g A →
  I ≠ ⊥ → Module.Finite F (A ⧸ I)

def bounded_approximation_arrays : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (I : Ideal R),
  I.IsRadical → Module.Finite F (R ⧸ I) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
    (χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L), IsGalois F L ∧ finrank F L ≤ (finrank F (R ⧸ I)).factorial ∧
      Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧ ∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧
        ((∀ i f, σ (χ i f) = χ i f) → σ = 1)

def separation_from_formally_unramified : Prop := ∀ (F L R : Type) [Field F] [Field L] [NumberField L] [Algebra F L] [CommRing R]
  [Algebra F R] (n : ℕ) (I : Ideal R) (χ : Fin n → R →ₐ[F] L) (v : FinitePlace L) (O : Subring F) (B : Subalgebra O R),
  (∀ a ∈ O, v (algebraMap F L a) ≤ 1) → Submodule.span F (B : Set R) = ⊤ → Module.Finite O (B ⧸ I.comap B.val) →
  Algebra.FormallyUnramified O (B ⧸ I.comap B.val) → Function.Injective χ → (∀ i, ∀ f ∈ I, χ i f = 0) →
    is_separated_by_valuation χ B v

def unramified_from_galois_separation_valuation_base_change_2 : Prop := ∀ (F L R : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] [CommRing R] [Algebra F R] (n : ℕ) (χ : Fin n → R →ₐ[F] L) (B : Set R) (w : FinitePlace F),
  (∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧ ((∀ i f, σ (χ i f) = χ i f) → σ = 1)) →
  (∀ v ∈ gen_set_at_j L {w}, is_separated_by_valuation χ B v) → Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def lift_embedding_through_base_change : Prop := ∀ (F L E : Type) [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E] [Algebra F E]
  [IsScalarTower F L E] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A')
  (χ : Fin n → A →ₐ[F] E) (χ' : Fin n → A' →ₐ[L] L) (v : AbsoluteValue E ℝ) ι' μ, compatible_field_extension j →
  (∀ i f, χ i f = algebraMap L E (χ' i (j f))) → approximation_property_height_bound_conjectures_3 g χ' v ι' μ → ∃ ι, adic_polynomial_approximation_property g χ v ι μ

def galois_correspondence_structure : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → 0 ≤ B →
  uniform_height_bound_statement_height_bound_conjectures_3_3 g n (r * n.factorial) ε B → height_bound_for_radical_ideals g n r ε (B + 2 * r * n.factorial)

def implies_base_change_preservation_valuation_base_change_3 : Prop := pair_with_step_bound → structure_embedding → base_change_preserves_property_g
def implies_admissible_base_change : Prop := pair_with_step_bound → conductor_properties_conjecture → structure_embedding → base_change_preserves_admissible_data
def pair_step_bound_implies_quotient_finite : Prop := pair_with_step_bound → quotient_finite_over_base
def long_chain_to_bounded_coefficient_condition : Prop := conductor_properties_conjecture → discriminant_conductor_inequality → structure_embedding → base_change_preserves_property_g → base_change_preserves_admissible_data → quotient_finite_over_base →
  bounded_approximation_arrays → separation_from_formally_unramified → unramified_from_galois_separation_valuation_base_change_2 → lift_embedding_through_base_change → galois_correspondence_structure

theorem apply_long_chain_implication (ext : structure_embedding) (def_X : implies_base_change_preservation_valuation_base_change_3) (model : implies_admissible_base_change) (finrank_quotient_I_eq_a : pair_step_bound_implies_quotient_finite)
    (split : bounded_approximation_arrays) (union_translated_tiles : separation_from_formally_unramified) (quotient_formally_unramified_five_adic_dvr_construction : unramified_from_galois_separation_valuation_base_change_2) (affine_ratio_map : lift_embedding_through_base_change)
    (last : long_chain_to_bounded_coefficient_condition) (c : pair_with_step_bound) (tensor_add_subgroup_closure : conductor_properties_conjecture) (derivative_of_minimal_polynomial : discriminant_conductor_inequality) : galois_correspondence_structure :=
  last tensor_add_subgroup_closure derivative_of_minimal_polynomial ext (def_X c ext) (model c tensor_add_subgroup_closure ext) (finrank_quotient_I_eq_a c) split union_translated_tiles quotient_formally_unramified_five_adic_dvr_construction affine_ratio_map

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
