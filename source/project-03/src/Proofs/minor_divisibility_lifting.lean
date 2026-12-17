module
public import Proofs.framed_variety_base_change

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

def minor_divisibility_lifting : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (i : F.Open) (E : Fin g → F.base_type_2) (h : R), h ≠ 0 → F.den i * F.minor E ∣ h →
      ∃ π : framed_variety_data F (adjoin_inverse_eval K h), π.base = E

def conjunction_of_hypotheses_implies_lifting : Prop :=
  away_localization_property → smooth_and_lifting_property → derivative_and_volume_preservation_property → localization_preserves_span_and_independence_valuation_ring_division_transfer_2 → localization_preserves_module_decomposition_valuation_ring_division_transfer_2 →
    localization_module_rank_bound_valuation_ring_division_transfer_2 → localization_preserves_witness_property → ideal_map_coefficient_transfer_valuation_ring_division_transfer_3 → minor_divisibility_lifting

def coordinate_ring_homomorphism_property : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (k : Type) [Field k] (ρ : F.extension_data_valuation_ring_integral_closure k) (i : F.Open) (h : R) (L : Type) [Field L]
    [Algebra ρ.Red L] [IsFractionRing ρ.Red L] [Algebra (adjoin_inverse_eval K h) L], h ≠ 0 → F.den i ∣ h →
    (∀ r, algebraMap (adjoin_inverse_eval K h) L (algebraMap R _ r) = algebraMap ρ.Red L (ρ.red r)) →
      nonzero_divisor_tensor_condition (adjoin_inverse_eval K h) L F.coord

def hypotheses_implies_coordinate_property_valuation_ring_division_transfer_2 : Prop := away_localization_property → smooth_and_lifting_property → coordinate_ring_homomorphism_property

def denominator_power_in_minor_ideal : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (i : F.Open), ∃ m : ℕ, F.den i ^ m ∈ Ideal.span (Set.range F.minor)

def hypotheses_implies_denominator_ideal : Prop := away_localization_property → denominator_power_in_minor_ideal

def integral_element_descent : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (k : Type) [Field k] (ρ : F.extension_data_valuation_ring_integral_closure k) (L : Type) [Field L] [Algebra ρ.Red L]
    [IsFractionRing ρ.Red L] (z : L), (∀ i E, ρ.red (F.minor E) ≠ 0 → ∃ (n : ℕ) (w : ρ.Red),
      algebraMap ρ.Red L (ρ.red (F.den i * F.minor E)) ^ n * z = algebraMap ρ.Red L w) →
      ∃ w, algebraMap ρ.Red L w = z

def denominator_ideal_implies_integral_descent_valuation_ring_division_transfer_2 : Prop := denominator_power_in_minor_ideal → integral_element_descent

def existence_of_discriminant : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : framed_variety_data F B), base_change_condition_prop F B T → ∃ 𝒟 : base_changed_data_type F B T, π.canonical_base_change_spec 𝒟

def existence_implies_main_valuation_ring_division_transfer : Prop :=
  adjoin_smooth_formally_smooth_transfer_valuation_ring_division_transfer_2 → nonzero_y_implies_kahler_vanishing → basis_of_kahler_differentials_from_minor → existence_of_diaphragm_structure_descent_data_frobenius_lifting_2 → existence_of_discriminant

def existence_of_measure : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : framed_variety_data F B) (𝒟 : base_changed_data_type F B T), base_change_condition_prop F B T → π.canonical_base_change_spec 𝒟 →
      ∃ μ : base_change_index_type 𝒟, π.base_change_function_spec μ

def measure_property_transfer : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : framed_variety_data F B) (𝒟 : base_changed_data_type F B T) (μ : base_change_index_type 𝒟), base_change_condition_prop F B T →
    π.canonical_base_change_spec 𝒟 → π.base_change_function_spec μ → μ.matrix_split_data

def prior_hypotheses_implies_measure_transfer_valuation_ring_division_transfer_2 : Prop := minor_determinant_identities → measure_property_transfer

def form_evaluation_formula : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : framed_variety_data F B) (𝒟 : base_changed_data_type F B T) (μ : base_change_index_type 𝒟),
    π.canonical_base_change_spec 𝒟 → π.base_change_function_spec μ → ∀ (s : span_power B F.coord F.order)
      (z : 𝒟.degree_submodule F.order), (z : T ⊗[B] normalized_weyl_element B F.coord) =
        (1 : T) ⊗ₜ[B] graded_component_map_valuation_ring_division_transfer B F.coord F.origin F.order s → ∀ E j l,
      μ.form (E, j, l) (𝒟.derivation_map_descent_data_morphisms_pole_submodules z) = algebraMap B T (π.form l
        ⟨_, π.graded_localization.field_preserves_ideal_up_to_power F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system E j F.origin s.2⟩)

def prior_hypotheses_implies_form_formula : Prop := minor_determinant_identities → form_evaluation_formula

def measure_rank_property : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : framed_variety_data F B) (𝒟 : base_changed_data_type F B T) (μ : base_change_index_type 𝒟), base_change_condition_prop F B T →
    π.canonical_base_change_spec 𝒟 → π.base_change_function_spec μ → μ.matrix_column_space F.rank

def form_formula_implies_rank_property_valuation_ring_division_transfer_2 : Prop := form_evaluation_formula → measure_rank_property

def linear_independence_existence_valuation_ring_division_transfer : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : framed_variety_data F B) (𝒟 : base_changed_data_type F B T) (μ : base_change_index_type 𝒟), base_change_condition_prop F B T →
    π.canonical_base_change_spec 𝒟 → π.base_change_function_spec μ → ∀ (A : Type) [Field A] (x : T →+* A),
      (F.option_condition : A) ≠ 0 → (∃ e : 𝒟.adjoin_subalgebra 𝒟.origin →+* A, ∀ w, e (algebraMap _ _ w) = x w) ∧
        ∃ β : Fin F.rank → Fin F.order → F.base_type,
          LinearIndependent A fun b => μ.eval_variable_type x (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func (β b)))

def prior_hypotheses_implies_linear_independence : Prop := form_evaluation_formula → ring_hom_extension_property → linear_independence_existence_valuation_ring_division_transfer

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
