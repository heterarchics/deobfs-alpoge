module
public import Proofs.ideal_flat_base_transfer
public import Proofs.localization_transfer
public import Proofs.kahler_differential_basis

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

structure framed_variety_data (F : geometric_data_bundle R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K] where
  base : Fin g → F.base_type_2
  graded_localization : structure_data_graded_localization_algebra B F.base_type_2 g F.coord
  deriv_eq : ∀ j f, graded_localization.deriv j f = F.deriv j f
  field_eq : graded_localization.grading_map = F.grading_map
  discriminant_eq_2 : graded_localization.volume = F.volume
  as_determinant : ∀ E, graded_localization.minor E = algebraMap R B (F.minor E)
  h_minor_is_unit : IsUnit (graded_localization.minor base)
  injective : Function.Injective (algebraMap B K)
  smooth : ∀ c, Algebra.Smooth B (adjoin_subalgebra B F.coord c)
  faithful : ∀ c, graded_localization.kaehler_condition c
  cohomology_at_zero : algebraically_independent_graded_localization_algebra B F.coord
  pull_zero : ∀ (T : Type) [CommRing T] [Algebra B T] (q m : ℕ), F.order ≤ m →
    quotient_degree_condition (mapped_ideal_mv_poly B T F.coord) q m
  rank_le : Module.rank B (span_power B F.coord F.order) ≤ (F.rank + 1 : ℕ)
  form : F.monic_homogeneous_degree_condition → span_power B F.coord (F.order + 2) →ₗ[B] B
  form_eq : ∀ l γ, form l ⟨finsupp_single_sum F.coord γ, finsupp_single_sum_in_chart_scheme_span _ _ _⟩ =
    algebraMap R B (F.witt_vector_coefficient_evaluation l γ)
  span_decomposition : ∃ s : F.monic_homogeneous_degree_condition → span_power B F.coord (F.order + 2), ∀ t, t = ∑ l, form l t • s l
  independent : ∀ (A : Type) [Field A] (x : B →+* A), (F.option_condition : A) ≠ 0 →
    ∃ β : Fin F.rank → Fin F.order → F.base_type,
      LinearIndependent A fun b (l : (Fin g → F.base_type_2) × Fin g × F.monic_homogeneous_degree_condition) => x (form l.2.2
        ⟨_, graded_localization.field_preserves_ideal_up_to_power F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system l.1 l.2.1 F.origin
          (finsupp_single_sum_in_chart_scheme_span _ F.coord (β b))⟩)
  exists_point : ∀ (A : Type) [Field A] (x : B →+* A),
    ∃ e : adjoin_subalgebra B F.coord F.origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  formally_smooth : Algebra.FormallySmooth ℤ B
  formally_smooth_2 : Algebra.FormallySmooth R B
  comm_ring_polynomial_derivative_structure : ∀ f, kaehler_derivation_splitting ℤ (fun i => algebraMap R B (F.frame f i))
    (algebraMap R B (F.jacobian f))

variable (F : geometric_data_bundle R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
  [CommRing T] [Algebra B T]

abbrev base_changed_data_type : Type := geometric_setup_linear_recurrence_and_polynomial_bounds g F.order (F.order + 2) F.base_type B (normalized_weyl_element B F.coord) T
  (T ⊗[B] normalized_weyl_element B F.coord)

abbrev base_change_condition_prop : Prop := degree_preservation_with_transcendental B T F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin F.order

abbrev base_change_pole_unit : F.base_type → (T ⊗[B] normalized_weyl_element B F.coord)ˣ :=
  tensor_right_unit B T F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin

abbrev base_change_linear_map (m : ℕ) : T ⊗[B] span_power B F.coord m →ₗ[T] T ⊗[B] normalized_weyl_element B F.coord :=
  (graded_component_map_valuation_ring_division_transfer B F.coord F.origin m).baseChange T

variable {F B T}

abbrev base_change_index_type (𝒟 : base_changed_data_type F B T) : Type :=
  𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules (Fin F.order → F.base_type) ((Fin g → F.base_type_2) × Fin g × F.monic_homogeneous_degree_condition)

namespace framed_variety_data

variable (π : framed_variety_data F B)

def action_2 (i : Fin g) : B := first_entry_indicator (π.graded_localization.minor π.base) i

def iterate_residue (E : Fin g → F.base_type_2) (j i : Fin g) : B :=
  π.graded_localization.minor (Function.update E j (π.base i)) * π.action_2 i

def canonical_base_change_spec (𝒟 : base_changed_data_type F B T) : Prop :=
  𝒟.base = algebraMap B T ∧ (∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v) ∧
    𝒟.jacobian_alg_hom = ratio_subalgebra_descent_data_frobenius_lifting B (ratio_is_unit B F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin) ∧
    𝒟.adjoin_subalgebra = ratio_subalgebra_descent_data_frobenius_lifting T (base_change_pole_unit F B T) ∧
    (∀ c, 𝒟.pole c = ((base_change_pole_unit F B T c)⁻¹ : (T ⊗[B] normalized_weyl_element B F.coord)ˣ)) ∧
    𝒟.origin = F.origin ∧ ∀ i (v : normalized_weyl_element B F.coord),
      algebraMap B K (π.action_2 i) * (𝒟.derivation_family i v : K) = π.graded_localization.field π.base i v

def base_change_function_spec {𝒟 : base_changed_data_type F B T} (μ : base_change_index_type 𝒟) : Prop :=
  (∀ β, (μ.func β : T ⊗[B] normalized_weyl_element B F.coord) = ∏ i, (base_change_pole_unit F B T (β i) : T ⊗[B] _)) ∧
    ∀ E j l (ω : 𝒟.triple_from_pair) (t : T ⊗[B] span_power B F.coord (F.order + 2)),
      algebraMap B T (π.graded_localization.minor π.base) • base_change_linear_map F B T _ t =
        ∑ i, algebraMap B T (π.iterate_residue E j i) • (ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i →
      μ.form (E, j, l) ω = linear_map_tensor_base_change B T (π.form l) t

end framed_variety_data

def grading_scale_condition {𝒟 : base_changed_data_type F B T} (Γ : 𝒟.graded_torsor_data) : Prop :=
  (∀ (d : ℤ) b, b ∈ Γ.graded_torsor_sets d ↔ F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b) ∧
    ∀ (d : ℤ) (v : normalized_weyl_element B F.coord), v ∈ Γ.degree d ↔ F.scale v = 2 ^ d * (v : K)

variable (F) in
def cyclic_index_weight (i : Fin g) : ℤ :=
  if (i : ℕ) = 0 then F.degree_field + (g - 1 : ℤ) * F.natural_number_field else -F.natural_number_field

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
