import Proofs.theta_series_quadratic_forms_5

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def toC (A : matrix_over g ℝ) : matrix_over g ℂ := A.map ofReal
def cons_bit (𝔩 : Lie g) : Submodule ℂ (matrix_over g ℂ) := Submodule.span ℂ ((fun A => toC (toR A)) '' (𝔩 : Set (matrix_over g ℚ)))
def neg_j_times_tau (τ : triplet_structure g) : matrix_over g ℝ := -(J (Fin g) ℝ * cast_to_complex τ)
def conjugate_tau (τ : triplet_structure g) : triplet_structure g := τ.map (starRingEnd ℂ)
def co (τ₀ τ : triplet_structure g) : triplet_structure g := (τ - conjugate_tau τ₀)⁻¹ - (τ₀ - conjugate_tau τ₀)⁻¹
def inverse_cayley_shift (τ₀ s : triplet_structure g) : triplet_structure g := conjugate_tau τ₀ + ((τ₀ - conjugate_tau τ₀)⁻¹ + s)⁻¹
def evaluated_family_in_kernel (τ₀ s : triplet_structure g) : matrix_over g ℂ := extract_row_from_torus (conjugate_tau τ₀) * s * tau_matrix (conjugate_tau τ₀)
def real_part_scaled_conjugate (τ₀ s : triplet_structure g) : matrix_over g ℝ := (evaluated_family_in_kernel τ₀ s).map fun z => 2 * z.re
open scoped ComplexOrder in
def p_adic_norm_bound (τ₀ : triplet_structure g) : Set (triplet_structure g) := {s | s.IsSymm ∧
  ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s).PosDef}
def slice (𝔩 : Lie g) (τ₀ : triplet_structure g) : Submodule ℂ (triplet_structure g) := Submodule.span ℂ {s | s.IsSymm ∧ evaluated_family_in_kernel τ₀ s ∈ cons_bit 𝔩}
def projection_structure_step_filtration_projection (𝔩 : Lie g) (N : ℕ) (v : indexed_function g ℤ) : Prop := 0 < N ∧
  ∀ A : matrix_over g ℤ, omega_is_good (primrec_fst_of_tuple v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • omega_is_good A - omega_is_good (primrec_fst_of_tuple v A)) * Y).trace = 0
def compatible_data (α : matrix_over g ℚ) (𝔩 coset_elem : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ α * A * α⁻¹ ∈ coset_elem
def multiplicative_map_preserves_nilpotent (S : Matrix (Fin g) (Fin g) ℝ) : matrix_over g ℝ := fromBlocks 0 S 0 0

def inverse_sq_list : Prop := ∀ g, (∀ τ ∈ symm_implies g, cast_to_complex τ * cast_to_complex τ = -1 ∧ anti_commutes_with_J (cast_to_complex τ) ∧ (neg_j_times_tau τ).PosDef ∧ (neg_j_times_tau τ).det = 1 ∧
  ∀ A, is_eigenvalue_condition τ A ↔ A = cast_to_complex τ) ∧ Set.InjOn cast_to_complex (symm_implies g) ∧ ContinuousOn cast_to_complex (symm_implies g) ∧ (symm_implies g).Nonempty
def symplectic_action_axiom : Prop := ∀ g, (∀ (γ : matrix_over g ℤ) τ, multiplicative_action_instance γ τ = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ) τ) ∧
  (∀ γ : multiplicative_submultiplicative g, omega_is_good γ.1 ∈ symplecticGroup (Fin g) ℚ ∧ ∀ τ ∈ symm_implies g, (den γ.1 τ).det ≠ 0 ∧
    ∀ δ : multiplicative_submultiplicative g, den (δ * γ).1 τ = den δ.1 (multiplicative_action_instance γ.1 τ) * den γ.1 τ) ∧
  (∀ τ : triplet_structure g, mobius_transform_matrix_quadratic_form_bounds 1 τ = τ ∧ mobius_transform_matrix_quadratic_form_bounds (-1) τ = τ) ∧
  ∀ α ∈ symplecticGroup (Fin g) ℚ, ContinuousOn (mobius_transform_matrix_quadratic_form_bounds α) (symm_implies g) ∧ ∀ τ ∈ symm_implies g, mobius_transform_matrix_quadratic_form_bounds α τ ∈ symm_implies g ∧
    cast_to_complex (mobius_transform_matrix_quadratic_form_bounds α τ) = toR α * cast_to_complex τ * (toR α)⁻¹ ∧
    ∀ β ∈ symplecticGroup (Fin g) ℚ, mobius_transform_matrix_quadratic_form_bounds (β * α) τ = mobius_transform_matrix_quadratic_form_bounds β (mobius_transform_matrix_quadratic_form_bounds α τ)
def pade_approximation_main : Prop := ∀ g, (∀ U : Submodule ℚ (matrix_over g ℚ), Module.finrank ℝ (real_span_of_rational_set (U : Set (matrix_over g ℚ))) = Module.finrank ℚ U ∧
    ∃ T : Finset (matrix_over g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0) ∧
  (∀ (T : Set (matrix_over g ℚ)) (Y : matrix_over g ℝ), Y ∈ real_span_of_rational_set {A | ∀ B ∈ T, (B * A).trace = 0} ↔
    ∀ B ∈ T, (toR B * Y).trace = 0) ∧
  ∀ (𝔩 : Lie g), (∀ Y Z : matrix_over g ℝ, toC Y + I • toC Z ∈ cons_bit 𝔩 ↔ Y ∈ real_span_lie 𝔩 ∧ Z ∈ real_span_lie 𝔩) ∧
    (∀ A, toR A ∈ real_span_lie 𝔩 ↔ A ∈ 𝔩) ∧ (∀ Y ∈ real_span_lie 𝔩, ∀ Z ∈ real_span_lie 𝔩, Y * Z - Z * Y ∈ real_span_lie 𝔩) ∧
    real_span_lie 𝔩 ≤ (real_span_lie 𝔩).topologicalClosure ∧ (real_span_lie 𝔩 : Set (matrix_over g ℝ)) ⊆ closure (toR '' (𝔩 : Set (matrix_over g ℚ)))
def analytic_coordinate_subalgebra : Prop := ∀ g, (∀ 𝒮 : Set (Lie g), real_span_lie (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, real_span_lie 𝔥) ∧
  (∃ 𝔰 : Lie g, (∀ A, A ∈ 𝔰 ↔ anti_commutes_with_J A) ∧ ∀ Y, Y ∈ real_span_lie 𝔰 ↔ anti_commutes_with_J Y) ∧
  (∀ (𝔩 : Lie g) Y, Y ∈ real_span_lie 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ real_span_lie 𝔩) ∧
  (∀ T : Set (matrix_over g ℚ), ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
    ∀ Y, Y ∈ real_span_lie 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y) ∧
  ∀ τ ∈ symm_implies g, good_sequence_properties (minimal_sub_object τ) τ ∧ ∀ 𝔥, cast_to_complex τ ∈ real_span_lie 𝔥 → minimal_sub_object τ ≤ 𝔥
def gram_matrix_determinant : Prop := ∀ g (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ → (∀ Y ∈ real_span_lie 𝔩, cast_to_complex τ * Y * cast_to_complex τ ∈ real_span_lie 𝔩) ∧
  (∀ Y ∈ real_span_lie 𝔩, (∀ Z ∈ real_span_lie 𝔩, (Y * Z).trace = 0) → Y = 0) ∧ (∃ N, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) N) ∧
  (∀ N, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) N ↔ ∃ v, projection_structure_step_filtration_projection 𝔩 N v) ∧
  (∃ A ∈ real_span_lie 𝔩, ∀ Y ∈ real_span_lie 𝔩, (cast_to_complex τ - A) * Y = Y * (cast_to_complex τ - A) ∧ ((cast_to_complex τ - A) * Y).trace = 0) ∧
  ∀ N v, projection_structure_step_filtration_projection 𝔩 N v → let e := primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ))
    (∀ Y, e Y ∈ real_span_lie 𝔩) ∧ (∀ Y ∈ real_span_lie 𝔩, e Y = (N : ℝ) • Y) ∧ (∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) ∧
    ∀ Y, e (cast_to_complex τ * Y - Y * cast_to_complex τ) = cast_to_complex τ * e Y - e Y * cast_to_complex τ
def block_matrix_decomposition_2 : Prop := ∀ g, ∀ τ₀ ∈ symm_implies g, (∀ τ ∈ symm_implies g, co τ₀ τ ∈ p_adic_norm_bound τ₀ ∧ inverse_cayley_shift τ₀ (co τ₀ τ) = τ) ∧
  (∀ s ∈ p_adic_norm_bound τ₀, inverse_cayley_shift τ₀ s ∈ symm_implies g ∧ co τ₀ (inverse_cayley_shift τ₀ s) = s ∧ ((τ₀ - conjugate_tau τ₀)⁻¹ + s).det ≠ 0) ∧
  co τ₀ τ₀ = 0 ∧ Convex ℝ (p_adic_norm_bound τ₀) ∧ (∃ O, IsOpen O ∧ p_adic_norm_bound τ₀ = O ∩ {s | s.IsSymm}) ∧
  ContinuousOn (co τ₀) (symm_implies g) ∧ ContinuousOn (inverse_cayley_shift τ₀) (p_adic_norm_bound τ₀)
def transfer_data_structure_lie_adjugation_intertwining : Prop := ∀ g, ∀ τ₀ ∈ symm_implies g, (∀ s : triplet_structure g, s.IsSymm → anti_commutes_with_J (real_part_scaled_conjugate τ₀ s) ∧ real_part_scaled_conjugate τ₀ s ∈ mono_order τ₀) ∧
  (∀ Y ∈ mono_order τ₀, anti_commutes_with_J Y → ∃! s : triplet_structure g, s.IsSymm ∧ real_part_scaled_conjugate τ₀ s = Y) ∧
  (∀ s ∈ p_adic_norm_bound τ₀, cast_to_complex (inverse_cayley_shift τ₀ s) * (1 + real_part_scaled_conjugate τ₀ s) = (1 + real_part_scaled_conjugate τ₀ s) * cast_to_complex τ₀ ∧
    (neg_j_times_tau τ₀ * (1 - real_part_scaled_conjugate τ₀ s * real_part_scaled_conjugate τ₀ s)).PosDef) ∧
  ∀ 𝔩 : Lie g, compatible_tau_lie 𝔩 τ₀ → (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ real_part_scaled_conjugate τ₀ s ∈ real_span_lie 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ evaluated_family_in_kernel τ₀ s ∈ cons_bit 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = product_height 𝔩 τ₀ ∧ Module.finrank ℝ ↥(real_span_lie 𝔩 ⊓ mono_order τ₀) = 2 * product_height 𝔩 τ₀
def polynomial_representation_cayley : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Q Y : Matrix κ κ ℝ), Q.PosDef → (Q * Y).IsSymm →
  (Q * (1 - Y * Y)).PosDef → ∃ q : Polynomial ℝ,
    Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * Polynomial.aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q
def saturation_subalgebra : Prop := ∀ g (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → ∀ τ ∈ symm_implies g, τ ∈ shifted_set 𝔩 τ₀ ↔ co τ₀ τ ∈ slice 𝔩 τ₀
def galois_gl_finite_fiber : Prop := ∀ g (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → τ₀ ∈ shifted_set 𝔩 τ₀ ∧
  (∀ τ ∈ shifted_set 𝔩 τ₀, compatible_tau_lie 𝔩 τ ∧ shifted_set 𝔩 τ = shifted_set 𝔩 τ₀ ∧ product_height 𝔩 τ = product_height 𝔩 τ₀) ∧
  (∀ τ ∈ symm_implies g, τ ∈ closure (shifted_set 𝔩 τ₀) → τ ∈ shifted_set 𝔩 τ₀) ∧
  (∀ coset_elem, compatible_tau_lie coset_elem τ₀ → (shifted_set 𝔩 τ₀ ⊆ shifted_set coset_elem τ₀ ↔ real_span_lie 𝔩 ⊓ mono_order τ₀ ≤ real_span_lie coset_elem) ∧
    (shifted_set 𝔩 τ₀ ⊆ shifted_set coset_elem τ₀ → product_height 𝔩 τ₀ ≤ product_height coset_elem τ₀ ∧ (product_height coset_elem τ₀ ≤ product_height 𝔩 τ₀ → shifted_set 𝔩 τ₀ = shifted_set coset_elem τ₀))) ∧
  ∀ (O : Set (triplet_structure g)) (𝒳 : Set (Set (triplet_structure g))), IsOpen O → τ₀ ∈ O → 𝒳.Finite →
    (∀ X ∈ 𝒳, ∃ coset_elem τ', compatible_tau_lie coset_elem τ' ∧ X = shifted_set coset_elem τ') → O ∩ shifted_set 𝔩 τ₀ ⊆ ⋃₀ 𝒳 → ∃ X ∈ 𝒳, shifted_set 𝔩 τ₀ ⊆ X
def field_descent_valuation : Prop := ∀ g (𝔩 : Lie g) τ, (compatible_tau_lie 𝔩 τ → ∃ w_lie_elem ≤ 𝔩, stewart_theorem_identity w_lie_elem τ ∧ shifted_set w_lie_elem τ = shifted_set 𝔩 τ ∧ 𝔩 ≤ w_lie_elem.normalizer) ∧
  (stewart_theorem_identity 𝔩 τ → (∀ τ₁ ∈ shifted_set 𝔩 τ, stewart_theorem_identity 𝔩 τ₁) ∧
    (∀ A ∈ 𝔩, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}) ∧
    ∀ coset_elem τ', compatible_tau_lie coset_elem τ' → shifted_set 𝔩 τ ⊆ shifted_set coset_elem τ' → 𝔩 ≤ coset_elem)
def axiom_dimension_formula : Prop := ∀ g (τ : triplet_structure g), (∀ 𝔥 : Lie g, τ ∈ h_omega_set 𝔥 → ∃ witness_lie, good_sequence_properties witness_lie τ ∧ h_omega_set witness_lie = h_omega_set 𝔥) ∧
  (∀ 𝔥 : Lie g, good_sequence_properties 𝔥 τ → compatible_tau_lie 𝔥 τ ∧ h_omega_set 𝔥 = shifted_set 𝔥 τ ∧ (∀ τ', τ' ∈ h_omega_set 𝔥 ↔ compatible_tau_lie 𝔥 τ') ∧
    (∀ τ', τ' ∈ h_omega_set 𝔥 ↔ good_sequence_properties 𝔥 τ') ∧ sd τ ≤ product_height 𝔥 τ ∧ (product_height 𝔥 τ ≤ sd τ → slice 𝔥 τ = slice (minimal_sub_object τ) τ)) ∧
  (∀ 𝔩 : Lie g, compatible_tau_lie 𝔩 τ → ∃ 𝔥, good_sequence_properties 𝔥 τ ∧ shifted_set 𝔩 τ ⊆ h_omega_set 𝔥 ∧ minimal_sub_object τ ≤ 𝔥 ∧
    product_height 𝔥 τ + Module.finrank ℂ ↥(slice 𝔩 τ ⊓ slice (minimal_sub_object τ) τ) = sd τ + product_height 𝔩 τ) ∧
  (τ ∈ symm_implies g → compatible_tau_lie ⊥ τ ∧ shifted_set ⊥ τ = {τ} ∧ ∃ 𝔰, good_sequence_properties 𝔰 τ ∧ h_omega_set 𝔰 = symm_implies g ∧ product_height 𝔰 τ = g * (g + 1) / 2)
def axiom_equivariance : Prop := ∀ g, ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ 𝔩, ∃ coset_elem, compatible_data α 𝔩 coset_elem) ∧
  (∀ τ ∈ symm_implies g, compatible_data α (minimal_sub_object τ) (minimal_sub_object (mobius_transform_matrix_quadratic_form_bounds α τ)) ∧ sd (mobius_transform_matrix_quadratic_form_bounds α τ) = sd τ ∧ (matrix_entrywise_bounded_analytic τ → matrix_entrywise_bounded_analytic (mobius_transform_matrix_quadratic_form_bounds α τ))) ∧
  ∀ 𝔩 coset_elem, compatible_data α 𝔩 coset_elem → Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 ∧
    (∀ γ : multiplicative_submultiplicative g, α = omega_is_good γ.1 → ∀ N, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) N → valuation_divisibility_property_bounded_integer_matrix_constructions (coset_elem : Set (matrix_over g ℚ)) N) ∧
    ∀ τ ∈ symm_implies g, (compatible_tau_lie 𝔩 τ → compatible_tau_lie coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ)) ∧ (stewart_theorem_identity 𝔩 τ → stewart_theorem_identity coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ)) ∧
      (good_sequence_properties 𝔩 τ → good_sequence_properties coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ)) ∧ mobius_transform_matrix_quadratic_form_bounds α '' shifted_set 𝔩 τ = shifted_set coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ) ∧ product_height coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ) = product_height 𝔩 τ
def integrality_implies_lie_condition_matrix_quadratic_form_bounds_2 : Prop := ∀ g (𝔩 : Lie g) N v τ₀, compatible_tau_lie 𝔩 τ₀ → projection_structure_step_filtration_projection 𝔩 N v → ∀ τ ∈ symm_implies g,
  (good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ↔ compatible_tau_lie 𝔩 τ)
def complex_direction_in_slice : Prop := ∀ g (𝔩 : Lie g) τ (S : Matrix (Fin g) (Fin g) ℝ), compatible_tau_lie 𝔩 τ → multiplicative_map_preserves_nilpotent S ∈ real_span_lie 𝔩 →
  ∀ z : ℂ, τ + z • S.map ofReal ∈ symm_implies g → τ + z • S.map ofReal ∈ shifted_set 𝔩 τ
def special_element_in_closure : Prop := ∀ g (𝔥 : Lie g) τ, good_sequence_properties 𝔥 τ → τ ∈ closure {x ∈ h_omega_set 𝔥 | matrix_entrywise_bounded_analytic x}
def special_elements_countable_zero_rank : Prop := ∀ g, {τ : triplet_structure g | matrix_entrywise_bounded_analytic τ}.Countable ∧ ∀ τ : triplet_structure g, matrix_entrywise_bounded_analytic τ → sd τ = 0

end matrix_quadratic_form_bounds
