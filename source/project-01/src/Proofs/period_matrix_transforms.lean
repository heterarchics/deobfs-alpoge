import Proofs.theta_series_quadratic_forms_5

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def toC (A : real_matrix g ℝ) : real_matrix g ℂ := A.map ofReal
def cons_bit (𝔩 : Lie g) : Submodule ℂ (real_matrix g ℂ) := Submodule.span ℂ ((fun A => toC (toR A)) '' (𝔩 : Set (real_matrix g ℚ)))
def neg_j_times_tau (τ : valuation_ring_structure g) : real_matrix g ℝ := -(J (Fin g) ℝ * cast_to_complex τ)
def d_minus (τ : valuation_ring_structure g) : valuation_ring_structure g := τ.map (starRingEnd ℂ)
def co (τ₀ τ : valuation_ring_structure g) : valuation_ring_structure g := (τ - d_minus τ₀)⁻¹ - (τ₀ - d_minus τ₀)⁻¹
def inverse_cayley_shift (τ₀ s : valuation_ring_structure g) : valuation_ring_structure g := d_minus τ₀ + ((τ₀ - d_minus τ₀)⁻¹ + s)⁻¹
def exists_measurable (τ₀ s : valuation_ring_structure g) : real_matrix g ℂ := extract_row_from_torus (d_minus τ₀) * s * tau_matrix (d_minus τ₀)
def real_part_scaled_conjugate (τ₀ s : valuation_ring_structure g) : real_matrix g ℝ := (exists_measurable τ₀ s).map fun z => 2 * z.re
open scoped ComplexOrder in
def field_sum_sq_bound (τ₀ : valuation_ring_structure g) : Set (valuation_ring_structure g) := {s | s.IsSymm ∧
  ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s).PosDef}
def slice (𝔩 : Lie g) (τ₀ : valuation_ring_structure g) : Submodule ℂ (valuation_ring_structure g) := Submodule.span ℂ {s | s.IsSymm ∧ exists_measurable τ₀ s ∈ cons_bit 𝔩}
def projection_structure_step_filtration_projection (𝔩 : Lie g) (N : ℕ) (v : indexed_function g ℤ) : Prop := 0 < N ∧
  ∀ A : real_matrix g ℤ, int_to_rat_matrix (primrec_fst_of_tuple v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (primrec_fst_of_tuple v A)) * Y).trace = 0
def galois_descent_data_galois_descent_framework (α : real_matrix g ℚ) (𝔩 coset_elem : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ α * A * α⁻¹ ∈ coset_elem
def nil_list (S : Matrix (Fin g) (Fin g) ℝ) : real_matrix g ℝ := fromBlocks 0 S 0 0

def inverse_sq_list : Prop := ∀ g, (∀ τ ∈ symm_implies g, cast_to_complex τ * cast_to_complex τ = -1 ∧ subring_second_projection_condition (cast_to_complex τ) ∧ (neg_j_times_tau τ).PosDef ∧ (neg_j_times_tau τ).det = 1 ∧
  ∀ A, is_eigenvalue_condition τ A ↔ A = cast_to_complex τ) ∧ Set.InjOn cast_to_complex (symm_implies g) ∧ ContinuousOn cast_to_complex (symm_implies g) ∧ (symm_implies g).Nonempty
def inductive_hypothesis : Prop := ∀ g, (∀ (γ : real_matrix g ℤ) τ, H_det_one γ τ = mobius_transform_matrix_quadratic_form_bounds (int_to_rat_matrix γ) τ) ∧
  (∀ γ : multiplicative_submultiplicative g, int_to_rat_matrix γ.1 ∈ symplecticGroup (Fin g) ℚ ∧ ∀ τ ∈ symm_implies g, (den γ.1 τ).det ≠ 0 ∧
    ∀ δ : multiplicative_submultiplicative g, den (δ * γ).1 τ = den δ.1 (H_det_one γ.1 τ) * den γ.1 τ) ∧
  (∀ τ : valuation_ring_structure g, mobius_transform_matrix_quadratic_form_bounds 1 τ = τ ∧ mobius_transform_matrix_quadratic_form_bounds (-1) τ = τ) ∧
  ∀ α ∈ symplecticGroup (Fin g) ℚ, ContinuousOn (mobius_transform_matrix_quadratic_form_bounds α) (symm_implies g) ∧ ∀ τ ∈ symm_implies g, mobius_transform_matrix_quadratic_form_bounds α τ ∈ symm_implies g ∧
    cast_to_complex (mobius_transform_matrix_quadratic_form_bounds α τ) = toR α * cast_to_complex τ * (toR α)⁻¹ ∧
    ∀ β ∈ symplecticGroup (Fin g) ℚ, mobius_transform_matrix_quadratic_form_bounds (β * α) τ = mobius_transform_matrix_quadratic_form_bounds β (mobius_transform_matrix_quadratic_form_bounds α τ)
def pade_approximation_main : Prop := ∀ g, (∀ U : Submodule ℚ (real_matrix g ℚ), Module.finrank ℝ (real_span_of_rational_set (U : Set (real_matrix g ℚ))) = Module.finrank ℚ U ∧
    ∃ T : Finset (real_matrix g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0) ∧
  (∀ (T : Set (real_matrix g ℚ)) (Y : real_matrix g ℝ), Y ∈ real_span_of_rational_set {A | ∀ B ∈ T, (B * A).trace = 0} ↔
    ∀ B ∈ T, (toR B * Y).trace = 0) ∧
  ∀ (𝔩 : Lie g), (∀ Y Z : real_matrix g ℝ, toC Y + I • toC Z ∈ cons_bit 𝔩 ↔ Y ∈ real_span_lie 𝔩 ∧ Z ∈ real_span_lie 𝔩) ∧
    (∀ A, toR A ∈ real_span_lie 𝔩 ↔ A ∈ 𝔩) ∧ (∀ Y ∈ real_span_lie 𝔩, ∀ Z ∈ real_span_lie 𝔩, Y * Z - Z * Y ∈ real_span_lie 𝔩) ∧
    real_span_lie 𝔩 ≤ (real_span_lie 𝔩).topologicalClosure ∧ (real_span_lie 𝔩 : Set (real_matrix g ℝ)) ⊆ closure (toR '' (𝔩 : Set (real_matrix g ℚ)))
def analytic_coordinate_subalgebra : Prop := ∀ g, (∀ 𝒮 : Set (Lie g), real_span_lie (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, real_span_lie 𝔥) ∧
  (∃ 𝔰 : Lie g, (∀ A, A ∈ 𝔰 ↔ subring_second_projection_condition A) ∧ ∀ Y, Y ∈ real_span_lie 𝔰 ↔ subring_second_projection_condition Y) ∧
  (∀ (𝔩 : Lie g) Y, Y ∈ real_span_lie 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ real_span_lie 𝔩) ∧
  (∀ T : Set (real_matrix g ℚ), ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
    ∀ Y, Y ∈ real_span_lie 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y) ∧
  ∀ τ ∈ symm_implies g, good_sequence_properties (minimal_sub_object τ) τ ∧ ∀ 𝔥, cast_to_complex τ ∈ real_span_lie 𝔥 → minimal_sub_object τ ≤ 𝔥
def gram_matrix_determinant : Prop := ∀ g (𝔩 : Lie g) τ, compatible_tau_lie 𝔩 τ → (∀ Y ∈ real_span_lie 𝔩, cast_to_complex τ * Y * cast_to_complex τ ∈ real_span_lie 𝔩) ∧
  (∀ Y ∈ real_span_lie 𝔩, (∀ Z ∈ real_span_lie 𝔩, (Y * Z).trace = 0) → Y = 0) ∧ (∃ N, is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N) ∧
  (∀ N, is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N ↔ ∃ v, projection_structure_step_filtration_projection 𝔩 N v) ∧
  (∃ A ∈ real_span_lie 𝔩, ∀ Y ∈ real_span_lie 𝔩, (cast_to_complex τ - A) * Y = Y * (cast_to_complex τ - A) ∧ ((cast_to_complex τ - A) * Y).trace = 0) ∧
  ∀ N v, projection_structure_step_filtration_projection 𝔩 N v → let e := primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ))
    (∀ Y, e Y ∈ real_span_lie 𝔩) ∧ (∀ Y ∈ real_span_lie 𝔩, e Y = (N : ℝ) • Y) ∧ (∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) ∧
    ∀ Y, e (cast_to_complex τ * Y - Y * cast_to_complex τ) = cast_to_complex τ * e Y - e Y * cast_to_complex τ
def block_matrix_decomposition_2 : Prop := ∀ g, ∀ τ₀ ∈ symm_implies g, (∀ τ ∈ symm_implies g, co τ₀ τ ∈ field_sum_sq_bound τ₀ ∧ inverse_cayley_shift τ₀ (co τ₀ τ) = τ) ∧
  (∀ s ∈ field_sum_sq_bound τ₀, inverse_cayley_shift τ₀ s ∈ symm_implies g ∧ co τ₀ (inverse_cayley_shift τ₀ s) = s ∧ ((τ₀ - d_minus τ₀)⁻¹ + s).det ≠ 0) ∧
  co τ₀ τ₀ = 0 ∧ Convex ℝ (field_sum_sq_bound τ₀) ∧ (∃ O, IsOpen O ∧ field_sum_sq_bound τ₀ = O ∩ {s | s.IsSymm}) ∧
  ContinuousOn (co τ₀) (symm_implies g) ∧ ContinuousOn (inverse_cayley_shift τ₀) (field_sum_sq_bound τ₀)
def field_extension_approximation : Prop := ∀ g, ∀ τ₀ ∈ symm_implies g, (∀ s : valuation_ring_structure g, s.IsSymm → subring_second_projection_condition (real_part_scaled_conjugate τ₀ s) ∧ real_part_scaled_conjugate τ₀ s ∈ P_monotone_decreasing τ₀) ∧
  (∀ Y ∈ P_monotone_decreasing τ₀, subring_second_projection_condition Y → ∃! s : valuation_ring_structure g, s.IsSymm ∧ real_part_scaled_conjugate τ₀ s = Y) ∧
  (∀ s ∈ field_sum_sq_bound τ₀, cast_to_complex (inverse_cayley_shift τ₀ s) * (1 + real_part_scaled_conjugate τ₀ s) = (1 + real_part_scaled_conjugate τ₀ s) * cast_to_complex τ₀ ∧
    (neg_j_times_tau τ₀ * (1 - real_part_scaled_conjugate τ₀ s * real_part_scaled_conjugate τ₀ s)).PosDef) ∧
  ∀ 𝔩 : Lie g, compatible_tau_lie 𝔩 τ₀ → (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ real_part_scaled_conjugate τ₀ s ∈ real_span_lie 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ exists_measurable τ₀ s ∈ cons_bit 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = ex_mem_degree_sum 𝔩 τ₀ ∧ Module.finrank ℝ ↥(real_span_lie 𝔩 ⊓ P_monotone_decreasing τ₀) = 2 * ex_mem_degree_sum 𝔩 τ₀
def polynomial_representation_cayley : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Q Y : Matrix κ κ ℝ), Q.PosDef → (Q * Y).IsSymm →
  (Q * (1 - Y * Y)).PosDef → ∃ q : Polynomial ℝ,
    Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * Polynomial.aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q
def saturation_subalgebra : Prop := ∀ g (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → ∀ τ ∈ symm_implies g, τ ∈ shifted_set 𝔩 τ₀ ↔ co τ₀ τ ∈ slice 𝔩 τ₀
def galois_gl_finite_fiber : Prop := ∀ g (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → τ₀ ∈ shifted_set 𝔩 τ₀ ∧
  (∀ τ ∈ shifted_set 𝔩 τ₀, compatible_tau_lie 𝔩 τ ∧ shifted_set 𝔩 τ = shifted_set 𝔩 τ₀ ∧ ex_mem_degree_sum 𝔩 τ = ex_mem_degree_sum 𝔩 τ₀) ∧
  (∀ τ ∈ symm_implies g, τ ∈ closure (shifted_set 𝔩 τ₀) → τ ∈ shifted_set 𝔩 τ₀) ∧
  (∀ coset_elem, compatible_tau_lie coset_elem τ₀ → (shifted_set 𝔩 τ₀ ⊆ shifted_set coset_elem τ₀ ↔ real_span_lie 𝔩 ⊓ P_monotone_decreasing τ₀ ≤ real_span_lie coset_elem) ∧
    (shifted_set 𝔩 τ₀ ⊆ shifted_set coset_elem τ₀ → ex_mem_degree_sum 𝔩 τ₀ ≤ ex_mem_degree_sum coset_elem τ₀ ∧ (ex_mem_degree_sum coset_elem τ₀ ≤ ex_mem_degree_sum 𝔩 τ₀ → shifted_set 𝔩 τ₀ = shifted_set coset_elem τ₀))) ∧
  ∀ (O : Set (valuation_ring_structure g)) (𝒳 : Set (Set (valuation_ring_structure g))), IsOpen O → τ₀ ∈ O → 𝒳.Finite →
    (∀ X ∈ 𝒳, ∃ coset_elem τ', compatible_tau_lie coset_elem τ' ∧ X = shifted_set coset_elem τ') → O ∩ shifted_set 𝔩 τ₀ ⊆ ⋃₀ 𝒳 → ∃ X ∈ 𝒳, shifted_set 𝔩 τ₀ ⊆ X
def field_descent_valuation : Prop := ∀ g (𝔩 : Lie g) τ, (compatible_tau_lie 𝔩 τ → ∃ w_lie_elem ≤ 𝔩, stewart_theorem_identity w_lie_elem τ ∧ shifted_set w_lie_elem τ = shifted_set 𝔩 τ ∧ 𝔩 ≤ w_lie_elem.normalizer) ∧
  (stewart_theorem_identity 𝔩 τ → (∀ τ₁ ∈ shifted_set 𝔩 τ, stewart_theorem_identity 𝔩 τ₁) ∧
    (∀ A ∈ 𝔩, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}) ∧
    ∀ coset_elem τ', compatible_tau_lie coset_elem τ' → shifted_set 𝔩 τ ⊆ shifted_set coset_elem τ' → 𝔩 ≤ coset_elem)
def axiom_dimension_formula : Prop := ∀ g (τ : valuation_ring_structure g), (∀ 𝔥 : Lie g, τ ∈ h_omega_set 𝔥 → ∃ witness_lie, good_sequence_properties witness_lie τ ∧ h_omega_set witness_lie = h_omega_set 𝔥) ∧
  (∀ 𝔥 : Lie g, good_sequence_properties 𝔥 τ → compatible_tau_lie 𝔥 τ ∧ h_omega_set 𝔥 = shifted_set 𝔥 τ ∧ (∀ τ', τ' ∈ h_omega_set 𝔥 ↔ compatible_tau_lie 𝔥 τ') ∧
    (∀ τ', τ' ∈ h_omega_set 𝔥 ↔ good_sequence_properties 𝔥 τ') ∧ sd τ ≤ ex_mem_degree_sum 𝔥 τ ∧ (ex_mem_degree_sum 𝔥 τ ≤ sd τ → slice 𝔥 τ = slice (minimal_sub_object τ) τ)) ∧
  (∀ 𝔩 : Lie g, compatible_tau_lie 𝔩 τ → ∃ 𝔥, good_sequence_properties 𝔥 τ ∧ shifted_set 𝔩 τ ⊆ h_omega_set 𝔥 ∧ minimal_sub_object τ ≤ 𝔥 ∧
    ex_mem_degree_sum 𝔥 τ + Module.finrank ℂ ↥(slice 𝔩 τ ⊓ slice (minimal_sub_object τ) τ) = sd τ + ex_mem_degree_sum 𝔩 τ) ∧
  (τ ∈ symm_implies g → compatible_tau_lie ⊥ τ ∧ shifted_set ⊥ τ = {τ} ∧ ∃ 𝔰, good_sequence_properties 𝔰 τ ∧ h_omega_set 𝔰 = symm_implies g ∧ ex_mem_degree_sum 𝔰 τ = g * (g + 1) / 2)
def axiom_equivariance : Prop := ∀ g, ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ 𝔩, ∃ coset_elem, galois_descent_data_galois_descent_framework α 𝔩 coset_elem) ∧
  (∀ τ ∈ symm_implies g, galois_descent_data_galois_descent_framework α (minimal_sub_object τ) (minimal_sub_object (mobius_transform_matrix_quadratic_form_bounds α τ)) ∧ sd (mobius_transform_matrix_quadratic_form_bounds α τ) = sd τ ∧ (trivial_ad_span_condition τ → trivial_ad_span_condition (mobius_transform_matrix_quadratic_form_bounds α τ))) ∧
  ∀ 𝔩 coset_elem, galois_descent_data_galois_descent_framework α 𝔩 coset_elem → Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 ∧
    (∀ γ : multiplicative_submultiplicative g, α = int_to_rat_matrix γ.1 → ∀ N, is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N → is_dense_orbit_condition (coset_elem : Set (real_matrix g ℚ)) N) ∧
    ∀ τ ∈ symm_implies g, (compatible_tau_lie 𝔩 τ → compatible_tau_lie coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ)) ∧ (stewart_theorem_identity 𝔩 τ → stewart_theorem_identity coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ)) ∧
      (good_sequence_properties 𝔩 τ → good_sequence_properties coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ)) ∧ mobius_transform_matrix_quadratic_form_bounds α '' shifted_set 𝔩 τ = shifted_set coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ) ∧ ex_mem_degree_sum coset_elem (mobius_transform_matrix_quadratic_form_bounds α τ) = ex_mem_degree_sum 𝔩 τ
def integrality_implies_lie_condition_matrix_quadratic_form_bounds_2 : Prop := ∀ g (𝔩 : Lie g) N v τ₀, compatible_tau_lie 𝔩 τ₀ → projection_structure_step_filtration_projection 𝔩 N v → ∀ τ ∈ symm_implies g,
  (good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ↔ compatible_tau_lie 𝔩 τ)
def complex_direction_in_slice : Prop := ∀ g (𝔩 : Lie g) τ (S : Matrix (Fin g) (Fin g) ℝ), compatible_tau_lie 𝔩 τ → nil_list S ∈ real_span_lie 𝔩 →
  ∀ z : ℂ, τ + z • S.map ofReal ∈ symm_implies g → τ + z • S.map ofReal ∈ shifted_set 𝔩 τ
def special_element_in_closure : Prop := ∀ g (𝔥 : Lie g) τ, good_sequence_properties 𝔥 τ → τ ∈ closure {x ∈ h_omega_set 𝔥 | trivial_ad_span_condition x}
def special_elements_countable_zero_rank : Prop := ∀ g, {τ : valuation_ring_structure g | trivial_ad_span_condition τ}.Countable ∧ ∀ τ : valuation_ring_structure g, trivial_ad_span_condition τ → sd τ = 0

end matrix_quadratic_form_bounds
