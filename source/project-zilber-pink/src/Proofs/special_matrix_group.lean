import Mathlib
import Proofs.holomorphic_domain_equivalence
set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open MeasureTheory Metric

section section_scope_17
variable (D : data_bundle_almost_complex_lattice_automorphic)

theorem det_is_unit_in_special_group {g : sq_matrix D.n ℝ} (hg : g ∈ height_growth_structure D) : IsUnit g.det := by
  have h : g ∈ {g : sq_matrix D.n ℝ | uniformly_expressible_family D g} := connectedComponentIn_subset {g : sq_matrix D.n ℝ | uniformly_expressible_family D g} 1 hg
  obtain ⟨⟨hd, -⟩, -⟩ := h
  exact hd

theorem one_mem_special_group : (1 : sq_matrix D.n ℝ) ∈ height_growth_structure D := by
  apply mem_connectedComponentIn
  show uniformly_expressible_family D 1
  refine And.intro (And.intro ?_ ?_) ?_
  · simp
  · intro x; simp
  · intro y hy; simpa using hy

abbrev special_matrix_group : Type := {g : sq_matrix D.n ℝ // g ∈ height_growth_structure D}

variable [hG : Fact gl_n_over_l]
include hG

theorem special_group_is_closed : IsClosed (height_growth_structure D) := (hG.out D).1

theorem inv_mem_special_group {g : sq_matrix D.n ℝ} (hg : g ∈ height_growth_structure D) : g⁻¹ ∈ height_growth_structure D := ((hG.out D).2.2.1 g hg).2.1

theorem mul_mem_special_group {g h : sq_matrix D.n ℝ} (hg : g ∈ height_growth_structure D) (hh : h ∈ height_growth_structure D) : g * h ∈ height_growth_structure D :=
  ((hG.out D).2.2.1 g hg).2.2 h hh

instance special_matrix_group_instance : Group (special_matrix_group D) where
  mul a b := ⟨a.1 * b.1, mul_mem_special_group D a.2 b.2⟩
  one := ⟨1, one_mem_special_group D⟩
  inv a := ⟨a.1⁻¹, inv_mem_special_group D a.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul a.1 (det_is_unit_in_special_group D a.2))

instance special_matrix_group_topological : IsTopologicalGroup (special_matrix_group D) where
  continuous_mul := by
    show Continuous fun p : special_matrix_group D × special_matrix_group D => (⟨p.1.1 * p.2.1, mul_mem_special_group D p.1.2 p.2.2⟩ : special_matrix_group D)
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    show Continuous fun a : special_matrix_group D => (⟨a.1⁻¹, inv_mem_special_group D a.2⟩ : special_matrix_group D)
    refine Continuous.subtype_mk ?_ _
    have hd : ∀ a : special_matrix_group D, a.1.det ≠ 0 := fun a => (det_is_unit_in_special_group D a.2).ne_zero
    have he : (fun a : special_matrix_group D => a.1⁻¹) = fun a => (a.1.det)⁻¹ • a.1.adjugate := by
      funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [he]
    exact ((continuous_subtype_val.matrix_det).inv₀ hd).smul continuous_subtype_val.matrix_adjugate

instance special_matrix_group_locally_compact : LocallyCompactSpace (special_matrix_group D) := by
  haveI : LocallyCompactSpace (sq_matrix D.n ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin D.n → Fin D.n → ℝ))
  exact (special_group_is_closed D).locallyCompactSpace

theorem exists_haar_measure : ∃ ν, haar_measure_properties D ν := by
  letI : MeasurableSpace (special_matrix_group D) := borel _
  haveI : BorelSpace (special_matrix_group D) := ⟨rfl⟩
  let μ : Measure (special_matrix_group D) := Measure.haar
  let f : special_matrix_group D → bracket_structure D.n := fun a => a.1
  have hfc : Continuous f := continuous_subtype_val
  have hfm : Measurable f := hfc.measurable
  have hy₀ : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h_q_in_omega_set : Continuous fun g : bracket_structure D.n => coercion_difference D D.y₀ (of g *ᵥ D.y₀) := by
    have boolean_component_weight : Continuous fun g : bracket_structure D.n => (of g *ᵥ D.y₀ - D.y₀) :=
      (continuous_id.matrix_mulVec continuous_const).sub continuous_const
    exact boolean_component_weight.dotProduct (continuous_const.matrix_mulVec boolean_component_weight)
  refine ⟨μ.map f, ?_, ?_, ?_⟩
  · have hc : MeasurableSet ((height_growth_structure D)ᶜ : Set (bracket_structure D.n)) := (special_group_is_closed D).isOpen_compl.measurableSet
    refine (Measure.map_apply hfm hc).trans ?_
    exact measure_mono_null (fun a ha => (ha a.2).elim) measure_empty
  · intro h hh
    have hL : @Measurable (bracket_structure D.n) (bracket_structure D.n) _ _ fun g : bracket_structure D.n => (h * of g : sq_matrix D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := bracket_structure D.n))).measurable
    refine (Measure.map_map hL hfm).trans ?_
    have hm : Measurable fun a : special_matrix_group D => (⟨h, hh⟩ : special_matrix_group D) * a :=
      (continuous_const.mul continuous_id).measurable
    show Measure.map (f ∘ fun a => (⟨h, hh⟩ : special_matrix_group D) * a) μ = Measure.map f μ
    rw [← Measure.map_map hfm hm, map_mul_left_eq_self]
  · intro r hr
    have hS : MeasurableSet {g : bracket_structure D.n | coercion_difference D D.y₀ (of g *ᵥ D.y₀) ≤ r} :=
      (isClosed_le h_q_in_omega_set continuous_const).measurableSet
    rw [Measure.map_apply hfm hS]
    constructor
    · have hU : IsOpen {a : special_matrix_group D | coercion_difference D D.y₀ (of (f a) *ᵥ D.y₀) < r} :=
        isOpen_lt (h_q_in_omega_set.comp hfc) continuous_const
      have h1 : (1 : special_matrix_group D) ∈ {a : special_matrix_group D | coercion_difference D D.y₀ (of (f a) *ᵥ D.y₀) < r} := by
        show coercion_difference D D.y₀ ((1 : sq_matrix D.n ℝ) *ᵥ D.y₀) < r
        simpa [coercion_difference, evaluation_norm_bound] using hr
      exact lt_of_lt_of_le (hU.measure_pos μ ⟨1, h1⟩) (measure_mono fun a (ha : coercion_difference D D.y₀ (of (f a) *ᵥ D.y₀) < r) =>
        show coercion_difference D D.y₀ (of (f a) *ᵥ D.y₀) ≤ r from le_of_lt ha)
    · have hK := (special_group_is_closed D).isClosedEmbedding_subtypeVal.isCompact_preimage
        (((hG.out D).2.2.2.2 D.y₀ hy₀).1 r)
      have he : f ⁻¹' {g : bracket_structure D.n | coercion_difference D D.y₀ (of g *ᵥ D.y₀) ≤ r} =
          Subtype.val ⁻¹' {g ∈ height_growth_structure D | coercion_difference D D.y₀ (g *ᵥ D.y₀) ≤ r} := by
        ext a
        exact Iff.intro (fun h => ⟨a.2, h⟩) (fun h => h.2)
      rw [he]
      exact hK.measure_lt_top

end section_scope_17

theorem measure_existence_from_final_conclusion : measure_existence := by
  intro hG D
  haveI : Fact gl_n_over_l := ⟨hG⟩
  exact exists_haar_measure D

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
