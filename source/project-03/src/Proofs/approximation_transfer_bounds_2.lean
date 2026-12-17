module
public import Proofs.separating_transcendence_section
public import Proofs.iterated_aeval_subring

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem section_membership_condition.smul {x z h : K} {n : ℕ} (hh : R.section_membership_condition F x z n h) {c : F}
    (hc : algebraMap F L c ∈ R.W) : R.section_membership_condition F x z n (c • h) := by
  refine ⟨Submodule.smul_mem _ c hh.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F K L]
  exact mul_mem hc hh.mem

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsGalois F k] [CharZero F] {x z : K} {n : ℕ}

variable (k L) in
include k L in
theorem transcendental_self_distance_one (hx : Transcendental F x) : dual_derivation F x x = 1 :=
  (algebraMap K L).injective (by
    rw [commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds k L hx, differential_at_tangent_vector_of_unit (transcendental_implies_valuation_condition k L hx), map_one])

theorem approximation_basis_expansion (hx : Transcendental F x) {h : K} :
    R.section_membership_condition F x x n h ↔ h ∈ degree_submodule F k L x n ∧ algebraMap K L h ∈ R.W := by
  have e : h / dual_derivation F x x ^ n = h := by rw [transcendental_self_distance_one k L hx, one_pow, div_one]
  constructor
  · intro hh
    have hm := hh.mem
    rw [e] at hm
    exact ⟨hh.mem_sections, hm⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    rwa [e]

theorem linear_independent_reductions.approximation_basis_expansion (hx : Transcendental F x) {ι : Type} [Fintype ι] {e : ι → K}
    (he : Submodule.span F (Set.range e) = degree_submodule F k L x n)
    (ho : R.linear_independent_reductions fun a => algebraMap K L (e a)) {h : K} :
    R.section_membership_condition F x x n h ↔ ∃ c : ι → F, (∀ a, algebraMap F L (c a) ∈ R.W) ∧ h = ∑ a, c a • e a := by
  have e1 : ∀ g : K, g / dual_derivation F x x ^ n = g := fun g =>
    by rw [transcendental_self_distance_one k L hx, one_pow, div_one]
  have coroot_commutes_with_other_e : ∀ a, e a ∈ degree_submodule F k L x n := fun a => he ▸ Submodule.subset_span ⟨a, rfl⟩
  have ho' : R.linear_independent_reductions fun a => algebraMap K L (e a / dual_derivation F x x ^ n) := by simpa only [e1] using ho
  constructor
  · intro hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (he ▸ hh.mem_sections)
    exact ⟨c, (linear_independent_reductions.section_linear_combination_criterion coroot_commutes_with_other_e ho' c).1 hh, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (linear_independent_reductions.section_linear_combination_criterion coroot_commutes_with_other_e ho' c).2 hc

variable [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]

theorem base_change_fiber_data.approximation_polynomial_coefficient_criterion (hx : Transcendental F x)
    (hz : R.separating_element_data (algebraMap K L z)) {u w y h : K} {N : ℕ}
    (hf : R.base_change_fiber_data (algebraMap K L u) fun j : Fin N => algebraMap K L w ^ (j : ℕ))
    (hu : R.separating_element_data (algebraMap K L u)) (hy : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap K L y) = 1)
    (hh : h ∈ degree_submodule F k L x n) {A : F[X][Y]} (hA : A.degree < N)
    (he : aevalAeval u w A * dual_derivation F x u ^ n = h * y) :
    R.section_membership_condition F x z n h ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  rw [section_condition_independent_of_z hx hz hu]
  have hd : dual_derivation F x u ^ n ≠ 0 := pow_ne_zero _ (hu.nonzero_derivation_preserves_valuation_lt_one_group hx)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have e : h / dual_derivation F x u ^ n = aevalAeval u w A / y := by
    rw [div_eq_div_iff hd hy0]
    exact he.symm
  have boolean_component_weight : algebraMap K L (h / dual_derivation F x u ^ n) ∈ R.W ↔ algebraMap K L (aevalAeval u w A) ∈ R.W := by
    rw [e, map_div₀, mem_ring_iff_val_le_one, mem_ring_iff_val_le_one, map_div₀, hy, div_one]
  rw [← hf.aeval_aeval_mem_W_algebra_map_iff hA, ← boolean_component_weight]
  exact ⟨fun hh' => hh'.mem, fun hm => ⟨hh, hm⟩⟩

theorem section_membership_condition.approximation_quotient_membership {sp : place_type_measure_minkowski_constructions k L → place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair} (homogeneous_submodule_as_span : R.preserves_divisor_support sp)
    (hg : R.degree_preservation_with_transcendental) (hx : Transcendental F x) (hz : R.separating_element_data (algebraMap K L z)) {h : K}
    (hh : R.section_membership_condition F x z n h) :
    algebraMap K L (h / dual_derivation F x z ^ n) ∈ def_zsmul_submodule k (algebraMap K L z) n ∧
      R.reduce_element (algebraMap K L (h / dual_derivation F x z ^ n)) ∈ def_zsmul_submodule index_degree (R.reduce_element (algebraMap K L z)) n := by
  have h1 : algebraMap K L (h / dual_derivation F x z ^ n) ∈ def_zsmul_submodule k (algebraMap K L z) n :=
    (section_equiv_under_division hx (hz.transcendental_from_separating_element F)).2 hh.mem_sections
  refine ⟨h1, ?_⟩
  rw [homogeneous_submodule_as_span.scalar_multiple_map_domain hg hz n]
  exact homogeneous_submodule_as_span _ _ h1

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
