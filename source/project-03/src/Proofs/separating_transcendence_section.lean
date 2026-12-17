module
public import Proofs.module_span_expansion
public import Proofs.valuation_map_domain_compat
public import Proofs.separating_element_specialization
public import Proofs.norm_map_domain
public import Proofs.galois_twist_invariance

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

variable (R F) in
structure section_membership_condition (x z : K) (n : ℕ) (h : K) : Prop where
  mem_sections : h ∈ degree_submodule F k L x n
  mem : algebraMap K L (h / dual_derivation F x z ^ n) ∈ R.W

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] [IsGalois F k]
  [CharZero F] {x z z' : K} {m n : ℕ}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem section_membership_condition.mul {h h' : K} (hh : R.section_membership_condition F x z m h)
    (hh' : R.section_membership_condition F x z n h') : R.section_membership_condition F x z (m + n) (h * h') := by
  refine ⟨valuation_submodule_mul hh.mem_sections hh'.mem_sections, ?_⟩
  have e : h * h' / dual_derivation F x z ^ (m + n) = h / dual_derivation F x z ^ m * (h' / dual_derivation F x z ^ n) := by
    rw [pow_add, div_mul_div_comm]
  rw [e, map_mul]
  exact mul_mem hh.mem hh'.mem

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] [IsGalois F k] [CharZero F] in
variable (F) in
theorem separating_element_data.transcendental_from_separating_element (hz : R.separating_element_data (algebraMap K L z)) : Transcendental F z :=
  (transcendental_algebraMap_iff_2 k L).1 hz.isSeparating.1

omit [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
theorem separating_element_data.nonzero_derivation_preserves_valuation_lt_one_group (hx : Transcendental F x) (hz : R.separating_element_data (algebraMap K L z)) :
    dual_derivation F x z ≠ 0 := by
  intro h0
  have e := commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds k L hx z
  rw [h0, map_zero] at e
  exact (tangent_vector_iff_differential_nonzero (transcendental_implies_valuation_condition k L hx)).1 hz.isSeparating e.symm

omit [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
theorem section_equiv_under_division (hx : Transcendental F x) (hz : Transcendental F z) {h : K} :
    h / dual_derivation F x z ^ n ∈ degree_submodule F k L z n ↔ h ∈ degree_submodule F k L x n := by
  rw [mem_restricted_valuation_iff, mem_restricted_valuation_iff, map_div₀, map_pow, commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds k L hx]
  exact (membership_ratio_transition (transcendental_implies_valuation_condition k L hx) (transcendental_implies_valuation_condition k L hz) n _).symm

theorem separating_element_data.valuation_equality_derivation_preserves_valuation_lt_one_group (hx : Transcendental F x) (hz : R.separating_element_data (algebraMap K L z))
    (hz' : R.separating_element_data (algebraMap K L z')) :
    R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap K L (dual_derivation F x z)) = R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap K L (dual_derivation F x z')) := by
  have hX := transcendental_implies_valuation_condition k L hx
  rw [commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds k L hx, commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds k L hx,
    tangent_vector_chain_rule hX hz.isSeparating (algebraMap K L z'), map_mul,
    hz.norm_eq_one_under_specialization hz'.mem hz'.frobenius_coeffs, mul_one]

theorem section_condition_independent_of_z (hx : Transcendental F x) (hz : R.separating_element_data (algebraMap K L z))
    (hz' : R.separating_element_data (algebraMap K L z')) {h : K} :
    R.section_membership_condition F x z n h ↔ R.section_membership_condition F x z' n h := by
  have key : algebraMap K L (h / dual_derivation F x z ^ n) ∈ R.W ↔ algebraMap K L (h / dual_derivation F x z' ^ n) ∈ R.W := by
    simp only [mem_ring_iff_val_le_one, map_div₀, map_pow, separating_element_data.valuation_equality_derivation_preserves_valuation_lt_one_group hx hz hz']
  exact ⟨fun hh => ⟨hh.mem_sections, key.1 hh.mem⟩, fun hh => ⟨hh.mem_sections, key.2 hh.mem⟩⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem linear_independent_reductions.section_linear_combination_criterion {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, e a ∈ degree_submodule F k L x n)
    (ho : R.linear_independent_reductions fun a => algebraMap K L (e a / dual_derivation F x z ^ n)) (c : ι → F) :
    R.section_membership_condition F x z n (∑ a, c a • e a) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  have hs : (∑ a, c a • e a) / dual_derivation F x z ^ n = ∑ a, c a • (e a / dual_derivation F x z ^ n) := by
    rw [Finset.sum_div]
    simp only [smul_div_assoc]
  constructor
  · intro hh
    have hm := hh.mem
    rw [hs] at hm
    exact (linear_independent_reductions.mem_W_iff_coefficients ho c).1 hm
  · intro hc
    refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he a), ?_⟩
    rw [hs]
    exact (linear_independent_reductions.mem_W_iff_coefficients ho c).2 hc

omit [IsAlgClosed index_degree] in
theorem full_degree_preservation_over_subfield.section_basis_existence (h : R.full_degree_preservation_over_subfield K) (hx : Transcendental F x)
    (hz : R.separating_element_data (algebraMap K L z)) (n : ℕ) :
    ∃ e : Basis (Fin (finrank F (degree_submodule F k L x n))) F (degree_submodule F k L x n),
      (R.linear_independent_reductions fun a => algebraMap K L ((e a : K) / dual_derivation F x z ^ n)) ∧
      ∀ c : Fin (finrank F (degree_submodule F k L x n)) → F,
        R.section_membership_condition F x z n (∑ a, c a • (e a : K)) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  classical
  have hzt := hz.transcendental_from_separating_element F
  have hw : dual_derivation F x z ^ n ≠ 0 := pow_ne_zero _ (hz.nonzero_derivation_preserves_valuation_lt_one_group hx)
  have := power_submodule_finite_dimensional k L hzt n
  obtain ⟨e', coroot_commutes_with_other_e⟩ := h.algebraic_independence_basis_existence (degree_submodule F k L z n)
  let φ : K ≃ₗ[F] K := (LinearEquiv.smulOfNeZero K K _ hw).restrictScalars F
  have hφ : ∀ g, φ g = dual_derivation F x z ^ n * g := fun g => rfl
  have is_unit_preserved_under_ring_map : (degree_submodule F k L z n).map (φ : K →ₗ[F] K) = degree_submodule F k L x n := by
    ext g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, hφ]
    constructor
    · rintro ⟨g', hg', rfl⟩
      rw [← section_equiv_under_division hx hzt, mul_div_cancel_left₀ _ hw]
      exact hg'
    · intro hg
      exact ⟨g / dual_derivation F x z ^ n, (section_equiv_under_division hx hzt).2 hg, mul_div_cancel₀ _ hw⟩
  let ψ := φ.ofSubmodules _ _ is_unit_preserved_under_ring_map
  have hr : finrank F (degree_submodule F k L z n) = finrank F (degree_submodule F k L x n) := ψ.finrank_eq
  let e := (e'.map ψ).reindex (finCongr hr)
  have he : ∀ a, (e a : K) / dual_derivation F x z ^ n = e' ((finCongr hr).symm a) := fun a => by
    simp only [e, Basis.reindex_apply, Basis.map_apply, ψ, LinearEquiv.ofSubmodules_apply, hφ]
    exact mul_div_cancel_left₀ _ hw
  have ho : R.linear_independent_reductions fun a => algebraMap K L ((e a : K) / dual_derivation F x z ^ n) := by
    convert coroot_commutes_with_other_e.comp (finCongr hr).symm.injective using 2 with a
    simp only [Function.comp_apply, he]
  exact ⟨e, ho, fun c => linear_independent_reductions.section_linear_combination_criterion (fun a => (e a).2) ho c⟩

theorem full_degree_preservation_over_subfield.span_of_normalized_basis_equals_ideal (h : R.full_degree_preservation_over_subfield K) (hx : Transcendental F x)
    (hz : R.separating_element_data (algebraMap K L z)) (hn : 2 ≤ n) (hg : 2 ≤ genus_2 k L) {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, R.section_membership_condition F x z n (e a))
    (hgen : ∀ f, R.section_membership_condition F x z n f →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • e i) :
    Submodule.span index_degree (Set.range fun a => R.reduce_element (algebraMap K L (e a / dual_derivation F x z ^ n))) =
      def_zsmul_submodule index_degree (R.reduce_element (algebraMap K L z)) n := by
  obtain ⟨sp, homogeneous_submodule_as_span⟩ := h.field_condition_implies.exists_something_from_relation
  have hzt := hz.transcendental_from_separating_element F
  have hw : dual_derivation F x z ^ n ≠ 0 := pow_ne_zero _ (hz.nonzero_derivation_preserves_valuation_lt_one_group hx)
  rw [homogeneous_submodule_as_span.scalar_multiple_map_domain h.field_condition_implies hz n]
  refine homogeneous_submodule_as_span.span_image_generates_mapped_module h (D := (n : ℤ) • finsupp_valuation k (algebraMap K L z))
    (E := degree_submodule F k L z n) ?_ (power_submodule_span_characterization k L hzt n) (fun i => ?_) (fun i => (he i).mem) ?_
  · have := degree_lower_bound_derivation_preserves_valuation_lt_one_group hz.isSeparating hn hg
    omega
  · exact (section_equiv_under_division hx hzt).2 (he i).mem_sections
  · intro f hf h_orthogonal_5
    have hf' : f * dual_derivation F x z ^ n ∈ degree_submodule F k L x n := by
      rw [← section_equiv_under_division hx hzt, mul_div_cancel_right₀ _ hw]
      exact hf
    obtain ⟨c, hc, hfc⟩ := hgen _ ⟨hf', by rwa [mul_div_cancel_right₀ _ hw]⟩
    refine ⟨c, hc, ?_⟩
    calc f = f * dual_derivation F x z ^ n / dual_derivation F x z ^ n := (mul_div_cancel_right₀ f hw).symm
      _ = ∑ i, c i • (e i / dual_derivation F x z ^ n) := by
        rw [hfc, Finset.sum_div]
        simp only [smul_div_assoc]

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
