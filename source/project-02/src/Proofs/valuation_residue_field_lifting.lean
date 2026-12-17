import Proofs.valuation_ring_extension

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_basis_trace_duality
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem red_sum_integral (V : lifted_valuation L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    V.subgroup_map (∑ i ∈ s, g i) = ∑ i ∈ s, V.subgroup_map (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V.extend_valuation_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, V.cast_zmod_add (hg a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hg i (Finset.mem_insert_of_mem hi)), ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] (h : closure_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem valuation_of_polynomial_eval_in_residue_field_gen {V : lifted_valuation L W} (hV : V ∈ relevant_valuations_set W f) {p : K[X]} (hp : ∀ n, p.coeff n ∈ W) :
    V.subgroup_map (aeval f p) ∈ (ResidueField W)⟮V.subgroup_map f⟯ := by
  have perm_invariant_family_pointwise := curve_coeff_in_ring h hW hV
  have hm : ∀ i, algebraMap K L (p.coeff i) * f ^ i ∈ V.V := fun i =>
    V.V.mul_mem _ _ ((constant_function_in_set V _).2 (hp i)) (V.V.pow_mem perm_invariant_family_pointwise i)
  rw [aeval_eq_sum_range, red_sum_integral _ _ _ (fun i _ => by rw [Algebra.smul_def]; exact hm i)]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, V.cast_zmod_mul ((constant_function_in_set V _).2 (hp i)) (V.V.pow_mem perm_invariant_family_pointwise i), V.red_pow_nat perm_invariant_family_pointwise]
  refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self _ _) _)
  rw [show algebraMap K L (p.coeff i) = algebraMap K L ((⟨p.coeff i, hp i⟩ : W) : K) from rfl, V.extend_valuation_algebra_map]
  exact IntermediateField.algebraMap_mem _ _

theorem valuation_of_rational_function_in_residue_field_gen (hf : Transcendental K f) {V : lifted_valuation L W} (hV : V ∈ relevant_valuations_set W f) {r : L} (hr : r ∈ K⟮f⟯)
    (h_bound_53 : r ∈ V.V) : V.subgroup_map r ∈ (ResidueField W)⟮V.subgroup_map f⟯ := by
  obtain ⟨p, u, hu, hu1, e⟩ := fraction_ring_representation h hW hf hr
  have h_scaled_construction := aeval_valuation_eq_one h hW hf hV hu hu1
  have outer_measure := (V.V.valuation_le_one_iff _).1 h_scaled_construction.le
  have hp : V.subgroup_map (aeval f p) = V.subgroup_map r * V.subgroup_map (aeval f u) := by rw [← e, V.cast_zmod_mul h_bound_53 outer_measure]
  have hu0 : V.subgroup_map (aeval f u) ≠ 0 := V.valuation_eq_one_iff_unit_map_nonzero.2 h_scaled_construction
  have : V.subgroup_map r = V.subgroup_map (aeval f p) / V.subgroup_map (aeval f u) := by rw [hp, mul_div_cancel_right₀ _ hu0]
  rw [this]
  have hpW := (aeval_mem_iff_coeff_mem h hW hV p).1 (e ▸ V.V.mul_mem _ _ h_bound_53 outer_measure)
  exact div_mem (valuation_of_polynomial_eval_in_residue_field_gen h hW hV hpW) (valuation_of_polynomial_eval_in_residue_field_gen h hW hV hu)

theorem residue_field_gen_lifting {V : lifted_valuation L W} (hV : V ∈ relevant_valuations_set W f) {μ : V.residue_field_of_lift} (hμ : μ ∈ (ResidueField W)⟮V.subgroup_map f⟯) :
    ∃ r ∈ K⟮f⟯, r ∈ V.V ∧ V.subgroup_map r = μ := by
  induction hμ using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨f, mem_adjoin_simple_self K f, curve_coeff_in_ring h hW hV, rfl⟩
  | algebraMap a =>
    obtain ⟨w, rfl⟩ := residue_surjective a
    exact ⟨algebraMap K L w, IntermediateField.algebraMap_mem _ _, (constant_function_in_set V _).2 w.2, V.extend_valuation_algebra_map w⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, h_bound_53, rfl⟩ := hx
    obtain ⟨s, hs, h_in_span_2, rfl⟩ := hy
    exact ⟨r + s, add_mem hr hs, V.V.add_mem _ _ h_bound_53 h_in_span_2, V.cast_zmod_add h_bound_53 h_in_span_2⟩
  | inv x _ hx =>
    obtain ⟨r, hr, h_bound_53, rfl⟩ := hx
    by_cases h0 : V.subgroup_map r = 0
    · exact ⟨0, zero_mem _, V.V.zero_mem, by rw [h0, inv_zero, V.extend_valuation_zero]⟩
    have u := V.valuation_eq_one_iff_unit_map_nonzero.1 h0
    exact ⟨r⁻¹, inv_mem hr, (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one]), V.red_inv_val_eq_one u⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, h_bound_53, rfl⟩ := hx
    obtain ⟨s, hs, h_in_span_2, rfl⟩ := hy
    exact ⟨r * s, mul_mem hr hs, V.V.mul_mem _ _ h_bound_53 h_in_span_2, V.cast_zmod_mul h_bound_53 h_in_span_2⟩

theorem transcendental_valuation_ratio_unit (hf : Transcendental K f) {ι : Type} [_root_.Finite ι] {a : ι → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (kernel_nonzero : ∃ i, a i ≠ 0) : ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ relevant_valuations_set W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ i0, a i0 ≠ 0 ∧ ∀ V ∈ relevant_valuations_set W f, V.V.valuation (a i0 / algebraMap K L t) = 1 := by
  obtain ⟨kernel_vanishes_on_range_complement, hV0⟩ := (h.closure K L W hW f hf).2.1
  choose c hc using fun i => exponential_weight_set h hW kernel_vanishes_on_range_complement (a i)
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hmax⟩ := Set.exists_max_image {i | a i ≠ 0} (fun i => W.valuation (c i)) (Set.toFinite _) kernel_nonzero
  have c0 : ∀ i, a i ≠ 0 → c i ≠ 0 := fun i hi z => by
    have := hc i; simp only [z, map_zero, Valuation.zero_iff] at this; exact hi this
  have chart_det_nonzero := (_root_.map_ne_zero (algebraMap K L)).2 (c0 i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi)
  have zero_mem_V : ∀ i, a i / algebraMap K L (c i0) ∈ kernel_vanishes_on_range_complement.V := fun i => by
    by_cases hi : a i = 0
    · simp [hi]
    rw [← kernel_vanishes_on_range_complement.V.valuation_le_one_iff, map_div₀, hc i, ← map_div₀, ← map_div₀, kernel_vanishes_on_range_complement.V.valuation_le_one_iff,
      constant_function_in_set, ← valuation_le_iff_div_mem_valuation_basis_trace_duality W (c0 i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi)]
    exact hmax i hi
  have nonzero_tuple_evaluation : kernel_vanishes_on_range_complement.V.valuation (a i0 / algebraMap K L (c i0)) = 1 := by
    rw [map_div₀, hc i0, div_self ((Valuation.ne_zero_iff _).2 chart_det_nonzero)]
  have hF : ∀ i, a i / algebraMap K L (c i0) ∈ K⟮f⟯ := fun i =>
    div_mem (ha i) (IntermediateField.algebraMap_mem _ _)
  refine ⟨c i0, c0 i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi, fun i V hV => valuation_ring_membership_independent h hW hf (hF i) hV0 hV (zero_mem_V i), i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, fun V hV => ?_⟩
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 (valuation_ring_membership_independent h hW hf (hF i0) hV0 hV (zero_mem_V i0)))
    (not_lt.1 fun hl => ?_)
  have := valuation_lt_one_independent h hW hf (hF i0) hV hV0 hl
  rw [nonzero_tuple_evaluation] at this; exact lt_irrefl _ this

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_basis_trace_duality
