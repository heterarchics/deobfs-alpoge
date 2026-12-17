module
public import Proofs.valuation_ring_reduction

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}

theorem mem_ring_iff_val_le_one {f : L} : f ∈ R.W ↔ R.valuation_map_derivation_preserves_valuation_lt_one_group f ≤ 1 :=
  (R.W.valuation_le_one_iff f).symm

private theorem coeff_of_mem_support (f : L) (hf : f ∈ R.W) : R.reduce_element f = R.mod_q_linear_map_from_integer_function ⟨f, hf⟩ := by
  simp [reduce_element, hf]

private theorem valuation_of_mem_support (a : k) (ha : a ∈ R.base_valuation_subring) :
    R.reduce_base_element a = R.valuation_ring_hom_valuation_power_series_derivations ⟨a, ha⟩ := by
  simp [reduce_base_element, ha]

theorem coeff_coe_subtype (f : R.W) : R.reduce_element f = R.mod_q_linear_map_from_integer_function f :=
  coeff_of_mem_support _ f.2

theorem coeff_of_not_mem_support {f : L} (hf : f ∉ R.W) : R.reduce_element f = 0 := by
  simp [reduce_element, hf]

theorem valuation_coe_subtype (a : R.base_valuation_subring) : R.reduce_base_element a = R.valuation_ring_hom_valuation_power_series_derivations a :=
  valuation_of_mem_support _ a.2

@[simp] theorem residue_zero_residue_map_valuation_subring_2 : R.reduce_element 0 = 0 := by
  rw [coeff_of_mem_support 0 (zero_mem _), ← map_zero R.mod_q_linear_map_from_integer_function]
  rfl

@[simp] theorem coeff_one_2 : R.reduce_element 1 = 1 := by
  rw [coeff_of_mem_support 1 (one_mem _), ← map_one R.mod_q_linear_map_from_integer_function]
  rfl

theorem residue_add {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.reduce_element (f + g) = R.reduce_element f + R.reduce_element g := by
  rw [coeff_of_mem_support _ (add_mem hf hg), coeff_of_mem_support _ hf, coeff_of_mem_support _ hg, ← map_add]
  rfl

theorem residue_neg (f : L) : R.reduce_element (-f) = -R.reduce_element f := by
  by_cases hf : f ∈ R.W
  · rw [coeff_of_mem_support _ (neg_mem hf), coeff_of_mem_support _ hf, ← map_neg]
    rfl
  · rw [coeff_of_not_mem_support hf, coeff_of_not_mem_support (by rwa [neg_mem_iff]), neg_zero]

theorem coeff_sub_derivation_preserves_valuation_lt_one_group {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.reduce_element (f - g) = R.reduce_element f - R.reduce_element g := by
  rw [sub_eq_add_neg, residue_add hf (neg_mem hg), residue_neg, sub_eq_add_neg]

theorem coeff_mul_2 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.reduce_element (f * g) = R.reduce_element f * R.reduce_element g := by
  rw [coeff_of_mem_support _ (mul_mem hf hg), coeff_of_mem_support _ hf, coeff_of_mem_support _ hg, ← map_mul]
  rfl

theorem coeff_pow_x (f : L) (n : ℕ) : R.reduce_element (f ^ n) = R.reduce_element f ^ n := by
  by_cases hf : f ∈ R.W
  · rw [coeff_of_mem_support _ (pow_mem hf n), coeff_of_mem_support _ hf, ← map_pow]
    rfl
  · cases n with
    | zero => simp
    | succ n =>
      have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hf (h ▸ zero_mem _)
      have hinv : f⁻¹ ∈ R.W := (R.W.mem_or_inv_mem f).resolve_left hf
      have house_pow_le_pow_house : f ^ (n + 1) ∉ R.W := fun h => hf (by
        have : f ^ (n + 1) * f⁻¹ ^ n = f := by
          rw [inv_pow, pow_succ, mul_comm (f ^ n) f, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n rational_in_zmultiples_implies_zero),
            mul_one]
        exact this ▸ mul_mem h (pow_mem hinv n))
      rw [coeff_of_not_mem_support house_pow_le_pow_house, coeff_of_not_mem_support hf, zero_pow n.succ_ne_zero]

theorem coeff_finset_sum_derivation_preserves_valuation_lt_one_group {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.reduce_element (∑ i ∈ s, f i) = ∑ i ∈ s, R.reduce_element (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (hf a (Finset.mem_insert_self a s)) (sum_mem hs), ih hs]

theorem coeff_finset_prod {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.reduce_element (∏ i ∈ s, f i) = ∏ i ∈ s, R.reduce_element (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      coeff_mul_2 (hf a (Finset.mem_insert_self a s)) (prod_mem hs), ih hs]

theorem coeff_eq_zero_iff_val_lt_one {f : L} (hf : f ∈ R.W) : R.reduce_element f = 0 ↔ R.valuation_map_derivation_preserves_valuation_lt_one_group f < 1 := by
  rw [coeff_of_mem_support _ hf, R.mod_q_map_zero_iff]

theorem residue_nonzero_iff_val_eq_one {f : L} : R.reduce_element f ≠ 0 ↔ R.valuation_map_derivation_preserves_valuation_lt_one_group f = 1 := by
  by_cases hf : f ∈ R.W
  · rw [ne_eq, coeff_eq_zero_iff_val_lt_one hf, not_lt]
    exact ⟨fun h => le_antisymm (mem_ring_iff_val_le_one.1 hf) h, fun h => h.ge⟩
  · rw [coeff_of_not_mem_support hf]
    exact ⟨fun h => absurd rfl h, fun h => absurd (mem_ring_iff_val_le_one.2 h.le) hf⟩

private theorem valuation_zero_when_inverse_not_in_W {f : L} (hinv : f⁻¹ ∉ R.W) :
    R.reduce_element f = 0 := by
  by_contra h
  have h1 := residue_nonzero_iff_val_eq_one.1 h
  exact hinv (mem_ring_iff_val_le_one.2 (by rw [map_inv₀, h1, inv_one]))

theorem valuation_of_inverse_derivation_preserves_valuation_lt_one_group (f : L) : R.reduce_element f⁻¹ = (R.reduce_element f)⁻¹ := by
  by_cases hf : f ∈ R.W
  · by_cases hinv : f⁻¹ ∈ R.W
    · by_cases h0 : f = 0
      · simp [h0]
      · refine eq_inv_of_mul_eq_one_right ?_
        rw [← coeff_mul_2 hf hinv, mul_inv_cancel₀ h0, coeff_one_2]
    · rw [coeff_of_not_mem_support hinv, valuation_zero_when_inverse_not_in_W hinv, inv_zero]
  · rw [coeff_of_not_mem_support hf, inv_zero,
      valuation_zero_when_inverse_not_in_W (f := f⁻¹) (by rwa [inv_inv])]

theorem valuation_of_quotient_derivation_preserves_valuation_lt_one_group {f g : L} (hf : f ∈ R.W) (hg : R.valuation_map_derivation_preserves_valuation_lt_one_group g = 1) :
    f / g ∈ R.W ∧ R.reduce_element (f / g) = R.reduce_element f / R.reduce_element g := by
  have hinv : g⁻¹ ∈ R.W := mem_ring_iff_val_le_one.2 (by rw [map_inv₀, hg, inv_one])
  refine ⟨div_eq_mul_inv f g ▸ mul_mem hf hinv, ?_⟩
  rw [div_eq_mul_inv, coeff_mul_2 hf hinv, valuation_of_inverse_derivation_preserves_valuation_lt_one_group, div_eq_mul_inv]

theorem valuation_surjective_derivation_preserves_valuation_lt_one_group (b : sum_type_with_bool_pair) : ∃ f ∈ R.W, R.reduce_element f = b := by
  obtain ⟨f, rfl⟩ := R.additive_map_mod_q_surjective b
  exact ⟨f, f.2, coeff_coe_subtype f⟩

theorem reduction_surjective (b : index_degree) : ∃ a ∈ R.base_valuation_subring, R.reduce_base_element a = b := by
  obtain ⟨a, rfl⟩ := R.h_surjective_3 b
  exact ⟨a, a.2, valuation_coe_subtype a⟩

theorem valuation_compat_algebraMap (a : k) :
    R.reduce_element (algebraMap k L a) = algebraMap index_degree sum_type_with_bool_pair (R.reduce_base_element a) := by
  by_cases ha : a ∈ R.base_valuation_subring
  · rw [coeff_of_mem_support _ ha, valuation_of_mem_support _ ha]
    exact R.comap_condition ⟨a, ha⟩
  · rw [coeff_of_not_mem_support ha]
    simp [reduce_base_element, ha]

theorem reduction_zero_iff_valuation_lt_one {a : k} (ha : a ∈ R.base_valuation_subring) :
    R.reduce_base_element a = 0 ↔ R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L a) < 1 := by
  rw [← map_eq_zero_iff _ (algebraMap index_degree sum_type_with_bool_pair).injective, ← valuation_compat_algebraMap,
    coeff_eq_zero_iff_val_lt_one ha]

theorem smul_linear_char_p_frobenius_coefficients {a : k} {f : L} (ha : a ∈ R.base_valuation_subring) (hf : f ∈ R.W) :
    a • f ∈ R.W ∧ R.reduce_element (a • f) = R.reduce_base_element a • R.reduce_element f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact ⟨mul_mem ha hf, by rw [coeff_mul_2 ha hf, valuation_compat_algebraMap]⟩

private def valuation_ring_to_W_ring_hom (R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair) : R.base_valuation_subring →+* R.W :=
  (algebraMap k L).restrict R.base_valuation_subring R.W fun _ ha => ha

private theorem valuation_ring_hom_commutes :
    R.mod_q_linear_map_from_integer_function.comp (valuation_ring_to_W_ring_hom R) = (algebraMap index_degree sum_type_with_bool_pair).comp R.valuation_ring_hom_valuation_power_series_derivations :=
  RingHom.ext fun a => R.comap_condition a

private theorem aeval_eval_eq {x : L} (hx : x ∈ R.W) (p : R.base_valuation_subring[X]) :
    aeval x p = ((p.eval₂ (valuation_ring_to_W_ring_hom R) ⟨x, hx⟩ : R.W) : L) := by
  rw [aeval_def, ← R.W.subtype_apply, hom_eval₂]
  rfl

private theorem valuation_aeval_eq_aeval_map {x : L} (hx : x ∈ R.W) (p : R.base_valuation_subring[X]) :
    R.mod_q_linear_map_from_integer_function (p.eval₂ (valuation_ring_to_W_ring_hom R) ⟨x, hx⟩) = aeval (R.reduce_element x) (p.map R.valuation_ring_hom_valuation_power_series_derivations) := by
  rw [hom_eval₂, valuation_ring_hom_commutes, aeval_def, eval₂_map, coeff_of_mem_support _ hx]

theorem aeval_mem_W_and_valuation {x : L} (hx : x ∈ R.W) (p : R.base_valuation_subring[X]) :
    aeval x p ∈ R.W ∧ R.reduce_element (aeval x p) = aeval (R.reduce_element x) (p.map R.valuation_ring_hom_valuation_power_series_derivations) := by
  rw [aeval_eval_eq hx]
  exact ⟨Subtype.prop _, by rw [coeff_coe_subtype, valuation_aeval_eq_aeval_map]⟩

theorem aevalAeval_mem_W_and_valuation {x y : L} (hx : x ∈ R.W) (hy : y ∈ R.W) (p : R.base_valuation_subring[X][X]) :
    aevalAeval x y p ∈ R.W ∧ R.reduce_element (aevalAeval x y p) =
      aevalAeval (R.reduce_element x) (R.reduce_element y) (p.map (mapRingHom R.valuation_ring_hom_valuation_power_series_derivations)) := by
  let E : R.base_valuation_subring[X][X] →+* R.W :=
    eval₂RingHom (eval₂RingHom (valuation_ring_to_W_ring_hom R) ⟨x, hx⟩) ⟨y, hy⟩
  have h1 : ((aevalAeval x y : R.base_valuation_subring[X][X] →ₐ[R.base_valuation_subring] L) : _ →+* L) =
      R.W.subtype.comp E := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply,
        E, eval₂_C, coe_eval₂RingHom]
      exact aeval_eval_eq hx a
    · simp [E]
  have h2 : R.mod_q_linear_map_from_integer_function.comp E = ((aevalAeval (R.reduce_element x) (R.reduce_element y) :
      index_degree[X][X] →ₐ[index_degree] sum_type_with_bool_pair) : _ →+* sum_type_with_bool_pair).comp (mapRingHom (mapRingHom R.valuation_ring_hom_valuation_power_series_derivations)) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, E, eval₂_C, coe_eval₂RingHom,
        coe_mapRingHom, map_C, RingHom.coe_coe, aevalAeval_C]
      exact valuation_aeval_eq_aeval_map hx a
    · simp [E, coeff_of_mem_support _ hy]
  have h3 : aevalAeval x y p = (E p : L) := congrArg (fun φ : _ →+* L => φ p) h1
  refine ⟨h3 ▸ (E p).2, ?_⟩
  rw [h3, coeff_coe_subtype]
  exact congrArg (fun φ : _ →+* sum_type_with_bool_pair => φ p) h2

theorem lift_polynomial_coefficients_derivation_preserves_valuation_lt_one_group {p : k[X]} (hp : ∀ i, p.coeff i ∈ R.base_valuation_subring) :
    ∃ q : R.base_valuation_subring[X], q.map (algebraMap R.base_valuation_subring k) = p ∧ q.natDegree = p.natDegree := by
  have hl : p ∈ lifts (algebraMap R.base_valuation_subring k) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts p).1 hl
  refine ⟨q, hq, ?_⟩
  rw [← hq, natDegree_map_eq_of_injective fun a b h => Subtype.ext h]

theorem image_submodule_iff {E : Submodule k L} {b : sum_type_with_bool_pair} :
    b ∈ R.span_of_reduced_submodule E ↔ ∃ f ∈ E, f ∈ R.W ∧ R.reduce_element f = b := by
  refine ⟨fun hb => ?_, fun ⟨f, hfE, _, hf⟩ => hf ▸ Submodule.subset_span ⟨f, hfE, rfl⟩⟩
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f, hfE, rfl⟩ := hb
    by_cases hf : f ∈ R.W
    · exact ⟨f, hfE, hf, rfl⟩
    · exact ⟨0, E.zero_mem, zero_mem _, by rw [residue_zero_residue_map_valuation_subring_2, coeff_of_not_mem_support hf]⟩
  | zero => exact ⟨0, E.zero_mem, zero_mem _, residue_zero_residue_map_valuation_subring_2⟩
  | add b c _ _ hb hc =>
    obtain ⟨f, hfE, h_orthogonal_5, rfl⟩ := hb
    obtain ⟨g, h_witt_in_filter, h_monomial_in, rfl⟩ := hc
    exact ⟨f + g, E.add_mem hfE h_witt_in_filter, add_mem h_orthogonal_5 h_monomial_in, residue_add h_orthogonal_5 h_monomial_in⟩
  | smul c b _ hb =>
    obtain ⟨f, hfE, h_orthogonal_5, rfl⟩ := hb
    obtain ⟨a, ha, rfl⟩ := R.reduction_surjective c
    exact ⟨a • f, E.smul_mem a hfE, (smul_linear_char_p_frobenius_coefficients ha h_orthogonal_5).1, (smul_linear_char_p_frobenius_coefficients ha h_orthogonal_5).2⟩

theorem radical_map_submodule_le_iff {E : Submodule k L} {E' : Submodule index_degree sum_type_with_bool_pair} :
    R.span_of_reduced_submodule E ≤ E' ↔ ∀ f ∈ E, R.reduce_element f ∈ E' := by
  rw [span_of_reduced_submodule, Submodule.span_le, Set.image_subset_iff]
  exact ⟨fun h f hf => h hf, fun h f hf => h f hf⟩

theorem transcendental_element_maps_to_one {x : L} (hx : Transcendental index_degree (R.reduce_element x)) :
    R.valuation_map_derivation_preserves_valuation_lt_one_group x = 1 :=
  residue_nonzero_iff_val_eq_one.1 fun h => hx (h ▸ isAlgebraic_zero)

private theorem adjoin_inverse_eq_adjoin_derivation_preserves_valuation_lt_one_group {K E : Type} [Field K] [Field E] [Algebra K E] (y : E) :
    K⟮y⁻¹⟯ = K⟮y⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K y)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K y⁻¹)))

theorem transcendental_reduction_element.inv_2 {x : L} (hx : R.transcendental_reduction_element x) : R.transcendental_reduction_element x⁻¹ := by
  have h1 := transcendental_element_maps_to_one hx.transcendental
  refine ⟨mem_ring_iff_val_le_one.2 (by rw [map_inv₀, h1, inv_one]), ?_, ?_⟩
  · rw [valuation_of_inverse_derivation_preserves_valuation_lt_one_group]
    exact fun h => hx.transcendental (IsAlgebraic.inv_iff.1 h)
  · rw [valuation_of_inverse_derivation_preserves_valuation_lt_one_group, adjoin_inverse_eq_adjoin_derivation_preserves_valuation_lt_one_group, adjoin_inverse_eq_adjoin_derivation_preserves_valuation_lt_one_group]
    exact hx.finrank_eq

theorem full_degree_preservation_over_subfield.field_condition_implies {K : Type} [Field K] [Algebra K L] (h : R.full_degree_preservation_over_subfield K) : R.degree_preservation_with_transcendental := by
  obtain ⟨x, hx⟩ := h.h_trans_reduction
  exact ⟨⟨_, hx⟩, h.different_exponent_formula⟩

theorem degree_preservation_with_transcendental.implies_field_condition (h : R.degree_preservation_with_transcendental) : R.full_degree_preservation_over_subfield L := by
  obtain ⟨x, hx⟩ := h.h_trans_reduction
  refine ⟨⟨x, by simpa using hx⟩, h.different_exponent_formula, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨f, -, hf⟩ := R.valuation_surjective_derivation_preserves_valuation_lt_one_group b
  exact subset_adjoin index_degree _ ⟨f, by simpa using hf⟩

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
