module
public import Proofs.divisor_module_valuation

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [transcendental_extension_class_valuation_derivation_degree k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [transcendental_extension_class_valuation_derivation_degree k'' G]

omit [transcendental_extension_class_valuation_derivation_degree k F] [transcendental_extension_class_valuation_derivation_degree k' E] in
theorem transcendental_preserved_under_equiv (m : field_extension_with_base_equiv k F k' E) {t : F} (h : Transcendental k t) : Transcendental k' (m.φ t) :=
  transcendental_iff_not_in_range.2 fun ⟨a, ha⟩ => transcendental_iff_not_in_range.1 h ⟨m.σ.symm a, m.φ.injective (by rw [m.comm, m.σ.apply_symm_apply, ha])⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem transcendental_ne_zero_valuation_derivation_degree {t : F} (h : Transcendental k t) : t ≠ 0 := fun z => h (z ▸ isAlgebraic_zero)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [IsAlgClosed k'] [transcendental_extension_class_valuation_derivation_degree k' E] in
theorem map_subfield_adjoin (m : field_extension_with_base_equiv k F k' E) (t : F) : k'⟮m.φ t⟯.toSubfield = k⟮t⟯.toSubfield.map m.φ := by
  rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, ← Set.range_comp, show m.φ ∘ algebraMap k F = algebraMap k' E ∘ m.σ from
      funext m.comm, m.σ.surjective.range_comp]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [IsAlgClosed k'] [transcendental_extension_class_valuation_derivation_degree k' E] in
theorem finrank_map_subfield (m : field_extension_with_base_equiv k F k' E) (A : Subfield F) : finrank (A.map m.φ) E = finrank A F * m.field_extension_degree := by
  rw [field_extension_with_base_equiv.field_extension_degree, m.φ.fieldRange_eq_map, ← Subfield.relfinrank_mul_finrank_top ((Subfield.gc_map_comap m.φ).monotone_l le_top),
    Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

theorem over_pullback_exists (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k' E) : m.Over Q (m.project_x Q) := by
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_valuation_derivation_degree.ex (k := k) (F := F)
  obtain ⟨P, hP⟩ := valuation_subring_gives_place (k := k) (Q.1.valuationSubring.comap m.φ) (fun z => by
    have w : ∀ f, Q.1 (m.φ f) ≤ 1 := fun f => z.ge (ValuationSubring.mem_top f)
    have a := Q.ring_hom_to_spec_construction (w t)
    have b := w (t - algebraMap k F (m.σ.symm (Q.ev (m.φ t))))⁻¹
    rw [map_inv₀, map_sub, m.comm, m.σ.apply_symm_apply, map_inv₀, inv_le_one₀ (Q.1.pos_iff.2
      fun e => transcendental_iff_not_in_range.1 (transcendental_preserved_under_equiv m ht) ⟨_, (sub_eq_zero.1 e).symm⟩)] at b
    exact a.not_ge b) fun a => (Q.valuation_le_one_implies_int_val_nonneg _).1 (by rw [m.comm, Q.valuation_base_field_trivial])
  exact Classical.epsilon_spec (p := m.Over Q) ⟨P, hP⟩

theorem exists_transcendental_characterizing_valuation (P : place_type_measure_minkowski_constructions k F) : ∃ t : F, Transcendental k t ∧ ∀ R : place_type_measure_minkowski_constructions k F, 0 < R.valuation_log_val t ↔ R = P := by
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_valuation_derivation_degree.ex (k := k) (F := F)
  obtain ⟨n, a, b, ha, hb, -, rfl⟩ := element_is_ratio_of_integral_elements P t
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ bounded_element_submodule (n • scaled_base_point P), Transcendental k s := by
    by_contra! c
    exact ht ((div_eq_mul_inv a b).symm ▸ (not_not.1 (c a ha)).mul (not_not.1 (c b hb)).inv)
  have i : Transcendental k s⁻¹ := fun h => s2 (IsAlgebraic.inv_iff.1 h)
  have k : ∀ R : place_type_measure_minkowski_constructions k F, 0 < R.valuation_log_val s⁻¹ → R = P := fun R h => by
    by_contra c
    have := (mem_bounded_iff_valuation_lower_bound (transcendental_ne_zero_valuation_derivation_degree s2)).1 s1 R
    rw [← zpow_neg_one, R.valuation_pow_additive_valuation_derivation_degree] at h
    simp [Ne.symm c] at this
    omega
  refine ⟨_, i, fun R => ⟨k R, fun e => ?_⟩⟩
  obtain ⟨R', h⟩ := exists_place_over_prime i 0
  rw [map_zero, sub_zero, ← R'.valuation_of_over_prime_positive (transcendental_ne_zero_valuation_derivation_degree i)] at h
  rwa [e, ← k R' h]

theorem field_extension_with_base_equiv.finite_2 (m : field_extension_with_base_equiv k F k' E) : FiniteDimensional m.φ.fieldRange E := by
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_valuation_derivation_degree.ex (k := k) (F := F)
  have := transcendental_finite_dimensional_valuation_derivation_degree (transcendental_preserved_under_equiv m ht)
  have h : k'⟮m.φ t⟯.toSubfield ≤ m.φ.fieldRange := by
    rw [map_subfield_adjoin, m.φ.fieldRange_eq_map]
    exact (Subfield.gc_map_comap m.φ).monotone_l le_top
  let _ : Algebra k'⟮m.φ t⟯ m.φ.fieldRange := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower k'⟮m.φ t⟯ m.φ.fieldRange E := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k'⟮m.φ t⟯ _ _

theorem field_extension_with_base_equiv.ramification_index_positive_valuation_derivation_degree (m : field_extension_with_base_equiv k F k' E) : 0 < m.field_extension_degree := have := m.finite_2; finrank_pos

theorem field_extension_with_base_equiv.ramification_index_mul_comp (n : field_extension_with_base_equiv k' E k'' G) (m : field_extension_with_base_equiv k F k' E) :
    (n.comp m).field_extension_degree = n.field_extension_degree * m.field_extension_degree := by
  rw [mul_comm, field_extension_with_base_equiv.field_extension_degree, ← show _ = (n.comp m).φ.fieldRange from RingHom.map_fieldRange n.φ m.φ]
  exact finrank_map_subfield n _

theorem field_extension_with_base_equiv.ramification_index_eq_one_iff_surjective (m : field_extension_with_base_equiv k F k' E) : m.field_extension_degree = 1 ↔ Function.Surjective m.φ := by
  rw [field_extension_with_base_equiv.field_extension_degree, ← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff, top_le_iff,
    RingHom.fieldRange_eq_top_iff]

theorem field_extension_with_base_equiv.over_iff_pullback_eq (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k' E) (P : place_type_measure_minkowski_constructions k F) :
    m.Over Q P ↔ m.project_x Q = P := ⟨fun h => place_type_measure_minkowski_constructions.valuation_extensionality_valuation_derivation_degree_3 fun f hf => (h f).1 ((over_pullback_exists m Q f).2 hf), fun h => h ▸ over_pullback_exists m Q⟩

theorem field_extension_with_base_equiv.pullback_eq_of_val_le_one (m : field_extension_with_base_equiv k F k' E) {Q : place_type_measure_minkowski_constructions k' E} {P : place_type_measure_minkowski_constructions k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 (m.φ f) ≤ 1) : m.project_x Q = P := (place_type_measure_minkowski_constructions.valuation_extensionality_valuation_derivation_degree_3 fun f hf => (over_pullback_exists m Q f).1 (h f hf)).symm

theorem field_extension_with_base_equiv.e_positive (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k' E) : 0 < m.e Q := by
  have h := (m.project_x Q).valuation_uniformizer_properties
  by_contra! c
  have := (place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg _ _).2 ((over_pullback_exists m Q ((m.project_x Q).u ^ (-1 : ℤ))).1 ((Q.valuation_le_one_implies_int_val_nonneg _).1 (by
    rw [map_zpow₀, Q.valuation_pow_additive_valuation_derivation_degree]; exact (neg_one_mul (m.e Q)).symm ▸ neg_nonneg.2 c)))
  rw [place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree, h.2.1] at this
  omega

theorem field_extension_with_base_equiv.valuation_of_map_formula (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k' E) (f : F) :
    Q.valuation_log_val (m.φ f) = m.e Q * (m.project_x Q).valuation_log_val f := by
  rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
  · simp [place_type_measure_minkowski_constructions.valuation_log_val]
  obtain ⟨-, u1, u0⟩ := (m.project_x Q).valuation_uniformizer_properties
  have z := zpow_ne_zero (-(m.project_x Q).valuation_log_val f) u0
  have k : ∀ n : ℤ, 0 ≤ Q.valuation_log_val (m.φ ((f * (m.project_x Q).u ^ (-(m.project_x Q).valuation_log_val f)) ^ n)) := fun n =>
    (Q.valuation_le_one_implies_int_val_nonneg _).2 ((over_pullback_exists m Q _).2 ((place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg _ _).1 (by
      rw [place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree, place_type_measure_minkowski_constructions.valuation_mul_brunn_minkowski_lattice _ pair_zero_eq_encode_decode_state z, place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree, u1]; simp)))
  have a := k 1
  have b := k (-1)
  rw [map_zpow₀, Q.valuation_pow_additive_valuation_derivation_degree, map_mul, Q.valuation_mul_brunn_minkowski_lattice ((map_ne_zero _).2 pair_zero_eq_encode_decode_state) ((map_ne_zero _).2 z),
    map_zpow₀, Q.valuation_pow_additive_valuation_derivation_degree] at a b
  rw [field_extension_with_base_equiv.e]
  linarith

theorem valuation_lt_one_iff_pullback_lt_one (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k' E) (f : F) : Q.1 (m.φ f) < 1 ↔ (m.project_x Q).1 f < 1 := by
  rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
  · simp
  rw [← Q.valuation_of_over_prime_positive ((map_ne_zero _).2 pair_zero_eq_encode_decode_state), ← place_type_measure_minkowski_constructions.valuation_of_over_prime_positive _ pair_zero_eq_encode_decode_state, m.valuation_of_map_formula, mul_pos_iff_of_pos_left (m.e_positive Q)]

theorem field_extension_with_base_equiv.scheme_field_aut_ev (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k' E) (f : F) :
    Q.ev (m.φ f) = m.σ ((m.project_x Q).ev f) := by
  rcases le_or_gt ((m.project_x Q).1 f) 1 with h | h
  · refine Q.ev_eq_section_hom ?_
    rw [← m.comm, ← map_sub, valuation_lt_one_iff_pullback_lt_one]
    exact place_type_measure_minkowski_constructions.ring_hom_to_spec_construction _ h
  · rw [place_type_measure_minkowski_constructions.ev_eq_zero_of_val_gt_one _ h, map_zero, Q.ev_eq_zero_of_val_gt_one (not_le.1 fun c => h.not_ge ((over_pullback_exists m Q f).1 c))]

theorem field_extension_with_base_equiv.comp_pullback_and_e_formula (n : field_extension_with_base_equiv k' E k'' G) (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k'' G) :
    (n.comp m).project_x Q = m.project_x (n.project_x Q) ∧ (n.comp m).e Q = n.e Q * m.e (n.project_x Q) := by
  have h : (n.comp m).project_x Q = m.project_x (n.project_x Q) :=
    ((n.comp m).over_iff_pullback_eq _ _).1 fun f => (over_pullback_exists n Q _).trans (over_pullback_exists m _ f)
  exact ⟨h, by rw [field_extension_with_base_equiv.e, h]; exact n.valuation_of_map_formula Q _⟩

theorem field_extension_with_base_equiv.mmap_id_apply (P : place_type_measure_minkowski_constructions k F) : (1 : field_extension_with_base_equiv k F k F).project_x P = P := field_extension_with_base_equiv.pullback_eq_of_val_le_one _ fun _ h => h

theorem field_extension_with_base_equiv.mmap_fiber_map_surjective (m : field_extension_with_base_equiv k F k' E) : Function.Surjective m.project_x := fun P => by
  obtain ⟨t, ht, h⟩ := exists_transcendental_characterizing_valuation P
  obtain ⟨Q, hQ⟩ := exists_place_over_prime (transcendental_preserved_under_equiv m ht) 0
  rw [map_zero, sub_zero, valuation_lt_one_iff_pullback_lt_one] at hQ
  exact ⟨Q, (h _).1 ((place_type_measure_minkowski_constructions.valuation_of_over_prime_positive _ (transcendental_ne_zero_valuation_derivation_degree ht)).2 hQ)⟩

theorem field_extension_with_base_equiv.mmap_fiber_finite (m : field_extension_with_base_equiv k F k' E) (P : place_type_measure_minkowski_constructions k F) : {Q | m.project_x Q = P}.Finite := by
  obtain ⟨t, ht, h⟩ := exists_transcendental_characterizing_valuation P
  exact (polys_coeff_ne_one_finite (transcendental_ne_zero_valuation_derivation_degree (transcendental_preserved_under_equiv m ht))).subset fun Q hQ =>
    ((valuation_lt_one_iff_pullback_lt_one m Q t).2 ((place_type_measure_minkowski_constructions.valuation_of_over_prime_positive _ (transcendental_ne_zero_valuation_derivation_degree ht)).1 ((h _).2 hQ))).ne

theorem finsum_over_fiber_eq_finset_sum {A : Type} [AddCommMonoid A] (m : field_extension_with_base_equiv k F k' E) (P : place_type_measure_minkowski_constructions k F) (f : place_type_measure_minkowski_constructions k' E → A) :
    ∑ᶠ (Q) (_ : m.project_x Q = P), f Q = ∑ Q ∈ (m.mmap_fiber_finite P).toFinset, f Q :=
  finsum_mem_eq_finite_toFinset_sum f (m.mmap_fiber_finite P)

theorem pull_of_divisor_eq_sum (m : field_extension_with_base_equiv k F k' E) (P : place_type_measure_minkowski_constructions k F) :
    m.pull (scaled_base_point P) = ∑ Q ∈ (m.mmap_fiber_finite P).toFinset, m.e Q • scaled_base_point Q := by
  rw [field_extension_with_base_equiv.pull, Finsupp.linearCombination_single, one_smul, finsum_over_fiber_eq_finset_sum]

open Classical in
theorem pull_of_divisor_apply_pointwise (m : field_extension_with_base_equiv k F k' E) (P : place_type_measure_minkowski_constructions k F) (Q : place_type_measure_minkowski_constructions k' E) :
    m.pull (scaled_base_point P) Q = if m.project_x Q = P then m.e Q else 0 := by
  simp [pull_of_divisor_eq_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem field_extension_with_base_equiv.sum_multiplicities_over_fiber (m : field_extension_with_base_equiv k F k' E) (P : place_type_measure_minkowski_constructions k F) :
    ∑ᶠ (Q) (_ : m.project_x Q = P), m.e Q = m.field_extension_degree := by
  classical
  obtain ⟨t, ht, h⟩ := exists_transcendental_characterizing_valuation P
  have p := (h P).2 rfl
  have a : (monomial_weight k t)⁺ = P.valuation_log_val t • scaled_base_point P := Finsupp.ext fun R => by
    change (monomial_weight k t R)⁺ = _
    rw [valuation_of_element, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with c
    · simp [← c, p.le]
    · simpa using not_lt.1 fun d => c ((h R).1 d).symm
  have b : (monomial_weight k' (m.φ t))⁺ = P.valuation_log_val t • m.pull (scaled_base_point P) := Finsupp.ext fun Q => by
    change (monomial_weight k' (m.φ t) Q)⁺ = _
    rw [valuation_of_element, m.valuation_of_map_formula, Finsupp.smul_apply, pull_of_divisor_apply_pointwise]
    have := m.e_positive Q
    split_ifs with c
    · rw [c, posPart_eq_self.2 (by positivity), smul_eq_mul, mul_comm]
    · rw [smul_zero, posPart_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.1 fun d => c ((h _).1 d))
  have c := transcendental_positive_degree ht
  have d := transcendental_positive_degree (transcendental_preserved_under_equiv m ht)
  rw [a] at c
  rw [b, show finrank k'⟮m.φ t⟯ E = finrank k'⟮m.φ t⟯.toSubfield E from rfl, map_subfield_adjoin, finrank_map_subfield,
    Nat.cast_mul, show finrank k⟮t⟯.toSubfield F = finrank k⟮t⟯ F from rfl, ← c, pull_of_divisor_eq_sum] at d
  rw [finsum_over_fiber_eq_finset_sum]
  refine mul_left_cancel₀ p.ne' ?_
  simpa using d

theorem field_extension_with_base_equiv.unramified_condition.card {m : field_extension_with_base_equiv k F k' E} (h : m.unramified_condition) (P : place_type_measure_minkowski_constructions k F) :
    {Q | m.project_x Q = P}.ncard = m.field_extension_degree := by
  have := m.sum_multiplicities_over_fiber P
  rw [finsum_over_fiber_eq_finset_sum, Finset.sum_congr rfl fun Q _ => h Q] at this
  rw [Set.ncard_eq_toFinset_card _ (m.mmap_fiber_finite P)]
  simpa using this

theorem field_extension_with_base_equiv.pull_apply_eq_mul (m : field_extension_with_base_equiv k F k' E) (D : derivation_structure_standard_etale_charts k F) (Q : place_type_measure_minkowski_constructions k' E) :
    m.pull D Q = m.e Q * D (m.project_x Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, pull_of_divisor_apply_pointwise]
    simp [Finsupp.single_apply, eq_comm, mul_comm]

theorem field_extension_with_base_equiv.pull_preserves_support (m : field_extension_with_base_equiv k F k' E) (D : derivation_structure_standard_etale_charts k F) (f : F) :
    m.φ f ∈ bounded_element_submodule (m.pull D) ↔ f ∈ bounded_element_submodule D := by
  rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
  · simp
  simp only [mem_bounded_iff_valuation_lower_bound pair_zero_eq_encode_decode_state, mem_bounded_iff_valuation_lower_bound ((map_ne_zero m.φ).2 pair_zero_eq_encode_decode_state), m.pull_apply_eq_mul, m.valuation_of_map_formula, ← mul_neg,
    mul_le_mul_iff_right₀ (m.e_positive _)]
  exact ⟨fun h => m.mmap_fiber_map_surjective.forall.2 h, fun h Q => h _⟩

theorem field_extension_with_base_equiv.push_pull_eq_degree_smul (m : field_extension_with_base_equiv k F k' E) (D : derivation_structure_standard_etale_charts k F) : m.push (m.pull D) = m.field_extension_degree • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_comm, pull_of_divisor_eq_sum,
      map_sum, ← natCast_zsmul, ← m.sum_multiplicities_over_fiber P, finsum_over_fiber_eq_finset_sum, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun Q hQ => ?_)
    rw [map_smul, ← (Set.Finite.mem_toFinset _).1 hQ]
    simp [field_extension_with_base_equiv.push]

theorem field_extension_with_base_equiv.push_preserves_degree (m : field_extension_with_base_equiv k F k' E) (D : derivation_structure_standard_etale_charts k' E) : (m.push D).degree = D.degree := by
  induction D using Finsupp.induction_linear <;> simp_all [field_extension_with_base_equiv.push, Finsupp.mapDomain_add]

theorem field_extension_with_base_equiv.pull_degree_eq_mul_degree (m : field_extension_with_base_equiv k F k' E) (D : derivation_structure_standard_etale_charts k F) :
    (m.pull D).degree = m.field_extension_degree * D.degree := by
  rw [← m.push_preserves_degree, m.push_pull_eq_degree_smul, map_nsmul, nsmul_eq_mul]

end valuation_derivation_degree.V

end
