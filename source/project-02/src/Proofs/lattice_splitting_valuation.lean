import Proofs.valuation_axiom_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity
namespace lattice_splitting_valuation_approximation
open valuation_derivation_degree.V IsLocalRing WithZero
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem red_sum_integral (V : lifted_valuation L W) {ι : Type} (s : Finset ι) (a : ι → W) {e : ι → L} (he : ∀ i, e i ∈ V.V) :
    V.subgroup_map (∑ i ∈ s, (a i : K) • e i) = ∑ i ∈ s, residue W (a i) • V.subgroup_map (e i) := by
  have m : ∀ i, (a i : K) • e i ∈ V.V := fun i => by
    rw [Algebra.smul_def]; exact mul_mem ((V.above _).2 (a i).2) (he i)
  induction s using Finset.induction_on with
  | empty => simp [V.extend_valuation_zero]
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, V.cast_zmod_add (m i) (sum_mem fun j _ => m j), ih, Algebra.smul_def,
      Algebra.smul_def, V.cast_zmod_mul ((V.above _).2 (a i).2) (he i), V.extend_valuation_algebra_map]

section Field
variable [IsAlgClosed K] [transcendence_cone_data K L]

theorem sup_det_log_bound (pair_zero_eq_encode_decode_state : f ≠ 0) (P : place_type_measure_minkowski_constructions K L) : P.1 f ≤ 1 ∧ (monomial_weight K f)⁻ P = 0 ∨ 1 < P.1 f ∧ exp ((monomial_weight K f)⁻ P) = P.1 f := by
  have := valuation_nonzero_inverse (k := K) pair_zero_eq_encode_decode_state P
  refine (le_or_gt (P.1 f) 1).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, by rwa [max_eq_right h.le] at this⟩
  rwa [max_eq_left h, ← exp_zero, exp_inj] at this

theorem f_in_valuation_set (pair_zero_eq_encode_decode_state : f ≠ 0) : f ∈ bounded_element_submodule (monomial_weight K f)⁻ := mem_bounded_iff_valuation_bound.2 fun P => valuation_nonzero_inverse (k := K) pair_zero_eq_encode_decode_state P ▸ le_max_right _ _

theorem relation_descend (pair_zero_eq_encode_decode_state : f ≠ 0) {D : valuation_finsupp_type K L} {y : L} (h : y ∈ bounded_element_submodule (D + (monomial_weight K f)⁻)) (h' : f * y ∈ bounded_element_submodule (D + (monomial_weight K f)⁻)) :
    y ∈ bounded_element_submodule D := mem_bounded_iff_valuation_bound.2 fun P => by
  rcases sup_det_log_bound pair_zero_eq_encode_decode_state P with ⟨-, e⟩ | ⟨l, e⟩
  · simpa only [Finsupp.add_apply, e, add_zero] using mem_bounded_iff_valuation_bound.1 h P
  · have := mem_bounded_iff_valuation_bound.1 h' P
    rw [Finsupp.add_apply, exp_add, e, map_mul, mul_comm] at this
    exact le_of_mul_le_mul_right this (zero_lt_one.trans l)

theorem bound (pair_zero_eq_encode_decode_state : f ≠ 0) {x : L} (h : ∀ P : place_type_measure_minkowski_constructions K L, P.1 f ≤ 1 → P.1 x ≤ 1) : ∃ n : ℕ, x ∈ bounded_element_submodule (n • (monomial_weight K f)⁻) := by
  obtain ⟨E, -, hE⟩ := exists_nonneg_divisor_containing_element (k := K) x
  obtain ⟨M, hM⟩ := E.finite_range.bddAbove
  refine ⟨M.toNat, mem_bounded_iff_valuation_bound.2 fun P => ?_⟩
  rw [Finsupp.smul_apply]
  rcases sup_det_log_bound pair_zero_eq_encode_decode_state P with ⟨l, e⟩ | ⟨l, e⟩
  · rw [e, smul_zero]; exact h P l
  · rw [← e, ← exp_zero, exp_lt_exp] at l
    refine (mem_bounded_iff_valuation_bound.1 hE P).trans (exp_le_exp.2 ((hM ⟨P, rfl⟩).trans ?_))
    rw [nsmul_eq_mul]
    nlinarith [Int.self_le_toNat M, Int.natCast_nonneg M.toNat]

theorem split [CharZero K] (h : combinatorial_structure_probabilistic_independence_bounds_2) (pair_zero_eq_encode_decode_state : f ≠ 0) {D : valuation_finsupp_type K L} (hD : 2 * (genus_2 K L : ℤ) - 1 ≤ D.degree) {x : L}
    (hx : x ∈ bounded_element_submodule (D + (monomial_weight K f)⁻ + (monomial_weight K f)⁻)) : ∃ b ∈ bounded_element_submodule (D + (monomial_weight K f)⁻), x - f * b ∈ bounded_element_submodule (D + (monomial_weight K f)⁻) := by
  obtain ⟨b, hb, hα⟩ := (h K L).2 (D + (monomial_weight K f)⁻) D (le_add_of_nonneg_right (negPart_nonneg _)) hD
    (fun P => if P.1 f ≤ 1 then 0 else x / f) fun P => by
      rcases sup_det_log_bound pair_zero_eq_encode_decode_state P with ⟨l, e⟩ | ⟨l, e⟩
      · simp [l]
      · have := mem_bounded_iff_valuation_bound.1 hx P
        rw [Finsupp.add_apply, exp_add, e] at this
        simpa only [l.not_ge, ite_false, map_div₀, div_le_iff₀ (zero_lt_one.trans l)] using this
  refine ⟨b, hb, mem_bounded_iff_valuation_bound.2 fun P => ?_⟩
  rcases sup_det_log_bound pair_zero_eq_encode_decode_state P with ⟨l, e⟩ | ⟨l, e⟩
  · refine P.1.map_sub_le (by simpa only [Finsupp.add_apply, e, add_zero] using mem_bounded_iff_valuation_bound.1 hx P) ?_
    simpa using mul_le_mul' l (mem_bounded_iff_valuation_bound.1 hb P)
  · have := hα P
    simp only [Pi.sub_apply, l.not_ge, ite_false] at this
    rw [show x - f * b = (x / f - b) * f by field_simp, map_mul, Finsupp.add_apply, exp_add, e]
    exact mul_le_mul' this le_rfl

end Field

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] (h : has_property_valuation_ring_axioms_6) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem measurable_infi_finite (hf : Transcendental K f) (E : Submodule K L) [FiniteDimensional K E] (b : L)
    (H : ∀ (l : K), ∀ u ∈ E, W.valuation l < 1 → (∀ V ∈ relevant_valuations_set W f, l • (b - u) ∈ V.V) →
      ∃ u' ∈ E, ∀ V ∈ relevant_valuations_set W f, u' ∈ V.V ∧ V.subgroup_map u' = V.subgroup_map (l • (b - u))) :
    ∃ u ∈ E, ∀ V ∈ relevant_valuations_set W f, b - u ∈ V.V := by
  by_cases hb : b ∈ E
  · exact ⟨b, hb, fun V _ => by simp⟩
  obtain ⟨l, relative_measure_of_cell_submodule, hl⟩ := E.exists_dual_map_eq_bot_of_notMem hb inferInstance
  have hl : ∀ u ∈ E, l u = 0 := fun u hu => hl.le ⟨u, hu, rfl⟩
  obtain ⟨e, -, sp, ind, he⟩ := h.lattice K L W hW f hf (E ⊔ K ∙ b) inferInstance
  have membership_predicate_from_set_family := fun i => (he (e i)).1 ⟨Pi.single i 1, fun j => by
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have : ∃ j, l (e j) ≠ 0 := by
    by_contra! z
    have : Submodule.span K (Set.range e) ≤ LinearMap.ker l := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact z j)
    exact relative_measure_of_cell_submodule (this (sp.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
  obtain ⟨j, hj⟩ := this
  obtain ⟨i, -, top⟩ := Finset.univ.exists_max_image (fun i => W.valuation (l (e i))) ⟨j, Finset.mem_univ j⟩
  have i0 : W.valuation (l (e i)) ≠ 0 := fun z => hj (by simpa [z] using top j (Finset.mem_univ j))
  obtain ⟨u, hu, _, hc, eq⟩ := Submodule.mem_sup.1 (membership_predicate_from_set_family i).1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have c0 : c ≠ 0 := fun z => i0 (by simp [← eq, z, hl u hu])
  have m : -(c⁻¹ • u) ∈ E := E.neg_mem (E.smul_mem _ hu)
  have eq' : c • (b - -(c⁻¹ • u)) = e i := by rw [← eq, sub_neg_eq_add, smul_add, smul_inv_smul₀ c0, add_comm]
  rcases lt_or_ge (W.valuation c) 1 with lt | ge
  · obtain ⟨u', hu', r⟩ := H c _ m lt (eq' ▸ (membership_predicate_from_set_family i).2)
    rw [eq'] at r
    obtain ⟨a, ha, idempotent_commutes_with_a⟩ := (he (e i - u')).2 ⟨sub_mem (membership_predicate_from_set_family i).1 (Submodule.mem_sup_left hu'),
      fun V range_e_mulvec_iff_fixed => sub_mem ((membership_predicate_from_set_family i).2 V range_e_mulvec_iff_fixed) (r V range_e_mulvec_iff_fixed).1⟩
    have z := Fintype.linearIndependent_iff.1 ind (fun j => residue W ⟨a j, ha j⟩) (funext fun V => by
      have := red_sum_integral V.1 Finset.univ (fun j => ⟨a j, ha j⟩) fun j => (membership_predicate_from_set_family j).2 _ V.2
      rw [← idempotent_commutes_with_a, V.1.red_sub ((membership_predicate_from_set_family i).2 _ V.2) (r _ V.2).1, (r _ V.2).2, sub_self] at this
      simpa using this.symm)
    have := congrArg l idempotent_commutes_with_a
    rw [map_sub, hl u' hu', sub_zero, map_sum] at this
    refine absurd (congrArg W.valuation this) (ne_of_gt (W.valuation.map_sum_lt i0 fun j _ => ?_))
    have lt := (W.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 (z j))
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_mul' le_rfl (top j (Finset.mem_univ j))).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 i0) lt)
  · refine ⟨_, m, fun V range_e_mulvec_iff_fixed => ?_⟩
    rw [(eq_inv_smul_iff₀ c0).2 eq', Algebra.smul_def]
    refine mul_mem ((V.above _).2 ((W.valuation_le_one_iff _).1 ?_)) ((membership_predicate_from_set_family i).2 V range_e_mulvec_iff_fixed)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ ge

theorem c_construction {c c' : tangent_data W f} (ht : ∀ O, c'.t O = c.t O * if f ∈ O then 1 else f)
    (hE : ∀ V ∈ relevant_valuations_set W f, c'.E V = c.E V + (monomial_weight (ResidueField W) (V.subgroup_map f))⁻) {y y' : ∀ V : lifted_valuation L W, V.residue_field_of_lift}
    (e : ∀ V ∈ relevant_valuations_set W f, y' V = V.subgroup_map f * y V) (hy : c'.consistency y) (hy' : c'.consistency y') : c.consistency y := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  have pair_zero_eq_encode_decode_state : ∀ V ∈ relevant_valuations_set W f, V.subgroup_map f ≠ 0 := fun V m z => ((hV V).2.2.1 f).1 m (z ▸ isAlgebraic_zero)
  refine ⟨fun V m => ?_, fun b b' m m' q => ?_⟩
  · obtain ⟨_, -⟩ := hV V
    exact relation_descend (pair_zero_eq_encode_decode_state V m) (hE V m ▸ hy.1 V m) (hE V m ▸ e V m ▸ hy'.1 V m)
  by_cases n : f ∈ b.center_subring f
  · have := hy.2 b b' m m' q
    rwa [ht, ht, ite_eq_left n, ite_eq_left (q ▸ n), mul_one, mul_one] at this
  · have := hy'.2 b b' m m' q
    rwa [ht, ht, ite_eq_right n, ite_eq_right (q ▸ n), e _ m, e _ m', mul_comm _ f, mul_comm _ f,
      b.1.cast_zmod_mul m.1 ((b.1.V.valuation_le_one_iff _).1 (c.unit b m).le),
      b'.1.cast_zmod_mul m'.1 ((b'.1.V.valuation_le_one_iff _).1 (c.unit b' m').le), mul_div_mul_left _ _ (pair_zero_eq_encode_decode_state _ m),
      mul_div_mul_left _ _ (pair_zero_eq_encode_decode_state _ m')] at this

variable {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W f Q)

theorem frame_degree (c : tangent_data W f) (hc : ∀ V ∈ relevant_valuations_set W f, 2 * V.g - 1 + ν.count_in_N V ≤ (c.E V).degree) :
    2 * (genus_2 K L : ℤ) - 1 ≤ c.D.degree := by
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  have e := (h.exact K L W hW f m Q ν).2.2.1 c
  have n := ν.count
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at e n
  have s := Finset.card_eq_sum_card_fiberwise (f := fun b : tower_solution L W => b.1) (s := ν.N) (t := fin.toFinset)
    fun b hb => fin.mem_toFinset.2 (ν.on b hb)
  have : ∑ V ∈ fin.toFinset, (2 * V.g - 2 + ν.count_in_N V) < ∑ V ∈ fin.toFinset, (c.E V).degree :=
    Finset.sum_lt_sum_of_nonempty (fin.toFinset_nonempty.2 ne) fun V m => by
      have := hc V (fin.mem_toFinset.1 m); omega
  rw [Finset.sum_add_distrib] at this
  have : (ν.N.card : ℤ) = ∑ V ∈ fin.toFinset, ν.count_in_N V := by rw [s]; simp [counting_bound_axioms.count_in_N]
  omega

theorem borel_step (c : tangent_data W f) (hc : ∀ V ∈ relevant_valuations_set W f, 2 * V.g - 1 + ν.count_in_N V ≤ (c.E V).degree) {x : L}
    (hx : x ∈ bounded_element_submodule (c.D + (monomial_weight K f)⁻ + (monomial_weight K f)⁻)) (interleave_sequences_transcendental_element_existence : ∀ V ∈ relevant_valuations_set W f, x ∈ V.V) :
    ∃ b ∈ bounded_element_submodule (c.D + (monomial_weight K f)⁻), x - f * b ∈ bounded_element_submodule (c.D + (monomial_weight K f)⁻) ∧ ∀ V ∈ relevant_valuations_set W f, b ∈ V.V := by
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨sec, ⟨p, pt, apply_endomorphism_to_poly_coefficients, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨c', ht, hD, hE⟩ := add c p 1
  simp only [one_smul, zpow_one, pt, apply_endomorphism_to_poly_coefficients] at ht hD hE
  obtain ⟨b, hb, ha⟩ := split h.construct_jacket_instance pair_zero_eq_encode_decode_state (frame_degree h hW ν c hc) hx
  have m₁ : ∀ u ∈ bounded_element_submodule c.D, b - u ∈ bounded_element_submodule (c.D + (monomial_weight K f)⁻) := fun u hu =>
    sub_mem hb (frame_rank_monotone (le_add_of_nonneg_right (negPart_nonneg _)) hu)
  have m₂ : ∀ u ∈ bounded_element_submodule c.D, x - f * (b - u) ∈ bounded_element_submodule (c.D + (monomial_weight K f)⁻) := fun u hu => by
    convert add_mem ha (divisor_shift_mul hu (f_in_valuation_set pair_zero_eq_encode_decode_state)) using 1; ring
  obtain ⟨u, hu, r⟩ := measurable_infi_finite h hW ν.tr (bounded_element_submodule c.D) b fun l u hu lt r => by
    have convolution_shift_identity_witt_vector_measure : ∀ V : lifted_valuation L W, algebraMap K L l ∈ V.V := fun V => (V.above l).2 ((W.valuation_le_one_iff _).1 lt.le)
    refine h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V range_e_mulvec_iff_fixed _ => hc V range_e_mulvec_iff_fixed) _
      (c_construction h hW ht (fun V range_e_mulvec_iff_fixed => pE V range_e_mulvec_iff_fixed ▸ hE V) (fun V range_e_mulvec_iff_fixed => ?_)
        ((sec c').2 _ (hD ▸ Submodule.smul_mem _ l (m₁ u hu)) r).2
        ((sec c').2 (f * l • (b - u) - algebraMap K L l * x) ?_ fun V range_e_mulvec_iff_fixed =>
          sub_mem (mul_mem range_e_mulvec_iff_fixed.1 (r V range_e_mulvec_iff_fixed)) (mul_mem (convolution_shift_identity_witt_vector_measure V) (interleave_sequences_transcendental_element_existence V range_e_mulvec_iff_fixed))).2)
    · rw [V.red_sub (mul_mem range_e_mulvec_iff_fixed.1 (r V range_e_mulvec_iff_fixed)) (mul_mem (convolution_shift_identity_witt_vector_measure V) (interleave_sequences_transcendental_element_existence V range_e_mulvec_iff_fixed)), V.cast_zmod_mul range_e_mulvec_iff_fixed.1 (r V range_e_mulvec_iff_fixed),
        V.cast_zmod_mul (convolution_shift_identity_witt_vector_measure V) (interleave_sequences_transcendental_element_existence V range_e_mulvec_iff_fixed), V.extend_valuation_algebra_map ⟨l, (V.above l).1 (convolution_shift_identity_witt_vector_measure V)⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 lt), map_zero, zero_mul, sub_zero]
    · rw [hD]
      convert Submodule.smul_mem _ (-l) (m₂ u hu) using 1
      simp only [Algebra.smul_def, map_neg]; ring
  exact ⟨_, m₁ u hu, m₂ u hu, r⟩

end lattice_splitting_valuation_approximation
open lattice_splitting_valuation_approximation valuation_derivation_degree.V

theorem implies_valuation_ring_axioms_5 (h : has_property_valuation_ring_axioms_6) : local_kahler_spanning := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hd x hx
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, top, cl, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨hx', interleave_sequences_transcendental_element_existence⟩ := (cl x).1 hx
  obtain ⟨n, hn⟩ := bound pair_zero_eq_encode_decode_state ((top x).1 hx')
  have pos : 0 ≤ (monomial_weight K f)⁻ := negPart_nonneg _
  replace hn : x ∈ bounded_element_submodule ((n + 2) • (monomial_weight K f)⁻) := frame_rank_monotone (nsmul_le_nsmul_left pos (by omega)) hn
  clear hx hx'
  obtain ⟨-, ⟨p, -, apply_endomorphism_to_poly_coefficients, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  induction n generalizing x with
  | zero => exact mem_gen_of_mem_set ⟨hn, interleave_sequences_transcendental_element_existence⟩
  | succ n ih =>
    obtain ⟨c, -, hD, hE⟩ := add p p n
    have e : c.D + (monomial_weight K f)⁻ = (n + 2) • (monomial_weight K f)⁻ := by rw [hD, apply_endomorphism_to_poly_coefficients, natCast_zsmul, add_smul, two_smul]; abel
    obtain ⟨b, hb, ha, reduction_maps_element_into_image⟩ := borel_step h hW ν c (fun V range_e_mulvec_iff_fixed => by
      rw [hE, pE V range_e_mulvec_iff_fixed, map_add]
      exact le_add_of_le_of_nonneg (hd V range_e_mulvec_iff_fixed) (transcendental_valuation_approximation.derivation_nonneg (smul_nonneg (by simp) (negPart_nonneg _))))
      (by rw [e, ← succ_nsmul]; exact hn) interleave_sequences_transcendental_element_existence
    rw [e] at ha hb
    have coeff_lift_surjective : f ∈ bounded_element_submodule (2 • (monomial_weight K f)⁻) := frame_rank_monotone (by rw [two_smul]; exact le_add_of_nonneg_right pos) (f_in_valuation_set pair_zero_eq_encode_decode_state)
    simpa using add_mem (ih (fun V range_e_mulvec_iff_fixed => sub_mem (interleave_sequences_transcendental_element_existence V range_e_mulvec_iff_fixed) (mul_mem range_e_mulvec_iff_fixed.1 (reduction_maps_element_into_image V range_e_mulvec_iff_fixed))) ha)
      (mul_mem (mem_gen_of_mem_set (x := f) (by exact ⟨coeff_lift_surjective, fun V range_e_mulvec_iff_fixed => range_e_mulvec_iff_fixed.1⟩)) (ih reduction_maps_element_into_image hb))

end bounded_height_framework.filter_structure_shift_lift_convexity
