import Proofs.valuation_axiom_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_adjoin_degree_bounds
open valuation_derivation_degree.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def valuation_eventually_max (x : L) (t e : K) : L := (x - algebraMap K L t) / algebraMap K L e

def Flat (x : L) (T : Finset K) (O : Subring L) : Prop := ∀ t ∈ T, ∃ e, is_unit_in_subring_valuation_ring_axioms O (valuation_eventually_max x t e)

variable {x f y : L} {T : Finset K} {a t e e' : K}

theorem membership_iff_integrality {U : ValuationSubring L} : is_unit_in_subring_valuation_ring_axioms U.toSubring y ↔ U.valuation y = 1 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have a1 := (U.valuation_le_one_iff y).2 h1
    have a2 := (U.valuation_le_one_iff y⁻¹).2 h2
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))] at a2
    exact le_antisymm a1 a2
  · intro h
    exact ⟨fun z => by simp [z] at h, (U.valuation_le_one_iff y).1 h.le,
      (U.valuation_le_one_iff y⁻¹).1 (by simp [h])⟩

theorem denominator_mono {O O' : Subring L} (h : O ≤ O') (u : is_unit_in_subring_valuation_ring_axioms O y) : is_unit_in_subring_valuation_ring_axioms O' y := ⟨u.1, h u.2.1, h u.2.2⟩

theorem Flat.mono {O O' : Subring L} (h : O ≤ O') (u : Flat x T O) : Flat x T O' :=
  fun t ht => (u t ht).imp fun _ => denominator_mono h

theorem nonzero_shifted_quotient_implies_nonzero_parts (h : valuation_eventually_max x t e ≠ 0) : x - algebraMap K L t ≠ 0 ∧ algebraMap K L e ≠ 0 := by
  simpa only [valuation_eventually_max, div_ne_zero_iff] using h

theorem constraint_edge_eval (x : L) (a t : K) (he : e ≠ 0) (e' : K) :
    valuation_eventually_max x t e' = valuation_eventually_max x a e * algebraMap K L (e / e') + algebraMap K L ((a - t) / e') := by
  have : algebraMap K L e ≠ 0 := (map_ne_zero _).2 he
  simp only [valuation_eventually_max, map_div₀, map_sub]
  rw [div_mul_div_cancel₀ this, ← add_div, sub_add_sub_cancel]

theorem unit_shifted_quotient_transfer {U V : ValuationSubring L} (hU : weighted_homogeneous_support_condition W U) (hV : weighted_homogeneous_support_condition W V) (h : U.toSubring ≤ V.toSubring)
    (h1 : is_unit_in_subring_valuation_ring_axioms V.toSubring (valuation_eventually_max x t e)) (h2 : is_unit_in_subring_valuation_ring_axioms U.toSubring (valuation_eventually_max x t e')) :
    is_unit_in_subring_valuation_ring_axioms U.toSubring (valuation_eventually_max x t e) := by
  obtain ⟨n1, shift_two_2⟩ := nonzero_shifted_quotient_implies_nonzero_parts h1.1
  have degree_triple := (nonzero_shifted_quotient_implies_nonzero_parts h2.1).2
  have c1 : algebraMap K L (e' / e) = valuation_eventually_max x t e * (valuation_eventually_max x t e')⁻¹ := by
    simp only [valuation_eventually_max, map_div₀]; field_simp
  have c2 : algebraMap K L (e / e') = (valuation_eventually_max x t e)⁻¹ * valuation_eventually_max x t e' := by
    simp only [valuation_eventually_max, map_div₀]; field_simp
  have d1 : algebraMap K L (e' / e) ∈ U.toSubring := (hU _).2 ((hV _).1 (c1 ▸ mul_mem h1.2.1 (h h2.2.2)))
  have d2 : algebraMap K L (e / e') ∈ U.toSubring := (hU _).2 ((hV _).1 (c2 ▸ mul_mem h1.2.2 (h h2.2.1)))
  refine ⟨h1.1, ?_, ?_⟩
  · simpa only [c1, inv_mul_cancel_right₀ h2.1] using mul_mem d1 h2.2.1
  · simpa only [c2, mul_inv_cancel_right₀ h2.1] using mul_mem d2 h2.2.2

theorem relation_holds_for_one {V : ValuationSubring L} (h : row_op_closed_property K V y) : V.valuation y = 1 :=
  le_antisymm ((V.valuation_le_one_iff y).2 h.1) (by simpa using h.2 0)

theorem denominator_nonzero_from_valuation {V : ValuationSubring L} (h : row_op_closed_property K V (valuation_eventually_max x a e)) : e ≠ 0 :=
  (map_ne_zero _).1 (nonzero_shifted_quotient_implies_nonzero_parts (membership_iff_integrality.2 (relation_holds_for_one h)).1).2

theorem val_ev_dominated_by_const {V : ValuationSubring L} (hV : weighted_homogeneous_support_condition W V) (h : row_op_closed_property K V (valuation_eventually_max x a e)) (m : valuation_eventually_max x t e' ∈ V) :
    e / e' ∈ W ∧ (a - t) / e' ∈ W := by
  have e0 := denominator_nonzero_from_valuation h
  have n : algebraMap K L e ≠ 0 := (map_ne_zero _).2 e0
  have k : valuation_eventually_max x t e' = (valuation_eventually_max x a e - algebraMap K L ((t - a) / e)) * algebraMap K L (e / e') := by
    simp only [valuation_eventually_max, map_div₀, map_sub]
    rw [← sub_div, div_mul_div_cancel₀ n, sub_sub_sub_cancel_right]
  have m1 : algebraMap K L (e / e') ∈ V := by
    rw [← V.valuation_le_one_iff] at m ⊢
    rw [k, map_mul] at m
    exact (le_mul_of_one_le_left' (h.2 _)).trans m
  refine ⟨(hV _).1 m1, (hV _).1 ?_⟩
  have := sub_mem m (mul_mem h.1 m1)
  rwa [constraint_edge_eval x a t e0 e', add_sub_cancel_left] at this

theorem algebraMap_mem_2 (U : ValuationSubring L) (ha : a ∈ W) : algebraMap K L a ∈ center_subring W f U := by
  have k : ∀ φ : L, ∀ z ∈ gen W.toSubring {φ}, z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ := fun φ z hz =>
    mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  obtain ⟨φ, p1, p2⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U :=
    (U.mem_or_inv_mem f).elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  exact Subring.subset_closure ⟨φ, p1, p2, 1, one_mem _, map_one _, by
    rw [one_mul]; exact k _ _ (algebra_map_mem_gen ha)⟩

variable [IsAlgClosed K] [transcendence_cone_data K L]

omit [IsAlgClosed K] [transcendence_cone_data K L] in
theorem valuation_one_outside_conditions (Q : place_type_measure_minkowski_constructions K L) (h : ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) (ht : t ∈ T) (he : e ≠ 0) : Q.1 (valuation_eventually_max x t e) = 1 := by
  rw [valuation_eventually_max, map_div₀, Q.2.2 e he, div_one]
  rw [not_or, not_lt] at h
  refine le_antisymm ((Q.1.map_sub _ _).trans (max_le h.1 (valuation_unit_bound_valuation_derivation_degree Q t))) (not_lt.1 fun c => h.2 ?_)
  rwa [Q.valuation_residue_unique c]

theorem main_approximation_refined (hx : Transcendental K x) (T : Finset K) :
    ∃ A : Finset (place_type_measure_minkowski_constructions K L), ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T := by
  have : {P : place_type_measure_minkowski_constructions K L | 1 < P.1 x ∨ P.ev x ∈ T}.Finite :=
    (polys_eval_finite_preimage hx (T.finite_toSet.insert 0)).subset fun P hP => hP.imp P.ev_eq_zero_of_val_gt_one id
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

variable [CharZero K] (h : has_join_property) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem ring_b_le_R (b : tower_solution L W) : b.ring.toSubring ≤ b.1.V.toSubring := fun y hy =>
  ((((h.basic K L W hq).2.2.2.1 b).2 y).2.1.1 hy).1

theorem valuation_eq_one_iff_coeff_eq_one (b : tower_solution L W) (hy : b.1.V.valuation y = 1) :
    is_unit_in_subring_valuation_ring_axioms b.ring.toSubring y ↔ b.2.1 (b.1.subgroup_map y) = 1 := by
  obtain ⟨-, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := ((h.basic K L W hq).2.2.2.1 b).2 y
  have m := (b.1.V.valuation_le_one_iff y).1 hy.le
  rw [membership_iff_integrality, eq_iff_le_not_lt, eq_iff_le_not_lt, degree_formula_local_embedding_approximation, ValuationSubring.valuation_le_one_iff, ceiling_quotient_formula]
  simp only [m, true_and]

theorem unique_threshold_index (hx : Transcendental K x) (V : lifted_valuation L W) (t : K) : ∃ e, V.V.valuation (valuation_eventually_max x t e) = 1 := by
  obtain ⟨e, he⟩ := ((h.basic K L W hq).2.2.1 V).2.1 (x - algebraMap K L t)
  refine ⟨e, ?_⟩
  rw [valuation_eventually_max, map_div₀, ← he, div_self ((map_ne_zero _).2 (sub_ne_zero.2 fun c => transcendental_iff_not_in_range.1 hx ⟨t, c.symm⟩))]

theorem exists_finset_characterizing_nonflat (hx : Transcendental K x) (T : Finset K) (V : lifted_valuation L W) :
    ∃ S : Finset (place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift), ∀ P, P ∈ S ↔ ¬ Flat x T (tower_solution.ring ⟨V, P⟩).toSubring := by
  obtain ⟨choice_I2_lower_bound, -, choice_alpha_exponential_bound, -⟩ := h.basic K L W hq
  have choice_lower_bound := (choice_alpha_exponential_bound V).1
  choose e he using unique_threshold_index h hq hx V
  have : {P : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift | ¬ Flat x T (tower_solution.ring ⟨V, P⟩).toSubring}.Finite := by
    refine (T.finite_toSet.biUnion fun t _ => polys_coeff_ne_one_finite (k := ResidueField W) (V.valuation_eq_one_iff_unit_map_nonzero.2 (he t))).subset
      fun P hP => by_contra fun c => hP fun t ht => ⟨e t, (valuation_eq_one_iff_coeff_eq_one h hq ⟨V, P⟩ (he t)).2 (by_contra fun n => c ?_)⟩
    exact Set.mem_biUnion ht n
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

theorem nonflat_from_valuation_and_coefficient (b : tower_solution L W) (ht : t ∈ T) (h1 : b.1.V.valuation (valuation_eventually_max x t e) = 1)
    (h2 : b.2.1 (b.1.subgroup_map (valuation_eventually_max x t e)) ≠ 1) : ¬ Flat x T b.ring.toSubring := fun c => by
  obtain ⟨e', u⟩ := c t ht
  exact h2 ((valuation_eq_one_iff_coeff_eq_one h hq b h1).1
    (unit_shifted_quotient_transfer ((h.basic K L W hq).2.2.2.1 b).1 b.1.above (ring_b_le_R h hq b) (membership_iff_integrality.2 h1) u))

theorem nonflat_from_ordering_or_evaluation (hT : T.Nonempty) (Q : place_type_measure_minkowski_constructions K L) (hQ : 1 < Q.1 x ∨ Q.ev x ∈ T) :
    ¬ Flat x T (core_K_indexed W Q).toSubring := fun c => by
  have k := ((h.basic K L W hq).2.2.2.2 Q).2
  have one : ∀ t ∈ T, Q.1 (x - algebraMap K L t) = 1 := fun t ht => by
    obtain ⟨e, u0, u1, primrec_snd_unpair⟩ := c t ht
    have a1 := ((k _).2.1.1 u1).1
    have a2 := ((k _).2.1.1 primrec_snd_unpair).1
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at a2
    have := le_antisymm a1 a2
    rwa [valuation_eventually_max, map_div₀, Q.2.2 e ((map_ne_zero _).1 (nonzero_shifted_quotient_implies_nonzero_parts u0).2), div_one] at this
  obtain ⟨t, ht⟩ := hT
  have le : Q.1 x ≤ 1 := by
    simpa using (Q.1.map_add (x - algebraMap K L t) (algebraMap K L t)).trans (max_le (one t ht).le (valuation_unit_bound_valuation_derivation_degree Q t))
  exact (Q.valuation_sub_algebra_map_lt_one le).ne (one _ (hQ.resolve_left le.not_gt))

theorem flat_transfer_along_morphism (hf : Transcendental K f) (b : tower_solution L W) (ha : a ∈ T) (hm : row_op_closed_property K b.1.V (valuation_eventually_max x a e))
    (ho : valuation_eventually_max x a e ∈ b.center_subring f ∨ (valuation_eventually_max x a e)⁻¹ ∈ b.center_subring f) (c : Flat x T b.ring.toSubring) : Flat x T (b.center_subring f) := by
  have hb := ((h.basic K L W hq).2.2.2.1 b).1
  have k := (h.valuation_subring_set K L W hq f hf b.ring hb).2.2.2.1
  obtain ⟨e₀, u₀⟩ := c a ha
  have u := membership_iff_integrality.1 (unit_shifted_quotient_transfer hb b.1.above (ring_b_le_R h hq b) (membership_iff_integrality.2 (relation_holds_for_one hm)) u₀)
  have z : valuation_eventually_max x a e ∈ b.center_subring f := ho.elim id fun i => by
    simpa only [inv_inv, tower_solution.center_subring] using k _ i (by simp [u])
  intro t ht
  obtain ⟨e', u'⟩ := c t ht
  obtain ⟨g1, g2⟩ := val_ev_dominated_by_const b.1.above hm (ring_b_le_R h hq b u'.2.1)
  have m : valuation_eventually_max x t e' ∈ b.center_subring f := by
    rw [constraint_edge_eval x a t (denominator_nonzero_from_valuation hm) e']
    exact add_mem (mul_mem z (algebraMap_mem_2 _ g1)) (algebraMap_mem_2 _ g2)
  exact ⟨e', u'.1, m, k _ m (membership_iff_integrality.1 u')⟩

theorem flat_from_uniqueness_and_nonflat_complement (hx : Transcendental K x) (hf : Transcendental K f) (b : tower_solution L W)
    (h1 : ∀ b' : tower_solution L W, b'.1 ∈ relevant_valuations_set W f → b'.center_subring f = b.center_subring f → b' = b)
    (h2 : ∀ Q : place_type_measure_minkowski_constructions K L, center_subring W f (core_K_indexed W Q) = b.center_subring f → ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) : Flat x T b.ring.toSubring := by
  obtain ⟨hb, hb'⟩ := (h.basic K L W hq).2.2.2.1 b
  refine Flat.mono (h.valuation_subring_set K L W hq f hf b.ring hb).2.2.1 fun t ht => ?_
  obtain ⟨e, he⟩ := unique_threshold_index h hq hx b.1 t
  have u := membership_iff_integrality.2 he
  have e0 : e ≠ 0 := (map_ne_zero _).1 (nonzero_shifted_quotient_implies_nonzero_parts u.1).2
  have k := h.locality K L W hq f hf b.ring hb (hb' f).1
  refine ⟨e, u.1, k _ (fun b' a1 a2 => ?_) fun Q a => ?_, k _ (fun b' a1 a2 => ?_) fun Q a => ?_⟩
  · rw [h1 b' a1 a2]; exact u.2.1
  · exact (valuation_one_outside_conditions Q (h2 Q a) ht e0).le
  · rw [h1 b' a1 a2]; exact u.2.2
  · rw [map_inv₀, valuation_one_outside_conditions Q (h2 Q a) ht e0, inv_one]

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_adjoin_degree_bounds
