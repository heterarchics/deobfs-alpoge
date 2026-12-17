import Proofs.valuation_subring_transfer_5

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_transfer
open IntermediateField smooth_proper_integral_curve height_bound_conjectures_2 valuation_derivation_degree.V Module CategoryTheory AlgebraicGeometry

section
variable {k M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field M] [Algebra k M] [transcendence_cone_data k M]

theorem integral_iff (h : filter_structure_shift_lift_convexity.frame_element_transcendence) {t : M} (ht : Transcendental k t) (x : M) :
    IsIntegral (Algebra.adjoin k {t}) x ↔ ∀ Q : place_type_measure_minkowski_constructions k M, Q.1 t ≤ 1 → Q.1 x ≤ 1 := by
  rw [← (h k M ⊤ (fun _ => trivial) t ht).2.2.2.1 x, gen_top_singleton_eq_adjoin_toSubring]
  exact Iff.rfl

theorem degree_eq_scaled_inverse (h : filter_structure_shift_lift_convexity.frame_element_transcendence) {t : M} (ht : Transcendental k t) (m : ℕ) :
    integral_submodule_height_bound_conjectures_3 k t m = bounded_element_submodule (m • (monomial_weight k t)⁻) := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  refine (congrArg (Submodule.span k) (Set.ext fun f => ?_)).trans (Submodule.span_eq _)
  rw [Set.mem_ofPred, integral_iff h ht, integral_iff h (fun c => ht (IsAlgebraic.inv_iff.1 c)), SetLike.mem_coe,
    mem_bounded_iff_valuation_bound, ← forall_and]
  refine forall_congr' fun P => ?_
  have p0 : 0 < P.1 t := zero_lt_iff.2 (by simpa using t0)
  rw [Finsupp.smul_apply, WithZero.exp_nsmul, valuation_nonzero_inverse t0 P, map_inv₀, inv_le_one₀ p0, map_div₀, map_pow,
    div_le_one₀ (pow_pos p0 _)]
  rcases lt_trichotomy (P.1 t) 1 with c | c | c
  · simp [c.le, c.not_ge]
  · simp [c]
  · simp [c.le, c.not_ge]

theorem v_rank_eq_g (h : filter_structure_shift_lift_convexity.frame_element_transcendence) {g : ℕ} (hg : transcendental_growth_condition k M g) : valuation_derivation_degree.V.genus_2 k M = g := by
  obtain ⟨⟨t, ht⟩, hg⟩ := hg
  obtain ⟨ht, _, hg⟩ := hg t ht
  obtain ⟨N, hN⟩ := canonical_galois_element_satisfies_property (k := k) (F := M)
  obtain ⟨m, h1, h2⟩ := (hg.and (Filter.eventually_ge_atTop N.toNat)).exists
  have hd : (m • (monomial_weight k t)⁻).degree = m * finrank k⟮t⟯ M := by rw [map_nsmul, transcendental_negative_degree ht, nsmul_eq_mul]
  have hp : 0 < finrank k⟮t⟯ M := finrank_pos
  have h3 := hN (m • (monomial_weight k t)⁻) (by rw [hd]; nlinarith [Int.toNat_le.1 h2])
  rw [degree_eq_scaled_inverse h ht] at h1
  rw [hd, bounded_dimension] at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at h4
  omega

end

variable {F E E' : Type} [Field F] [Field E] [Field E']

theorem exists_admissible_extension [PerfectField E] [Algebra E E'] [Algebra.IsAlgebraic E E'] (C : smooth_proper_integral_curve E) :
    ∃ (C' : smooth_proper_integral_curve E') (p : C'.X ⟶ C.X) (i : C.field →+* C'.field) (e : C.pointed_stalk_hom → C'.pointed_stalk_hom), scheme_pullback_condition p ∧
      C'.genus_2 = C.genus_2 ∧ (∀ a, i (algebraMap E _ a) = algebraMap E' _ (algebraMap E E' a)) ∧
      adjoin E' (Set.range i) = ⊤ ∧ (∀ x, p ⁻¹' {x.sequence_term} = {(e x).sequence_term}) ∧
      ∀ x (O : ValuationSubring C'.field), Over E' O →
        (O.toSubring = stalk_image_subring (e x).sequence_term ↔ ∀ f, i f ∈ O ↔ f ∈ stalk_image_subring x.sequence_term) := by
  obtain ⟨⟨C', p, hp⟩, hC⟩ := base_change_compatibility_condition_holds E E' C
  obtain ⟨hg, e, he, -⟩ := hC C' p hp
  obtain ⟨i, h1, h2, h3⟩ := main_construction.field_morphism_lift E E' C C' p hp
  obtain ⟨-, u, hu⟩ := main_construction.valuation_local_props E C
  obtain ⟨-, v, frame_derivative_formula⟩ := main_construction.valuation_local_props E' C'
  refine ⟨C', p, i, e, hp, hg, h1, h2, he, fun x O hO => ⟨fun h f => ?_, fun h => ?_⟩⟩
  · have : p (e x).sequence_term = x.sequence_term := (he x).ge rfl
    rw [← this, ← (h3 _ f).1, ← h]
    exact Iff.rfl
  · obtain ⟨y, hy⟩ := v.surjective ⟨O, hO⟩
    have a : O.toSubring = stalk_image_subring y := by rw [← (frame_derivative_formula y).1, hy]
    have b : p y = x.sequence_term := u.injective (Subtype.ext (SetLike.ext fun f => by
      change f ∈ (u _).1.toSubring ↔ f ∈ (u _).1.toSubring
      rw [(hu _).1, (hu _).1, ← h, ← (h3 _ f).1, ← a]
      exact Iff.rfl))
    rw [a, show y = (e x).sequence_term from (he x).le b]

def pullback_configuration_along_morphism [Algebra F E] [Algebra E E'] [Algebra F E'] [IsScalarTower F E E'] {P : Pair F} {m : ℕ}
    (τ : P.matrix_split_data E m) {C' : smooth_proper_integral_curve E'} {p : C'.X ⟶ τ.C.X} (e : τ.C.pointed_stalk_hom → C'.pointed_stalk_hom) (hp : scheme_pullback_condition p)
    (he : ∀ x, p ⁻¹' {x.sequence_term} = {(e x).sequence_term}) : P.matrix_split_data E' m where
  C := C'
  p := p ≫ τ.p
  x := e τ.x
  y j := e (τ.y j)
  change := by
    have := IsPullback.paste_horiz hp τ.change
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq] at this
  point := by rw [Scheme.Hom.comp_apply, show p (e τ.x).sequence_term = τ.x.sequence_term from (he _).ge rfl, τ.point]
  injective j j' h := τ.injective ((main_construction.card_injectivity E ⟨τ.C, τ.x, ∅, by simp, by simp⟩ 0).1 (by
    have a : ∀ x, p (e x).sequence_term = x.sequence_term := fun x => (he x).ge rfl
    change (τ.y j).sequence_term = (τ.y j').sequence_term
    rw [← a, ← a (τ.y j')]
    exact congrArg (fun z => p z.sequence_term) h))
  divisor := by
    ext w
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, τ.divisor]
    exact exists_congr fun j => ⟨fun h => ((he _).le h.symm).symm, fun h => ((he _).ge h.symm).symm⟩

theorem exists_valuation_strict_on_ideal {k : Type} [Field k] [IsAlgClosed k] (C : smooth_proper_integral_curve k) [transcendence_cone_data k C.field] : ∃ y : C.pointed_stalk_hom →
    place_type_measure_minkowski_constructions k C.field, Function.Injective y ∧ ∀ x, (y x).1.valuationSubring.toSubring = stalk_image_subring x.sequence_term := by
  obtain ⟨-, -, ⟨⟨t, ht⟩, -⟩, e, he⟩ := feasible_set_def k C
  have : ∀ x, ∃ P : place_type_measure_minkowski_constructions k C.field, ∀ f, f ∈ (e x).1 ↔ P.1 f ≤ 1 := fun x => valuation_subring_gives_place _ (fun c => by
    obtain ⟨a, ha⟩ := (e x).2.2 t (by rw [c]; trivial)
    rcases (valuation_lt_one_iff_in_span_of_pi _ _).1 ha with d | d
    · exact ht ⟨a, (sub_eq_zero.1 d).symm⟩
    · exact d (by rw [c]; trivial)) (e x).2.1
  choose y hy using this
  refine ⟨y, fun x x' h => e.injective (Subtype.ext (SetLike.ext fun f => by rw [hy, hy, h])), fun x => ?_⟩
  rw [← he]
  exact SetLike.ext fun f => (hy x f).symm

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_transfer
