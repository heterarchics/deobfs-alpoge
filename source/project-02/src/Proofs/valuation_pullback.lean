import Proofs.spec_functoriality_gluing
import Proofs.ring_pushout_factorization

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ring_subring_factorization
open valuation_derivation_degree.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry smooth_proper_integral_curve Limits
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} {d : Derivation K L L} {k : ℕ}
  {A : extended_polynomial_valuation_conditions Q d k} (S : lifting_data_valuation_ring_axioms A)

theorem lifted_polynomial : spec S.X.ι ≫ S.X.X.fromSpecStalk (genericPoint S.X.X) ≫ S.π =
    spec (algebraMap K L) ≫ spec S.T.ι ≫ S.T.X.fromSpecStalk (genericPoint S.T.X) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec S.T.X).specializes (y := S.π (genericPoint S.X.X)) trivial)]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  have := S.compat (genericPoint S.X.X) a
  simpa [RingHom.algebraMap_toAlgebra] using this

theorem regular_function_division {O : Subring L} {x y : L} (h : is_unit_in_subring_valuation_ring_axioms O (x / y)) : is_unit_in_subring_valuation_ring_axioms O x ↔ is_unit_in_subring_valuation_ring_axioms O y := by
  obtain ⟨x0, residual_vector⟩ := div_ne_zero_iff.1 h.1
  refine ⟨fun u => ⟨residual_vector, ?_, ?_⟩, fun u => ⟨x0, ?_, ?_⟩⟩
  · convert mul_mem h.2.2 u.2.1 using 1; field_simp
  · convert mul_mem h.2.1 u.2.2 using 1; field_simp
  · convert mul_mem h.2.1 u.2.1 using 1; field_simp
  · convert mul_mem h.2.2 u.2.2 using 1; field_simp

section
variable {Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m} {R : Subring K} {E : Type} [Field E]

theorem pullback_scheme_factorization {M : Type} [Field M] [Algebra E M] {P : Set (ValuationSubring M)} (φ : pullback_context Δ R Q E P)
    (g : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) {Z T : Scheme.{0}} [Z.IsSeparated] (π : Z ⟶ T) (a : Spec (.of R) ⟶ T) [Mono a]
    (u : ∀ b, Spec (.of (Δ.ring R b)) ⟶ Z) (uo : ∀ b, IsOpenImmersion (u b))
    (case_split_complex_function : ∀ b b', spec (Subring.subtype _) ≫ u b = spec (Subring.subtype _) ≫ u b')
    (sq : ∀ b, u b ≫ π = spec (algebraMap _ _) ≫ a) (cover : ∀ y, π y ∈ Set.range a → ∃ b q, u b q = y) :
    ∃ w : ∀ b, Spec (.of (ring φ b)) ⟶ pullback π (spec φ.ψ ≫ a), open_cover_compatible_family _ w ∧
      (∀ b, w b ≫ pullback.fst _ _ = spec (residue_map_abbrev φ b) ≫ u b) ∧ ∀ b, w b ≫ pullback.snd _ _ = spec (congruence_bound φ b) := by
  let t := spec φ.ψ ≫ a
  have pb : ∀ b, IsPullback (spec (congruence_bound φ b)) (spec (residue_map_abbrev φ b)) t (u b ≫ π) := fun b => by
    rw [sq]
    simpa only [Category.comp_id] using (isPullback_SpecMap_of_isPushout _ _ _ _ (pushout_square φ b)).paste_vert
      (.of_vert_isIso_mono (f := a) ⟨(Category.id_comp _).symm⟩)
  have ex : ∀ b, ∃ w : Spec (.of (ring φ b)) ⟶ pullback π t, w ≫ pullback.fst _ _ = spec (residue_map_abbrev φ b) ≫ u b ∧
      w ≫ pullback.snd _ _ = spec (congruence_bound φ b) := fun b => ⟨pullback.lift (spec (residue_map_abbrev φ b) ≫ u b) (spec (congruence_bound φ b))
        (by rw [Category.assoc, (pb b).w]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  choose w period_matrix_col0 between_points_inequality using ex
  have power_2 : ∀ b, IsPullback (w b) (spec (residue_map_abbrev φ b)) (pullback.fst π t) (u b) := fun b =>
    .of_right (by rw [between_points_inequality]; exact pb b) (period_matrix_col0 b) (IsPullback.of_hasPullback π t).flip
  obtain ⟨D, i, inj, hi⟩ := derivation_common_divisor φ g
  have agree : ∀ b b', spec (i b) ≫ u b = spec (i b') ≫ u b' := fun b b' => hom_ext_gen _ inj (by
    have : ∀ b, ((RingHom.fst _ _).comp D.subtype).comp (i b) = Subring.subtype _ := fun b =>
      RingHom.ext fun y => congrArg Prod.fst (hi b y)
    rw [← Category.assoc, ← Category.assoc, spec_comp, spec_comp, this, this, case_split_complex_function b b'])
  have block_to_move_alt : open_cover_compatible_family (pullback π t) w := by
    refine ⟨fun b => MorphismProperty.of_isPullback (P := @IsOpenImmersion) (power_2 b).flip (uo b), fun y => ?_,
      fun b b' => pullback.hom_ext ?_ ?_⟩
    · obtain ⟨b, q, hq⟩ := cover (pullback.fst π t y) (by
        rw [← Scheme.Hom.comp_apply, pullback.condition]
        exact ⟨(pullback.snd π t ≫ spec φ.ψ) y, by rw [← Scheme.Hom.comp_apply, Category.assoc]⟩)
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (power_2 b) y q hq.symm
      exact ⟨b, z, hz⟩
    · have : ∀ b, (ring φ b).subtype.comp (residue_map_abbrev φ b) = ((RingHom.snd _ _).comp D.subtype).comp (i b) := fun b =>
        RingHom.ext fun y => (congrArg Prod.snd (hi b y)).symm
      rw [Category.assoc, Category.assoc, period_matrix_col0, period_matrix_col0, ← Category.assoc, ← Category.assoc, spec_comp, spec_comp, this, this,
        ← spec_comp (i b), ← spec_comp (i b'), Category.assoc, Category.assoc, agree b b']
    · rw [Category.assoc, Category.assoc, between_points_inequality, between_points_inequality, spec_comp, spec_comp, ring_subtype_comp_algebra_map, ring_subtype_comp_algebra_map]
  exact ⟨w, block_to_move_alt, period_matrix_col0, between_points_inequality⟩

theorem weighted_indicator_product {C : smooth_proper_integral_curve E} {P : Set (ValuationSubring C.field)} (φ : pullback_context Δ R Q E P) (b : Bool)
    (c : Spec (.of (ring φ b)) ⟶ C.X) [IsOpenImmersion c]
    (cg : C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ c) (q : PrimeSpectrum (ring φ b))
    {ch : reduction_problem_data K L m} (hch : ch ∈ Δ.torsor_construction b) (h z : Δ.ring R b) (hh : h.1 = ch.val ch.h) (hz : z.1 = ch.denominator_2 Q)
    (hr : residue_map_abbrev φ b h ∉ q.asIdeal) : residue_map_abbrev φ b z ∈ q.asIdeal ↔ ∃ O ∈ P, O.toSubring = stalk_image_subring (c q) := by
  obtain ⟨-, l, hl⟩ := main_construction.valuation_local_props E C
  have val := valuation_subring_and_adic_ring.valuation_subring_membership_valuation_subring_and_adic_ring _ c (𝟙 _) (by rw [Category.comp_id, cg]) (c q) q rfl _ (hl (c q)).1
  have hx : ∀ y : C.field, y ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring E) y := fun y =>
    mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 (isIntegral_algebraMap (x := (⟨y, mem_gen_of_mem_set rfl⟩ : gen (⊤ : Subring E) {y})))
  have mk := φ.marks b ch hch h z (l (c q)).1 hh hz (l (c q)).2 (val ⟨_, hx _⟩).1
    (le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (val (residue_map_abbrev φ b h)).1)
      (not_lt.1 fun n => hr ((val (residue_map_abbrev φ b h)).2.2 n)))
  refine ((val (residue_map_abbrev φ b z)).2.trans mk).trans ⟨fun o => ⟨_, o, (hl _).1⟩, fun ⟨O, o, e⟩ => ?_⟩
  rwa [ValuationSubring.toSubring_injective ((hl _).1.trans e.symm)]

end

end ring_subring_factorization
open ring_subring_factorization CategoryTheory AlgebraicGeometry smooth_proper_integral_curve Limits

theorem pullback_compatibility_with_valuations_valuation_ring_axioms_3 (_ : condition_level_3_valuation_ring_axioms) : pullback_compatibility_with_valuations_valuation_ring_axioms_2 := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _ j hj E _ _ C P f φ hf
  obtain ⟨hV, hU, hπ⟩ := S.local_deriv_bound j hj
  obtain ⟨a, option_sign_int, ar, component_2, -⟩ := open_subvariety_affine_chart S.T hV
  choose u uo unit_valuation_one_implies_isometry case_split_complex_function psi_alpha using fun b => open_subvariety_affine_chart S.X (hU b)
  have := separated_of_map_to_affine S.T.b
  have := separated_of_map_to_affine S.X.b
  have := separated_of_map_to_affine C.hom
  let t := spec φ.ψ ≫ a
  have := separated_of_map_to_affine (pullback.snd S.π t)
  have sq : ∀ b, u b ≫ S.π = spec (algebraMap _ _) ≫ a := fun b =>
    hom_ext_gen (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% case_split_complex_function, lifted_polynomial, ← component_2, ← Category.assoc, ← Category.assoc, spec_comp, spec_comp]; rfl)
  obtain ⟨w, block_to_move_alt, period_matrix_col0, between_points_inequality⟩ := pullback_scheme_factorization φ (A.good j hj) S.π a u uo (fun b b' => (case_split_complex_function b).trans (case_split_complex_function b').symm) sq
    fun y h => by
      have : y ∈ S.π ⁻¹ᵁ S.V j := ar.le h
      rw [hπ] at this
      exact this.elim (fun h => ⟨false, (unit_valuation_one_implies_isometry false).ge h⟩) fun h => ⟨true, (unit_valuation_one_implies_isometry true).ge h⟩
  obtain ⟨c, hc, cg⟩ := transcendental_cover_exists C φ.x φ.tr
  obtain ⟨e, he⟩ := hc.equivalence_instance block_to_move_alt
  refine ⟨t, e.hom ≫ pullback.fst _ _, ?_, fun p => ?_⟩
  · have : e.hom ≫ pullback.snd _ _ = C.hom := hc.ext fun b => hom_ext_gen (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% he, between_points_inequality, ← reassoc_of% cg, spec_stalk_integral_closure.from_spec_stalk_commutes_with_map, spec_comp, ring_subtype_comp_algebra_map])
    exact .of_iso_pullback ⟨by rw [← this, Category.assoc, Category.assoc, pullback.condition]⟩ e rfl this
  obtain ⟨b, q, rfl⟩ := hc.cover p
  have := hc.isOpen b
  have e1 : (e.hom ≫ pullback.fst _ _) (c b q) = u b (PrimeSpectrum.comap (residue_map_abbrev φ b) q) := by
    rw [← Scheme.Hom.comp_apply, reassoc_of% he, period_matrix_col0]; rfl
  obtain ⟨ch, hch, h, z, hh, hz, hr, le⟩ := elim_2 (A.good j hj) b _ (PrimeSpectrum.comap (residue_map_abbrev φ b) q).2.ne_top
  have un := hf j hj b ch hch _ (le _ (((hU b).2.2.2 _).1 ((unit_valuation_one_implies_isometry b).le ⟨_, rfl⟩)) ((psi_alpha b _ h).2 hr).2.2)
  rw [one_mul] at un
  rw [e1, ← membership_iff_integrality, regular_function_division (y := ch.denominator_2 Q) un, ← hz, psi_alpha, not_not]
  exact weighted_indicator_product φ b (c b) (cg b) q hch h z hh hz hr

end bounded_height_framework.filter_structure_shift_lift_convexity
