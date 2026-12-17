import Proofs.fractional_subring_integral
import Proofs.algebraic_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Polynomial almost_complex_lattice_automorphic.matrix_degree_bounded Subring arithmetic_data_bundle_integral_extension_automorphism

theorem galois_finite_finite_group_fixed_field (V : ValuationSubring ℂ) (G : Subgroup (ℂ ≃+* ℂ)) (A : Finset algebraic_closure_Q_in_C) (h : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → σ ∈ G) :
    ∃ a : algebraic_closure_Q_in_C, a.1 ∈ V ∧ ∀ σ, σ ∈ G ↔ σ a = a := by
  classical
  obtain ⟨a, -, -, k⟩ := fixed_element_in_adjoin V A
  haveI := (algebraic_orbit_finite (G := G) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (element_is_algebraic_over_integers a))).fintype
  let P : algebraic_closure_Q_in_C[X] := ∏ w : MulAction.orbit G a.1, (X - .C ⟨w.1, let ⟨g, e⟩ := w.2; e ▸ (e_is_idempotent g a).2⟩)
  have e : P.map (algebraMap algebraic_closure_Q_in_C ℂ) = ∏ w : MulAction.orbit G a.1, (X - .C w.1) := by simp [P, Polynomial.map_prod]
  obtain ⟨b, m, u, w⟩ := fixed_element_in_adjoin V P.coeffs
  refine ⟨b, m, fun σ => ⟨fun s => ?_, fun s => ?_⟩⟩
  · refine IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField fun q => by simp) |>.2 ?_ u
    rintro _ ⟨c, t, rfl⟩
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 t
    have := (co_output_in_cone (G := G) (C := FixedPoints.subring ℂ G) (fun _ u => u) (fun w : MulAction.orbit G a.1 => X - .C w.1)
      (fun g w => by rw [smul_sub, smul_X, smul_C]; rfl) n).2 ⟨σ, s⟩
    rwa [← e, coeff_map] at this
  · have : (P.map (algebraMap algebraic_closure_Q_in_C ℂ)).map σ.toRingHom = P.map (algebraMap algebraic_closure_Q_in_C ℂ) := Polynomial.ext fun n => by
      rw [coeff_map, coeff_map]
      by_cases z : P.coeff n = 0
      · simp [z]
      · exact w σ s _ (coeff_mem_coeffs z)
    have := congrArg (eval (σ a)) this
    simp only [e, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at this
    obtain ⟨⟨_, g, rfl⟩, -, t⟩ := Finset.prod_eq_zero_iff.1 (this.symm.trans (Finset.prod_eq_zero
      (Finset.mem_univ ⟨a.1, MulAction.mem_orbit_self _⟩) (sub_self _)))
    simpa using G.mul_mem g.2 (h (g.1⁻¹ * σ) (k _ (g.1.symm_apply_eq.2 (sub_eq_zero.1 t))))
theorem etale_inclusion_sup (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) {F : Type} [Field F] [Algebra algebraic_closure_Q_in_C F] {S : Subring F} {n : ℕ} {t : Fin n → S} (h : good_homomorphism_data t) {W : Subring ℂ}
    (e : (Int.castRingHom W).Etale) (q : ∀ a ∈ W, a ∈ algebraic_closure_Q_in_C) : (inclusion (le_sup_left : S ≤ S ⊔ ring_hom_agreement_on_vanishing_elements F W)).Etale := by
  letI := (inclusion (le_sup_left : S ≤ S ⊔ ring_hom_agreement_on_vanishing_elements F W)).toAlgebra
  obtain ⟨twisted_coeval_term, -, -, -, nm⟩ := etale_eval2_hom_property n S t h
  haveI := (nm inferInstance).1
  haveI : FaithfulSMul S ↥(S ⊔ ring_hom_agreement_on_vanishing_elements F W) := (faithfulSMul_iff_algebraMap_injective _ _).2 (inclusion_injective _)
  obtain ⟨_, amf_construction⟩ := formally_unramified_finite_type_criterion (R := S) (((algebraMap algebraic_closure_Q_in_C F).comp (W.subtype.codRestrict algebraic_closure_Q_in_C fun x => q _ x.2)).codRestrict (S ⊔ ring_hom_agreement_on_vanishing_elements F W)
    fun x => le_sup_right (a := S) (coeq_mem_span x.2)) e Empty.elim (fun T u _ => top_unique fun x _ => by
      obtain ⟨y, r, e⟩ := (sup_le (fun y m => ⟨_, T.algebraMap_mem ⟨y, m⟩, rfl⟩) (integral_closure_le_of_mem fun c m => ⟨_, u ⟨c, m⟩, rfl⟩) :
        S ⊔ ring_hom_agreement_on_vanishing_elements F W ≤ T.toSubring.map (S ⊔ ring_hom_agreement_on_vanishing_elements F W).subtype) x.2
      exact (Subtype.ext e : y = x) ▸ r) fun i => i.elim
  haveI := Algebra.FinitePresentation.of_finiteType.1 amf_construction
  exact RingHom.etale_algebraMap.2 existence_large_set.formally_unramified_implies_etale

theorem tag_of (gcd_in_span_bound : subfield_integral_element) (dec : step_5_property) (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) : subring_containment_property := by
  intro D C s K W l H N A p hp v P M j E lv distance_bound_for_approximants_probabilistic_independence_bounds hE
  classical
  haveI := A.fin.1
  obtain ⟨-, d2, d3⟩ := dec p v.V hp.out v.lt
  obtain ⟨h, e1, e2⟩ := P.etale_and_subring M lv distance_bound_for_approximants_probabilistic_independence_bounds j
  generalize hB : W.S j ⊔ W.B v.V.toSubring M (W.i j) = B at *
  have reindex_family_via_equiv_structure_transfer_via_reindexing : B ≤ W.OpSubgroupStructure M := hB ▸ sup_le (A.S_le_of_three_dvd_M lv.2) inf_le_left
  let G : Subgroup ((ℂ ≃+* ℂ) × (B ≃+* B)) :=
    { carrier := {g | direct_sum_decomposition v.V g.1 ∧ structure_special_element_closure_congruence C g.1 M ∧ ∀ b : B, W.compatible_data g.1 M 1 b (g.2 b)}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b =>
        A.lie_correspondence_transitive lv w.2.1 u.2.1 (reindex_family_via_equiv_structure_transfer_via_reindexing (Subtype.prop _)) (w.2.2 b) (u.2.2 _)⟩
      one_mem' := ⟨fun _ _ => Iff.rfl, .identity_2, fun b => A.refl_satisfies lv.1 (reindex_family_via_equiv_structure_transfer_via_reindexing b.2)⟩
      inv_mem' := fun {g} u => ⟨u.1.symm, u.2.1.symm lv, fun b =>
        A.divisibility_symmetry (P.span_implies u.1) lv u.2.1 (reindex_family_via_equiv_structure_transfer_via_reindexing b.2) (by simpa using u.2.2 (g.2.symm b))⟩ }
  have un : ∀ g ∈ G, ∀ (b : B) a, W.compatible_data g.1 M 1 b a → (g.2 b).1 = a := fun g u b a w =>
    let ⟨_, _, _, k⟩ := A.exists_divisibility_characterization (P.span_implies u.1) lv u.2.1; ((k _ (reindex_family_via_equiv_structure_transfer_via_reindexing b.2) _).1 (u.2.2 b)).symm.trans ((k _ (reindex_family_via_equiv_structure_transfer_via_reindexing b.2) _).1 w)
  have ex : ∀ σ, direct_sum_decomposition v.V σ → structure_special_element_closure_congruence C σ M → ∃ Ψ, (σ, Ψ) ∈ G := fun σ d m => by
    obtain ⟨_, Ψ, c, k⟩ := A.exists_divisibility_characterization (P.span_implies d) lv m
    have f := fun a => A.equiv_fixes_S_elements (a := a) (j := j) c (P.span_implies d)
    have st : ∀ Φ : W.F →+* W.F, (∀ a ∈ W.S j, Φ a = a) → (∀ a ∈ W.B v.V.toSubring M (W.i j), Φ a ∈ W.B v.V.toSubring M (W.i j)) →
        B ≤ B.comap Φ := fun Φ u w => hB.ge.trans (sup_le (fun a m => (congrArg (· ∈ B) (u a m)).mpr (hB.le (mem_sup_left_2 m)))
          fun a m => hB.le (mem_sup_right_2 (w a m)))
    exact ⟨Ψ.restrict B B fun a => ⟨@st Ψ f (fun _ => (c.B d lv).2) a, fun m => Ψ.symm_apply_apply a ▸ st Ψ.symm
      (fun a m => Ψ.symm_apply_eq.2 (f a m).symm) (fun a m => (c.B d lv).1 ((Ψ.apply_symm_apply a).symm ▸ m)) m⟩,
      d, m, fun b => (k _ (reindex_family_via_equiv_structure_transfer_via_reindexing b.2) _).2 rfl⟩
  have inverse_right_mul_eq_one : ∀ σ, monotone_predicate_le v.V σ → structure_special_element_closure_congruence C σ M := fun σ i => let ⟨y, y', u, a, b, _⟩ := P.iterated_f_final_property σ M i lv distance_bound_for_approximants_probabilistic_independence_bounds; ⟨y, y', u, a, b⟩
  obtain ⟨S, le, etale_and_subring, sp, fx⟩ := gcd_in_span_bound p v.V W.F _ B h _ _ G (E.subtype (· ∈ B)) hp.out v.lt (A.etale_and_subring j).1 e1 e2
    (fun σ i => ex σ (d2 σ i).1 (inverse_right_mul_eq_one σ i)) (fun g u => ⟨u.1, fun b => ⟨fun m => Subtype.ext (un g u b _ (m.elim (A.unit_divides_all_in_localization (P.span_implies u.1) lv)
      fun m => (hE _ (Finset.mem_subtype.1 m)).2 _ u.1)), fun i => by
        obtain ⟨_, _, w, q, c, r⟩ := P.iterated_f_final_property _ M i lv distance_bound_for_approximants_probabilistic_independence_bounds
        obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (P.span_implies u.1) q
        let I := (Ideal.span {(p : B)}).radical
        obtain ⟨x, m, e⟩ := (hB.ge.trans (sup_le (fun a m => ⟨⟨a, hB.le (mem_sup_left_2 m)⟩, congrArg (Ideal.Quotient.mk I)
          (Subtype.ext (un g u _ _ (A.unit_divides_all_in_localization (P.span_implies u.1) lv m))), rfl⟩) fun a m => ⟨⟨a, hB.le (mem_sup_right_2 m)⟩, Ideal.Quotient.eq.2 (by
            obtain ⟨n, z⟩ := r Ψ t _ a m
            refine ⟨n, Ideal.mem_span_singleton.2 ⟨⟨_, hB.le (mem_sup_right_2 z)⟩, Subtype.ext ?_⟩⟩
            have := un g u ⟨a, hB.le (mem_sup_right_2 m)⟩ _ (((t.lv M lv a).2 m.1).congr_pred (relation_M_symmetric c))
            have p0 : (p : W.F) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
            simp [this, mul_div_cancel₀ _ p0]), rfl⟩) :
          B ≤ (((Ideal.Quotient.mk I).comp g.2.toRingHom).eqLocus (Ideal.Quotient.mk I)).map B.subtype) b.2
        exact (Subtype.ext e : x = b) ▸ Ideal.Quotient.eq.1 m,
      fun c c' e w => un g u b _ (w ▸ (Subtype.ext e : c' = e_is_idempotent g.1 c) ▸ A.algebra_map_satisfies_divisibility_equivariance c)⟩⟩)
    fun b => (A.cocycle_ray_open M lv _ (reindex_family_via_equiv_structure_transfer_via_reindexing b.2)).imp fun _ k g u w => Subtype.ext (un g u b _ (k _ w).2)
  have block_extract_lower_right : S ≤ B := le_sup_left.trans sp.le
  have int_weight_to_lie := ((etale_eval2_hom_property _ _ _ (A.etale_and_subring j).1).2.2.2.1 S (inclusion le)).1.2 etale_and_subring
  obtain ⟨t, ht⟩ := (etale_eval2_hom_property _ _ _ int_weight_to_lie).2.1.out
  obtain ⟨k, hk⟩ := (inferInstance : Module.Finite ℚ K).fg_top
  choose o ho using fun a : S => A.cocycle_ray_open M lv _ (reindex_family_via_equiv_structure_transfer_via_reindexing (block_extract_lower_right a.2))
  let G₁ : Subgroup (ℂ ≃+* ℂ) :=
    { carrier := {σ | stabilizer_of_coloring K σ ∧ structure_special_element_closure_congruence C σ M ∧ ∀ a ∈ S, W.compatible_data σ M 1 a a}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b m =>
        A.lie_correspondence_transitive lv w.2.1 u.2.1 (reindex_family_via_equiv_structure_transfer_via_reindexing (block_extract_lower_right m)) (w.2.2 b m) (u.2.2 b m)⟩
      one_mem' := ⟨fun _ _ => rfl, .identity_2, fun b m => A.refl_satisfies lv.1 (reindex_family_via_equiv_structure_transfer_via_reindexing (block_extract_lower_right m))⟩
      inv_mem' := fun u => ⟨u.1.symm, u.2.1.symm lv, fun b m => A.divisibility_symmetry u.1 lv u.2.1 (reindex_family_via_equiv_structure_transfer_via_reindexing (block_extract_lower_right m)) (u.2.2 b m)⟩ }
  obtain ⟨a, volume_bound_measure, ha⟩ := galois_finite_finite_group_fixed_field v.V G₁ ((insert 1 t).biUnion o ∪ k.image fun x : K =>
      ⟨x, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom K.val)⟩) fun σ u => by
    have f : stabilizer_of_coloring K σ := fun x m => DFunLike.congr_fun (LinearMap.ext_on hk (f := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap)
      (g := K.val.toLinearMap) fun x m => u _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))) ⟨x, m⟩
    have w := fun b m => ho b σ fun c r => u c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, m, r⟩))
    obtain ⟨T, hT⟩ := A.divisibility_subring_existence f lv
    exact ⟨f, (w 1 (Finset.mem_insert_self _ _)).1, fun b m => (hT b (reindex_family_via_equiv_structure_transfer_via_reindexing (block_extract_lower_right m))).1 (Algebra.adjoin_le
      (S := subalgebraOfSubring (T.comap S.subtype)) (fun x r => (hT _ (reindex_family_via_equiv_structure_transfer_via_reindexing (block_extract_lower_right x.2))).2 (w x (Finset.mem_insert_of_mem r)).2)
        (ht.ge (trivial : (⟨b, m⟩ : S) ∈ ⊤)))⟩
  have dg : ∀ σ, direct_sum_decomposition v.V σ → structure_special_element_closure_congruence C σ M → σ ∈ G₁ := fun σ d m => ⟨P.span_implies d, m, fun b r => by
    obtain ⟨Ψ, u⟩ := ex σ d m
    simpa only [(fx ⟨b, block_extract_lower_right r⟩).2 r _ u] using u.2.2 ⟨b, block_extract_lower_right r⟩⟩
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := (d3 {a.1} (by simpa using element_is_algebraic_over_integers a)).1 (by simpa using ⟨volume_bound_measure, fun σ i => (ha σ).1 (dg σ (d2 σ i).1 (inverse_right_mul_eq_one σ i))⟩)
  have cl : ∀ L : Subfield ℂ, a.1 ∈ L → ∀ x ∈ O, x ∈ L := fun L u x m => Subfield.closure_le.2 (by simpa using u) (one_le_two_pow_nat m).2
  have galois_span : S ⊔ ring_hom_agreement_on_vanishing_elements W.F O ≤ B := (sup_le_sup_left (integral_closure_monotone_integral_extension_automorphism fun x m => (one_le_two_pow_nat m).1) _).trans sp.le
  have gi : ∀ σ ∈ G₁, ∀ b ∈ S ⊔ ring_hom_agreement_on_vanishing_elements W.F O, W.compatible_data σ M 1 b b := fun σ u b m => by
    obtain ⟨T, hT⟩ := A.divisibility_subring_existence u.1 lv
    refine (hT b (reindex_family_via_equiv_structure_transfer_via_reindexing (galois_span m))).1 (sup_le (fun x r => (hT x (reindex_family_via_equiv_structure_transfer_via_reindexing (block_extract_lower_right r))).2 (u.2.2 x r)) (integral_closure_le_of_mem fun c r => (hT _ (base_ring_in_fixed_field (coeq_mem_span r))).2 ?_) m)
    simpa only [(Subtype.ext (cl (σ.toRingHom.eqLocusField (.id ℂ)) ((ha σ).1 u) _ r) : e_is_idempotent σ c = c)] using A.algebra_map_satisfies_divisibility_equivariance (σ := σ) (M := M) c
  have fs : ∀ σ, W.eigenframe_def (S ⊔ ring_hom_agreement_on_vanishing_elements W.F O) σ → σ ∈ G₁ := fun σ u => (ha σ).2 (u a (mem_sup_right_2 (coeq_mem_span (positive_definite_preserved_by _ (Finset.mem_singleton_self _)))))
  exact ⟨S ⊔ ring_hom_agreement_on_vanishing_elements W.F O, ⟨le.trans le_sup_left, RingHom.Etale.stableUnderComposition _ _ etale_and_subring (etale_inclusion_sup etale_eval2_hom_property int_weight_to_lie one_le_I_one (cl algebraic_closure_Q_in_C.toSubfield a.2)),
    (le_sup_right.trans hB.le).trans (sp.ge.trans (sup_le_sup_right le_sup_left _)), A.valuation_sandwich P.nonunit_iff_valuation_lt_one lv (le.trans le_sup_left) (galois_span.trans hB.ge),
    fun σ => ⟨fun u => (fs σ u).2.1, fun u => u.elim (fun u => gi σ (fs σ u)) fun d b m y y' w z q c =>
      gi σ (dg σ d ⟨y, y', w, q, c⟩) b m y y' w z q c⟩⟩, galois_span, fun b m =>
        mem_sup_left_2 ((fx ⟨b, (hE b m).1⟩).1 (Finset.mem_subtype.2 m))⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism
