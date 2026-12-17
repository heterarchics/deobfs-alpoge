import Proofs.valuation_wronskian_bound_2
set_option autoImplicit false

namespace derivation_approximation_framework.derivation_valuation_dvr.divisibility_constraints_full
open IntermediateField Set TensorProduct
open scoped Cardinal
variable {Ω R L : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L]
theorem fin (fg : (⊤ : IntermediateField Ω R).FG) : Algebra.trdeg Ω R < ℵ₀ := by
  obtain ⟨T, hT⟩ := fg
  have : Algebra.IsAlgebraic (Algebra.adjoin Ω (T : Set R)) R := isAlgebraic_adjoin_iff_top.1 ⟨fun a => isAlgebraic_algebraMap (⟨a, hT.ge mem_top⟩ : adjoin Ω (T : Set R))⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk Ω (T : Set R)).trans_lt (Cardinal.lt_aleph0_of_finite _)
theorem algebraic_identity_TEPQ {I κ : Type} {ι : I → R →ₐ[Ω] L} (h : ⨆ i, (ι i).fieldRange = ⊤) {y : κ → R} (hy : IsTranscendenceBasis Ω y) :
    Algebra.IsAlgebraic (Algebra.adjoin Ω (range fun p : I × κ => ι p.1 (y p.2))) L := by
  refine isAlgebraic_adjoin_iff_top.1 ⟨fun a => ?_⟩
  have le : ⨆ i, (ι i).fieldRange ≤ (algebraicClosure (adjoin Ω (range fun p : I × κ => ι p.1 (y p.2))) L).restrictScalars Ω := iSup_le fun i => by
    rintro _ ⟨r, rfl⟩
    have m : adjoin Ω (range y) ≤ (adjoin Ω (range fun p : I × κ => ι p.1 (y p.2))).comap (ι i) :=
      adjoin_le_iff.2 (range_subset_iff.2 fun l => subset_adjoin Ω _ ⟨(i, l), rfl⟩)
    let f : adjoin Ω (range y) →+* adjoin Ω (range fun p : I × κ => ι p.1 (y p.2)) := ((ι i : R →+* L).comp (algebraMap _ R)).codRestrict _ fun b => m b.2
    exact mem_algebraicClosure_iff.2 ((hy.isAlgebraic_field.isAlgebraic r).ringHom_of_comp_eq f (ι i : R →+* L) f.injective (by ext; rfl))
  exact mem_algebraicClosure_iff.1 (le (h.ge mem_top))
theorem basis_2 (fg : (⊤ : IntermediateField Ω R).FG) {I κ : Type} [Fintype I] {ι : I → R →ₐ[Ω] L}
    (h : ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R) {y : κ → R} (hy : IsTranscendenceBasis Ω y) :
    IsTranscendenceBasis Ω fun p : I × κ => ι p.1 (y p.2) := by
  have := algebraic_identity_TEPQ h.1 hy
  have : Finite κ := Cardinal.lt_aleph0_iff_finite.1 (hy.cardinalMk_eq_trdeg.trans_lt (fin fg))
  refine Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω _ (le_of_eq ?_)
  rw [h.2, ← hy.cardinalMk_eq_trdeg, ← Cardinal.mk_fintype, Cardinal.mul_def]
theorem sub_2 (fg : (⊤ : IntermediateField Ω R).FG) {I J : Type} [Fintype I] [Fintype J] {ι : I → R →ₐ[Ω] L}
    (h : ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R) {e : J → I} (he : Function.Injective e) (F : IntermediateField Ω L)
    (hF : ⨆ j, (ι (e j)).fieldRange = F) : ∃ ι₀ : J → R →ₐ[Ω] F, (∀ j a, (ι₀ j a : L) = ι (e j) a) ∧
      ⨆ j, (ι₀ j).fieldRange = ⊤ ∧ Algebra.trdeg Ω F = Fintype.card J * Algebra.trdeg Ω R := by
  let ι₀ : J → R →ₐ[Ω] F := fun j => (ι (e j)).codRestrict F.toSubalgebra fun a => ((le_iSup (fun j => (ι (e j)).fieldRange) j).trans hF.le) ⟨a, rfl⟩
  have t : ⨆ j, (ι₀ j).fieldRange = ⊤ := map_injective F.val (by
    rw [IntermediateField.map_iSup, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    exact (iSup_congr fun j => AlgHom.map_fieldRange _ _).trans hF)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis Ω R
  have independent_2 : AlgebraicIndependent Ω fun p : J × s => ι₀ p.1 p.2 := .of_comp F.val ((basis_2 fg h hs).1.comp (Prod.map e id) (he.prodMap Function.injective_id))
  refine ⟨ι₀, fun _ _ => rfl, t, ?_⟩
  rw [← (independent_2.isTranscendenceBasis_iff_isAlgebraic.2 (algebraic_identity_TEPQ t hs)).cardinalMk_eq_trdeg, ← hs.cardinalMk_eq_trdeg, ← Cardinal.mk_fintype, Cardinal.mul_def]
theorem card_bound_trivial {I : Type} [Fintype I] [DecidableEq I] (i : I) : Fintype.card I = Fintype.card {j // j ≠ i} + 1 :=
  (Fintype.card_congr (Equiv.optionSubtypeNe i)).symm.trans Fintype.card_option
theorem trdeg_eq_via_adjoin_embedding (fg : (⊤ : IntermediateField Ω R).FG) {I : Type} [Fintype I] [DecidableEq I] {ι : I → R →ₐ[Ω] L}
    (h : ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R) (i : I) (F : IntermediateField Ω L)
    (hF : ⨆ j : {j // j ≠ i}, (ι j.1).fieldRange = F) : adjoin F (range (ι i)) = ⊤ ∧ Algebra.trdeg F L = Algebra.trdeg Ω R := by
  obtain ⟨-, -, -, t⟩ := sub_2 fg h Subtype.val_injective F hF
  refine ⟨top_unique fun a _ => ?_, Cardinal.eq_of_add_eq_add_left (a := Algebra.trdeg Ω F) ?_ (t ▸ Cardinal.mul_lt_aleph0 (Cardinal.natCast_lt_aleph0) (fin fg))⟩
  · have le : ⨆ j, (ι j).fieldRange ≤ (adjoin F (range (ι i))).restrictScalars Ω := iSup_le fun j b hb => by
      by_cases q : j = i
      · exact subset_adjoin F _ (q ▸ hb)
      · exact (adjoin F (range (ι i))).algebraMap_mem ⟨b, ((le_iSup (fun j : {j // j ≠ i} => (ι j.1).fieldRange) ⟨j, q⟩).trans hF.le) hb⟩
    exact le (h.1.ge mem_top)
  · rw [trdeg_add_eq, h.2, t, card_bound_trivial i, Nat.cast_succ, add_one_mul]
theorem finite_index_sup_implies_fg (fg : (⊤ : IntermediateField Ω R).FG) {I : Type} [Finite I] {ι : I → R →ₐ[Ω] L} (h : ⨆ i, (ι i).fieldRange = ⊤) : (⊤ : IntermediateField Ω L).FG := by
  obtain ⟨T, hT⟩ := fg
  rw [← h]
  refine fg_iSup fun i => ?_
  rw [AlgHom.fieldRange_eq_map, ← hT, adjoin_map]
  exact fg_adjoin_of_finite (T.finite_toSet.image _)
theorem fraction_ring_exists {A : Type} [CommRing A] [Algebra Ω A] (μ : A →ₐ[Ω] L) (P : A →ₐ[Ω] R) (k : ∀ a, μ a = 0 → P a = 0) (S : Set L)
    (h : ∀ s ∈ S, ∃ a b, P b ≠ 0 ∧ μ a = μ b * s) : Nonempty (Algebra.adjoin Ω S →ₐ[Ω] R) := by
  let M := (nonZeroDivisors R).comap P
  have u : ∀ b : M, IsUnit (P b) := fun b => (nonZeroDivisors.ne_zero b.2).isUnit
  have u' : ∀ b : M, IsUnit (μ b) := fun b => Ne.isUnit fun q => (u b).ne_zero (k _ q)
  let μ₁ : Localization M →ₐ[Ω] L := IsLocalization.liftAlgHom u'
  let P₁ : Localization M →ₐ[Ω] R := IsLocalization.liftAlgHom u
  have le : Algebra.adjoin Ω S ≤ μ₁.range := Algebra.adjoin_le fun s hs => by
    obtain ⟨a, b, n, e⟩ := h s hs
    exact ⟨IsLocalization.mk' _ a (⟨b, mem_nonZeroDivisors_of_ne_zero n⟩ : M), (IsLocalization.lift_mk'_spec u' _ _ _).2 e⟩
  refine ⟨(AlgHom.liftOfSurjective μ₁.rangeRestrict μ₁.rangeRestrict_surjective P₁ fun z hz => ?_).comp (Subalgebra.inclusion le)⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  exact (IsLocalization.lift_mk'_spec u _ _ _).2 ((k a (((IsLocalization.lift_mk'_spec u' _ _ _).1 (congrArg Subtype.val hz)).trans (mul_zero _))).trans (mul_zero _).symm)
theorem cone_set {F : Type} [Field F] [Algebra Ω F] [Algebra F L] [IsScalarTower Ω F L] (j : R →ₐ[Ω] L) (h : adjoin F (range j) = ⊤)
    (li : ∀ (ι : Type) (ψ : ι → R), LinearIndependent Ω ψ → LinearIndependent F (j ∘ ψ)) (F_j_maps_into_G : ∀ S : Finset F, Nonempty (Algebra.adjoin Ω (S : Set F) →ₐ[Ω] Ω))
    (growth_bound_extraction : ∀ S : Finset R, Nonempty (Algebra.adjoin Ω (S : Set R) →ₐ[Ω] Ω)) (S : Finset L) : Nonempty (Algebra.adjoin Ω (S : Set L) →ₐ[Ω] Ω) := by
  classical
  obtain ⟨⟨ι, ψ⟩⟩ := Module.Free.exists_basis Ω R
  have sp : ∀ u ∈ Algebra.adjoin F (range j), ∃ c : ι →₀ F, (c.sum fun l f => f • j (ψ l)) = u := fun u hu => by
    have le : (Algebra.adjoin F (range j)).toSubmodule ≤ Submodule.span F (range fun l => j (ψ l)) := by
      rw [Algebra.adjoin_eq_span, Submodule.span_le]
      intro x hx
      obtain ⟨r, rfl⟩ : x ∈ MonoidHom.mrange j := Submonoid.closure_le.2 (fun _ q => q) hx
      rw [← ψ.linearCombination_repr r, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ fun l _ => by
        rw [map_smul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 (le hu)
  have fr : ∀ s : L, ∃ c : Fin 2 → ι →₀ F, c 1 ≠ 0 ∧ ((c 0).sum fun l f => f • j (ψ l)) = ((c 1).sum fun l f => f • j (ψ l)) * s := fun s => by
    obtain ⟨a, ha, b, hb, index_three, e⟩ : ∃ a ∈ Algebra.adjoin F (range j), ∃ b ∈ Algebra.adjoin F (range j), b ≠ 0 ∧ a = b * s := by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 (h.ge (mem_top (x := s)))
      by_cases index_three : b = 0
      · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [index_three]⟩
      · exact ⟨a, ha, b, hb, index_three, (mul_div_cancel₀ a index_three).symm⟩
    obtain ⟨c, rfl⟩ := sp a ha
    obtain ⟨d, rfl⟩ := sp b hb
    exact ⟨![c, d], fun q : d = 0 => index_three (by rw [q, Finsupp.sum_zero_index]), e⟩
  choose c c1 hc using fr
  obtain ⟨T, hT⟩ : ∃ T : Finset F, ∀ s ∈ S, ∀ i l, c s i l ∈ T ∧ (c s i l)⁻¹ ∈ T := by
    have f : (⋃ s ∈ S, ⋃ i, range (c s i)).Finite := S.finite_toSet.biUnion fun s _ => finite_iUnion fun i => (c s i).finite_range
    refine ⟨f.toFinset ∪ f.toFinset.image (·⁻¹), fun s hs i l => ?_⟩
    have m : c s i l ∈ f.toFinset := f.mem_toFinset.2 (mem_biUnion (Finset.mem_coe.2 hs) (mem_iUnion.2 ⟨i, l, rfl⟩))
    exact ⟨Finset.mem_union_left _ m, Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)⟩
  obtain ⟨q⟩ := F_j_maps_into_G T
  have hA : ∀ x ∈ T, x ∈ Algebra.adjoin Ω (T : Set F) := fun x hx => Algebra.subset_adjoin hx
  generalize Algebra.adjoin Ω (T : Set F) = A at q hA
  let μ : A ⊗[Ω] R →ₐ[Ω] L := Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom Ω F L).comp A.val) j
  let P : A ⊗[Ω] R →ₐ[Ω] R := Algebra.TensorProduct.productMap ((Algebra.ofId Ω R).comp q) (AlgHom.id Ω R)
  have h_mu_eq : ∀ (s : Finset ι) (d : ι → A), μ (∑ l ∈ s, d l ⊗ₜ ψ l) = ∑ l ∈ s, (d l : F) • j (ψ l) := fun s d => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => (Algebra.smul_def (d l : F) _).symm
  have nonvanishing_product_lambda_action_and_filtration : ∀ (s : Finset ι) (d : ι → A), P (∑ l ∈ s, d l ⊗ₜ ψ l) = ∑ l ∈ s, q (d l) • ψ l := fun s d => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => (Algebra.smul_def (q (d l)) _).symm
  obtain ⟨φ⟩ := fraction_ring_exists μ P (fun a z => by
    obtain ⟨d, rfl⟩ := TensorProduct.eq_repr_basis_right ψ a
    refine (nonvanishing_product_lambda_action_and_filtration _ d).trans (Finset.sum_eq_zero fun l hl => ?_)
    rw [show d l = 0 from Subtype.ext (linearIndependent_iff'.1 (li ι ψ ψ.linearIndependent) _ (fun l => (d l : F)) ((h_mu_eq _ d).symm.trans z) l hl), map_zero, zero_smul])
    (S : Set L) fun s hs => by
      refine ⟨∑ l ∈ (c s 0).support, (⟨_, hA _ (hT s hs 0 l).1⟩ : A) ⊗ₜ ψ l, ∑ l ∈ (c s 1).support, (⟨_, hA _ (hT s hs 1 l).1⟩ : A) ⊗ₜ ψ l, fun z => ?_, ?_⟩
      · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 (c1 s)
        have w := linearIndependent_iff'.1 ψ.linearIndependent _ _ ((nonvanishing_product_lambda_action_and_filtration _ _).symm.trans z) l hl
        have e : (⟨_, hA _ (hT s hs 1 l).1⟩ : A) * ⟨_, hA _ (hT s hs 1 l).2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (Finsupp.mem_support_iff.1 hl))
        exact left_ne_zero_of_mul_eq_one ((map_mul q _ _).symm.trans (by rw [e, map_one])) w
      · rw [h_mu_eq, h_mu_eq]
        exact hc s
  obtain ⟨U, hU⟩ := ((Subalgebra.fg_top _).2 (Subalgebra.fg_adjoin_finset S)).map φ
  obtain ⟨p⟩ := growth_bound_extraction U
  exact ⟨p.comp (φ.codRestrict _ fun x => hU.ge ⟨x, trivial, rfl⟩)⟩
end derivation_approximation_framework.derivation_valuation_dvr.divisibility_constraints_full
namespace derivation_approximation_framework.derivation_valuation_dvr.divisibility_constraints_full
open IntermediateField Set
variable {Ω R : Type} [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R]
theorem ex (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (fg : field_extension_finitely_generated Ω R) (n : ℕ) : ∀ (I : Type) [Fintype I], Fintype.card I = n →
    ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : I → R →ₐ[Ω] L), derivation_extension_data ι := by
  induction n with
  | zero =>
    intro I _ h
    have := Fintype.card_eq_zero_iff.1 h
    exact ⟨Ω, _, inferInstance, isEmptyElim, top_unique fun a _ => IntermediateField.algebraMap_mem _ a, by rw [h, trdeg_eq_zero, Nat.cast_zero, zero_mul]⟩
  | succ n ih =>
    classical
    intro I _ h
    obtain ⟨i⟩ := (Fintype.card_pos_iff (α := I)).1 (by omega)
    obtain ⟨F, _, _, ι₀, p⟩ := ih {j // j ≠ i} (Nat.succ_injective ((card_bound_trivial i).symm.trans h))
    obtain ⟨L, _, _, _, _, j, f⟩ := to_function.2 Ω R fg F
    obtain ⟨ι, e1, e2⟩ : ∃ ι : I → R →ₐ[Ω] L, ι i = j ∧ ∀ l : {j // j ≠ i}, ι l = (IsScalarTower.toAlgHom Ω F L).comp (ι₀ l) :=
      ⟨fun l => if q : l = i then j else (IsScalarTower.toAlgHom Ω F L).comp (ι₀ ⟨l, q⟩), by simp, fun l => by simp [l.2]⟩
    refine ⟨L, _, _, ι, top_unique fun a _ => ?_, by rw [← trdeg_add_eq Ω F (A := L), p.2, f.2, card_bound_trivial i, Nat.cast_succ, add_one_mul]⟩
    have le : ⨆ l, (ι₀ l).fieldRange ≤ (⨆ l, (ι l).fieldRange).comap (IsScalarTower.toAlgHom Ω F L) := iSup_le fun l => by
      rintro _ ⟨r, rfl⟩
      exact le_iSup (fun l => (ι l).fieldRange) l.1 ⟨r, DFunLike.congr_fun (e2 l) r⟩
    exact adjoin_le_subfield F (range j) (K := (⨆ l, (ι l).fieldRange).toSubfield) (range_subset_iff.2 fun c => le (p.1.ge mem_top))
      (range_subset_iff.2 fun r => le_iSup (fun l => (ι l).fieldRange) i ⟨r, DFunLike.congr_fun e1 r⟩) (f.1.ge mem_top)
theorem ite_one_zero (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (fg : field_extension_finitely_generated Ω R) (property_transfer_to_module : algebraic_elements_in_bottom Ω R) (n : ℕ) : ∀ (L I : Type) [Field L] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L), Fintype.card I = n → derivation_extension_data ι →
    algebraic_elements_in_bottom Ω L ∧ (complex_points_of_subalgebra Ω R → complex_points_of_subalgebra Ω L) ∧ (∀ (κ : Type) (ψ : κ → R), LinearIndependent Ω ψ → LinearIndependent Ω fun J : I → κ => ∏ i, ι i (ψ (J i))) ∧
      ∀ (L' : Type) [Field L'] [Algebra Ω L'] (ι' : I → R →ₐ[Ω] L'), derivation_extension_data ι' → ∃ α : L →ₐ[Ω] L', ∀ i a, α (ι i a) = ι' i a := by
  induction n with
  | zero =>
    intro L I _ _ _ ι h p
    have := Fintype.card_eq_zero_iff.1 h
    have b : ∀ a : L, a ∈ (⊥ : IntermediateField Ω L) := fun a => ((iSup_of_empty _).symm.trans p.1).ge mem_top
    let e := AlgEquiv.ofBijective (Algebra.ofId Ω L) ⟨(algebraMap Ω L).injective, fun a => mem_bot.1 (b a)⟩
    exact ⟨fun a _ => b a, fun _ S => ⟨e.symm.toAlgHom.comp (Subalgebra.val _)⟩, fun κ ψ _ => (linearIndependent_subsingleton_index_iff _).2 fun J => by simp,
      fun L' _ _ _ _ => ⟨(Algebra.ofId Ω L').comp e.symm.toAlgHom, isEmptyElim⟩⟩
  | succ n ih =>
    classical
    intro L I _ _ _ ι h p
    obtain ⟨i⟩ := (Fintype.card_pos_iff (α := I)).1 (by omega)
    obtain ⟨F, hF⟩ : ∃ F, ⨆ j : {j // j ≠ i}, (ι j.1).fieldRange = F := ⟨_, rfl⟩
    obtain ⟨ι₀, e, p₀⟩ := sub_2 fg p Subtype.val_injective F hF
    have f := trdeg_eq_via_adjoin_embedding fg p i F hF
    obtain ⟨g1, p1, l1, m1⟩ := ih F {j // j ≠ i} ι₀ (Nat.succ_injective ((card_bound_trivial i).symm.trans h)) p₀
    obtain ⟨g2, q_times_H1_times_exp_le_H1_pi, double_poly_map⟩ := to_function.1 Ω F L R (ι i) fg property_transfer_to_module f
    refine ⟨fun a ha => ?_, fun q => cone_set (ι i) f.1 q_times_H1_times_exp_le_H1_pi (p1 q) q, fun κ ψ q => ?_, fun L' _ _ ι' p' => ?_⟩
    · obtain ⟨c, rfl⟩ := mem_bot.1 (g2 a (ha.tower_top F))
      obtain ⟨d, rfl⟩ := mem_bot.1 (g1 c ((isAlgebraic_algebraMap_iff (algebraMap F L).injective).1 ha))
      exact IntermediateField.algebraMap_mem _ d
    · have w := (linearIndependent_smul (l1 κ ψ q) (q_times_H1_times_exp_le_H1_pi κ ψ q)).comp (fun J : I → κ => (fun l : {j // j ≠ i} => J l, J i)) fun J J' z => funext fun l => by
        by_cases c : l = i
        · exact c ▸ congrArg Prod.snd z
        · exact congrFun (congrArg Prod.fst z) ⟨l, c⟩
      refine (congrArg (fun v : (I → κ) → L => LinearIndependent Ω v) (funext fun J => ?_)).mp w
      show (∏ l, ι₀ l (ψ (J l))) • ι i (ψ (J i)) = ∏ l, ι l (ψ (J l))
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_comm, Algebra.smul_def, map_prod]
      exact congrArg (· * _) (Finset.prod_congr rfl fun l _ => e l _)
    · obtain ⟨F', hF'⟩ : ∃ F, ⨆ j : {j // j ≠ i}, (ι' j.1).fieldRange = F := ⟨_, rfl⟩
      obtain ⟨ι₁, e', p₁⟩ := sub_2 fg p' Subtype.val_injective F' hF'
      obtain ⟨s, hs⟩ := m1 F' ι₁ p₁
      obtain ⟨α, a1, a2⟩ := double_poly_map F' L' (ι' i) s (trdeg_eq_via_adjoin_embedding fg p' i F' hF')
      refine ⟨α, fun l a => ?_⟩
      by_cases c : l = i
      · exact c ▸ a1 a
      · rw [← e ⟨l, c⟩ a, ← e' ⟨l, c⟩ a, ← hs]
        exact a2 _
end derivation_approximation_framework.derivation_valuation_dvr.divisibility_constraints_full
open derivation_approximation_framework.derivation_valuation_dvr.divisibility_constraints_full in
theorem derivation_approximation_framework.derivation_valuation_dvr.pow (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) : derivation_approximation_framework.steinberg_definition := by
  refine ⟨fun Ω R _ _ _ _ fg I _ => ex to_function fg _ I rfl, fun Ω R _ _ _ _ fg property_transfer_to_module L I _ _ _ _ ι p => ?_⟩
  obtain ⟨g, q, l, m⟩ := ite_one_zero to_function fg property_transfer_to_module _ L I ι rfl p
  refine ⟨finite_index_sup_implies_fg fg p.1, g, q, fun κ y => basis_2 fg p, l, fun i => trdeg_eq_via_adjoin_embedding fg p i _ rfl, fun L' I' _ _ _ ι' e p' => ?_⟩
  obtain ⟨ι₁, e', p₁⟩ := sub_2 fg p' e.injective _ rfl
  obtain ⟨α, h⟩ := m _ ι₁ p₁
  exact ⟨(IntermediateField.val _).comp α, fun i a => (congrArg Subtype.val (h i a)).trans (e' i a)⟩
