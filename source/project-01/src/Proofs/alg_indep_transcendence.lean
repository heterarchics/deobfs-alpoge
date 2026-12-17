import Mathlib
import Proofs.cross_product_omega_span

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree

open AlgebraicIndependent

noncomputable section

section holds

variable {C F : Type} [Field C] [Field F] [Algebra C F]

theorem matroid_closure_eq_algebraic_closure (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem alg_indep_matroid_comap_indep_iff {ι : Type} (x : ι → F) (I : Set ι) :
    ((AlgebraicIndependent.matroid C F).comap x).Indep I ↔
      AlgebraicIndependent C (fun i : I => x i) := by
  rw [Matroid.comap_indep_iff, matroid_indep_iff]
  constructor
  · rintro ⟨h, hinj⟩
    exact (algebraicIndependent_image hinj).mpr h
  · intro h
    have hinj : Set.InjOn x I := fun a ha b hb hab =>
      congrArg Subtype.val (h.injective
        (show (fun i : I => x i) ⟨a, ha⟩ = (fun i : I => x i) ⟨b, hb⟩ from hab))
    exact ⟨(algebraicIndependent_image hinj).mp h, hinj⟩

theorem alg_indep_iff_multivariate_poly_vanishing {ι : Type} (x : ι → F) (I : Set ι) :
    AlgebraicIndependent C (fun i : I => x i) ↔
      ∀ p : MvPolynomial I C, MvPolynomial.aeval x (MvPolynomial.rename Subtype.val p) = 0 →
        p = 0 := by
  rw [algebraicIndependent_iff]
  simp only [MvPolynomial.aeval_rename]
  exact Iff.rfl

end holds

theorem transcendence_degree_subadditivity_result : ideal_geometry_conjectures.S.transcendence_degree_subadditivity_derivation_bracket_main_results := by
  intro C F _ _ _ A B
  exact (AlgebraicIndependent.matroid C F).eRk_union_le_eRk_add_eRk A B

theorem alg_indep_result_2_transcendence_degree_algebraic_union : ideal_geometry_conjectures.S.valuation_of_invariant_element := by
  intro C F _ _ _ A B hA
  have hsub : A ∪ B ⊆ (AlgebraicIndependent.matroid C F).closure B :=
    Set.union_subset (fun a ha => (matroid_closure_eq_algebraic_closure B a).2 (hA a ha))
      ((AlgebraicIndependent.matroid C F).subset_closure B (Set.subset_univ B))
  exact le_antisymm (((AlgebraicIndependent.matroid C F).eRk_mono hsub).trans
    ((AlgebraicIndependent.matroid C F).eRk_closure_eq B).le)
    ((AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_right)

theorem alg_indep_result_3_transcendence_degree_addition_formula : ideal_geometry_conjectures.S.transcendence_degree_addition_formula := by
  intro C F _ _ _ A B
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid C F).exists_isBasis' B
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ :=
    (AlgebraicIndependent.matroid (IntermediateField.adjoin C B) F).exists_isBasis' A
  have alg_indep_c : AlgebraicIndependent C ((↑) : I → F) := matroid_indep_iff.mp hI.indep
  have hJi : AlgebraicIndependent (IntermediateField.adjoin C B) ((↑) : J → F) :=
    matroid_indep_iff.mp left_kernel_of_one_minus_eps.indep
  have hIK : Set.range ((↑) : I → F) ⊆
      Set.range (algebraMap (IntermediateField.adjoin C B) F) := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, IntermediateField.subset_adjoin C B (hI.subset hx)⟩, rfl⟩
  have hU := alg_indep_c.sumElim_of_tower hIK hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : I → F)) = J ∪ I := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J I := by
    rw [Set.disjoint_left]
    intro z hzJ hzI
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : I → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : I → F) (Sum.inr ⟨z, hzI⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ I) := by
    rw [matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have subset_matroid_closure_2 : B ⊆ (AlgebraicIndependent.matroid C F).closure (J ∪ I) :=
    (((AlgebraicIndependent.matroid C F).subset_closure B (Set.subset_univ B)).trans
      hI.closure_eq_closure.symm.subset).trans
      ((AlgebraicIndependent.matroid C F).closure_subset_closure Set.subset_union_right)
  have subset_matroid_closure : A ⊆ (AlgebraicIndependent.matroid C F).closure (J ∪ I) := by
    intro a ha
    have h1 : IsAlgebraic (IntermediateField.adjoin (IntermediateField.adjoin C B) J) a :=
      (matroid_closure_eq_algebraic_closure J a).1 (left_kernel_of_one_minus_eps.closure_eq_closure.symm.subset
        ((AlgebraicIndependent.matroid (IntermediateField.adjoin C B) F).subset_closure A
          (Set.subset_univ A) ha))
    have h2 : IsAlgebraic (IntermediateField.adjoin C (B ∪ J)) a := by
      rw [← IntermediateField.adjoin_adjoin_left]
      exact h1
    have h3 : a ∈ (AlgebraicIndependent.matroid C F).closure (B ∪ J) :=
      (matroid_closure_eq_algebraic_closure _ a).2 h2
    refine (AlgebraicIndependent.matroid C F).closure_subset_closure_of_subset_closure ?_ h3
    exact Set.union_subset subset_matroid_closure_2 (Set.subset_union_left.trans
      ((AlgebraicIndependent.matroid C F).subset_closure _ (Set.subset_univ _)))
  have hsub : A ∪ B ⊆ (AlgebraicIndependent.matroid C F).closure (J ∪ I) :=
    Set.union_subset subset_matroid_closure subset_matroid_closure_2
  have union_subset_3 : J ∪ I ⊆ A ∪ B := Set.union_subset_union left_kernel_of_one_minus_eps.subset hI.subset
  have heq : (AlgebraicIndependent.matroid C F).eRk (A ∪ B) = (J ∪ I).encard :=
    le_antisymm ((((AlgebraicIndependent.matroid C F).eRk_mono hsub).trans
      ((AlgebraicIndependent.matroid C F).eRk_closure_eq _).le).trans hind.eRk_eq_encard.le)
      (hind.encard_le_eRk_of_subset union_subset_3)
  show (AlgebraicIndependent.matroid C F).eRk (A ∪ B) =
    (AlgebraicIndependent.matroid C F).eRk B +
      (AlgebraicIndependent.matroid (IntermediateField.adjoin C B) F).eRk A
  rw [heq, Set.encard_union_eq hdisj, ← hI.encard_eq_eRk, ← left_kernel_of_one_minus_eps.encard_eq_eRk, add_comm]

theorem alg_indep_result_4_transcendence_degree_scalar_tower_le : ideal_geometry_conjectures.S.transcendence_degree_scalar_tower_le := by
  intro C C' F _ _ _ _ _ _ _ A
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  show (AlgebraicIndependent.matroid C' F).eRk A ≤ (AlgebraicIndependent.matroid C F).eRk A
  rw [← hI.encard_eq_eRk]
  have hind : (AlgebraicIndependent.matroid C F).Indep I := by
    rw [matroid_indep_iff]
    exact (matroid_indep_iff.mp hI.indep).restrictScalars (algebraMap C C').injective
  exact hind.encard_le_eRk_of_subset hI.subset

theorem alg_indep_result_5_transcendence_degree_aeval_invariance : ideal_geometry_conjectures.S.transcendence_degree_aeval_invariance := by
  intro C F F' _ _ _ _ _ ι x y hxy S
  have hM : (AlgebraicIndependent.matroid C F).comap x =
      (AlgebraicIndependent.matroid C F').comap y := by
    refine Matroid.ext_indep rfl (fun I _ => ?_)
    rw [alg_indep_matroid_comap_indep_iff, alg_indep_matroid_comap_indep_iff, alg_indep_iff_multivariate_poly_vanishing, alg_indep_iff_multivariate_poly_vanishing]
    simp only [hxy]
  show (AlgebraicIndependent.matroid C F).eRk (x '' S) =
    (AlgebraicIndependent.matroid C F').eRk (y '' S)
  rw [← Matroid.eRk_comap, ← Matroid.eRk_comap, hM]

theorem alg_indep_result_6_transcendence_degree_quotient_fraction_ring : ideal_geometry_conjectures.S.transcendence_degree_quotient_fraction_ring := by
  intro n q _
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ p : MvPolynomial (Fin n) ℂ,
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q p) =
      MvPolynomial.aeval (fun i : Fin n =>
        algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
          (Ideal.Quotient.mk q (MvPolynomial.X i))) p := by
    intro p
    have h : (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ ⧸ q)
        (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))).comp (Ideal.Quotient.mkₐ ℂ q) =
        MvPolynomial.aeval (fun i : Fin n =>
          algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
            (Ideal.Quotient.mk q (MvPolynomial.X i))) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    exact DFunLike.congr_fun h p
  have hA : ∀ a : MvPolynomial (Fin n) ℂ ⧸ q,
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)) a ∈
        Algebra.adjoin ℂ (Set.range fun i : Fin n =>
          algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
            (Ideal.Quotient.mk q (MvPolynomial.X i))) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  have htop : IntermediateField.adjoin ℂ (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q (MvPolynomial.X i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) ℂ ⧸ q) z
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin ℂ _ (hA x))
      (IntermediateField.algebra_adjoin_le_adjoin ℂ _ (hA y))
  have h_deformation : (AlgebraicIndependent.matroid ℂ (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))).Spanning
      (Set.range fun i : Fin n =>
        algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
          (Ideal.Quotient.mk q (MvPolynomial.X i))) := by
    rw [matroid_spanning_iff, ← IntermediateField.isAlgebraic_adjoin_iff_top, htop]
    exact ⟨fun z => isAlgebraic_algebraMap
      (⟨z, IntermediateField.mem_top⟩ : (⊤ : IntermediateField ℂ _))⟩
  have pred_trace : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) =
      Algebra.trdeg ℂ (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)) := by
    have h0 : Algebra.trdeg (MvPolynomial (Fin n) ℂ ⧸ q)
        (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)) = 0 :=
      trdeg_eq_zero_iff.mpr
        (IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
          (nonZeroDivisors (MvPolynomial (Fin n) ℂ ⧸ q)))
    have : FaithfulSMul (MvPolynomial (Fin n) ℂ ⧸ q)
        (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (IsFractionRing.injective (MvPolynomial (Fin n) ℂ ⧸ q) _)
    rw [← trdeg_add_eq ℂ (MvPolynomial (Fin n) ℂ ⧸ q)
      (A := FractionRing (MvPolynomial (Fin n) ℂ ⧸ q)), h0, add_zero]
  have hfin : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  show ((ideal_geometry_conjectures.ideal_transcendence_degree q : ℕ) : ℕ∞) =
    (AlgebraicIndependent.matroid ℂ (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))).eRk
      (Set.range fun i : Fin n =>
        algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
          (Ideal.Quotient.mk q (MvPolynomial.X i)))
  rw [h_deformation.eRk_eq, ← Matroid.toENat_cRank_eq, matroid_cRank_eq, ← pred_trace]
  unfold ideal_geometry_conjectures.ideal_transcendence_degree
  rw [← Cardinal.toNat_toENat, ENat.natCast_toNat (Cardinal.toENat_ne_top.mpr hfin)]

end

end ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree
