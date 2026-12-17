module

public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open bounded_height_framework_2.gaussian_theta_transformations.Dual Set IntermediateField AlgebraicIndependent

namespace matroid_algebraic_independence

section Matroid

variable {α : Type*} {M : Matroid α}

theorem independent_set_cardinality_bound {S X Z : Set α} (hS : S.Finite) (hX : X.Finite) (morphism_evaluation_at_points : M.Indep Z)
    (z_subset_closure : Z ⊆ M.closure (S ∪ X)) (hle : S.encard + X.encard ≤ Z.encard) :
    M.Indep (S ∪ X) ∧ Disjoint S X := by
  have hrk : Z.encard ≤ M.eRk (S ∪ X) := by
    rw [← M.eRk_closure_eq]
    exact morphism_evaluation_at_points.encard_le_eRk_of_subset z_subset_closure
  have hsum : S.encard + X.encard ≤ (S ∪ X).encard :=
    hle.trans (hrk.trans (M.eRk_le_encard _))
  refine ⟨(M.indep_iff_eRk_eq_encard_of_finite (hS.union hX)).mpr
    (le_antisymm (M.eRk_le_encard _) ((encard_union_le S X).trans (hle.trans hrk))), ?_⟩
  have hfin : (S ∪ X).encard ≠ ⊤ := (hS.union hX).encard_lt_top.ne
  have h_encard_union_bound : (S ∪ X).encard + (S ∩ X).encard ≤ (S ∪ X).encard + 0 := by
    rw [encard_union_add_encard_inter, add_zero]
    exact hsum
  rw [disjoint_iff_inter_eq_empty, ← encard_eq_zero]
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_left hfin).mp h_encard_union_bound)

theorem independent_subset_extension {S U T : Set α} (hU : U.Finite) (hT : T.Finite)
    (hUT : M.Indep (U ∪ T)) (hd : Disjoint U T) (hS : M.Indep S) (hSU : S ⊆ M.closure U) :
    M.Indep (S ∪ T) ∧ Disjoint S T ∧ S.Finite := by
  have h_indep_subset_4 : M.Indep U := hUT.subset subset_union_left
  obtain ⟨J, left_kernel_of_one_minus_eps, h_intro_25⟩ :=
    hS.subset_isBasis_of_subset subset_union_left (union_subset hS.subset_ground h_indep_subset_4.subset_ground)
  have h_encard_le : J.encard ≤ U.encard := by
    rw [left_kernel_of_one_minus_eps.encard_eq_eRk, ← h_indep_subset_4.eRk_eq_encard, ← M.eRk_closure_eq U]
    exact M.eRk_mono (union_subset hSU (M.subset_closure U h_indep_subset_4.subset_ground))
  have finite_encard : J.Finite := encard_lt_top_iff.mp (h_encard_le.trans_lt hU.encard_lt_top)
  have h_30 : T ⊆ M.E := (hUT.subset subset_union_right).subset_ground
  have h_deformation : U ∪ T ⊆ M.closure (J ∪ T) := union_subset
    ((left_kernel_of_one_minus_eps.subset_closure.trans (M.closure_mono subset_union_left)).trans' subset_union_right)
    ((M.subset_closure (J ∪ T) (union_subset left_kernel_of_one_minus_eps.indep.subset_ground h_30)).trans'
      subset_union_right)
  obtain ⟨hind, hdis⟩ := independent_set_cardinality_bound finite_encard hT hUT h_deformation
    (by rw [encard_union_eq hd]; exact add_le_add_left h_encard_le _)
  exact ⟨hind.subset (union_subset_union_left T h_intro_25), hdis.mono_left h_intro_25, finite_encard.subset h_intro_25⟩

end Matroid

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem subset_of_matroid_ground_set (s : Set ℂ) : s ⊆ (matroid dual_algebraic_closure_Q ℂ).E := by
  rw [matroid_e]
  exact subset_univ s

theorem matroid_closure_eq_algebraic_closure {s : Set ℂ} {y : ℂ} :
    y ∈ (matroid dual_algebraic_closure_Q ℂ).closure s ↔ IsAlgebraic (IntermediateField.adjoin dual_algebraic_closure_Q s) y := by
  rw [matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  rfl

theorem algebraic_independence_from_matroid_indep {B : IntermediateField dual_algebraic_closure_Q ℂ} {S X : Set ℂ} (hSB : S ⊆ B)
    (hBS : ∀ b ∈ B, b ∈ (matroid dual_algebraic_closure_Q ℂ).closure S) (h : (matroid dual_algebraic_closure_Q ℂ).Indep (S ∪ X))
    (hd : Disjoint S X) : AlgebraicIndependent B ((↑) : X → ℂ) := by
  have hsum : AlgebraicIndependent dual_algebraic_closure_Q (Sum.elim ((↑) : X → ℂ) ((↑) : S → ℂ)) := by
    have hinj : Function.Injective (Sum.elim (inclusion (subset_union_right : X ⊆ S ∪ X))
        (inclusion (subset_union_left : S ⊆ S ∪ X))) :=
      (Set.inclusion_injective _).sumElim (Set.inclusion_injective _)
        fun a b hab => hd.ne_of_mem b.2 a.2 (congrArg Subtype.val hab).symm
    have := (matroid_indep_iff.mp h).comp _ hinj
    convert this using 1
    ext (_ | _) <;> rfl
  have hadj := (AlgebraicIndependent.sumElim_iff.mp hsum).2
  rw [Subtype.range_coe] at hadj
  have hle : Algebra.adjoin dual_algebraic_closure_Q S ≤ B.toSubalgebra := Algebra.adjoin_le hSB
  let : Algebra (Algebra.adjoin dual_algebraic_closure_Q S) B := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin dual_algebraic_closure_Q S) B ℂ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin dual_algebraic_closure_Q S) B := ⟨fun b => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin dual_algebraic_closure_Q S) B ℂ)
      Subtype.val_injective]
    have hb := hBS b b.2
    rw [matroid_closure_eq] at hb
    exact hb⟩
  exact hadj.extendScalars B

end matroid_algebraic_independence

open matroid_algebraic_independence in
public theorem algebraic_independence_transfer_main_valuation_extension_main_theorems : valuation_filter_properties := by
  intro _ I J _ _ u t B hut
  have hinj := hut.injective
  have hu : Function.Injective u := hinj.comp Sum.inl_injective
  have ht : Function.Injective t := hinj.comp Sum.inr_injective
  have hUT : (matroid dual_algebraic_closure_Q ℂ).Indep (range u ∪ range t) := by
    rw [← Sum.elim_range]
    exact hut.to_subtype_range
  have hd : Disjoint (range u) (range t) := by
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (hinj (hj.symm : Sum.elim u t (.inl i) = Sum.elim u t (.inr j)))
  obtain ⟨S, hS⟩ := (matroid dual_algebraic_closure_Q ℂ).exists_isBasis (B : Set ℂ) (subset_of_matroid_ground_set _)
  have hSB : S ⊆ B := hS.subset
  have hBS : ∀ b ∈ B, b ∈ (matroid dual_algebraic_closure_Q ℂ).closure S := fun b hb => hS.subset_closure hb
  refine ⟨fun h_bounded_6 J' x hx hxt => ?_, fun hB h_b_bound => ?_⟩
  · have hSU : S ⊆ (matroid dual_algebraic_closure_Q ℂ).closure (range u) := fun s hs =>
      matroid_closure_eq_algebraic_closure.mpr (h_bounded_6 s (hSB hs))
    obtain ⟨h_st_obtain, hST, h_finite_6⟩ :=
      independent_subset_extension (finite_range u) (finite_range t) hUT hd hS.indep hSU
    have h_norm_le_t : range x ⊆ (matroid dual_algebraic_closure_Q ℂ).closure (range t) := by
      rintro _ ⟨j, rfl⟩
      exact matroid_closure_eq_algebraic_closure.mpr (hxt j)
    obtain ⟨h_step_cond, h_indep_subset_ext, -⟩ := independent_subset_extension (finite_range t) h_finite_6
      (by rwa [union_comm]) hST.symm hx.to_subtype_range h_norm_le_t
    exact (algebraicIndependent_subtype_range hx.injective).mp
      (algebraic_independence_from_matroid_indep hSB hBS (union_comm S _ ▸ h_step_cond) h_indep_subset_ext.symm)
  · have h_encard_le_card : S.encard ≤ Fintype.card I := by
      by_contra hlt
      have hle : ((Fintype.card (Option I) : ℕ) : ℕ∞) ≤ S.encard := by
        rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt (not_le.mp hlt)
      obtain ⟨s, hsS, hs⟩ := exists_subset_encard_eq hle
      have hsfin : s.Finite := finite_of_encard_eq_coe hs
      have : Finite s := hsfin.to_subtype
      have hcard : Nat.card (Option I) = Nat.card s := by
        rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact_mod_cast (hs ▸ hsfin.cast_ncard_eq).symm
      obtain ⟨e⟩ := Finite.card_eq.mp hcard
      exact hB (fun o => ⟨e o, hSB (hsS (e o).2)⟩) (AlgebraicIndependent.of_comp B.val
        ((matroid_indep_iff.mp (hS.indep.subset hsS)).comp e e.injective))
    have h_finite_6 : S.Finite := finite_of_encard_le_coe h_encard_le_card
    have h_deformation : range u ∪ range t ⊆ (matroid dual_algebraic_closure_Q ℂ).closure (S ∪ range t) := by
      obtain ⟨A, h_a_2, h_a_property⟩ :=
        matroid_isFlat_iff.mp ((matroid dual_algebraic_closure_Q ℂ).isFlat_closure (X := S ∪ range t))
      have hmem : ∀ r ∈ Algebra.adjoin B (range t), r ∈ A := fun r hr => by
        induction hr using Algebra.adjoin_induction with
        | mem y hy =>
          rw [← SetLike.mem_coe, h_a_2]
          exact (matroid dual_algebraic_closure_Q ℂ).subset_closure _ (subset_of_matroid_ground_set _) (subset_union_right hy)
        | algebraMap b =>
          rw [← SetLike.mem_coe, h_a_2]
          exact (matroid dual_algebraic_closure_Q ℂ).closure_mono subset_union_left (hBS b b.2)
        | add y z _ _ hy hz => exact A.add_mem hy hz
        | mul y z _ _ hy hz => exact A.mul_mem hy hz
      rintro _ (⟨i, rfl⟩ | hy)
      · apply h_a_property
        have hui := IntermediateField.isAlgebraic_adjoin_iff.mp (h_b_bound i)
        let : Algebra (Algebra.adjoin B (range t)) A :=
          ((algebraMap (Algebra.adjoin B (range t)) ℂ).codRestrict A
            fun r => hmem r r.2).toAlgebra
        have : IsScalarTower (Algebra.adjoin B (range t)) A ℂ := .of_algebraMap_eq fun _ => rfl
        exact IsAlgebraic.extendScalars (R := Algebra.adjoin B (range t)) (S := A)
          (fun a b hab => Subtype.val_injective (congrArg (fun z : A => (z : ℂ)) hab)) hui
      · exact (matroid dual_algebraic_closure_Q ℂ).subset_closure _ (subset_of_matroid_ground_set _) (subset_union_right hy)
    obtain ⟨hind, hdis⟩ := independent_set_cardinality_bound h_finite_6 (finite_range t) hUT h_deformation (by
      rw [encard_union_eq hd, hu.encard_range, ht.encard_range, ENat.card_eq_coe_fintype_card,
        ENat.card_eq_coe_fintype_card]
      exact add_le_add_left h_encard_le_card _)
    exact (algebraicIndependent_subtype_range ht).mp (algebraic_independence_from_matroid_indep hSB hBS hind hdis)

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
