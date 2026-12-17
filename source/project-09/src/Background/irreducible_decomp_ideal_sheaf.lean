import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.ideal_sheaf_pullback
import Background.irreducible_topology_properties
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.finset_lex_order_preservation
import Background.boundary_ideal_tower_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem sets_are_closed {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ maximal_irreducible_components L J) : IsClosed C := by
  have h : is_maximal_irreducible_subset C (↑(sup_ideal_from_list L J).support : Set ↥Y) :=
    (ideal_sheaf_data_membership_iff_maximal_irreducible L J C).1 hC
  have hclosed : IsClosed (↑(sup_ideal_from_list L J).support : Set ↥Y) :=
    (sup_ideal_from_list L J).support.2
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure C = C :=
    h.2.2 (closure C) h.1.closure subset_closure (closure_minimal h.2.1 hclosed)
  exact isClosed_of_closure_subset nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.subset

theorem sets_are_irreducible {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ maximal_irreducible_components L J) : IsIrreducible C := by
  have h : is_maximal_irreducible_subset C (↑(sup_ideal_from_list L J).support : Set ↥Y) :=
    (ideal_sheaf_data_membership_iff_maximal_irreducible L J C).1 hC
  exact h.1

theorem sets_have_generic_point {Y : Scheme.{u}}
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ maximal_irreducible_components L J) :
    IsGenericPoint (sets_are_irreducible hC).genericPoint C := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure C = C := (sets_are_closed hC).closure_eq
  have h : closure {(sets_are_irreducible hC).genericPoint} = closure C := by
    simp
  exact h.trans nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat

theorem ideal_val_from_irreducible_decomp {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ maximal_irreducible_components L J) :
    irreducible_set_invariant I C = ideal_sheaf_order I (sets_are_irreducible hC).genericPoint := by
  unfold irreducible_set_invariant
  exact dif_pos (sets_are_irreducible hC)

theorem ideal_val_eq_generic_point {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {C : Set ↥Y} (h : IsIrreducible C) : irreducible_set_invariant I C = ideal_sheaf_order I h.genericPoint := by
  unfold irreducible_set_invariant
  exact dif_pos h

theorem ideal_val_closure_invariant {Y : Scheme.{u}} (I : Y.IdealSheafData) {S : Set ↥Y}
    (hS : IsIrreducible S) {C : Set ↥Y} (hC : IsIrreducible C)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure S = closure C) : irreducible_set_invariant I S = irreducible_set_invariant I C := by
  rw [ideal_val_eq_generic_point I hS, ideal_val_eq_generic_point I hC]
  have e1 : closure ({hS.genericPoint} : Set ↥Y) = closure S := by simp
  have e2 : closure ({hC.genericPoint} : Set ↥Y) = closure C := by simp
  have h1 : closure ({hS.genericPoint} : Set ↥Y) = closure ({hC.genericPoint} : Set ↥Y) := by
    rw [e1, e2, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
  rw [(inseparable_iff_closure_eq.mpr h1).eq]

private theorem bot_ideal_support_univ {Y : Scheme.{u}} (x : ↥Y) :
    x ∈ (⊥ : Y.IdealSheafData).support := by
  rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_bot_is_bot]
  exact bot_le

private theorem sup_ideal_support_union {Y : Scheme.{u}} {I J : Y.IdealSheafData} {x : ↥Y}
    (hI : x ∈ I.support) (left_kernel_of_one_minus_eps : x ∈ J.support) : x ∈ (I ⊔ J).support := by
  rw [mem_support_iff_stalk_le_maximal_ideal] at hI left_kernel_of_one_minus_eps ⊢
  rw [stalk_map_sup]
  exact sup_le hI left_kernel_of_one_minus_eps

private theorem finset_sup_ideal_support {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (x : ↥Y) (S : Finset (Fin L.length)) (hx : ∀ j ∈ S, x ∈ (L.get j).support) :
    x ∈ (S.sup fun j => L.get j).support := by
  revert hx
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.sup_empty]
    exact bot_ideal_support_univ x
  · intro a s ha ih hS
    rw [Finset.sup_insert]
    exact sup_ideal_support_union (hS a (Finset.mem_insert_self a s))
      (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))

theorem list_sup_ideal_support {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (x : ↥Y) (hx : ∀ j ∈ J, x ∈ (L.get j).support) :
    x ∈ (sup_ideal_from_list L J).support := by
  have he : sup_ideal_from_list L J = J.sup fun j => L.get j :=
    (sup_ideal_from_list_unfold L J).trans (Finset.sup_eq_iSup J fun j => L.get j).symm
  rw [he]
  exact finset_sup_ideal_support L x J hx

theorem boundary_support_iff_index_in_J (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ maximal_irreducible_components T.boundary J) (i : Fin T.boundary.length) :
    C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J :=
  h_boundary_class.boundary_cover_subsupport_iff T hT.valid J C hC i

theorem generic_point_in_boundary_support_iff (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ maximal_irreducible_components T.boundary J) (i : Fin T.boundary.length) :
    (sets_are_irreducible hC).genericPoint ∈ (T.boundary.get i).support ↔ i ∈ J := by
  have hgen : closure {(sets_are_irreducible hC).genericPoint} = C :=
    sets_have_generic_point hC
  have hsub := boundary_support_iff_index_in_J h_boundary_class hT hC i
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
    (T.boundary.get i).support.2
  constructor
  · intro hx
    refine hsub.1 ?_
    have hx' : ({(sets_are_irreducible hC).genericPoint} : Set ↥T.scheme) ⊆
        (↑(T.boundary.get i).support : Set ↥T.scheme) := Set.singleton_subset_iff.2 hx
    have ball_subset_2 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.closure_subset_iff.2 hx'
    rwa [hgen] at ball_subset_2
  · intro hi
    have hmem : (sets_are_irreducible hC).genericPoint ∈
        closure ({(sets_are_irreducible hC).genericPoint} : Set ↥T.scheme) :=
      subset_closure rfl
    rw [hgen] at hmem
    exact hsub.2 hi hmem

theorem ideal_val_le_implies_subset {T : torsion_data.{u}} (hT : T.good_hypotheses)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ maximal_irreducible_components T.boundary J) (c : ℕ) (hc : (c : ℕ∞) ≤ irreducible_set_invariant T.ideal C) :
    C ⊆ ideal_sheaf_vanishing_set T.ideal c := by
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.smooth
  have hmem : (sets_are_irreducible hC).genericPoint ∈ ideal_sheaf_vanishing_set T.ideal c := by
    rw [ideal_sheaf_vanishing_set_mem, ← ideal_val_from_irreducible_decomp T.ideal hC]
    exact hc
  have hclosed : IsClosed (ideal_sheaf_vanishing_set T.ideal c) :=
    order_locus_is_closed T.base T.stratum_inclusion T.ideal c
  have h2 : closure ({(sets_are_irreducible hC).genericPoint} : Set ↥T.scheme) = C :=
    sets_have_generic_point hC
  have hsub :
      closure ({(sets_are_irreducible hC).genericPoint} : Set ↥T.scheme) ⊆
        ideal_sheaf_vanishing_set T.ideal c :=
    closure_minimal (Set.singleton_subset_iff.2 hmem) hclosed
  rw [← h2]
  exact hsub

def support_index_finset {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y) :
    Finset (Fin L.length) :=
  @Finset.filter _ (fun j => x ∈ (L.get j).support) (Classical.decPred _) Finset.univ

theorem mem_support_index_finset_iff {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y)
    (j : Fin L.length) : j ∈ support_index_finset L x ↔ x ∈ (L.get j).support := by
  simp [support_index_finset]

theorem ideal_val_sum_smooth (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (x : ↥X) (L : List X.IdealSheafData) :
    ideal_sheaf_order (L.foldr (· * ·) ⊤) x = (L.map (fun I => ideal_sheaf_order I x)).sum := by
  induction L with
  | nil => simp [ideal_sheaf_order_top_zero]
  | cons I L ih => simp [order_function_additive k p, ih]

theorem ideal_val_as_weighted_support_indicator (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) (U : T.scheme.Opens)
    (a : Fin T.boundary.length → ℕ)
    (h_nat_degree_bound : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (x : ↥T.scheme) (hx : x ∈ U) :
    ideal_sheaf_order T.ideal x =
      ∑ j : Fin T.boundary.length,
        (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.valid.smooth
  have : AlgebraicGeometry.Smooth U.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U.ι ≫ T.stratum_inclusion) := inferInstance
  have h1 : ideal_sheaf_order (T.ideal.comap U.ι) ⟨x, hx⟩ = ideal_sheaf_order T.ideal x :=
    smooth_comap_ideal_sheaf_stalk_eq T.base T.stratum_inclusion U.ι T.ideal ⟨x, hx⟩
  have h2 : ideal_sheaf_order (T.ideal.comap U.ι) ⟨x, hx⟩
      = ∑ i : Fin T.boundary.length,
          ideal_sheaf_order ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := by
    rw [h_nat_degree_bound, ideal_val_sum_smooth T.base (U.ι ≫ T.stratum_inclusion) ⟨x, hx⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have h3 : ∀ i : Fin T.boundary.length,
      ideal_sheaf_order ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩
        = (a i : ℕ∞) *
            (↑(T.boundary.get i).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
    intro i
    have h_boundary_mem_2 : T.boundary.get i ∈ T.boundary := by simp
    have hcomap : ideal_sheaf_order ((T.boundary.get i).comap U.ι) ⟨x, hx⟩
        = ideal_sheaf_order (T.boundary.get i) x :=
      smooth_comap_ideal_sheaf_stalk_eq T.base T.stratum_inclusion U.ι (T.boundary.get i) ⟨x, hx⟩
    rw [order_function_power T.base (U.ι ≫ T.stratum_inclusion) ((T.boundary.get i).comap U.ι) (a i) ⟨x, hx⟩,
      hcomap]
    by_cases hmem : x ∈ (T.boundary.get i).support
    · have h_set_eq_singleton : x ∈ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [h_boundary_class.boundary_divisor_value_one T hT.valid (T.boundary.get i) h_boundary_mem_2 x hmem,
        Set.indicator_of_mem h_set_eq_singleton]
    · have h_set_eq_singleton : x ∉ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [(multiplicity_zero_iff_not_support (T.boundary.get i) x).2 hmem,
        Set.indicator_apply, if_neg h_set_eq_singleton]
  calc ideal_sheaf_order T.ideal x = ideal_sheaf_order (T.ideal.comap U.ι) ⟨x, hx⟩ := h1.symm
    _ = ∑ i : Fin T.boundary.length,
          ideal_sheaf_order ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := h2
    _ = ∑ j : Fin T.boundary.length,
          (a j : ℕ∞) *
            (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x :=
        Finset.sum_congr rfl fun i _ => h3 i

private theorem indicator_nat_infinity_outside {α : Type u} (s : Set α) (x : α) (h : x ∉ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 0 := by
  simp [Set.indicator, h]

private theorem indicator_nat_infinity_inside {α : Type u} (s : Set α) (x : α) (h : x ∈ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 1 := by
  simp [Set.indicator, h]

theorem boundary_component_multiplicity_eq_sum (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) {J : Finset (Fin T.boundary.length)}
    {C : Set ↥T.scheme} (hC : C ∈ maximal_irreducible_components T.boundary J) {x : ↥T.scheme} (hxC : x ∈ C)
    (U : T.scheme.Opens) (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_nat_degree_bound : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    irreducible_set_invariant T.ideal C = ((∑ j ∈ J, a j : ℕ) : ℕ∞) := by
  have hgen : closure ({(sets_are_irreducible hC).genericPoint} : Set ↥T.scheme) = C :=
    sets_have_generic_point hC
  have h_generic_in_u : (sets_are_irreducible hC).genericPoint ∈ U := by
    by_contra hnot
    have h2 : C ⊆ (↑U : Set ↥T.scheme)ᶜ := by
      rw [← hgen]
      exact closure_minimal (Set.singleton_subset_iff.2 hnot)
        (TopologicalSpace.Opens.isOpen U).isClosed_compl
    exact h2 hxC hxU
  obtain ⟨ξ, add_order_eq_n, h_mem_closed_ball, h_choose_5⟩ :
      ∃ ξ : ↥T.scheme, irreducible_set_invariant T.ideal C = ideal_sheaf_order T.ideal ξ ∧ ξ ∈ U ∧
        ∀ j : Fin T.boundary.length, (ξ ∈ (T.boundary.get j).support ↔ j ∈ J) :=
    ⟨(sets_are_irreducible hC).genericPoint,
      ideal_val_from_irreducible_decomp T.ideal hC, h_generic_in_u,
      fun j => generic_point_in_boundary_support_iff h_boundary_class hT hC j⟩
  rw [add_order_eq_n, ideal_val_as_weighted_support_indicator h_boundary_class hT U a h_nat_degree_bound ξ h_mem_closed_ball]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)), j ∉ J →
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ = 0 := by
    intro j _ hj
    have h1 : ξ ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := fun hm => hj ((h_choose_5 j).1 hm)
    rw [indicator_nat_infinity_outside _ ξ h1, mul_zero]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ j ∈ J,
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ
        = (a j : ℕ∞) := by
    intro j hj
    have h1 : ξ ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) := (h_choose_5 j).2 hj
    rw [indicator_nat_infinity_inside _ ξ h1, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ J) house_zero_eq_zero_house_function_and_theta_polynomials, Finset.sum_congr rfl house_one_le_one_house_function_and_theta_polynomials]
  exact (Nat.cast_sum J a).symm

theorem point_multiplicity_eq_sum (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) (x : ↥T.scheme) (U : T.scheme.Opens)
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_nat_degree_bound : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    ideal_sheaf_order T.ideal x = ((∑ j ∈ support_index_finset T.boundary x, a j : ℕ) : ℕ∞) := by
  classical
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)),
      j ∉ support_index_finset T.boundary x →
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x = 0 := by
    intro j _ hj
    have hx : x ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := by
      intro hmem
      exact hj ((mem_support_index_finset_iff T.boundary x j).2 hmem)
    rw [Set.indicator_apply, if_neg hx, mul_zero]
  have h1 : ∀ j ∈ support_index_finset T.boundary x,
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x
        = (a j : ℕ∞) := by
    intro j hj
    have hx : x ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
      (mem_support_index_finset_iff T.boundary x j).1 hj
    rw [Set.indicator_apply, if_pos hx]
    exact mul_one _
  rw [ideal_val_as_weighted_support_indicator h_boundary_class hT U a h_nat_degree_bound x hxU, Nat.cast_sum,
    ← Finset.sum_subset (Finset.subset_univ (support_index_finset T.boundary x)) h2]
  exact Finset.sum_congr rfl h1

private theorem boundary_cover_from_relation {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ) (J : Finset (Fin L.length)) (C : Set ↥Y)
    (h : valid_cover_condition I m L r J C) : C ∈ maximal_irreducible_components L J := by
  unfold valid_cover_condition at h
  simp only [ideal_sheaf_data_membership_iff_maximal_irreducible] at h ⊢
  tauto

theorem boundary_cover_pairs_finite (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ∃ r : ℕ, valid_cover_condition T.ideal T.mult T.boundary r p.1 p.2}.Finite := by
  classical
  have hfin : (⋃ J : Finset (Fin T.boundary.length),
      (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme)) ''
        maximal_irreducible_components T.boundary J).Finite :=
    Set.finite_iUnion fun J =>
      Set.Finite.image
        (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme))
        (h_boundary_class.boundary_components_finite T hT.valid J)
  refine hfin.subset ?_
  rintro ⟨J, C⟩ ⟨r, h_valid_cover⟩
  have hmem : C ∈ maximal_irreducible_components T.boundary J :=
    boundary_cover_from_relation T.ideal T.mult T.boundary r J C h_valid_cover
  exact Set.mem_iUnion.2 ⟨J, Set.mem_image_of_mem _ hmem⟩

private theorem bounded_enat_lt_top {a : ℕ∞} {B : ℕ} (h : a ≤ (B : ℕ∞)) : a < ⊤ :=
  h.trans_lt (ENat.natCast_lt_top B)

theorem boundary_component_multiplicity_finite (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T) {r : ℕ}
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (h_valid_cover : valid_cover_condition T.ideal T.mult T.boundary r J C) :
    irreducible_set_invariant T.ideal C < ⊤ := by
  have hC : C ∈ maximal_irreducible_components T.boundary J := by
    unfold valid_cover_condition at h_valid_cover
    tauto
  obtain ⟨B, hB⟩ :=
    h_boundary_class.torsion_good_hyp_2 T hT.valid T.ideal hT.valid.generic_preservation_2
  rw [ideal_val_from_irreducible_decomp T.ideal hC]
  exact bounded_enat_lt_top (hB _)

private theorem minimal_cover_size_as_sInf {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    minimal_cover_size I m L =
      sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        valid_cover_condition I m L r J C} := rfl

theorem minimal_cover_size_properties {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData)
    (hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      valid_cover_condition I m L r J C) :
    1 ≤ minimal_cover_size I m L ∧
      (∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        valid_cover_condition I m L (minimal_cover_size I m L) J C) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ (J : Finset (Fin L.length)) (C : Set ↥Y),
        valid_cover_condition I m L r J C → minimal_cover_size I m L ≤ r) := by
  classical
  have kernel_nonzero : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      valid_cover_condition I m L r J C}.Nonempty := hex
  have hmem : minimal_cover_size I m L ∈ {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      valid_cover_condition I m L r J C} := by
    rw [minimal_cover_size_as_sInf I m L]
    exact Nat.sInf_mem kernel_nonzero
  obtain ⟨h1, h2⟩ := hmem
  refine ⟨h1, h2, ?_⟩
  intro r hr J C h_valid_cover
  rw [minimal_cover_size_as_sInf I m L]
  exact Nat.sInf_le ⟨hr, J, C, h_valid_cover⟩

theorem minimal_cover_size_eq_zero_iff {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    minimal_cover_size I m L = 0 ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        valid_cover_condition I m L r J C := by
  rw [minimal_cover_size_as_sInf I m L, Nat.sInf_eq_zero]
  constructor
  · rintro (h0 | hempty) hex
    · obtain ⟨h1, -⟩ := h0
      omega
    · obtain ⟨r, hr⟩ := hex
      have h2 : r ∈ (∅ : Set ℕ) := by
        rw [← hempty]
        exact hr
      exact (Set.mem_empty_iff_false r).mp h2
  · intro kernel_nonzero
    refine Or.inr ?_
    ext r
    constructor
    · intro hr
      exact (kernel_nonzero ⟨r, hr⟩).elim
    · intro hr
      exact ((Set.mem_empty_iff_false r).mp hr).elim

theorem minimal_cover_size_pos {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : minimal_cover_size I m L ≠ 0) : 1 ≤ minimal_cover_size I m L :=
  Nat.pos_of_ne_zero h

theorem minimal_cover_size_achieved {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : minimal_cover_size I m L ≠ 0) :
    ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), valid_cover_condition I m L (minimal_cover_size I m L) J C := by
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      valid_cover_condition I m L r J C := by
    by_contra hc
    exact h ((minimal_cover_size_eq_zero_iff I m L).2 hc)
  exact (minimal_cover_size_properties I m L hex).2.1

private theorem max_multiplicity_as_sup {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    max_invariant_at_min_size I m L =
      ⨆ J : Finset (Fin L.length), ⨆ C : Set ↥Y,
        ⨆ _ : valid_cover_condition I m L (minimal_cover_size I m L) J C, irreducible_set_invariant I C :=
  rfl

theorem max_multiplicity_properties (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    (∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        valid_cover_condition T.ideal T.mult T.boundary (minimal_cover_size T.ideal T.mult T.boundary) J C ∧
          irreducible_set_invariant T.ideal C = max_invariant_at_min_size T.ideal T.mult T.boundary) ∧
      (∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        valid_cover_condition T.ideal T.mult T.boundary (minimal_cover_size T.ideal T.mult T.boundary) J C →
          irreducible_set_invariant T.ideal C ≤ max_invariant_at_min_size T.ideal T.mult T.boundary) ∧
      ((T.mult : ℕ∞) ≤ max_invariant_at_min_size T.ideal T.mult T.boundary) ∧
      max_invariant_at_min_size T.ideal T.mult T.boundary < ⊤ := by
  classical
  obtain ⟨J₁, C₁, h_valid_cover_4⟩ := minimal_cover_size_achieved T.ideal T.mult T.boundary h
  have hsub : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        valid_cover_condition T.ideal T.mult T.boundary (minimal_cover_size T.ideal T.mult T.boundary) p.1 p.2} ⊆
      {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        ∃ r : ℕ, valid_cover_condition T.ideal T.mult T.boundary r p.1 p.2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨minimal_cover_size T.ideal T.mult T.boundary, hp⟩
  have hfin : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      valid_cover_condition T.ideal T.mult T.boundary (minimal_cover_size T.ideal T.mult T.boundary)
        p.1 p.2}.Finite :=
    (boundary_cover_pairs_finite h_boundary_class hT).subset hsub
  have kernel_nonzero : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      valid_cover_condition T.ideal T.mult T.boundary (minimal_cover_size T.ideal T.mult T.boundary)
        p.1 p.2}.Nonempty := ⟨(J₁, C₁), h_valid_cover_4⟩
  obtain ⟨p₀, h_nilpotent, value_group_eq⟩ :=
    Set.exists_max_image _
      (fun q : Finset (Fin T.boundary.length) × Set ↥T.scheme => irreducible_set_invariant T.ideal q.2) hfin kernel_nonzero
  have h_c0_property : valid_cover_condition T.ideal T.mult T.boundary (minimal_cover_size T.ideal T.mult T.boundary)
      p₀.1 p₀.2 := h_nilpotent
  have v_le_bound_expr : max_invariant_at_min_size T.ideal T.mult T.boundary = irreducible_set_invariant T.ideal p₀.2 := by
    rw [max_multiplicity_as_sup]
    refine le_antisymm ?_ ?_
    · apply iSup_le
      intro J
      apply iSup_le
      intro C
      apply iSup_le
      intro hc
      exact value_group_eq (J, C) hc
    · exact le_iSup_of_le p₀.1 (le_iSup_of_le p₀.2 (le_iSup_of_le h_c0_property le_rfl))
  refine ⟨⟨p₀.1, p₀.2, h_c0_property, v_le_bound_expr.symm⟩, ?_, ?_, ?_⟩
  · intro J C hc
    rw [v_le_bound_expr]
    exact value_group_eq (J, C) hc
  · rw [v_le_bound_expr]
    have hcomp := h_c0_property
    unfold valid_cover_condition at hcomp
    exact hcomp.2.2
  · rw [v_le_bound_expr]
    exact boundary_component_multiplicity_finite h_boundary_class hT h_c0_property

theorem exists_minimal_cover (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : Finset (Fin T.boundary.length), optimal_coprime_pair T.ideal T.mult T.boundary J := by
  obtain ⟨J, C, h_valid_cover, add_order_eq_n⟩ := (max_multiplicity_properties h_boundary_class hT h).1
  refine ⟨J, ?_⟩
  unfold optimal_coprime_pair
  exact ⟨C, h_valid_cover, add_order_eq_n⟩

private theorem max_cover_card_as_sup {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    max_binary_weight_at_max I m L =
      sSup {c : ℕ | ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J ∧ finset_binary_weight J = c} := rfl

private theorem minimal_cover_card_eq_minimal_size {Y : Scheme.{u}} {I : Y.IdealSheafData}
    {m : ℕ} {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} (left_kernel_of_one_minus_eps : optimal_coprime_pair I m L J) :
    J.card = minimal_cover_size I m L := by
  unfold optimal_coprime_pair at left_kernel_of_one_minus_eps
  obtain ⟨C, h_valid_cover, -⟩ := left_kernel_of_one_minus_eps
  unfold valid_cover_condition at h_valid_cover
  exact h_valid_cover.1

theorem minimal_index_exists_and_is_lex_minimal (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    optimal_coprime_pair T.ideal T.mult T.boundary (optimal_index_set T.ideal T.mult T.boundary) ∧
      ∀ J : Finset (Fin T.boundary.length), optimal_coprime_pair T.ideal T.mult T.boundary J →
        ¬ List.Lex (· < ·) (ideal_sheaf_list_equivalence.positions_list J)
            (ideal_sheaf_list_equivalence.positions_list (optimal_index_set T.ideal T.mult T.boundary)) := by
  classical
  obtain ⟨eisenstein_lambert_series, j_squared_eq_neg_one⟩ := exists_minimal_cover h_boundary_class hT h
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      optimal_coprime_pair T.ideal T.mult T.boundary J ∧ finset_binary_weight J = c} := by
    refine Set.Finite.bddAbove (Set.Finite.subset
      (Set.finite_range (fun J : Finset (Fin T.boundary.length) => finset_binary_weight J)) ?_)
    rintro c ⟨J, -, rfl⟩
    exact Set.mem_range_self J
  have kernel_nonzero : {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      optimal_coprime_pair T.ideal T.mult T.boundary J ∧ finset_binary_weight J = c}.Nonempty :=
    ⟨finset_binary_weight eisenstein_lambert_series, ⟨eisenstein_lambert_series, j_squared_eq_neg_one, rfl⟩⟩
  have hex : ∃ J : Finset (Fin T.boundary.length),
      optimal_coprime_pair T.ideal T.mult T.boundary J ∧
        finset_binary_weight J = max_binary_weight_at_max T.ideal T.mult T.boundary := by
    have hmem : max_binary_weight_at_max T.ideal T.mult T.boundary ∈
        {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
          optimal_coprime_pair T.ideal T.mult T.boundary J ∧ finset_binary_weight J = c} := by
      rw [max_cover_card_as_sup]
      exact Nat.sSup_mem kernel_nonzero hbdd
    exact hmem
  have h_optimal_pair : optimal_coprime_pair T.ideal T.mult T.boundary (optimal_index_set T.ideal T.mult T.boundary) ∧
      finset_binary_weight (optimal_index_set T.ideal T.mult T.boundary)
        = max_binary_weight_at_max T.ideal T.mult T.boundary := by
    unfold optimal_index_set
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨h_optimal_pair.1, ?_⟩
  intro J left_kernel_of_one_minus_eps h_left_kernel
  have hcard : J.card = (optimal_index_set T.ideal T.mult T.boundary).card := by
    rw [minimal_cover_card_eq_minimal_size left_kernel_of_one_minus_eps, minimal_cover_card_eq_minimal_size h_optimal_pair.1]
  have hlt : finset_binary_weight (optimal_index_set T.ideal T.mult T.boundary) < finset_binary_weight J :=
    (ideal_sheaf_list_equivalence.finset_order_iff_lex J (optimal_index_set T.ideal T.mult T.boundary) hcard).2
      h_left_kernel
  have hle : finset_binary_weight J ≤ finset_binary_weight (optimal_index_set T.ideal T.mult T.boundary) := by
    rw [h_optimal_pair.2, max_cover_card_as_sup]
    exact le_csSup hbdd ⟨J, left_kernel_of_one_minus_eps, rfl⟩
  exact absurd hlt (not_lt.2 hle)

theorem minimal_index_card_equals_boundary_count (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    (optimal_index_set T.ideal T.mult T.boundary).card = minimal_cover_size T.ideal T.mult T.boundary := by
  have h_w_lt_one := (minimal_index_exists_and_is_lex_minimal h_boundary_class hT h).1
  unfold optimal_coprime_pair at h_w_lt_one
  obtain ⟨C, h_valid_cover⟩ := h_w_lt_one
  unfold valid_cover_condition at h_valid_cover
  tauto

theorem zero_count_implies_top_ideal {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : minimal_cover_size I m L = 0) : refined_ideal_sheaf I m L = ⊤ := by
  unfold refined_ideal_sheaf
  simp [h]

def valid_cover_set {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Set ↥Y) :=
  {C : Set ↥Y |
    valid_cover_condition I m L (minimal_cover_size I m L) (optimal_index_set I m L) C ∧
      irreducible_set_invariant I C = max_invariant_at_min_size I m L}

theorem mem_valid_cover_set_iff {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (C : Set ↥Y) :
    C ∈ valid_cover_set I m L ↔
      valid_cover_condition I m L (minimal_cover_size I m L) (optimal_index_set I m L) C ∧
        irreducible_set_invariant I C = max_invariant_at_min_size I m L :=
  Iff.rfl

theorem valid_cover_subset_of_indexed_covers {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    valid_cover_set I m L ⊆ maximal_irreducible_components L (optimal_index_set I m L) := by
  intro C hC
  exact boundary_cover_from_relation I m L (minimal_cover_size I m L) (optimal_index_set I m L) C
    ((mem_valid_cover_set_iff I m L C).1 hC).1

theorem preimage_of_valid_cover_union_is_open (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    IsOpen (⇑(sup_ideal_from_list T.boundary (optimal_index_set T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      ⋃₀ valid_cover_set T.ideal T.mult T.boundary) :=
  h_boundary_class.good_hyp_implies_2 T hT.valid _ _
    (valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary)

theorem target_equals_union_of_valid_covers {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    optimal_cover_union I m L = ⋃₀ valid_cover_set I m L := by
  ext x
  simp [optimal_cover_union, valid_cover_set, Set.mem_sUnion]

theorem preimage_of_is_open (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    IsOpen (⇑(sup_ideal_from_list T.boundary (optimal_index_set T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      optimal_cover_union T.ideal T.mult T.boundary) := by
  rw [target_equals_union_of_valid_covers]
  exact preimage_of_valid_cover_union_is_open h_boundary_class hT

private theorem restrict_open_set_eq_constructed_ideal {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (S : Set ↥(sup_ideal_from_list L J).subscheme)
    (q_exists : S = ⇑(sup_ideal_from_list L J).subschemeι ⁻¹' ⋃₀ 𝒞)
    (hS : IsOpen S) (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ideal_sheaf_from_open (sup_ideal_from_list L J).subschemeι S hS = ideal_sheaf_data_from_cover L J 𝒞 base_result_concludes_main_package := by
  subst q_exists
  rfl

theorem ideal_sheaf_equals_constructed_from_covers (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    refined_ideal_sheaf T.ideal T.mult T.boundary =
      ideal_sheaf_data_from_cover T.boundary (optimal_index_set T.ideal T.mult T.boundary)
        (valid_cover_set T.ideal T.mult T.boundary)
        (preimage_of_valid_cover_union_is_open h_boundary_class hT) := by
  have hc : minimal_cover_size T.ideal T.mult T.boundary ≠ 0 ∧
      IsOpen (⇑(sup_ideal_from_list T.boundary (optimal_index_set T.ideal T.mult T.boundary)).subschemeι ⁻¹'
        optimal_cover_union T.ideal T.mult T.boundary) :=
    ⟨h, preimage_of_is_open h_boundary_class hT⟩
  unfold refined_ideal_sheaf
  rw [dif_pos hc]
  exact restrict_open_set_eq_constructed_ideal T.boundary (optimal_index_set T.ideal T.mult T.boundary)
    (valid_cover_set T.ideal T.mult T.boundary) _
    (by rw [target_equals_union_of_valid_covers]) _ _

theorem support_equals_target_locus (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    (↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme) =
      optimal_cover_union T.ideal T.mult T.boundary := by
  rw [target_equals_union_of_valid_covers T.ideal T.mult T.boundary,
    ideal_sheaf_equals_constructed_from_covers h_boundary_class hT h]
  exact h_boundary_class.torsion_boundary_map T hT.valid _ _
    (valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary) _

theorem target_locus_nonempty (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    (optimal_cover_union T.ideal T.mult T.boundary).Nonempty := by
  have h_w_lt_one := (minimal_index_exists_and_is_lex_minimal h_boundary_class hT h).1
  unfold optimal_coprime_pair at h_w_lt_one
  obtain ⟨C, h_valid_cover, add_order_eq_n⟩ := h_w_lt_one
  have hmem : C ∈ valid_cover_set T.ideal T.mult T.boundary :=
    (mem_valid_cover_set_iff T.ideal T.mult T.boundary C).2 ⟨h_valid_cover, add_order_eq_n⟩
  have hC : C ∈ maximal_irreducible_components T.boundary (optimal_index_set T.ideal T.mult T.boundary) :=
    boundary_cover_from_relation T.ideal T.mult T.boundary
      (minimal_cover_size T.ideal T.mult T.boundary) (optimal_index_set T.ideal T.mult T.boundary) C h_valid_cover
  obtain ⟨x, hx⟩ := (sets_are_irreducible hC).1
  refine ⟨x, ?_⟩
  rw [target_equals_union_of_valid_covers T.ideal T.mult T.boundary]
  exact Set.mem_sUnion.2 ⟨C, hmem, hx⟩

theorem ideal_sheaf_not_top (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    refined_ideal_sheaf T.ideal T.mult T.boundary ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx⟩ := target_locus_nonempty h_boundary_class hT h
  have hsupp := support_equals_target_locus h_boundary_class hT h
  have vec_in_lifted_ideal : x ∈ (↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
    rw [hsupp]
    exact hx
  have hx2 : x ∈ (refined_ideal_sheaf T.ideal T.mult T.boundary).support := vec_in_lifted_ideal
  rw [mem_support_iff_stalk_ne_top, htop, stalk_ideal_top_is_top] at hx2
  exact hx2 rfl

theorem ideal_sheaf_subscheme_is_smooth (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    AlgebraicGeometry.Smooth
      ((refined_ideal_sheaf T.ideal T.mult T.boundary).subschemeι ≫ T.stratum_inclusion) := by
  rw [ideal_sheaf_equals_constructed_from_covers h_boundary_class hT h]
  exact h_boundary_class.boundary_chart_smooth_morphism T hT.valid _ _
    (valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary) _

theorem smoothness_property_of_ideal_sheaf (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    locally_generated_by_chart T.stratum_inclusion (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary := by
  rw [ideal_sheaf_equals_constructed_from_covers h_boundary_class hT h]
  exact h_boundary_class.boundary_chart_satisfies_condition T hT.valid _ _
    (valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary) _

theorem support_subset_of_nonzero_boundary (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    (↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      ideal_sheaf_vanishing_set T.ideal T.mult := by
  rw [support_equals_target_locus h_boundary_class hT h,
    target_equals_union_of_valid_covers T.ideal T.mult T.boundary]
  rintro x ⟨C, hC, hxC⟩
  have h_valid_cover : valid_cover_condition T.ideal T.mult T.boundary (minimal_cover_size T.ideal T.mult T.boundary)
      (optimal_index_set T.ideal T.mult T.boundary) C :=
    ((mem_valid_cover_set_iff T.ideal T.mult T.boundary C).1 hC).1
  have hmem : C ∈ maximal_irreducible_components T.boundary (optimal_index_set T.ideal T.mult T.boundary) :=
    boundary_cover_from_relation T.ideal T.mult T.boundary
      (minimal_cover_size T.ideal T.mult T.boundary) (optimal_index_set T.ideal T.mult T.boundary) C h_valid_cover
  have add_order_eq_n : (T.mult : ℕ∞) ≤ irreducible_set_invariant T.ideal C := by
    have hcomp := h_valid_cover
    unfold valid_cover_condition at hcomp
    exact hcomp.2.2
  exact ideal_val_le_implies_subset hT.valid hmem T.mult add_order_eq_n hxC

theorem support_subset_union_boundary_supports (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    (↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      ⋃ D ∈ T.boundary, (↑D.support : Set ↥T.scheme) := by
  rw [support_equals_target_locus h_boundary_class hT h,
    target_equals_union_of_valid_covers T.ideal T.mult T.boundary]
  intro x hx
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
  have h_max_irred : C ∈ maximal_irreducible_components T.boundary (optimal_index_set T.ideal T.mult T.boundary) :=
    valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary hC
  have hcard : (optimal_index_set T.ideal T.mult T.boundary).card =
      minimal_cover_size T.ideal T.mult T.boundary := minimal_index_card_equals_boundary_count h_boundary_class hT h
  have kernel_nonzero : (optimal_index_set T.ideal T.mult T.boundary).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.pos_of_ne_zero h
  obtain ⟨j, hj⟩ := kernel_nonzero
  have hsub : C ⊆ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
    (boundary_support_iff_index_in_J h_boundary_class hT h_max_irred j).2 hj
  have h_boundary_mem_2 : T.boundary.get j ∈ T.boundary := by simp
  exact Set.mem_iUnion₂.2 ⟨T.boundary.get j, h_boundary_mem_2, hsub hxC⟩

theorem ideal_factorization_via_projection (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : (ideal_sheaf_blowup (refined_ideal_sheaf T.ideal T.mult T.boundary)).IdealSheafData,
      ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap
            (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))) ^ T.mult * J =
        T.ideal.comap (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary)) := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.valid.smooth
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.noetherian_scheme_from_condition
  have : AlgebraicGeometry.IsNoetherian (ideal_sheaf_blowup (refined_ideal_sheaf T.ideal T.mult T.boundary)) :=
    noetherian_of_ideal_condition (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property (refined_ideal_sheaf T.ideal T.mult T.boundary))
  have hle : T.ideal ≤ refined_ideal_sheaf T.ideal T.mult T.boundary ^ T.mult :=
    smooth_ideal_power_from_list T.stratum_inclusion (refined_ideal_sheaf T.ideal T.mult T.boundary) T.ideal T.boundary
      (smoothness_property_of_ideal_sheaf h_boundary_class hT h) T.mult (support_subset_of_nonzero_boundary h_boundary_class hT h)
  obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ :=
    comap_factorization_exists_unique_flat
      (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))
      (refined_ideal_sheaf T.ideal T.mult T.boundary) T.ideal T.mult
      (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property (refined_ideal_sheaf T.ideal T.mult T.boundary)) hle
  exact ⟨J, left_kernel_of_one_minus_eps⟩

theorem boundary_construction_properties_ideal_sheaf_smooth_resolution_2 (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    refined_ideal_sheaf T.ideal T.mult T.boundary ≠ ⊤ ∧
      AlgebraicGeometry.Smooth
        ((refined_ideal_sheaf T.ideal T.mult T.boundary).subschemeι ≫ T.stratum_inclusion) ∧
      locally_generated_by_chart T.stratum_inclusion (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary ∧
      (↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
        ideal_sheaf_vanishing_set T.ideal T.mult ∧
      (∃ J : (ideal_sheaf_blowup (refined_ideal_sheaf T.ideal T.mult T.boundary)).IdealSheafData,
        ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap
              (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))) ^ T.mult * J =
          T.ideal.comap (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))) :=
  ⟨ideal_sheaf_not_top h_boundary_class hT h, ideal_sheaf_subscheme_is_smooth h_boundary_class hT h, smoothness_property_of_ideal_sheaf h_boundary_class hT h,
    support_subset_of_nonzero_boundary h_boundary_class hT h,
    ideal_factorization_via_projection h_boundary_class hT h⟩

theorem exists_covering_set_containing_point {Y : Scheme.{u}} (S : Set ↥Y) (x : ↥Y) (hx : x ∈ S) :
    ∃ C : Set ↥Y, x ∈ C ∧ is_maximal_irreducible_subset C S := by
  have h_extra_19 : IsPreirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) := by
    intro u v _ _ hu boolean_component_weight
    obtain ⟨p, hp, hpu⟩ := hu
    obtain ⟨q, hq, hqv⟩ := boolean_component_weight
    rw [Set.mem_singleton_iff] at hp hq
    subst hp
    subst hq
    exact ⟨(⟨x, hx⟩ : ↥S), rfl, hpu, hqv⟩
  obtain ⟨t, ht, height_one_spectrum_of_maximal, hmax⟩ := exists_preirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) h_extra_19
  have hxt : (⟨x, hx⟩ : ↥S) ∈ t := height_one_spectrum_of_maximal (Set.mem_singleton_iff.2 rfl)
  have hxim : x ∈ Subtype.val '' t := ⟨(⟨x, hx⟩ : ↥S), hxt, rfl⟩
  have h_subset_6 : Subtype.val '' t ⊆ S := by
    rintro y ⟨p, -, rfl⟩
    exact p.2
  have hpre : IsPreirreducible (Subtype.val '' t) := by
    intro u v hu boolean_component_weight hu' hv'
    obtain ⟨p, h_sigma_5, hpu⟩ := hu'
    obtain ⟨q, h_q_3, hqv⟩ := hv'
    obtain ⟨p', h_p_exists, h_third_2⟩ := h_sigma_5
    obtain ⟨q', q_prime, q_eq_q⟩ := h_q_3
    have h_p'_in_preimage : p' ∈ Subtype.val ⁻¹' u := by
      rw [Set.mem_preimage, h_third_2]
      exact hpu
    have h_v_zero : q' ∈ Subtype.val ⁻¹' v := by
      rw [Set.mem_preimage, q_eq_q]
      exact hqv
    obtain ⟨r, monic_root_height_bound, h_reduce, hrv⟩ :=
      ht (Subtype.val ⁻¹' u) (Subtype.val ⁻¹' v) (hu.preimage continuous_subtype_val)
        (boolean_component_weight.preimage continuous_subtype_val) ⟨p', h_p_exists, h_p'_in_preimage⟩ ⟨q', q_prime, h_v_zero⟩
    exact ⟨(r : ↥Y), ⟨r, monic_root_height_bound, rfl⟩, h_reduce, hrv⟩
  have hirr : IsIrreducible (Subtype.val '' t) := ⟨⟨x, hxim⟩, hpre⟩
  have h_irreducible_cover : ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S →
      C' = Subtype.val '' t := by
    intro C' hC' hle h_minimality_cond
    have is_preirreducible : IsPreirreducible (Subtype.val ⁻¹' C' : Set ↥S) := by
      intro u v hu boolean_component_weight hu' hv'
      obtain ⟨u₀, h_u0_le_u, h_preimage_eq⟩ : ∃ u₀ : Set ↥Y, IsOpen u₀ ∧ Subtype.val ⁻¹' u₀ = u :=
        isOpen_induced_iff.1 hu
      obtain ⟨v₀, hv₀, h_open_preimage_2⟩ : ∃ v₀ : Set ↥Y, IsOpen v₀ ∧ Subtype.val ⁻¹' v₀ = v :=
        isOpen_induced_iff.1 boolean_component_weight
      subst h_preimage_eq
      subst h_open_preimage_2
      obtain ⟨p, hp, hpu⟩ := hu'
      obtain ⟨q, hq, hqv⟩ := hv'
      obtain ⟨y, h_intro_var_29, h_y_le_u_sq, hyv⟩ :=
        hC'.2 u₀ v₀ h_u0_le_u hv₀ ⟨(p : ↥Y), hp, hpu⟩ ⟨(q : ↥Y), hq, hqv⟩
      exact ⟨(⟨y, h_minimality_cond h_intro_var_29⟩ : ↥S), h_intro_var_29, h_y_le_u_sq, hyv⟩
    have subset_preimage_x : t ⊆ Subtype.val ⁻¹' C' := fun p hp => hle ⟨p, hp, rfl⟩
    have v_le_bound_expr : Subtype.val ⁻¹' C' = t := hmax _ is_preirreducible subset_preimage_x
    refine Set.Subset.antisymm ?_ hle
    intro y hy
    refine ⟨(⟨y, h_minimality_cond hy⟩ : ↥S), ?_, rfl⟩
    rw [← v_le_bound_expr]
    exact hy
  refine ⟨Subtype.val '' t, hxim, ?_⟩
  show IsIrreducible (Subtype.val '' t) ∧ Subtype.val '' t ⊆ S ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S → C' = Subtype.val '' t
  exact ⟨hirr, h_subset_6, h_irreducible_cover⟩

theorem support_point_in_topology_member {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (x : ↥Y)
    (hx : x ∈ (↑(sup_ideal_from_list L J).support : Set ↥Y)) :
    ∃ C : Set ↥Y, x ∈ C ∧ C ∈ maximal_irreducible_components L J := by
  obtain ⟨C, hxC, hcomp⟩ :=
    exists_covering_set_containing_point (↑(sup_ideal_from_list L J).support : Set ↥Y) x hx
  exact ⟨C, hxC, (ideal_sheaf_data_membership_iff_maximal_irreducible L J C).2 hcomp⟩

theorem vanishing_locus_empty_when_obstruction_zero (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary = 0) :
    ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme) := by
  classical
  by_contra kernel_nonzero
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 kernel_nonzero
  obtain ⟨U, hxU, a, h_nat_degree_bound⟩ := hT.boundary_condition_2 x hx
  have h_nonzero_conductor : 1 ≤ T.mult := hT.valid.one_le_mult
  have remainder_bound : (T.mult : ℕ∞) ≤ ideal_sheaf_order T.ideal x := (ideal_sheaf_vanishing_set_mem _ _ _).1 hx
  have add_order_eq_n : ideal_sheaf_order T.ideal x
      = ((∑ j ∈ support_index_finset T.boundary x, a j : ℕ) : ℕ∞) :=
    point_multiplicity_eq_sum h_boundary_class hT x U hxU a h_nat_degree_bound
  have j_nonzero : (support_index_finset T.boundary x).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (support_index_finset T.boundary x) with he | hne'
    · exfalso
      rw [he, Finset.sum_empty] at add_order_eq_n
      rw [add_order_eq_n] at remainder_bound
      have hm0 : T.mult ≤ 0 := by exact_mod_cast remainder_bound
      omega
    · exact hne'
  have in_ideal_support : x ∈ (↑(sup_ideal_from_list T.boundary (support_index_finset T.boundary x)).support :
      Set ↥T.scheme) :=
    list_sup_ideal_support T.boundary (support_index_finset T.boundary x) x
      fun j hj => (mem_support_index_finset_iff T.boundary x j).1 hj
  obtain ⟨C, hxC, hcomp⟩ :=
    exists_covering_set_containing_point
      (↑(sup_ideal_from_list T.boundary (support_index_finset T.boundary x)).support : Set ↥T.scheme) x in_ideal_support
  have h_image_in_r : C ∈ maximal_irreducible_components T.boundary (support_index_finset T.boundary x) :=
    (ideal_sheaf_data_membership_iff_maximal_irreducible T.boundary (support_index_finset T.boundary x) C).2 hcomp
  have base_change_eq : irreducible_set_invariant T.ideal C
      = ((∑ j ∈ support_index_finset T.boundary x, a j : ℕ) : ℕ∞) :=
    boundary_component_multiplicity_eq_sum h_boundary_class hT h_image_in_r hxC U hxU a h_nat_degree_bound
  have h_add_order_eq : (T.mult : ℕ∞) ≤ irreducible_set_invariant T.ideal C := by
    rw [base_change_eq, ← add_order_eq_n]
    exact remainder_bound
  have h_valid_cover : valid_cover_condition T.ideal T.mult T.boundary
      (support_index_finset T.boundary x).card (support_index_finset T.boundary x) C := by
    unfold valid_cover_condition
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · assumption
    · assumption
  have h_ball_bound_4 : ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      valid_cover_condition T.ideal T.mult T.boundary r J C := (minimal_cover_size_eq_zero_iff _ _ _).1 h
  have hcard : 1 ≤ (support_index_finset T.boundary x).card := by
    have hpos := Finset.card_pos.2 j_nonzero
    omega
  exact h_ball_bound_4 ⟨(support_index_finset T.boundary x).card, hcard,
    support_index_finset T.boundary x, C, h_valid_cover⟩

theorem obstruction_zero_from_empty_vanishing_locus {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (h : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    minimal_cover_size T.ideal T.mult T.boundary = 0 := by
  rw [minimal_cover_size_eq_zero_iff]
  rintro ⟨r, hr, J, C, h_valid_cover⟩
  have hC : C ∈ maximal_irreducible_components T.boundary J := by
    unfold valid_cover_condition at h_valid_cover
    tauto
  have add_order_eq_n : (T.mult : ℕ∞) ≤ irreducible_set_invariant T.ideal C := by
    unfold valid_cover_condition at h_valid_cover
    exact h_valid_cover.2.2
  have hsub : C ⊆ ideal_sheaf_vanishing_set T.ideal T.mult :=
    ideal_val_le_implies_subset hT hC T.mult add_order_eq_n
  obtain ⟨x, hx⟩ := (sets_are_irreducible hC).1
  rw [h] at hsub
  exact (Set.mem_empty_iff_false x).mp (hsub hx)

def boundary_pair_collection {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Finset (Fin L.length) × Set ↥Y) :=
  {p : Finset (Fin L.length) × Set ↥Y |
    valid_cover_condition I m L (minimal_cover_size I m L) p.1 p.2 ∧ irreducible_set_invariant I p.2 = max_invariant_at_min_size I m L}

theorem boundary_pair_collection_mem_iff {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (p : Finset (Fin L.length) × Set ↥Y) :
    p ∈ boundary_pair_collection I m L ↔
      valid_cover_condition I m L (minimal_cover_size I m L) p.1 p.2 ∧ irreducible_set_invariant I p.2 = max_invariant_at_min_size I m L :=
  Iff.rfl

theorem boundary_pair_collection_finite (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    (boundary_pair_collection T.ideal T.mult T.boundary).Finite := by
  refine (boundary_cover_pairs_finite h_boundary_class hT).subset ?_
  rintro ⟨J, C⟩ ⟨h_valid_cover, -⟩
  exact ⟨minimal_cover_size T.ideal T.mult T.boundary, h_valid_cover⟩

theorem finite_ideal_sheaf_smooth_resolution (h_boundary_class : boundary_theory_class.{u}) {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    (valid_cover_set T.ideal T.mult T.boundary).Finite :=
  (h_boundary_class.boundary_components_finite T hT.valid (optimal_index_set T.ideal T.mult T.boundary)).subset
    (valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary)

end ideal_sheaf_smooth_resolution

end
