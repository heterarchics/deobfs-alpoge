import Mathlib
import Background.scheme_ideal_coprod
import Background.blowup_factorization
import Background.toric_affine_patch_morphism
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.boundary_pair_structure
import Background.ideal_sheaf_decomposition
import Background.monomial_ideal_ordering
import Background.monomial_ideal_sheaf
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {X : Scheme.{u}}

private theorem submonoid_closure_list_product_characterization {α : Type*} {N : Type*} [CommMonoid N]
    (E : List α) (f : α → N) (y : N) :
    y ∈ Submonoid.closure (f '' {D | D ∈ E}) ↔
      ∃ a : Fin E.length → ℕ, y = ∏ i, f (E.get i) ^ a i := by
  constructor
  · intro hy
    induction hy using Submonoid.closure_induction with
    | mem z hz =>
        obtain ⟨D, hD, rfl⟩ := hz
        have hD' : D ∈ E := hD
        obtain ⟨i, hi⟩ := List.get_of_mem hD'
        refine ⟨fun j => if j = i then 1 else 0, ?_⟩
        have h1 : (∏ j, f (E.get j) ^ (if j = i then 1 else 0))
            = f (E.get i) ^ (if i = i then 1 else 0) :=
          Finset.prod_eq_single i (fun j _ hj => by simp [hj])
            (fun h => absurd (Finset.mem_univ i) h)
        rw [h1, hi]
        simp
    | one => exact ⟨fun _ => 0, by simp⟩
    | mul z w hz hw ihz h_b_exists_3 =>
        obtain ⟨a, rfl⟩ := ihz
        obtain ⟨b, rfl⟩ := h_b_exists_3
        refine ⟨a + b, ?_⟩
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  · rintro ⟨a, rfl⟩
    apply Submonoid.prod_mem
    intro i _
    exact pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem f (by simp))) _

theorem ideal_sheaf_membership_local_characterization (E : List X.IdealSheafData)
    (M : X.IdealSheafData) :
    monomial_ideal_sheaf E M ↔ ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  unfold monomial_ideal_sheaf
  refine forall_congr' fun x => exists_congr fun U => and_congr_right fun _ => ?_
  exact (submonoid_closure_list_product_characterization E (fun D : X.IdealSheafData => D.comap U.ι)
    (M.comap U.ι)).symm

theorem closure_monotone_in_nontrivial {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} (hM : monomial_ideal_sheaf E M) :
    monomial_ideal_sheaf E' M := by
  rw [ideal_sheaf_membership_local_characterization] at hM ⊢
  intro x
  obtain ⟨U, hxU, hMU⟩ := hM x
  refine ⟨U, hxU, Submonoid.mem_closure.mp hMU _ ?_⟩
  rintro y ⟨D, hD, rfl⟩
  by_cases galois_stab_snd : D = ⊤
  · have h1 : D.comap U.ι = 1 := by
      rw [galois_stab_snd]
      simp
    show D.comap U.ι ∈ _
    rw [h1]
    exact Submonoid.one_mem _
  · exact Submonoid.subset_closure ⟨D, h D hD galois_stab_snd, rfl⟩

theorem closure_invariant_under_set_equality {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} (hM : monomial_ideal_sheaf E M) :
    monomial_ideal_sheaf E' M := by
  refine closure_monotone_in_nontrivial (fun D hD galois_stab_snd => ?_) hM
  have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, galois_stab_snd⟩
  rw [h] at hmem
  obtain ⟨h_mem_witness_2, -⟩ := hmem
  exact h_mem_witness_2

theorem relation_invariant_under_set_equality {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {I M N : X.IdealSheafData} (hs : factorization_with_support_condition E I M N) :
    factorization_with_support_condition E' I M N := by
  refine ⟨hs.eq_mul, ?_, closure_invariant_under_set_equality h hs.monomial, ?_⟩
  · intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (hs.support_subset_union_2 hx)
    have galois_stab_snd : D ≠ ⊤ := by
      intro h_diff_det
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty D).1 h_diff_det
      rw [hempty] at hxD
      simp at hxD
    have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, galois_stab_snd⟩
    rw [h] at hmem
    obtain ⟨h_mem_witness_2, -⟩ := hmem
    exact Set.mem_iUnion₂.2 ⟨D, h_mem_witness_2, hxD⟩
  · intro D hD C hC hCD weight_bound_2
    by_cases galois_stab_snd : D = ⊤
    · exfalso
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty D).1 galois_stab_snd
      obtain ⟨y, hy⟩ := hC.nonempty
      have hy' := hCD hy
      rw [hempty] at hy'
      simp at hy'
    · have hmem : D ∈ {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := ⟨hD, galois_stab_snd⟩
      rw [← h] at hmem
      obtain ⟨h_mem_witness_2, -⟩ := hmem
      exact hs.h_support_condition D h_mem_witness_2 C hC hCD weight_bound_2

private theorem filter_nontrivial_membership (E : List X.IdealSheafData)
    (D : X.IdealSheafData) :
    D ∈ torsion_data.filter_non_top E ↔ D ∈ E ∧ D ≠ ⊤ := by
  classical
  simp [torsion_data.filter_non_top, List.mem_filter]

theorem torsion_data.equivalent_non_top.equiv_implies_nontrivial_set_equality {E E' : List X.IdealSheafData}
    (h : torsion_data.equivalent_non_top E E') :
    {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := by
  have hE : torsion_data.filter_non_top E = torsion_data.filter_non_top E' :=
    (torsion_data.equivalent_non_top_iff E E').1 h
  ext D
  constructor
  · intro hD
    have hD' := (filter_nontrivial_membership E D).2 hD
    rw [hE] at hD'
    exact (filter_nontrivial_membership E' D).1 hD'
  · intro hD
    have hD' := (filter_nontrivial_membership E' D).2 hD
    rw [← hE] at hD'
    exact (filter_nontrivial_membership E D).1 hD'

theorem closure_iff_under_equivalence {E E' : List X.IdealSheafData}
    (h : torsion_data.equivalent_non_top E E') (M : X.IdealSheafData) :
    monomial_ideal_sheaf E M ↔ monomial_ideal_sheaf E' M :=
  ⟨fun hM => closure_invariant_under_set_equality h.equiv_implies_nontrivial_set_equality hM,
    fun hM => closure_invariant_under_set_equality h.symm.equiv_implies_nontrivial_set_equality hM⟩

theorem relation_iff_under_equivalence {E E' : List X.IdealSheafData}
    (h : torsion_data.equivalent_non_top E E') (I M N : X.IdealSheafData) :
    factorization_with_support_condition E I M N ↔ factorization_with_support_condition E' I M N :=
  ⟨fun hs => relation_invariant_under_set_equality h.equiv_implies_nontrivial_set_equality hs,
    fun hs => relation_invariant_under_set_equality h.symm.equiv_implies_nontrivial_set_equality hs⟩

private theorem top_ideal_sheaf_support_empty {X : Scheme.{u}} :
    ((⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty
    (⊤ : X.IdealSheafData)).1 rfl

theorem ideal_sheaf_decomposition_base_case (I : X.IdealSheafData) :
    factorization_with_support_condition ([] : List X.IdealSheafData) I ⊤ I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Scheme.IdealSheafData.one_eq_top, one_mul]
  · rw [top_ideal_sheaf_support_empty]
    exact Set.empty_subset _
  · intro x
    refine ⟨⊤, by simp, fun _ => 0, ?_⟩
    rw [Scheme.IdealSheafData.comap_top, ← Scheme.IdealSheafData.one_eq_top]
    exact (Fin.prod_univ_zero _).symm
  · intro D hD
    exact absurd hD (by simp)

namespace factorization_with_support_condition

variable {E : List X.IdealSheafData} {I M N : X.IdealSheafData}

theorem decomposition_ideal_le_N (h : factorization_with_support_condition E I M N) : I ≤ N := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_right

theorem decomposition_ideal_le_M (h : factorization_with_support_condition E I M N) : I ≤ M := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_left

theorem decomposition_N_support_subset_I_support (h : factorization_with_support_condition E I M N) :
    (↑N.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have h_alpha_coord_eq : x ∈ N.support := hx
  have hIN : I ≤ N := h.decomposition_ideal_le_N
  have h1 : stalk_ideal N x ≠ ⊤ := (mem_support_iff_stalk_ne_top N x).1 h_alpha_coord_eq
  have h2 : stalk_ideal I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := stalk_ideal_monotone hIN x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (mem_support_iff_stalk_ne_top I x).2 h2

theorem decomposition_M_support_subset_I_support (h : factorization_with_support_condition E I M N) :
    (↑M.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have h_extra_71 : x ∈ M.support := hx
  have hIM : I ≤ M := h.decomposition_ideal_le_M
  have h1 : stalk_ideal M x ≠ ⊤ := (mem_support_iff_stalk_ne_top M x).1 h_extra_71
  have h2 : stalk_ideal I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := stalk_ideal_monotone hIM x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (mem_support_iff_stalk_ne_top I x).2 h2

theorem decomposition_preserves_property_N (h : factorization_with_support_condition E I M N)
    (hI : gen_generic_preservation I) : gen_generic_preservation N := by
  rw [ideal_sheaf_avoids_irreducible_components_iff] at hI ⊢
  intro T hT h_degree_le_n
  exact hI T hT (h_degree_le_n.trans h.decomposition_N_support_subset_I_support)

theorem decomposition_preserves_property_M (h : factorization_with_support_condition E I M N)
    (hI : gen_generic_preservation I) : gen_generic_preservation M := by
  rw [ideal_sheaf_avoids_irreducible_components_iff] at hI ⊢
  intro T hT hsub
  refine hI T hT (fun x hx => ?_)
  have h_extra_71 : x ∈ M.support := hsub hx
  have hIM : I ≤ M := h.decomposition_ideal_le_M
  have h1 : stalk_ideal M x ≠ ⊤ := (mem_support_iff_stalk_ne_top M x).1 h_extra_71
  have h2 : stalk_ideal I x ≠ ⊤ := by
    intro h_index_6
    apply h1
    have hle := stalk_ideal_monotone hIM x
    rw [h_index_6] at hle
    exact top_le_iff.1 hle
  exact (mem_support_iff_stalk_ne_top I x).2 h2

theorem decomposition_N_level_set_subset_I (h : factorization_with_support_condition E I M N) (c : ℕ) :
    ideal_sheaf_vanishing_set N c ⊆ ideal_sheaf_vanishing_set I c :=
  ideal_sheaf_vanishing_antitone_ideal h.decomposition_ideal_le_N c

theorem decomposition_M_level_set_subset_I (h : factorization_with_support_condition E I M N) (c : ℕ) :
    ideal_sheaf_vanishing_set M c ⊆ ideal_sheaf_vanishing_set I c :=
  ideal_sheaf_vanishing_antitone_ideal h.decomposition_ideal_le_M c

theorem decomposition_multiplicity_additive_smooth {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    {E : List Y.IdealSheafData} {I M N : Y.IdealSheafData}
    (h : factorization_with_support_condition E I M N) (x : ↥Y) :
    ideal_sheaf_order I x = ideal_sheaf_order M x + ideal_sheaf_order N x := by
  rw [h.eq_mul]
  exact order_function_additive k p M N x

private theorem ideal_sheaf_comap_prod {Z W : Scheme.{u}} (f : W ⟶ Z) {κ : Type*}
    (s : Finset κ) (J : κ → Z.IdealSheafData) :
    (∏ i ∈ s, J i).comap f = ∏ i ∈ s, (J i).comap f := by
  induction s using Finset.cons_induction
  · rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.one_eq_top]
  · rename_i b t hb ih
    rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.comap_mul, ih]

theorem decomposition_local_product_form (h : factorization_with_support_condition E I M N) {x : ↥X}
    (hx : ideal_sheaf_order N x = 0) :
    ∃ (U : X.Opens) (e : Fin E.length → ℕ), x ∈ U ∧
      I.comap U.ι = ∏ i : Fin E.length, ((E.get i).comap U.ι) ^ e i := by
  have h_nat_degree_bound_3 : ∀ y : ↥X, ∃ V : X.Opens, y ∈ V ∧ ∃ c : Fin E.length → ℕ,
      M.comap V.ι = ∏ i : Fin E.length, ((E.get i).comap V.ι) ^ c i := h.monomial
  obtain ⟨U, hxU, a, haM⟩ := h_nat_degree_bound_3 x
  have h_alpha_coord_eq : x ∉ N.support := (multiplicity_zero_iff_not_support N x).1 hx
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : X.Opens, (U₀ : Set ↥X) = ((N.support : Set ↥X))ᶜ :=
    ⟨⟨((N.support : Set ↥X))ᶜ, N.support.2.isOpen_compl⟩, rfl⟩
  have hx0 : x ∈ (U₀ : Set ↥X) := by
    rw [hU₀]
    exact h_alpha_coord_eq
  have hxV : x ∈ U ⊓ U₀ := by
    have hmem : x ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := by
      rw [TopologicalSpace.Opens.coe_inf]
      exact ⟨hxU, hx0⟩
    exact hmem
  have hle : U ⊓ U₀ ≤ U := inf_le_left
  have hcomp : X.homOfLE hle ≫ U.ι = (U ⊓ U₀).ι := by simp
  have restr : ∀ J : X.IdealSheafData,
      (J.comap U.ι).comap (X.homOfLE hle) = J.comap (U ⊓ U₀).ι := by
    intro J
    rw [← hcomp, Scheme.IdealSheafData.comap_comp]
  have norm_tendsto_at_top : N.comap (U ⊓ U₀).ι = ⊤ := by
    refine comap_top_of_disjoint_support _ N ?_
    intro y hy
    have hy1 : ((U ⊓ U₀).ι y) ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := y.2
    rw [TopologicalSpace.Opens.coe_inf, hU₀] at hy1
    exact hy1.2 hy
  have hM : M.comap (U ⊓ U₀).ι
      = ∏ i : Fin E.length, ((E.get i).comap (U ⊓ U₀).ι) ^ a i := by
    rw [← restr M, haM, ideal_sheaf_comap_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Scheme.IdealSheafData.comap_pow, restr]
  refine ⟨U ⊓ U₀, a, hxV, ?_⟩
  rw [h.eq_mul, Scheme.IdealSheafData.comap_mul, norm_tendsto_at_top,
    ← Scheme.IdealSheafData.one_eq_top, mul_one, hM]

end factorization_with_support_condition

namespace boundary_pair_structure

theorem boundary_ideal_decomposition_exists (hG : boundary_pair_structure.{u}) (T : torsion_data.{u}) (hT : T.good_hypotheses) :
    factorization_with_support_condition T.boundary T.ideal (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal) := by
  obtain ⟨M, N, h⟩ := hG.h_torsion T hT
  exact decomposition_pair_satisfies_relation T.boundary T.ideal ⟨(M, N), h⟩

theorem boundary_ideal_decomposition_M_unique (hG : boundary_pair_structure.{u}) (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (M N : T.scheme.IdealSheafData) (h : factorization_with_support_condition T.boundary T.ideal M N) :
    decomposition_first_component T.boundary T.ideal = M :=
  (hG.good_hyp_implication T hT _ _ M N (hG.boundary_ideal_decomposition_exists T hT) h).1

theorem unique_pair_from_relation (hG : boundary_pair_structure.{u}) (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (M N : T.scheme.IdealSheafData) (h : factorization_with_support_condition T.boundary T.ideal M N) :
    decomposition_second_component T.boundary T.ideal = N :=
  (hG.good_hyp_implication T hT _ _ M N (hG.boundary_ideal_decomposition_exists T hT) h).2

theorem ideal_decomposition_boundary_ideal_decomposition (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) :
    T.ideal = decomposition_first_component T.boundary T.ideal * decomposition_second_component T.boundary T.ideal :=
  (hG.boundary_ideal_decomposition_exists T hT).eq_mul

theorem second_ideal_trivial_boundary (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (hE : T.boundary = []) :
    decomposition_second_component T.boundary T.ideal = T.ideal := by
  have h : factorization_with_support_condition T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact ideal_sheaf_decomposition_base_case T.ideal
  exact unique_pair_from_relation hG T hT ⊤ T.ideal h

theorem first_ideal_top_boundary (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (hE : T.boundary = []) :
    decomposition_first_component T.boundary T.ideal = ⊤ := by
  have h : factorization_with_support_condition T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact ideal_sheaf_decomposition_base_case T.ideal
  exact hG.boundary_ideal_decomposition_M_unique T hT ⊤ T.ideal h

theorem ideal_invariance_under_boundary_extension (hG : boundary_pair_structure.{u}) (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (E' : List T.scheme.IdealSheafData) (hE : torsion_data.equivalent_non_top T.boundary E')
    (hT' : (T.set_boundary E').good_hypotheses) :
    decomposition_second_component E' T.ideal = decomposition_second_component T.boundary T.ideal := by
  have h0 : factorization_with_support_condition E' T.ideal (decomposition_first_component E' T.ideal)
      (decomposition_second_component E' T.ideal) :=
    hG.boundary_ideal_decomposition_exists (T.set_boundary E') hT'
  have h1 : factorization_with_support_condition T.boundary T.ideal (decomposition_first_component E' T.ideal)
      (decomposition_second_component E' T.ideal) :=
    (relation_iff_under_equivalence hE T.ideal (decomposition_first_component E' T.ideal)
      (decomposition_second_component E' T.ideal)).mpr h0
  exact (unique_pair_from_relation hG T hT _ _ h1).symm

theorem ideal_invariance_under_boundary_extension_top (hG : boundary_pair_structure.{u}) (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (E' : List T.scheme.IdealSheafData) (hE : torsion_data.equivalent_non_top T.boundary E')
    (hT' : (T.set_boundary E').good_hypotheses) :
    decomposition_first_component E' T.ideal = decomposition_first_component T.boundary T.ideal := by
  have h := hG.boundary_ideal_decomposition_exists T hT
  have h' : factorization_with_support_condition E' T.ideal (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal) :=
    (relation_iff_under_equivalence hE T.ideal (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal)).1 h
  exact hG.boundary_ideal_decomposition_M_unique (T.set_boundary E') hT'
    (decomposition_first_component T.boundary T.ideal) (decomposition_second_component T.boundary T.ideal) h'

theorem ideal_comap_smooth_base_change (hG : boundary_pair_structure.{u}) (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.stratum_inclusion = q)
    (hT' : (T.pullback_structure Y q h).good_hypotheses) :
    decomposition_second_component (T.pullback_structure Y q h).boundary (T.pullback_structure Y q h).ideal =
      (decomposition_second_component T.boundary T.ideal).comap h := by
  have hsplit : factorization_with_support_condition T.boundary T.ideal (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal) := hG.boundary_ideal_decomposition_exists T hT
  have pullback_pos_def_instance : factorization_with_support_condition (T.pullback_structure Y q h).boundary (T.pullback_structure Y q h).ideal
      ((decomposition_first_component T.boundary T.ideal).comap h)
      ((decomposition_second_component T.boundary T.ideal).comap h) :=
    hG.h_torsion_prop T hT Y q h hq hT' (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal) hsplit
  exact unique_pair_from_relation hG (T.pullback_structure Y q h) hT'
    ((decomposition_first_component T.boundary T.ideal).comap h)
    ((decomposition_second_component T.boundary T.ideal).comap h) pullback_pos_def_instance

theorem ideal_top_comap_smooth_base_change (hG : boundary_pair_structure.{u}) (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.stratum_inclusion = q)
    (hT' : (T.pullback_structure Y q h).good_hypotheses) :
    decomposition_first_component (T.pullback_structure Y q h).boundary (T.pullback_structure Y q h).ideal =
      (decomposition_first_component T.boundary T.ideal).comap h := by
  have h0 : factorization_with_support_condition T.boundary T.ideal (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal) :=
    hG.boundary_ideal_decomposition_exists T hT
  have h1 : factorization_with_support_condition (T.pullback_structure Y q h).boundary (T.pullback_structure Y q h).ideal
      ((decomposition_first_component T.boundary T.ideal).comap h)
      ((decomposition_second_component T.boundary T.ideal).comap h) :=
    hG.h_torsion_prop T hT Y q h hq hT'
      (decomposition_first_component T.boundary T.ideal) (decomposition_second_component T.boundary T.ideal) h0
  exact hG.boundary_ideal_decomposition_M_unique (T.pullback_structure Y q h) hT'
    ((decomposition_first_component T.boundary T.ideal).comap h)
    ((decomposition_second_component T.boundary T.ideal).comap h) h1

theorem ideal_extended_boundary_comap_smooth (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.stratum_inclusion = q)
    (hT' : (T.pullback_structure Y q h).good_hypotheses) (E' : List Y.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
    (hT'' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses) :
    decomposition_second_component E' (T.ideal.comap h) = (decomposition_second_component T.boundary T.ideal).comap h := by
  have h0 : factorization_with_support_condition T.boundary T.ideal (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal) :=
    hG.boundary_ideal_decomposition_exists T hT
  have h1 : factorization_with_support_condition (T.pullback_structure Y q h).boundary (T.pullback_structure Y q h).ideal
      ((decomposition_first_component T.boundary T.ideal).comap h)
      ((decomposition_second_component T.boundary T.ideal).comap h) :=
    hG.h_torsion_prop T hT Y q h hq hT'
      (decomposition_first_component T.boundary T.ideal) (decomposition_second_component T.boundary T.ideal) h0
  have h2 : decomposition_second_component (T.pullback_structure Y q h).boundary (T.pullback_structure Y q h).ideal
      = (decomposition_second_component T.boundary T.ideal).comap h :=
    unique_pair_from_relation hG (T.pullback_structure Y q h) hT'
      ((decomposition_first_component T.boundary T.ideal).comap h)
      ((decomposition_second_component T.boundary T.ideal).comap h) h1
  have h3 : decomposition_second_component E' (T.ideal.comap h)
      = decomposition_second_component (T.pullback_structure Y q h).boundary (T.pullback_structure Y q h).ideal :=
    ideal_invariance_under_boundary_extension hG (T.pullback_structure Y q h) hT' E' hE hT''
  exact h3.trans h2

theorem ideal_top_extended_boundary_comap_smooth (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.stratum_inclusion = q)
    (hT' : (T.pullback_structure Y q h).good_hypotheses) (E' : List Y.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
    (hT'' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses) :
    decomposition_first_component E' (T.ideal.comap h) = (decomposition_first_component T.boundary T.ideal).comap h := by
  have h1 := hG.ideal_invariance_under_boundary_extension_top (T.pullback_structure Y q h) hT' E' hE hT''
  have h2 := hG.ideal_top_comap_smooth_base_change T hT Y q h hq hT'
  exact h1.trans h2

theorem ideal_comap_fiber_specialization (hG : boundary_pair_structure.{u}) (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.base_change_along_field_ext L f).good_hypotheses) :
    decomposition_second_component (T.base_change_along_field_ext L f).boundary (T.base_change_along_field_ext L f).ideal =
      (decomposition_second_component T.boundary T.ideal).comap
        (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) := by
  have hsplit : factorization_with_support_condition T.boundary T.ideal (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal) := hG.boundary_ideal_decomposition_exists T hT
  have hbc := hG.torsion_good_hypotheses_2 T hT L f hT' (decomposition_first_component T.boundary T.ideal)
    (decomposition_second_component T.boundary T.ideal) hsplit
  exact unique_pair_from_relation hG (T.base_change_along_field_ext L f) hT' _ _ hbc

theorem ideal_top_comap_fiber_specialization (hG : boundary_pair_structure.{u}) (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.base_change_along_field_ext L f).good_hypotheses) :
    decomposition_first_component (T.base_change_along_field_ext L f).boundary (T.base_change_along_field_ext L f).ideal =
      (decomposition_first_component T.boundary T.ideal).comap
        (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) := by
  have h0 : factorization_with_support_condition T.boundary T.ideal (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal) :=
    hG.boundary_ideal_decomposition_exists T hT
  have h1 : factorization_with_support_condition (T.base_change_along_field_ext L f).boundary (T.base_change_along_field_ext L f).ideal
      ((decomposition_first_component T.boundary T.ideal).comap
        (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
      ((decomposition_second_component T.boundary T.ideal).comap
        (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))) :=
    hG.torsion_good_hypotheses_2 T hT L f hT' (decomposition_first_component T.boundary T.ideal)
      (decomposition_second_component T.boundary T.ideal) h0
  exact hG.boundary_ideal_decomposition_M_unique (T.base_change_along_field_ext L f) hT'
    ((decomposition_first_component T.boundary T.ideal).comap
      (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
    ((decomposition_second_component T.boundary T.ideal).comap
      (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))) h1

theorem ideal_extended_boundary_comap_fiber (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.base_change_along_field_ext L f).good_hypotheses)
    (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E')
    (hT'' : ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses) :
    decomposition_second_component E'
        (T.ideal.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))) =
      (decomposition_second_component T.boundary T.ideal).comap
        (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) := by
  have h1 := hG.ideal_invariance_under_boundary_extension (T.base_change_along_field_ext L f) hT' E' hE hT''
  have h2 := hG.ideal_comap_fiber_specialization T hT L f hT'
  exact h1.trans h2

theorem ideal_top_extended_boundary_comap_fiber (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.base_change_along_field_ext L f).good_hypotheses)
    (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E')
    (hT'' : ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses) :
    decomposition_first_component E'
        (T.ideal.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))) =
      (decomposition_first_component T.boundary T.ideal).comap
        (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) := by
  have h1 := hG.ideal_invariance_under_boundary_extension_top (T.base_change_along_field_ext L f) hT' E' hE hT''
  have h2 := hG.ideal_top_comap_fiber_specialization T hT L f hT'
  exact h1.trans h2

end boundary_pair_structure

end ideal_sheaf_smooth_resolution

end
