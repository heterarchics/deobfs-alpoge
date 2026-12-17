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
import Background.irreducible_decomp_ideal_sheaf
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

def reconstruct_triple_data (T : torsion_data.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) : torsion_data.{u} where
  base := T.base
  instField := inferInstance
  scheme := X'
  stratum_inclusion := q
  ideal := I'
  mult := T.mult
  boundary := extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary

theorem reconstruct_base_proj (T : torsion_data.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (reconstruct_triple_data T π q I').base = T.base := rfl

@[simp] theorem reconstruct_scheme_proj (T : torsion_data.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (reconstruct_triple_data T π q I').scheme = X' := rfl

theorem reconstruct_map_proj (T : torsion_data.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (reconstruct_triple_data T π q I').stratum_inclusion = q := rfl

@[simp] theorem reconstruct_ideal_proj (T : torsion_data.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (reconstruct_triple_data T π q I').ideal = I' := rfl

@[simp] theorem reconstruct_mult_proj (T : torsion_data.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (reconstruct_triple_data T π q I').mult = T.mult := rfl

@[simp] theorem reconstruct_boundary_proj (T : torsion_data.{u}) {X' : Scheme.{u}}
    (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (reconstruct_triple_data T π q I').boundary =
      extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary := rfl

theorem ideal_stalk_eq_under_conditions (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : normalized_blowup π (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (refined_ideal_sheaf T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (x' : ↥X')
    (hx' : x' ∉ (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).support) :
    ideal_sheaf_order I' x' = ideal_sheaf_order T.ideal (π x') := by
  have hE : ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)
      = (refined_ideal_sheaf T.ideal T.mult T.boundary).comap π := by
    rw [ideal_sheaf_data_comap_eq]
  have hx2 : x' ∉ ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap π).support := by
    rw [← hE]
    exact hx'
  have htop : stalk_ideal ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap π) x' = ⊤ := by
    by_contra kernel_nonzero
    exact hx2 ((mem_support_iff_stalk_ne_top _ _).2 kernel_nonzero)
  have hst : stalk_ideal (T.ideal.comap π) x' = stalk_ideal I' x' := by
    rw [← hI', stalk_map_mul, stalk_map_pow, htop, ← Ideal.one_eq_top, one_pow, one_mul]
  exact (multiplicity_depends_on_stalk_ideal hst).symm.trans
    (h_boundary_class.field_cond T hT.valid X' π
      (refined_ideal_sheaf T.ideal T.mult T.boundary) hπ x' hx' T.ideal)

theorem ideal_section_eq_image_under_conditions (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (_h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : normalized_blowup π (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (refined_ideal_sheaf T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    {J : Finset (Fin T.boundary.length)} {C' : Set ↥X'}
    (hC' : C' ∈ maximal_irreducible_components
      (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
      (J.image (extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)))
    (hoff : (sets_are_irreducible hC').genericPoint ∉
      (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).support) :
    irreducible_set_invariant I' C' = irreducible_set_invariant T.ideal (⇑π '' C') := by
  have hgen : IsGenericPoint (sets_are_irreducible hC').genericPoint C' :=
    sets_have_generic_point hC'
  have h_irreducible_6 : IsIrreducible (⇑π '' C') :=
    (sets_are_irreducible hC').image _ π.continuous.continuousOn
  have h_closure_image : closure (⇑π '' C')
      = closure ({π (sets_are_irreducible hC').genericPoint} : Set ↥T.scheme) :=
    continuous_generic_point_closure_image (f := ⇑π) π.continuous hgen
  have h2 : irreducible_set_invariant T.ideal (⇑π '' C')
      = ideal_sheaf_order T.ideal (π (sets_are_irreducible hC').genericPoint) := by
    rw [ideal_val_eq_generic_point T.ideal h_irreducible_6]
    have h3 : closure ({h_irreducible_6.genericPoint} : Set ↥T.scheme)
        = closure ({π (sets_are_irreducible hC').genericPoint} : Set ↥T.scheme) := by
      rw [← h_closure_image]
      simp
    rw [(inseparable_iff_closure_eq.mpr h3).eq]
  rw [ideal_val_from_irreducible_decomp I' hC', h2]
  exact ideal_stalk_eq_under_conditions h_boundary_class hT π hπ I' hI' _ hoff

private theorem get_indexed_boundary_pullback {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (extend_ideal_sheaf_list π Z L).get (extend_ideal_sheaf_list_index_cast π Z L j) = ideal_sheaf_data_ker_of_morphism π Z (L.get j) := by
  have hlt : ((extend_ideal_sheaf_list_index_cast π Z L j : Fin (extend_ideal_sheaf_list π Z L).length) : ℕ)
      < (L.map (ideal_sheaf_data_ker_of_morphism π Z)).length := by
    rw [extend_ideal_sheaf_list_index_cast_val]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left hlt]
  exact List.getElem_map _

private theorem get_last_indexed_boundary_pullback {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (extend_ideal_sheaf_list π Z L).get (last_index_in_extended_list π Z L) = ideal_sheaf_data_comap π Z := by
  have independent_on_Z : (L.map (ideal_sheaf_data_ker_of_morphism π Z)).length
      ≤ ((last_index_in_extended_list π Z L : Fin (extend_ideal_sheaf_list π Z L).length) : ℕ) := by
    rw [last_index_nat_eq_length]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right independent_on_Z]
  simp [last_index_nat_eq_length]

private theorem boundary_index_map_injective {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (extend_ideal_sheaf_list_index_cast π Z L) := by
  intro i j hij
  have boolean_component_weight : ((extend_ideal_sheaf_list_index_cast π Z L i : Fin (extend_ideal_sheaf_list π Z L).length) : ℕ)
      = ((extend_ideal_sheaf_list_index_cast π Z L j : Fin (extend_ideal_sheaf_list π Z L).length) : ℕ) := by rw [hij]
  rw [extend_ideal_sheaf_list_index_cast_val, extend_ideal_sheaf_list_index_cast_val] at boolean_component_weight
  exact Fin.val_injective boolean_component_weight

private theorem boundary_index_cases {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (i : Fin (extend_ideal_sheaf_list π Z L).length) :
    i = last_index_in_extended_list π Z L ∨ ∃ j : Fin L.length, extend_ideal_sheaf_list_index_cast π Z L j = i := by
  have hlen := extend_ideal_sheaf_list_length π Z L
  have hi : (i : ℕ) < (extend_ideal_sheaf_list π Z L).length := i.isLt
  have hlt : (i : ℕ) < L.length + 1 := by omega
  rcases Nat.lt_or_ge (i : ℕ) L.length with hj | hj
  · exact Or.inr ⟨⟨(i : ℕ), hj⟩, Fin.val_injective (by rw [extend_ideal_sheaf_list_index_cast_val])⟩
  · refine Or.inl (Fin.val_injective ?_)
    rw [last_index_nat_eq_length]
    omega

private theorem reindex_image_erase_special_index {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (extend_ideal_sheaf_list π Z L).length))
    (hnew : last_index_in_extended_list π Z L ∉ J') :
    (filter_indices_via_embedding π Z L J').image (extend_ideal_sheaf_list_index_cast π Z L) = J' := by
  classical
  ext i
  simp only [Finset.mem_image, mem_filter_indices_iff_ideal_sheaf_smooth_resolution_2]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    rcases boundary_index_cases π Z L i with rfl | ⟨j, rfl⟩
    · exact absurd hi hnew
    · exact ⟨j, hi, rfl⟩

private theorem boundary_finset_card_eq_when_excludes_last {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (extend_ideal_sheaf_list π Z L).length)) (hnew : last_index_in_extended_list π Z L ∉ J') :
    (filter_indices_via_embedding π Z L J').card = J'.card := by
  classical
  have h1 := Finset.card_image_of_injective (filter_indices_via_embedding π Z L J') (boundary_index_map_injective π Z L)
  rw [reindex_image_erase_special_index π Z L J' hnew] at h1
  exact h1.symm

private theorem boundary_finset_card_succ_when_includes_last {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (extend_ideal_sheaf_list π Z L).length)) (hnew : last_index_in_extended_list π Z L ∈ J') :
    (filter_indices_via_embedding π Z L J').card + 1 = J'.card := by
  classical
  have h_zero_locus_prop : (filter_indices_via_embedding π Z L J').image (extend_ideal_sheaf_list_index_cast π Z L) = J'.erase (last_index_in_extended_list π Z L) := by
    ext i
    simp only [Finset.mem_image, mem_filter_indices_iff_ideal_sheaf_smooth_resolution_2, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hj⟩
      intro hc
      have complex_sign_to_zmod2 : ((extend_ideal_sheaf_list_index_cast π Z L j : Fin (extend_ideal_sheaf_list π Z L).length) : ℕ)
          = ((last_index_in_extended_list π Z L : Fin (extend_ideal_sheaf_list π Z L).length) : ℕ) := by rw [hc]
      rw [extend_ideal_sheaf_list_index_cast_val, last_index_nat_eq_length] at complex_sign_to_zmod2
      exact absurd complex_sign_to_zmod2 (Nat.ne_of_lt j.isLt)
    · rintro ⟨kernel_nonzero, hi⟩
      rcases boundary_index_cases π Z L i with rfl | ⟨j, rfl⟩
      · exact absurd rfl kernel_nonzero
      · exact ⟨j, hi, rfl⟩
  have h1 := Finset.card_image_of_injective (filter_indices_via_embedding π Z L J') (boundary_index_map_injective π Z L)
  rw [h_zero_locus_prop, Finset.card_erase_of_mem hnew] at h1
  have h2 : 1 ≤ J'.card := Finset.card_pos.2 ⟨_, hnew⟩
  omega

private theorem boundary_multiplicity_decomposition (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hq : AlgebraicGeometry.Smooth q)
    (hπ : normalized_blowup π (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (i : Fin T.boundary.length) (x' : ↥X') :
    ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
        ((↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme) ∩
            (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
      ideal_sheaf_order ((T.boundary.get i).comap π) x'
        = ideal_sheaf_order (ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
          + (ε : ℕ∞) *
            ideal_sheaf_order (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)) x' := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hq
  have h_residual_in_adjoin : T.boundary.get i ∈ T.boundary := by simp
  obtain ⟨U', ε, neighborhood_exist, h_bound_52, h_11, h_log_factorial_bound⟩ :=
    h_boundary_class.h_boundary_2 T hT.valid (refined_ideal_sheaf T.ideal T.mult T.boundary)
      (ideal_sheaf_subscheme_is_smooth h_boundary_class hT h) (smoothness_property_of_ideal_sheaf h_boundary_class hT h) X' π hπ
      (T.boundary.get i) h_residual_in_adjoin x'
  refine ⟨ε, h_bound_52, h_11, ?_⟩
  have : AlgebraicGeometry.Smooth U'.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U'.ι ≫ q) := inferInstance
  have e1 : ideal_sheaf_order (((T.boundary.get i).comap π).comap U'.ι) ⟨x', neighborhood_exist⟩
      = ideal_sheaf_order ((T.boundary.get i).comap π) x' :=
    smooth_comap_ideal_sheaf_stalk_eq T.base q U'.ι ((T.boundary.get i).comap π) ⟨x', neighborhood_exist⟩
  have e2 : ideal_sheaf_order ((ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι) ⟨x', neighborhood_exist⟩
      = ideal_sheaf_order (ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
          (T.boundary.get i)) x' :=
    smooth_comap_ideal_sheaf_stalk_eq T.base q U'.ι
      (ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary) (T.boundary.get i))
      ⟨x', neighborhood_exist⟩
  have eval_rename_sum_inr_eq_aeval_map : ideal_sheaf_order ((ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).comap U'.ι)
        ⟨x', neighborhood_exist⟩
      = ideal_sheaf_order (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)) x' :=
    smooth_comap_ideal_sheaf_stalk_eq T.base q U'.ι
      (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)) ⟨x', neighborhood_exist⟩
  have hmul := order_function_additive T.base (U'.ι ≫ q)
      ((ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι)
      (((ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
      ⟨x', neighborhood_exist⟩
  have house_pow_le_pow_house := order_function_power T.base (U'.ι ≫ q)
      ((ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).comap U'.ι) ε
      ⟨x', neighborhood_exist⟩
  have h4 : ideal_sheaf_order (((ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).comap U'.ι)
        ^ ε) ⟨x', neighborhood_exist⟩
      = (ε : ℕ∞) *
        ideal_sheaf_order (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)) x' :=
    house_pow_le_pow_house.trans (congrArg (fun z : ℕ∞ => (ε : ℕ∞) * z) eval_rename_sum_inr_eq_aeval_map)
  calc ideal_sheaf_order ((T.boundary.get i).comap π) x'
      = ideal_sheaf_order (((T.boundary.get i).comap π).comap U'.ι) ⟨x', neighborhood_exist⟩ := e1.symm
    _ = ideal_sheaf_order ((ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι *
          ((ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
          ⟨x', neighborhood_exist⟩ := by rw [h_log_factorial_bound]
    _ = ideal_sheaf_order ((ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι) ⟨x', neighborhood_exist⟩
        + ideal_sheaf_order (((ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).comap U'.ι)
            ^ ε) ⟨x', neighborhood_exist⟩ := hmul
    _ = ideal_sheaf_order (ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
        + (ε : ℕ∞) *
          ideal_sheaf_order (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)) x' := by
        rw [e2, h4]

private theorem ideal_sheaf_foldr_comap_commutes {X Y : Scheme.{u}} (f : Y ⟶ X) (l : List X.IdealSheafData) :
    (l.foldr (· * ·) ⊤).comap f = (l.map (fun A => A.comap f)).foldr (· * ·) ⊤ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.foldr_cons, List.map_cons,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, ih]

theorem multiplicity_additive_formula (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : normalized_blowup π (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (refined_ideal_sheaf T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : ideal_sheaf_list_equivalence.valid_triple (reconstruct_triple_data T π q I'))
    {J' : Finset (Fin (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
      T.boundary).length)}
    (hJ' : last_index_in_extended_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ maximal_irreducible_components
      (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) J')
    (U : T.scheme.Opens)
    (hU : π (sets_are_irreducible hC').genericPoint ∈ U)
    (a : Fin T.boundary.length → ℕ)
    (h_nat_degree_bound : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    {C₀ : Set ↥T.scheme}
    (hC₀ : C₀ ∈ valid_cover_set T.ideal T.mult T.boundary)
    (h_nilpotent : π (sets_are_irreducible hC').genericPoint ∈ C₀) :
    irreducible_set_invariant I' C' + (T.mult : ℕ∞) =
      ((∑ i ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + irreducible_set_invariant T.ideal C₀ := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hC'' : C' ∈ maximal_irreducible_components (reconstruct_triple_data T π q I').boundary J' := hC'
  have h_irred_comp_iff : ∀ i : Fin (extend_ideal_sheaf_list π
      (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary).length,
      ((sets_are_irreducible hC').genericPoint ∈
        ((extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => generic_point_in_boundary_support_iff h_boundary_class hT' hC'' i
  have h_eval_in_a : (sets_are_irreducible hC').genericPoint ∈
      (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).support := by
    have hx := (h_irred_comp_iff (last_index_in_extended_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)).2 hJ'
    rwa [get_last_indexed_boundary_pullback] at hx
  have h_ideal_sheaf_comap_4 : ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)
      ∈ (reconstruct_triple_data T π q I').boundary := by
    simp only [reconstruct_boundary_proj]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have h_ideal_sheaf_order_3 : ideal_sheaf_order (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary))
      (sets_are_irreducible hC').genericPoint = 1 :=
    h_boundary_class.boundary_divisor_value_one (reconstruct_triple_data T π q I') hT'.valid
      (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)) h_ideal_sheaf_comap_4
      (sets_are_irreducible hC').genericPoint h_eval_in_a
  have ideal_sheaf_order_2 : ideal_sheaf_order ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap π)
      (sets_are_irreducible hC').genericPoint = 1 := by
    rw [← ideal_sheaf_data_comap_eq]
    exact h_ideal_sheaf_order_3
  have h3 : ideal_sheaf_order (T.ideal.comap π) (sets_are_irreducible hC').genericPoint
      = (T.mult : ℕ∞) + ideal_sheaf_order I' (sets_are_irreducible hC').genericPoint := by
    rw [← hI', order_function_additive T.base q, order_function_power T.base q, ideal_sheaf_order_2, mul_one]
  have h_z_eq_eval : ∀ i ∈ optimal_index_set T.ideal T.mult T.boundary,
      (↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme)
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
    intro i hi
    rw [support_equals_target_locus h_boundary_class hT h, target_equals_union_of_valid_covers]
    rintro y ⟨C, h_image_in_r, h_c_exists⟩
    exact (boundary_support_iff_index_in_J h_boundary_class hT
      (valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary h_image_in_r) i).2 hi h_c_exists
  have h_boundary_opens : ∀ (i : Fin T.boundary.length) (V : T.scheme.Opens),
      π (sets_are_irreducible hC').genericPoint ∈ V →
      ((↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme)
          ∩ (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) →
      i ∈ optimal_index_set T.ideal T.mult T.boundary := by
    intro i V hs_witness h_mem_nhds_2
    have h_in_minimal_prime : C₀ ∈ maximal_irreducible_components T.boundary (optimal_index_set T.ideal T.mult T.boundary) :=
      valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary hC₀
    have irreducible_proof : IsIrreducible C₀ := sets_are_irreducible h_in_minimal_prime
    have h_c0_subset_support : C₀ ⊆ (↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
      rw [support_equals_target_locus h_boundary_class hT h, target_equals_union_of_valid_covers]
      intro y hy
      exact ⟨C₀, hC₀, hy⟩
    have hclosed : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      (T.boundary.get i).support.2
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure (C₀ ∩ (V : Set ↥T.scheme))
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      closure_minimal (fun z hz => h_mem_nhds_2 ⟨h_c0_subset_support hz.1, hz.2⟩) hclosed
    have h_ball_subset_4 : C₀ ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
      intro y hy
      refine nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ?_
      rw [mem_closure_iff]
      intro W hW hy_witness
      obtain ⟨z, hzC, h_witness_62, hzV⟩ :=
        irreducible_proof.2 W (V : Set ↥T.scheme) hW V.isOpen ⟨y, hy, hy_witness⟩
          ⟨π (sets_are_irreducible hC').genericPoint, h_nilpotent, hs_witness⟩
      exact ⟨z, h_witness_62, hzC, hzV⟩
    exact (boundary_support_iff_index_in_J h_boundary_class hT h_in_minimal_prime i).1 h_ball_subset_4
  have h_mem_closed_ball : (sets_are_irreducible hC').genericPoint ∈ π ⁻¹ᵁ U := hU
  have ideal_sheaf_data_prop : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap (π ∣_ U) = (A.comap π).comap (π ⁻¹ᵁ U).ι := by
    intro A
    have h1 : A.comap ((π ∣_ U) ≫ U.ι) = A.comap ((π ⁻¹ᵁ U).ι ≫ π) := by
      rw [morphismRestrict_ι]
    simpa only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp] using h1
  have monic_preserved : (T.ideal.comap π).comap (π ⁻¹ᵁ U).ι
      = (List.ofFn fun i : Fin T.boundary.length =>
          ((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i).foldr (· * ·) ⊤ := by
    rw [← ideal_sheaf_data_prop T.ideal, h_nat_degree_bound, ideal_sheaf_foldr_comap_commutes]
    congr 1
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ideal_sheaf_data_prop]
  have : AlgebraicGeometry.Smooth (π ⁻¹ᵁ U).ι := inferInstance
  have : AlgebraicGeometry.Smooth ((π ⁻¹ᵁ U).ι ≫ q) := inferInstance
  have e0 : ideal_sheaf_order ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(sets_are_irreducible hC').genericPoint, h_mem_closed_ball⟩
      = ideal_sheaf_order (T.ideal.comap π) (sets_are_irreducible hC').genericPoint :=
    smooth_comap_ideal_sheaf_stalk_eq T.base q (π ⁻¹ᵁ U).ι (T.ideal.comap π)
      ⟨(sets_are_irreducible hC').genericPoint, h_mem_closed_ball⟩
  have h_boundary_index : ∀ i : Fin T.boundary.length,
      ideal_sheaf_order (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι)
          ⟨(sets_are_irreducible hC').genericPoint, h_mem_closed_ball⟩
        = ideal_sheaf_order ((T.boundary.get i).comap π)
            (sets_are_irreducible hC').genericPoint :=
    fun i => smooth_comap_ideal_sheaf_stalk_eq T.base q (π ⁻¹ᵁ U).ι ((T.boundary.get i).comap π)
      ⟨(sets_are_irreducible hC').genericPoint, h_mem_closed_ball⟩
  have e2 : ideal_sheaf_order ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(sets_are_irreducible hC').genericPoint, h_mem_closed_ball⟩
      = ∑ i : Fin T.boundary.length,
          ideal_sheaf_order (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
            ⟨(sets_are_irreducible hC').genericPoint, h_mem_closed_ball⟩ := by
    rw [monic_preserved, ideal_val_sum_smooth T.base ((π ⁻¹ᵁ U).ι ≫ q)
      ⟨(sets_are_irreducible hC').genericPoint, h_mem_closed_ball⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have eval_rename_sum_inr_eq_aeval_map : ∀ i : Fin T.boundary.length,
      ideal_sheaf_order (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
          ⟨(sets_are_irreducible hC').genericPoint, h_mem_closed_ball⟩
        = (a i : ℕ∞) * ideal_sheaf_order ((T.boundary.get i).comap π)
            (sets_are_irreducible hC').genericPoint := by
    intro i
    have hp := order_function_power T.base ((π ⁻¹ᵁ U).ι ≫ q)
      (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι) (a i)
      ⟨(sets_are_irreducible hC').genericPoint, h_mem_closed_ball⟩
    exact hp.trans (congrArg (fun z : ℕ∞ => (a i : ℕ∞) * z) (h_boundary_index i))
  have h1 : ideal_sheaf_order (T.ideal.comap π) (sets_are_irreducible hC').genericPoint
      = ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
          ideal_sheaf_order ((T.boundary.get i).comap π)
            (sets_are_irreducible hC').genericPoint := by
    rw [← e0, e2]
    exact Finset.sum_congr rfl fun i _ => eval_rename_sum_inr_eq_aeval_map i
  have open_immersion_iso : ∀ i : Fin T.boundary.length,
      ideal_sheaf_order ((T.boundary.get i).comap π)
          (sets_are_irreducible hC').genericPoint
        = (((if extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ optimal_index_set T.ideal T.mult T.boundary then 1 else 0) : ℕ) : ℕ∞) := by
    intro i
    obtain ⟨ε, h_bound_52, h_11, h_log_factorial_bound⟩ :=
      boundary_multiplicity_decomposition h_boundary_class hT h π q hT'.valid.smooth hπ i
        (sets_are_irreducible hC').genericPoint
    have h_sheaf_kernel : ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        (T.boundary.get i) ∈ (reconstruct_triple_data T π q I').boundary := by
      simp only [reconstruct_boundary_proj]
      exact List.mem_append_left _
        (List.mem_map_of_mem
          (f := ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)) (by simp))
    have hstrict : ideal_sheaf_order (ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
          (T.boundary.get i)) (sets_are_irreducible hC').genericPoint
        = ((if extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0 : ℕ) : ℕ∞) := by
      by_cases hi : extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i ∈ J'
      · have hmem := (h_irred_comp_iff
          (extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i)).2 hi
        rw [get_indexed_boundary_pullback] at hmem
        have house_one_le_one_house_function_and_theta_polynomials : ideal_sheaf_order (ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
            (T.boundary.get i)) (sets_are_irreducible hC').genericPoint = 1 :=
          h_boundary_class.boundary_divisor_value_one (reconstruct_triple_data T π q I') hT'.valid _ h_sheaf_kernel _ hmem
        rw [house_one_le_one_house_function_and_theta_polynomials]
        simp [hi]
      · have hnot : (sets_are_irreducible hC').genericPoint ∉
            (ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
              (T.boundary.get i)).support := by
          intro hc
          refine hi ((h_irred_comp_iff
            (extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i)).1 ?_)
          rw [get_indexed_boundary_pullback]
          exact hc
        rw [(multiplicity_zero_iff_not_support _ _).2 hnot]
        simp [hi]
    have epsilon_def : ε = (if i ∈ optimal_index_set T.ideal T.mult T.boundary then 1 else 0) := by
      by_cases hi : i ∈ optimal_index_set T.ideal T.mult T.boundary
      · rw [if_pos hi]
        exact h_11.2 ⟨⊤, trivial, fun y hy => h_z_eq_eval i hi hy.1⟩
      · rw [if_neg hi]
        rcases h_bound_52 with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨V, hs_witness, h_mem_nhds_2⟩ := h_11.1 h1
          exact hi (h_boundary_opens i V hs_witness h_mem_nhds_2)
    rw [h_log_factorial_bound, hstrict, h_ideal_sheaf_order_3, mul_one, epsilon_def, Nat.cast_add]
  have hA : ∑ i : Fin T.boundary.length,
      a i * ((if extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i ∈ J'
        then 1 else 0 : ℕ))
      = ∑ i ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J', a i := by
    simp [filter_indices_via_embedding, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  have hB : ∑ i : Fin T.boundary.length,
      a i * ((if i ∈ optimal_index_set T.ideal T.mult T.boundary then 1 else 0 : ℕ))
      = ∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j := by
    simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
  have logHeight_nat_bound : ∑ i : Fin T.boundary.length,
      a i * ((if extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i ∈ J'
          then 1 else 0)
        + (if i ∈ optimal_index_set T.ideal T.mult T.boundary then 1 else 0))
      = (∑ i ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J', a i)
        + ∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j := by
    calc ∑ i : Fin T.boundary.length,
        a i * ((if extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0)
          + (if i ∈ optimal_index_set T.ideal T.mult T.boundary then 1 else 0))
        = ∑ i : Fin T.boundary.length,
            (a i * (if extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
              + a i * (if i ∈ optimal_index_set T.ideal T.mult T.boundary then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => mul_add _ _ _
      _ = (∑ i : Fin T.boundary.length,
            a i * (if extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0))
          + ∑ i : Fin T.boundary.length,
            a i * (if i ∈ optimal_index_set T.ideal T.mult T.boundary then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J', a i)
          + ∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j := by rw [hA, hB]
  have h_irred_invariant : irreducible_set_invariant T.ideal C₀
      = ((∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    boundary_component_multiplicity_eq_sum h_boundary_class hT
      (valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary hC₀) h_nilpotent U hU a h_nat_degree_bound
  have h_sum_eq_7 : ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
        ideal_sheaf_order ((T.boundary.get i).comap π)
          (sets_are_irreducible hC').genericPoint
      = ((∑ i : Fin T.boundary.length,
          a i * ((if extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ optimal_index_set T.ideal T.mult T.boundary then 1 else 0)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [open_immersion_iso i, Nat.cast_mul]
  have key : (T.mult : ℕ∞) + ideal_sheaf_order I' (sets_are_irreducible hC').genericPoint
      = ((∑ i ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + ((∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
    rw [← h3, h1, h_sum_eq_7, logHeight_nat_bound, Nat.cast_add]
  rw [ideal_val_from_irreducible_decomp I' hC', h_irred_invariant,
    add_comm (ideal_sheaf_order I' (sets_are_irreducible hC').genericPoint) ((T.mult : ℕ∞))]
  exact key

private theorem last_index_not_in_boundary_finset (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : normalized_blowup π (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (refined_ideal_sheaf T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : ideal_sheaf_list_equivalence.valid_triple (reconstruct_triple_data T π q I'))
    (hr : minimal_cover_size I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
      = minimal_cover_size T.ideal T.mult T.boundary)
    (boolean_component_weight : max_invariant_at_min_size I' T.mult
                              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
      = max_invariant_at_min_size T.ideal T.mult T.boundary)
    {J' : Finset (Fin (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
      T.boundary).length)}
    {C' : Set ↥X'}
    (h_valid_cover : valid_cover_condition I' T.mult
      (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
      (minimal_cover_size I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)) J' C')
    (h_irred_invariant_3 : irreducible_set_invariant I' C'
      = max_invariant_at_min_size I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)) :
    last_index_in_extended_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary ∉ J' := by
  classical
  intro hnew
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have h_maximal_irred : C' ∈ maximal_irreducible_components
      (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) J' := by
    have hc := h_valid_cover
    unfold valid_cover_condition at hc
    tauto
  have hC'' : C' ∈ maximal_irreducible_components (reconstruct_triple_data T π q I').boundary J' := h_maximal_irred
  have h_irred_comp_iff : ∀ i : Fin (extend_ideal_sheaf_list π
      (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary).length,
      ((sets_are_irreducible h_maximal_irred).genericPoint ∈
        ((extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => generic_point_in_boundary_support_iff h_boundary_class hT' hC'' i
  have h_eval_in_a : (sets_are_irreducible h_maximal_irred).genericPoint ∈
      (ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).support := by
    have hx := (h_irred_comp_iff (last_index_in_extended_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)).2 hnew
    rwa [get_last_indexed_boundary_pullback] at hx
  have z_in_weight_le_submodule : (sets_are_irreducible h_maximal_irred).genericPoint ∈
      ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap π).support := by
    rw [← ideal_sheaf_data_comap_eq]
    exact h_eval_in_a
  have generic_point_mem : π (sets_are_irreducible h_maximal_irred).genericPoint ∈
      (refined_ideal_sheaf T.ideal T.mult T.boundary).support :=
    (AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff ..).mp z_in_weight_le_submodule
  have generic_point_in_image : π (sets_are_irreducible h_maximal_irred).genericPoint ∈
      (↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme) := generic_point_mem
  have hcos : π (sets_are_irreducible h_maximal_irred).genericPoint ∈
      ideal_sheaf_vanishing_set T.ideal T.mult := support_subset_of_nonzero_boundary h_boundary_class hT h generic_point_in_image
  obtain ⟨U, hU, a, h_nat_degree_bound⟩ := hT.boundary_condition_2 _ hcos
  have pi_generic_point : π (sets_are_irreducible h_maximal_irred).genericPoint ∈
      optimal_cover_union T.ideal T.mult T.boundary := by
    rw [← support_equals_target_locus h_boundary_class hT h]
    exact generic_point_in_image
  rw [target_equals_union_of_valid_covers] at pi_generic_point
  obtain ⟨C₀, hC₀, h_nilpotent⟩ := Set.mem_sUnion.1 pi_generic_point
  have h_mult_formula := multiplicity_additive_formula h_boundary_class hT h π q hπ I' hI' hT'
    hnew h_maximal_irred U hU a h_nat_degree_bound hC₀ h_nilpotent
  have cons_le_sum_pairs : irreducible_set_invariant T.ideal C₀ = max_invariant_at_min_size T.ideal T.mult T.boundary :=
    ((mem_valid_cover_set_iff T.ideal T.mult T.boundary C₀).1 hC₀).2
  have hvU : irreducible_set_invariant I' C' = max_invariant_at_min_size T.ideal T.mult T.boundary := by rw [h_irred_invariant_3, boolean_component_weight]
  rw [hvU, cons_le_sum_pairs] at h_mult_formula
  have valuation_lt_one_iff_2 : max_invariant_at_min_size T.ideal T.mult T.boundary < ⊤ := (max_multiplicity_properties h_boundary_class hT h).2.2.2
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt valuation_lt_one_iff_2)
  rw [← hN] at h_mult_formula
  have h_sum_2 : N + T.mult
      = (∑ i ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J', a i) + N := by
    exact_mod_cast h_mult_formula
  have weighted_sum_eq_2 : (∑ i ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J', a i)
      = T.mult := by omega
  have floor_log_pos : 1 ≤ T.mult := hT.valid.one_le_mult
  have h_claim_6 :
      1 ≤ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card := by
    rcases Finset.eq_empty_or_nonempty
        (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J') with he | kernel_nonzero
    · exfalso
      rw [he, Finset.sum_empty] at weighted_sum_eq_2
      omega
    · exact Finset.card_pos.2 kernel_nonzero
  have log_height_division_bound : ∀ j ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J',
      π (sets_are_irreducible h_maximal_irred).genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    have hj' : extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary j ∈ J' :=
      (mem_filter_indices_iff_ideal_sheaf_smooth_resolution_2 π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J' j).1 hj
    have hmem := (h_irred_comp_iff
      (extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary j)).2 hj'
    rw [get_indexed_boundary_pullback] at hmem
    obtain ⟨ε, h_bound_52, h_11, h_log_factorial_bound⟩ :=
      boundary_multiplicity_decomposition h_boundary_class hT h π q hT'.valid.smooth hπ j
        (sets_are_irreducible h_maximal_irred).genericPoint
    have h1 : (1 : ℕ∞) ≤ ideal_sheaf_order (ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        (T.boundary.get j)) (sets_are_irreducible h_maximal_irred).genericPoint :=
      (multiplicity_pos_iff_support _ _).2 hmem
    have h2 : (1 : ℕ∞) ≤ ideal_sheaf_order ((T.boundary.get j).comap π)
        (sets_are_irreducible h_maximal_irred).genericPoint := by
      rw [h_log_factorial_bound]
      exact le_trans h1 le_self_add
    have h3 : (sets_are_irreducible h_maximal_irred).genericPoint ∈
        ((T.boundary.get j).comap π).support :=
      (multiplicity_pos_iff_support _ _).1 h2
    exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff ..).mp h3
  have hsupp : π (sets_are_irreducible h_maximal_irred).genericPoint ∈
      (sup_ideal_from_list T.boundary
        (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J')).support :=
    list_sup_ideal_support T.boundary
      (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J') _ log_height_division_bound
  obtain ⟨C₁, h_c1_cover, h_covering⟩ := exists_covering_set_containing_point
    (↑(sup_ideal_from_list T.boundary
      (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J')).support :
        Set ↥T.scheme) _ hsupp
  have hC₁ : C₁ ∈ maximal_irreducible_components T.boundary
      (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J') :=
    (ideal_sheaf_data_membership_iff_maximal_irreducible _ _ _).2 h_covering
  have h_ideal_sheaf_bound : irreducible_set_invariant T.ideal C₁
      = ((∑ i ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J',
          a i : ℕ) : ℕ∞) :=
    boundary_component_multiplicity_eq_sum h_boundary_class hT hC₁ h_c1_cover U hU a h_nat_degree_bound
  have h_valid_cover_4 : valid_cover_condition T.ideal T.mult T.boundary
      (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card
      (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J') C₁ := by
    unfold valid_cover_condition
    refine ⟨rfl, hC₁, ?_⟩
    rw [h_ideal_sheaf_bound, weighted_sum_eq_2]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      valid_cover_condition T.ideal T.mult T.boundary r J C :=
    ⟨_, h_claim_6, _, _, h_valid_cover_4⟩
  have hle := (minimal_cover_size_properties T.ideal T.mult T.boundary hex).2.2 _ h_claim_6 _ _ h_valid_cover_4
  have card_eq_min_cover : J'.card = minimal_cover_size I' T.mult
      (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) := by
    have hc := h_valid_cover
    unfold valid_cover_condition at hc
    exact hc.1
  have card_ge_two : (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card + 1
      = J'.card :=
    boundary_finset_card_succ_when_includes_last π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J' hnew
  rw [hr] at card_eq_min_cover
  omega

theorem boundary_count_strictly_decreases (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : normalized_blowup π (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (refined_ideal_sheaf T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : ideal_sheaf_list_equivalence.valid_triple (reconstruct_triple_data T π q I'))
    (_h' : minimal_cover_size I' T.mult
      (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) ≠ 0)
    (hr : minimal_cover_size I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
      = minimal_cover_size T.ideal T.mult T.boundary)
    (boolean_component_weight : max_invariant_at_min_size I' T.mult
                              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
      = max_invariant_at_min_size T.ideal T.mult T.boundary) :
    (boundary_pair_collection I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)).ncard
      < (boundary_pair_collection T.ideal T.mult T.boundary).ncard := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have h_finite_support_val : (boundary_pair_collection T.ideal T.mult T.boundary).Finite :=
    boundary_pair_collection_finite h_boundary_class hT
  have h_w_lt_one := (minimal_index_exists_and_is_lex_minimal h_boundary_class hT h).1
  unfold optimal_coprime_pair at h_w_lt_one
  obtain ⟨C₀, h_c0_property, hc0_2⟩ := h_w_lt_one
  have h_valid_cover_2 : C₀ ∈ valid_cover_set T.ideal T.mult T.boundary :=
    (mem_valid_cover_set_iff T.ideal T.mult T.boundary C₀).2 ⟨h_c0_property, hc0_2⟩
  have hp₀ : (optimal_index_set T.ideal T.mult T.boundary, C₀)
      ∈ boundary_pair_collection T.ideal T.mult T.boundary :=
    (boundary_pair_collection_mem_iff T.ideal T.mult T.boundary _).2 ⟨h_c0_property, hc0_2⟩
  have hπ' : normalized_blowup π (ideal_sheaf_data_from_cover T.boundary (optimal_index_set T.ideal T.mult T.boundary)
      (valid_cover_set T.ideal T.mult T.boundary)
      (preimage_of_valid_cover_union_is_open h_boundary_class hT)) := by
    rw [← ideal_sheaf_equals_constructed_from_covers h_boundary_class hT h]
    exact hπ
  have htc := h_boundary_class.boundary_divisor_field T hT.valid
    (optimal_index_set T.ideal T.mult T.boundary)
    (valid_cover_set T.ideal T.mult T.boundary)
    (valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary)
    (preimage_of_valid_cover_union_is_open h_boundary_class hT) X' π hπ'
  rw [← ideal_sheaf_equals_constructed_from_covers h_boundary_class hT h] at htc
  have v_le_bound_expr : ∀ p ∈ boundary_pair_collection I' T.mult
      (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary),
      ((filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)) ∈ boundary_pair_collection T.ideal T.mult T.boundary) ∧
        closure (⇑π '' p.2) ∉ valid_cover_set T.ideal T.mult T.boundary ∧
        last_index_in_extended_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary ∉ p.1 ∧
        p.2 = closure ((⇑π ⁻¹' closure (⇑π '' p.2)) \
          (↑(ideal_sheaf_data_comap π (refined_ideal_sheaf T.ideal T.mult T.boundary)).support :
            Set ↥X')) := by
    intro p hp
    obtain ⟨h_valid_cover, h_irred_invariant_3⟩ := (boundary_pair_collection_mem_iff I' T.mult
      (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) p).1 hp
    have hnew := last_index_not_in_boundary_finset h_boundary_class hT h π q hπ I' hI' hT' hr boolean_component_weight
      h_valid_cover h_irred_invariant_3
    have h_maximal_irred : p.2 ∈ maximal_irreducible_components
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) p.1 := by
      have hc := h_valid_cover
      unfold valid_cover_condition at hc
      tauto
    have p_in_min_prime : p.2 ∈ maximal_irreducible_components
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
        ((filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1).image
          (extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)) := by
      rw [reindex_image_erase_special_index π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1
        hnew]
      exact h_maximal_irred
    have hgen : IsGenericPoint (sets_are_irreducible p_in_min_prime).genericPoint p.2 :=
      sets_have_generic_point p_in_min_prime
    obtain ⟨hoff, C, hC, h_bound_20, obtain_fifth, hlast⟩ :=
      htc (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1) p.2 p_in_min_prime _ hgen
    have irreducible_map : IsIrreducible C := sets_are_irreducible hC
    have h_is_closed_9 : IsClosed C := sets_are_closed hC
    have h_is_generic_point : IsGenericPoint irreducible_map.genericPoint C :=
      sets_have_generic_point hC
    have pi_generic_pt_eq : π (sets_are_irreducible p_in_min_prime).genericPoint = irreducible_map.genericPoint :=
      hlast _ h_is_generic_point
    have h_closure_image : closure (⇑π '' p.2) = C := by
      rw [continuous_generic_point_closure_image (f := ⇑π) π.continuous hgen, pi_generic_pt_eq, h_is_generic_point]
    have h_irreducible_6 : IsIrreducible (⇑π '' p.2) :=
      (sets_are_irreducible p_in_min_prime).image _ π.continuous.continuousOn
    have h_final_bound : closure (⇑π '' p.2) = closure C := by
      rw [h_closure_image, h_is_closed_9.closure_eq]
    have irred_set_eq : irreducible_set_invariant I' p.2 = irreducible_set_invariant T.ideal C := by
      have h1 := ideal_section_eq_image_under_conditions h_boundary_class hT h π hπ I' hI' p_in_min_prime hoff
      rw [h1]
      exact ideal_val_closure_invariant T.ideal h_irreducible_6 irreducible_map h_final_bound
    have base_change_eq : irreducible_set_invariant T.ideal C = max_invariant_at_min_size T.ideal T.mult T.boundary := by
      rw [← irred_set_eq, h_irred_invariant_3, boolean_component_weight]
    refine ⟨?_, ?_, hnew, ?_⟩
    · refine (boundary_pair_collection_mem_iff T.ideal T.mult T.boundary _).2 ⟨?_, ?_⟩
      · unfold valid_cover_condition
        refine ⟨?_, ?_, ?_⟩
        · rw [boundary_finset_card_eq_when_excludes_last π (refined_ideal_sheaf T.ideal T.mult T.boundary)
            T.boundary p.1 hnew]
          have hc := h_valid_cover
          unfold valid_cover_condition at hc
          rw [hc.1]
          exact hr
        · rw [h_closure_image]
          exact hC
        · rw [h_closure_image, base_change_eq]
          exact (max_multiplicity_properties h_boundary_class hT h).2.2.1
      · rw [h_closure_image, base_change_eq]
    · rw [h_closure_image]
      exact h_bound_20
    · rw [h_closure_image]
      exact obtain_fifth
  have hinj : Set.InjOn
      (fun p : Finset (Fin (extend_ideal_sheaf_list π
          (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)))
      (boundary_pair_collection I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)) := by
    intro p hp p' hp' heq
    obtain ⟨-, -, hnew1, new_bound⟩ := v_le_bound_expr p hp
    obtain ⟨-, -, hnew2, h_divisibility_3⟩ := v_le_bound_expr p' hp'
    have left_kernel_of_one_minus_eps : filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1
        = filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p'.1 :=
      congrArg Prod.fst heq
    have hC : closure (⇑π '' p.2) = closure (⇑π '' p'.2) := congrArg Prod.snd heq
    have hfst : p.1 = p'.1 := by
      rw [← reindex_image_erase_special_index π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1
          hnew1,
        ← reindex_image_erase_special_index π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p'.1
          hnew2,
        left_kernel_of_one_minus_eps]
    have hsnd : p.2 = p'.2 := by
      rw [new_bound, hC]
      exact h_divisibility_3.symm
    exact Prod.ext hfst hsnd
  have h_zero_locus_prop : (fun p : Finset (Fin (extend_ideal_sheaf_list π
        (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (boundary_pair_collection I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))
      ⊆ boundary_pair_collection T.ideal T.mult T.boundary := by
    rintro _ ⟨p, hp, rfl⟩
    exact (v_le_bound_expr p hp).1
  have finite_place_cond : (optimal_index_set T.ideal T.mult T.boundary, C₀) ∉
      (fun p : Finset (Fin (extend_ideal_sheaf_list π
          (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2))) ''
      (boundary_pair_collection I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)) := by
    rintro ⟨p, hp, heq⟩
    have hsnd : closure (⇑π '' p.2) = C₀ := congrArg Prod.snd heq
    refine (v_le_bound_expr p hp).2.1 ?_
    rw [hsnd]
    exact h_valid_cover_2
  have hss : (fun p : Finset (Fin (extend_ideal_sheaf_list π
        (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (boundary_pair_collection I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))
      ⊂ boundary_pair_collection T.ideal T.mult T.boundary := by
    refine Set.ssubset_iff_subset_ne.2 ⟨h_zero_locus_prop, ?_⟩
    intro q_exists
    apply finite_place_cond
    rw [q_exists]
    exact hp₀
  have hlt := Set.ncard_lt_ncard hss h_finite_support_val
  rwa [Set.InjOn.ncard_image hinj] at hlt

end ideal_sheaf_smooth_resolution

end
