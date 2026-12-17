import Mathlib
import Background.scheme_ideal_coprod
import Background.blowup_factorization
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.irreducible_decomp_ideal_sheaf
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.finset_lex_order_preservation
import Background.boundary_ideal_tower_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_list_equivalence

theorem boundary_length_preserved (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    (T.pullback_of_structure Y k' q g).boundary.length = T.boundary.length :=
  torsion_data.pullback_boundary_length_preserved T Y k' q g

def boundary_index_forward (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullback_of_structure Y k' q g).boundary.length :=
  pullback_boundary_index_cast T Y k' q g

@[simp]
theorem boundary_index_forward_val (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((boundary_index_forward T Y k' q g j : Fin (T.pullback_of_structure Y k' q g).boundary.length) : ℕ) = (j : ℕ) :=
  pullback_boundary_index_cast_val T Y k' q g j

def boundary_index_backward (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin (T.pullback_of_structure Y k' q g).boundary.length → Fin T.boundary.length :=
  Fin.cast (torsion_data.pullback_boundary_length_preserved T Y k' q g)

@[simp]
theorem boundary_index_backward_val (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.pullback_of_structure Y k' q g).boundary.length) :
    ((boundary_index_backward T Y k' q g j : Fin T.boundary.length) : ℕ) = (j : ℕ) :=
  rfl

@[simp]
theorem boundary_index_backward_inverse (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    boundary_index_backward T Y k' q g (boundary_index_forward T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [boundary_index_backward_val, boundary_index_forward_val]

@[simp]
theorem boundary_index_forward_inverse (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.pullback_of_structure Y k' q g).boundary.length) :
    boundary_index_forward T Y k' q g (boundary_index_backward T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [boundary_index_forward_val, boundary_index_backward_val]

def boundary_index_forward_base (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullback_structure Y q g).boundary.length :=
  specialized_pullback_boundary_index_cast T Y q g

@[simp]
theorem boundary_index_forward_base_val (T : torsion_data.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((boundary_index_forward_base T Y q g j : Fin (T.pullback_structure Y q g).boundary.length) : ℕ) = (j : ℕ) :=
  specialized_pullback_boundary_index_cast_val T Y q g j

theorem ideal_local_factorization (T : torsion_data.{u})
    (hT : valid_triple T) (x : ↥T.scheme) (hx : x ∈ ideal_sheaf_vanishing_set T.ideal T.mult) :
    ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i : Fin T.boundary.length =>
          (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ := by
  obtain ⟨U, hxU, a, h_nat_degree_bound_2⟩ := hT.boundary_condition_2 x hx
  exact ⟨U, hxU, a, h_nat_degree_bound_2⟩

theorem ideal_property_from_local_factorization (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (h : ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult,
      ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
        T.ideal.comap U.ι =
          (List.ofFn fun i : Fin T.boundary.length =>
            (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    valid_triple T := by
  refine ⟨hV, ?_⟩
  intro x hx
  obtain ⟨U, hxU, a, h_nat_degree_bound_2⟩ := h x hx
  exact ⟨U, hxU, a, h_nat_degree_bound_2⟩

def boundary_compatibility_prop (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop :=
  ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ maximal_irreducible_components T.boundary J →
    ∀ base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ h_is_open_3 : IsOpen (⇑(sup_ideal_from_list (T.pullback_of_structure Y k' q g).boundary
          (Finset.image (boundary_index_forward T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
              (Finset.image (boundary_index_forward T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).comap g =
          ideal_sheaf_data_from_cover (T.pullback_of_structure Y k' q g).boundary
            (Finset.image (boundary_index_forward T Y k' q g) J)
            {C' | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
              (Finset.image (boundary_index_forward T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_is_open_3

structure boundary_morphism_structure (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop where
  boundary_cover_cond : ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ maximal_irreducible_components T.boundary J →
    ∀ base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ h_is_open_3 : IsOpen (⇑(sup_ideal_from_list (T.pullback_of_structure Y k' q g).boundary
          (Finset.image (boundary_index_forward T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
              (Finset.image (boundary_index_forward T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).comap g =
          ideal_sheaf_data_from_cover (T.pullback_of_structure Y k' q g).boundary
            (Finset.image (boundary_index_forward T Y k' q g) J)
            {C' | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
              (Finset.image (boundary_index_forward T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_is_open_3
  boundary_morphism_condition : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary (Finset.image (boundary_index_forward T Y k' q g) J),
      ∃ C ∈ maximal_irreducible_components T.boundary J, Set.MapsTo (⇑g) C' C ∧
        ∀ (index_map_x : ↥Y) (ξ : ↥T.scheme), IsGenericPoint index_map_x C' → IsGenericPoint ξ C → g index_map_x = ξ
  boundary_morphism : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C ∈ maximal_irreducible_components T.boundary J, ∀ y : ↥Y, g y ∈ C →
      ∃ C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary (Finset.image (boundary_index_forward T Y k' q g) J),
        y ∈ C' ∧
          ∀ (index_map_x : ↥Y) (ξ : ↥T.scheme), IsGenericPoint index_map_x C' → IsGenericPoint ξ C → g index_map_x = ξ
  ideal_order_comap : ∀ (I : T.scheme.IdealSheafData) (y : ↥Y), ideal_sheaf_order (I.comap g) y = ideal_sheaf_order I (g y)

theorem boundary_morphism_structure.boundary_morphism_structure_implies_compatibility {T : torsion_data.{u}} {Y : Scheme.{u}}
    {k' : Type u} [Field k'] {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme}
    (hP : boundary_morphism_structure T Y k' q g) : boundary_compatibility_prop T Y k' q g :=
  hP.boundary_cover_cond

theorem le_iff_lt_or_eq_chain {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (I' : Y'.IdealSheafData) (m' : ℕ) (L' : List Y'.IdealSheafData) :
    (def_reindex_slice I m L).Le (def_reindex_slice I' m' L') ↔
      ((def_reindex_slice I m L).join_of_ring_hom_ranges (def_reindex_slice I' m' L') ∨
        (minimal_cover_size I m L = minimal_cover_size I' m' L' ∧ max_invariant_at_min_size I m L = max_invariant_at_min_size I' m' L' ∧
          positions_list (optimal_index_set I m L) = positions_list (optimal_index_set I' m' L'))) :=
  Iff.rfl

theorem pullback_invariant_nonzero_and_le (boundary_theory_2 : boundary_theory_class.{u}) (T : torsion_data.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (_hT : valid_triple T)
    (h_good_hyp : valid_triple (T.pullback_of_structure Y k' q g))
    (hP : boundary_morphism_structure T Y k' q g)
    (h0 : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary ≠ 0) :
    minimal_cover_size T.ideal T.mult T.boundary ≠ 0 ∧
      minimal_cover_size T.ideal T.mult T.boundary ≤
        minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
          (T.pullback_of_structure Y k' q g).boundary := by
  obtain ⟨J', C', h_antidiag_card_bound, tau_maps_into_o, h_base_change⟩ :=
    minimal_cover_size_achieved (T.pullback_of_structure Y k' q g).ideal
      (T.pullback_of_structure Y k' q g).mult (T.pullback_of_structure Y k' q g).boundary h0
  have hinj : Function.Injective (boundary_index_backward T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg (fun z : Fin T.boundary.length => (z : ℕ)) hab
    simpa using h
  have left_kernel_of_one_minus_eps : Finset.image (boundary_index_forward T Y k' q g)
      (Finset.image (boundary_index_backward T Y k' q g) J') = J' := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rwa [boundary_index_forward_inverse]
    · intro hx
      exact Finset.mem_image.2 ⟨boundary_index_backward T Y k' q g x,
        Finset.mem_image.2 ⟨x, hx, rfl⟩, boundary_index_forward_inverse T Y k' q g x⟩
  obtain ⟨C, hC, -, hgen⟩ :=
    hP.boundary_morphism_condition (Finset.image (boundary_index_backward T Y k' q g) J') C'
      (by rw [left_kernel_of_one_minus_eps]; exact tau_maps_into_o)
  have h4 : g (sets_are_irreducible tau_maps_into_o).genericPoint
      = (sets_are_irreducible hC).genericPoint :=
    hgen _ _ (sets_have_generic_point tau_maps_into_o)
      (sets_have_generic_point hC)
  have heq : irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' = irreducible_set_invariant T.ideal C := by
    have e1 : irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C'
        = ideal_sheaf_order (T.pullback_of_structure Y k' q g).ideal
            (sets_are_irreducible tau_maps_into_o).genericPoint :=
      ideal_val_from_irreducible_decomp _ tau_maps_into_o
    have e2 : ideal_sheaf_order (T.pullback_of_structure Y k' q g).ideal
          (sets_are_irreducible tau_maps_into_o).genericPoint
        = ideal_sheaf_order T.ideal (g (sets_are_irreducible tau_maps_into_o).genericPoint) :=
      hP.ideal_order_comap T.ideal _
    have eval_rename_sum_inr_eq_aeval_map : irreducible_set_invariant T.ideal C
        = ideal_sheaf_order T.ideal (sets_are_irreducible hC).genericPoint :=
      ideal_val_from_irreducible_decomp _ hC
    rw [e1, e2, h4, eval_rename_sum_inr_eq_aeval_map]
  have second_component : (T.mult : ℕ∞) ≤ irreducible_set_invariant T.ideal C := by
    have hx : (T.mult : ℕ∞) ≤ irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' := h_base_change
    rw [heq] at hx
    exact hx
  have n_d1_card_le_g2 : (Finset.image (boundary_index_backward T Y k' q g) J').card = J'.card :=
    Finset.card_image_of_injective J' hinj
  have h_valid_cover : valid_cover_condition T.ideal T.mult T.boundary
      (minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary)
      (Finset.image (boundary_index_backward T Y k' q g) J') C :=
    ⟨n_d1_card_le_g2.trans h_antidiag_card_bound, hC, second_component⟩
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary := Nat.pos_of_ne_zero h0
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      valid_cover_condition T.ideal T.mult T.boundary r J C :=
    ⟨minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary, house_one_le_one_house_function_and_theta_polynomials,
      Finset.image (boundary_index_backward T Y k' q g) J', C, h_valid_cover⟩
  have hspec := minimal_cover_size_properties T.ideal T.mult T.boundary hex
  refine ⟨?_, hspec.2.2 _ house_one_le_one_house_function_and_theta_polynomials _ _ h_valid_cover⟩
  have h1 := hspec.1
  omega

theorem equal_invariant_implies_secondary_le (h_boundary_class : boundary_theory_class.{u}) (T : torsion_data.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : valid_triple T)
    (hT' : valid_triple (T.pullback_of_structure Y k' q g))
    (hP : boundary_morphism_structure T Y k' q g)
    (exists_orthogonal_nilpotent_element : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary = minimal_cover_size T.ideal T.mult T.boundary)
    (h0 : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    max_invariant_at_min_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary ≤ max_invariant_at_min_size T.ideal T.mult T.boundary := by
  have k_nonneg : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary ≠ 0 := by
    rw [exists_orthogonal_nilpotent_element]
    exact h0
  obtain ⟨J', C', constant_exists, h_base_change⟩ := (max_multiplicity_properties h_boundary_class hT' k_nonneg).1
  have h_claim_4 :
      J'.card = minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
          (T.pullback_of_structure Y k' q g).boundary ∧
        C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary J' ∧
        ((T.pullback_of_structure Y k' q g).mult : ℕ∞) ≤
          irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' := constant_exists
  obtain ⟨h_antidiag_card_bound, h_second_2, h_mult_eq_2⟩ := h_claim_4
  have h_injective_11 : Function.Injective (boundary_index_backward T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg Fin.val hab
    rwa [boundary_index_backward_val, boundary_index_backward_val] at h
  have h_zero_locus_prop : Finset.image (boundary_index_forward T Y k' q g)
      (Finset.image (boundary_index_backward T Y k' q g) J') = J' := by
    apply Finset.ext
    intro j
    constructor
    · intro hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rw [boundary_index_forward_inverse]
      exact hb
    · intro hj
      exact Finset.mem_image.2 ⟨boundary_index_backward T Y k' q g j,
        Finset.mem_image.2 ⟨j, hj, rfl⟩, boundary_index_forward_inverse T Y k' q g j⟩
  have hmem : C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
      (Finset.image (boundary_index_forward T Y k' q g) (Finset.image (boundary_index_backward T Y k' q g) J')) := by
    rw [h_zero_locus_prop]
    exact h_second_2
  obtain ⟨C, hC, h_gen_condition, hgen⟩ :=
    hP.boundary_morphism_condition (Finset.image (boundary_index_backward T Y k' q g) J') C' hmem
  have hg : g (sets_are_irreducible h_second_2).genericPoint =
      (sets_are_irreducible hC).genericPoint :=
    hgen _ _ (sets_have_generic_point h_second_2)
      (sets_have_generic_point hC)
  have add_order_eq_n : irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' = irreducible_set_invariant T.ideal C := by
    rw [ideal_val_from_irreducible_decomp (T.pullback_of_structure Y k' q g).ideal h_second_2,
      ideal_val_from_irreducible_decomp T.ideal hC, ← hg]
    exact hP.ideal_order_comap T.ideal (sets_are_irreducible h_second_2).genericPoint
  have n_d1_card_le_g2 : (Finset.image (boundary_index_backward T Y k' q g) J').card
      = minimal_cover_size T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ h_injective_11, h_antidiag_card_bound]
    exact exists_orthogonal_nilpotent_element
  have h_mult_le_irred_inv : (T.mult : ℕ∞) ≤ irreducible_set_invariant T.ideal C := by
    have hb := h_mult_eq_2
    rw [add_order_eq_n] at hb
    exact hb
  have h_valid_cover_3 : valid_cover_condition T.ideal T.mult T.boundary (minimal_cover_size T.ideal T.mult T.boundary)
      (Finset.image (boundary_index_backward T Y k' q g) J') C :=
    And.intro n_d1_card_le_g2 (And.intro hC h_mult_le_irred_inv)
  have h_aux_6 := (max_multiplicity_properties h_boundary_class hT h0).2.1 _ _ h_valid_cover_3
  rw [← h_base_change, add_order_eq_n]
  exact h_aux_6

private theorem lt_iff_lex_ordering {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (I' : Y'.IdealSheafData) (m' : ℕ)
    (L' : List Y'.IdealSheafData) :
    (def_reindex_slice I m L).join_of_ring_hom_ranges (def_reindex_slice I' m' L') ↔
      (minimal_cover_size I m L < minimal_cover_size I' m' L' ∨
        (minimal_cover_size I m L = minimal_cover_size I' m' L' ∧
          (max_invariant_at_min_size I' m' L' < max_invariant_at_min_size I m L ∨
            (max_invariant_at_min_size I m L = max_invariant_at_min_size I' m' L' ∧
              List.Lex (· < ·) (positions_list (optimal_index_set I m L))
                (positions_list (optimal_index_set I' m' L')))))) :=
  Iff.rfl

private theorem pullback_index_map_injective (T : torsion_data.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Function.Injective (boundary_index_backward T Y k' q g) := by
  intro a b h
  apply Fin.val_injective
  rw [← boundary_index_backward_val T Y k' q g a, ← boundary_index_backward_val T Y k' q g b, h]

private theorem pullback_index_map_strictly_monotone (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    StrictMono (boundary_index_forward T Y k' q g) := by
  intro a b hab
  have h : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
  rw [Fin.lt_def, boundary_index_forward_val, boundary_index_forward_val]
  exact h

private theorem image_under_index_map_preserves_sort (T : torsion_data.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    positions_list (Finset.image (boundary_index_forward T Y k' q g) J) = positions_list J := by
  rw [finset_image_sort_formula (boundary_index_forward T Y k' q g)
    (pullback_index_map_strictly_monotone T Y k' q g) J]
  simp only [boundary_index_forward_val]
  rfl

private theorem ideal_sheaf_data_preserved_at_generic_points (T : torsion_data.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (hP : boundary_morphism_structure T Y k' q g) (J : Finset (Fin T.boundary.length))
    (C' : Set ↥Y) (C : Set ↥T.scheme)
    (hC' : C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
      (Finset.image (boundary_index_forward T Y k' q g) J))
    (hC : C ∈ maximal_irreducible_components T.boundary J)
    (hgen : ∀ (index_map_x : ↥Y) (ξ : ↥T.scheme), IsGenericPoint index_map_x C' → IsGenericPoint ξ C → g index_map_x = ξ) :
    irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' = irreducible_set_invariant T.ideal C := by
  have h1 := ideal_val_from_irreducible_decomp (T.pullback_of_structure Y k' q g).ideal hC'
  have h2 := ideal_val_from_irreducible_decomp T.ideal hC
  have hg := hgen (sets_are_irreducible hC').genericPoint
      (sets_are_irreducible hC).genericPoint
      (sets_have_generic_point hC')
      (sets_have_generic_point hC)
  have h3 := hP.ideal_order_comap T.ideal (sets_are_irreducible hC').genericPoint
  exact h1.trans (h3.trans ((congrArg (ideal_sheaf_order T.ideal) hg).trans h2.symm))

theorem pullback_le_or_zero_invariant (h_boundary_class : boundary_theory_class.{u}) (T : torsion_data.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : valid_triple T)
    (hT' : valid_triple (T.pullback_of_structure Y k' q g))
    (hP : boundary_morphism_structure T Y k' q g) :
    minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary = 0 ∨
      (def_reindex_slice T.ideal T.mult T.boundary).Le
        (def_reindex_slice (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
          (T.pullback_of_structure Y k' q g).boundary) := by
  by_cases k_nonneg : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary = 0
  · exact Or.inl k_nonneg
  refine Or.inr ?_
  obtain ⟨h0, hle⟩ := pullback_invariant_nonzero_and_le h_boundary_class T Y k' q g hT hT' hP k_nonneg
  rw [le_iff_lt_or_eq_chain, lt_iff_lex_ordering]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (Or.inl hlt)
  have h_secondary_le := equal_invariant_implies_secondary_le h_boundary_class T Y k' q g hT hT' hP heq.symm h0
  rcases lt_or_eq_of_le h_secondary_le with h_m_lt_card | term_jfzvpa
  · exact Or.inl (Or.inr ⟨heq, Or.inl h_m_lt_card⟩)
  have h_minimal_index := minimal_index_exists_and_is_lex_minimal h_boundary_class hT h0
  have w_minimal_index := minimal_index_exists_and_is_lex_minimal h_boundary_class hT' k_nonneg
  have h_exists_set : ∃ C : Set ↥Y,
      valid_cover_condition (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary
        (minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
          (T.pullback_of_structure Y k' q g).boundary)
        (optimal_index_set (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
          (T.pullback_of_structure Y k' q g).boundary) C ∧
        irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C =
          max_invariant_at_min_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
            (T.pullback_of_structure Y k' q g).boundary := And.left w_minimal_index
  obtain ⟨C', constant_exists, h_c'_bound⟩ := h_exists_set
  have h_second_2 : C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
      (optimal_index_set (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary) := And.left (And.right constant_exists)
  have h_mult_bound : ((T.pullback_of_structure Y k' q g).mult : ℕ∞) ≤
      irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' := And.right (And.right constant_exists)
  have hex : ∃ B : Finset (Fin T.boundary.length),
      Finset.image (boundary_index_forward T Y k' q g) B =
          optimal_index_set (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
            (T.pullback_of_structure Y k' q g).boundary ∧
        B.card = (optimal_index_set (T.pullback_of_structure Y k' q g).ideal
          (T.pullback_of_structure Y k' q g).mult (T.pullback_of_structure Y k' q g).boundary).card := by
    refine ⟨Finset.image (boundary_index_backward T Y k' q g)
      (optimal_index_set (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary), ?_, ?_⟩
    · rw [Finset.image_image]
      have hcomp : (boundary_index_forward T Y k' q g) ∘ (boundary_index_backward T Y k' q g) = id :=
        funext (boundary_index_forward_inverse T Y k' q g)
      rw [hcomp, Finset.image_id]
    · exact Finset.card_image_of_injective _ (pullback_index_map_injective T Y k' q g)
  obtain ⟨B, h_exists_b_2, card_b_le_g⟩ := hex
  have quotient_mv_poly_prop : C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
      (Finset.image (boundary_index_forward T Y k' q g) B) := by
    rw [h_exists_b_2]
    exact h_second_2
  obtain ⟨C, hC, -, h_adjoin_eq_top⟩ := hP.boundary_morphism_condition B C' quotient_mv_poly_prop
  have irred_set_invariant_eq : irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' = irreducible_set_invariant T.ideal C :=
    ideal_sheaf_data_preserved_at_generic_points T Y k' q g hP B C' C quotient_mv_poly_prop hC h_adjoin_eq_top
  have card_lt_bound : B.card = minimal_cover_size T.ideal T.mult T.boundary := by
    rw [card_b_le_g, minimal_index_card_equals_boundary_count h_boundary_class hT' k_nonneg]
    exact heq.symm
  have h_mult_le_irred_inv : (T.mult : ℕ∞) ≤ irreducible_set_invariant T.ideal C := by
    rw [← irred_set_invariant_eq]
    exact h_mult_bound
  have irred_set_eq_bound : irreducible_set_invariant T.ideal C = max_invariant_at_min_size T.ideal T.mult T.boundary := by
    rw [← irred_set_invariant_eq, h_c'_bound]
    exact term_jfzvpa
  have h_optimal_pair_2 : norm_dominance T.ideal T.mult T.boundary B :=
    Exists.intro C (And.intro (And.intro card_lt_bound (And.intro hC h_mult_le_irred_inv)) irred_set_eq_bound)
  have lex_minimal_index := And.right h_minimal_index B h_optimal_pair_2
  have homogeneous_submodule_as_span : positions_list (optimal_index_set (T.pullback_of_structure Y k' q g).ideal
      (T.pullback_of_structure Y k' q g).mult (T.pullback_of_structure Y k' q g).boundary) =
      positions_list B := by
    rw [← h_exists_b_2]
    exact image_under_index_map_preserves_sort T Y k' q g B
  rcases trichotomous_of (List.Lex (· < ·))
      (positions_list (optimal_index_set T.ideal T.mult T.boundary))
      (positions_list (optimal_index_set (T.pullback_of_structure Y k' q g).ideal
        (T.pullback_of_structure Y k' q g).mult (T.pullback_of_structure Y k' q g).boundary)) with
    h_left_kernel_2 | h_eq_symm | h_left_kernel_2
  · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨term_jfzvpa.symm, h_left_kernel_2⟩⟩)
  · exact Or.inr ⟨heq, term_jfzvpa.symm, h_eq_symm⟩
  · rw [homogeneous_submodule_as_span] at h_left_kernel_2
    exact absurd h_left_kernel_2 lex_minimal_index

theorem characteristic_subvariety_image_under_pullback (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (h : positions_list (optimal_index_set T.ideal T.mult T.boundary) =
      positions_list (optimal_index_set (T.pullback_of_structure Y k' q g).ideal
        (T.pullback_of_structure Y k' q g).mult (T.pullback_of_structure Y k' q g).boundary)) :
    optimal_index_set (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary =
      Finset.image (boundary_index_forward T Y k' q g) (optimal_index_set T.ideal T.mult T.boundary) := by
  apply Finset.ext
  intro j'
  constructor
  · intro hj'
    have hmem : ((j' : ℕ)) ∈ positions_list (optimal_index_set (T.pullback_of_structure Y k' q g).ideal
        (T.pullback_of_structure Y k' q g).mult (T.pullback_of_structure Y k' q g).boundary) :=
      (mem_sorted_finset_to_nat_list _ _).2 ⟨j', hj', rfl⟩
    rw [← h] at hmem
    obtain ⟨j, hj, complex_sign_to_zmod2⟩ := (mem_sorted_finset_to_nat_list _ _).1 hmem
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    apply Fin.val_injective
    rw [boundary_index_forward_val]
    exact complex_sign_to_zmod2
  · intro hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    have hmem : ((j : ℕ)) ∈ positions_list (optimal_index_set T.ideal T.mult T.boundary) :=
      (mem_sorted_finset_to_nat_list _ _).2 ⟨j, hj, rfl⟩
    rw [h] at hmem
    obtain ⟨j_cusp_form_discriminant_decay, hj2, complex_sign_to_zmod2⟩ := (mem_sorted_finset_to_nat_list _ _).1 hmem
    have h_discriminant_decay : j_cusp_form_discriminant_decay = boundary_index_forward T Y k' q g j := by
      apply Fin.val_injective
      rw [boundary_index_forward_val]
      exact complex_sign_to_zmod2
    rwa [h_discriminant_decay] at hj2

private theorem well_defined_on_equivalence {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J J' : Finset (Fin L.length)) (𝒞 𝒞' : Set (Set ↥Y)) (left_kernel_of_one_minus_eps : J = J') (h𝒞 : 𝒞 = 𝒞')
    (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list L J).subschemeι ⁻¹' ⋃₀ 𝒞))
    (h_is_open_3 : IsOpen (⇑(sup_ideal_from_list L J').subschemeι ⁻¹' ⋃₀ 𝒞')) :
    ideal_sheaf_data_from_cover L J 𝒞 base_result_concludes_main_package = ideal_sheaf_data_from_cover L J' 𝒞' h_is_open_3 := by
  subst left_kernel_of_one_minus_eps
  subst h𝒞
  rfl

theorem pullback_characteristic_subvariety_eq_comap (h_boundary_class : boundary_theory_class.{u}) (T : torsion_data.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : valid_triple T)
    (hT' : valid_triple (T.pullback_of_structure Y k' q g))
    (hP : boundary_morphism_structure T Y k' q g)
    (exists_orthogonal_nilpotent_element : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary = minimal_cover_size T.ideal T.mult T.boundary)
    (hmax : max_invariant_at_min_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary = max_invariant_at_min_size T.ideal T.mult T.boundary)
    (hch : optimal_index_set (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary =
      Finset.image (boundary_index_forward T Y k' q g) (optimal_index_set T.ideal T.mult T.boundary)) :
    refined_ideal_sheaf (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary =
      (refined_ideal_sheaf T.ideal T.mult T.boundary).comap g := by
  by_cases h0 : minimal_cover_size T.ideal T.mult T.boundary = 0
  · have k_nonneg : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary = 0 := by rw [exists_orthogonal_nilpotent_element]; exact h0
    rw [zero_count_implies_top_ideal _ _ _ k_nonneg]
    rw [zero_count_implies_top_ideal _ _ _ h0]
    exact (Scheme.IdealSheafData.comap_top g).symm
  · have k_nonneg : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary ≠ 0 := by rw [exists_orthogonal_nilpotent_element]; exact h0
    obtain ⟨h_is_open_3, heq⟩ := hP.boundary_cover_cond (optimal_index_set T.ideal T.mult T.boundary)
      (valid_cover_set T.ideal T.mult T.boundary)
      (valid_cover_subset_of_indexed_covers T.ideal T.mult T.boundary)
      (preimage_of_valid_cover_union_is_open h_boundary_class hT)
    have graded_ring_inst : valid_cover_set (T.pullback_of_structure Y k' q g).ideal
          (T.pullback_of_structure Y k' q g).mult (T.pullback_of_structure Y k' q g).boundary =
        {C' | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
            (Finset.image (boundary_index_forward T Y k' q g) (optimal_index_set T.ideal T.mult T.boundary)) ∧
          ∃ C ∈ valid_cover_set T.ideal T.mult T.boundary, Set.MapsTo (⇑g) C' C} := by
      ext C'
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hmem
        obtain ⟨h_valid_cover, h_c'_bound⟩ := (mem_valid_cover_set_iff _ _ _ C').1 hmem
        obtain ⟨card_eq_min_cover, h_second_2, h_mult_bound⟩ := h_valid_cover
        rw [hch] at h_second_2
        refine ⟨h_second_2, ?_⟩
        obtain ⟨C, hC, hmaps, hgen⟩ :=
          hP.boundary_morphism_condition (optimal_index_set T.ideal T.mult T.boundary) C' h_second_2
        have add_order_eq_n : irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' = irreducible_set_invariant T.ideal C :=
          ideal_sheaf_data_preserved_at_generic_points T Y k' q g hP
            (optimal_index_set T.ideal T.mult T.boundary) C' C h_second_2 hC hgen
        refine ⟨C, (mem_valid_cover_set_iff _ _ _ C).2
          ⟨⟨minimal_index_card_equals_boundary_count h_boundary_class hT h0, hC, ?_⟩, ?_⟩, hmaps⟩
        · rw [← add_order_eq_n]
          exact h_mult_bound
        · rw [← add_order_eq_n, h_c'_bound]
          exact hmax
      · rintro ⟨h_second_2, C, h_c_bound_6, hmaps⟩
        obtain ⟨h_valid_cover_5, base_change_eq⟩ := (mem_valid_cover_set_iff _ _ _ C).1 h_c_bound_6
        obtain ⟨n_d1_card_le_g2, h_image_in_r, h_mult_le_irred_inv⟩ := h_valid_cover_5
        obtain ⟨C₀, hC₀, h_gen_3, hgen⟩ :=
          hP.boundary_morphism_condition (optimal_index_set T.ideal T.mult T.boundary) C' h_second_2
        obtain ⟨x, hx⟩ := (sets_are_irreducible h_second_2).nonempty
        have h_c0_eq_c : C₀ = C := by
          by_contra kernel_nonzero
          exact Set.disjoint_left.1
            (h_boundary_class.boundary_components_disjoint_ideal_sheaf_boundary_tower_2 T hT.valid _ C₀ hC₀ C h_image_in_r kernel_nonzero) (h_gen_3 hx) (hmaps hx)
        have add_order_eq_n : irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' = irreducible_set_invariant T.ideal C₀ :=
          ideal_sheaf_data_preserved_at_generic_points T Y k' q g hP
            (optimal_index_set T.ideal T.mult T.boundary) C' C₀ h_second_2 hC₀ hgen
        refine (mem_valid_cover_set_iff _ _ _ C').2
          ⟨⟨minimal_index_card_equals_boundary_count h_boundary_class hT' k_nonneg, ?_, ?_⟩, ?_⟩
        · rw [hch]
          exact h_second_2
        · rw [add_order_eq_n, h_c0_eq_c]
          exact h_mult_le_irred_inv
        · rw [add_order_eq_n, h_c0_eq_c, base_change_eq]
          exact hmax.symm
    rw [ideal_sheaf_equals_constructed_from_covers h_boundary_class hT' k_nonneg,
      ideal_sheaf_equals_constructed_from_covers h_boundary_class hT h0, heq]
    exact well_defined_on_equivalence _ _ _ _ _ hch graded_ring_inst _ _

theorem pullback_characteristic_subvariety_eq_comap_base (h_boundary_class : boundary_theory_class.{u}) (T : torsion_data.{u})
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    (hT : valid_triple T)
    (hT' : valid_triple (T.pullback_structure Y q g))
    (hP : boundary_morphism_structure T Y T.base q g)
    (exists_orthogonal_nilpotent_element : minimal_cover_size (T.pullback_structure Y q g).ideal (T.pullback_structure Y q g).mult
        (T.pullback_structure Y q g).boundary = minimal_cover_size T.ideal T.mult T.boundary)
    (hmax : max_invariant_at_min_size (T.pullback_structure Y q g).ideal (T.pullback_structure Y q g).mult
        (T.pullback_structure Y q g).boundary = max_invariant_at_min_size T.ideal T.mult T.boundary)
    (hch : optimal_index_set (T.pullback_structure Y q g).ideal (T.pullback_structure Y q g).mult
        (T.pullback_structure Y q g).boundary =
      Finset.image (boundary_index_forward_base T Y q g) (optimal_index_set T.ideal T.mult T.boundary)) :
    refined_ideal_sheaf (T.pullback_structure Y q g).ideal (T.pullback_structure Y q g).mult
        (T.pullback_structure Y q g).boundary =
      (refined_ideal_sheaf T.ideal T.mult T.boundary).comap g := by
  have iterated_tower_bounds_2 : valid_triple (T.pullback_of_structure Y T.base q g) := by
    rw [torsion_data.pullback_with_base_field_eq_specialized T Y q g]
    exact hT'
  exact pullback_characteristic_subvariety_eq_comap h_boundary_class T Y T.base q g hT iterated_tower_bounds_2 hP exists_orthogonal_nilpotent_element hmax hch

theorem trivial_comap_implies_top (h_boundary_class : boundary_theory_class.{u}) (T : torsion_data.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : valid_triple T)
    (hT' : valid_triple (T.pullback_of_structure Y k' q g))
    (hP : boundary_morphism_structure T Y k' q g)
    (h0 : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    (v_le_bound_expr : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
                     (T.pullback_of_structure Y k' q g).boundary = 0 ∨
        (def_reindex_slice T.ideal T.mult T.boundary).join_of_ring_hom_ranges
          (def_reindex_slice (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
            (T.pullback_of_structure Y k' q g).boundary)) :
    (refined_ideal_sheaf T.ideal T.mult T.boundary).comap g = ⊤ := by
  refine comap_top_of_disjoint_support g (refined_ideal_sheaf T.ideal T.mult T.boundary) ?_
  intro y hy
  have hmem : g y ∈ optimal_cover_union T.ideal T.mult T.boundary := by
    rw [← support_equals_target_locus h_boundary_class hT h0]
    exact hy
  rw [target_equals_union_of_valid_covers, Set.mem_sUnion] at hmem
  obtain ⟨C, h_c_bound_6, h_mem_witness⟩ := hmem
  obtain ⟨h_valid_cover_5, base_change_eq⟩ :=
    (mem_valid_cover_set_iff T.ideal T.mult T.boundary C).1 h_c_bound_6
  obtain ⟨-, h_is_algebraic_2, h_mult_le_irred_inv⟩ := h_valid_cover_5
  obtain ⟨C', h_gen, -, hgen⟩ :=
    hP.boundary_morphism (optimal_index_set T.ideal T.mult T.boundary) C h_is_algebraic_2 y h_mem_witness
  have irred_set_invariant_eq : irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' = irreducible_set_invariant T.ideal C :=
    ideal_sheaf_data_preserved_at_generic_points T Y k' q g hP
      (optimal_index_set T.ideal T.mult T.boundary) C' C h_gen h_is_algebraic_2 hgen
  have hinj : Function.Injective (boundary_index_forward T Y k' q g) :=
    (pullback_index_map_strictly_monotone T Y k' q g).injective
  have h_antidiag_card_bound : (Finset.image (boundary_index_forward T Y k' q g)
      (optimal_index_set T.ideal T.mult T.boundary)).card
      = minimal_cover_size T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ hinj]
    exact minimal_index_card_equals_boundary_count h_boundary_class hT h0
  have h_mult_bound : ((T.pullback_of_structure Y k' q g).mult : ℕ∞)
      ≤ irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C' := by
    rw [irred_set_invariant_eq]
    exact h_mult_le_irred_inv
  have constant_exists : valid_cover_condition (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary (minimal_cover_size T.ideal T.mult T.boundary)
      (Finset.image (boundary_index_forward T Y k' q g) (optimal_index_set T.ideal T.mult T.boundary)) C' :=
    ⟨h_antidiag_card_bound, h_gen, h_mult_bound⟩
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ minimal_cover_size T.ideal T.mult T.boundary := Nat.pos_of_ne_zero h0
  have hspec := minimal_cover_size_properties (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary
      ⟨minimal_cover_size T.ideal T.mult T.boundary, house_one_le_one_house_function_and_theta_polynomials,
        Finset.image (boundary_index_forward T Y k' q g) (optimal_index_set T.ideal T.mult T.boundary), C',
        constant_exists⟩
  have hle : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary ≤ minimal_cover_size T.ideal T.mult T.boundary :=
    hspec.2.2 _ house_one_le_one_house_function_and_theta_polynomials _ _ constant_exists
  have h_spec_left := hspec.1
  rcases v_le_bound_expr with house_zero_eq_zero_house_function_and_theta_polynomials | hlt
  · omega
  rw [lt_iff_lex_ordering] at hlt
  have k_nonneg : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary ≠ 0 := by omega
  rcases hlt with hml | ⟨term_jfzvpa, h_prod_bound⟩
  · omega
  have valid_cover_cond : valid_cover_condition (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary
      (minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary)
      (Finset.image (boundary_index_forward T Y k' q g) (optimal_index_set T.ideal T.mult T.boundary)) C' := by
    rw [← term_jfzvpa]
    exact constant_exists
  have h_c'_bound : irreducible_set_invariant (T.pullback_of_structure Y k' q g).ideal C'
      = max_invariant_at_min_size T.ideal T.mult T.boundary := by
    rw [irred_set_invariant_eq]
    exact base_change_eq
  rcases h_prod_bound with hmax | ⟨h_max_or_pair, h_left_kernel_2⟩
  · have hb := (max_multiplicity_properties h_boundary_class hT' k_nonneg).2.1 _ _ valid_cover_cond
    rw [h_c'_bound] at hb
    exact absurd hmax (not_lt.mpr hb)
  have h_w_lt_one : norm_dominance (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary
      (Finset.image (boundary_index_forward T Y k' q g) (optimal_index_set T.ideal T.mult T.boundary)) :=
    ⟨C', valid_cover_cond, h_c'_bound.trans h_max_or_pair⟩
  have hnot := (minimal_index_exists_and_is_lex_minimal h_boundary_class hT' k_nonneg).2 _ h_w_lt_one
  rw [image_under_index_map_preserves_sort T Y k' q g (optimal_index_set T.ideal T.mult T.boundary)] at hnot
  exact hnot h_left_kernel_2

theorem top_comap_implies_ordering_or_zero (h_boundary_class : boundary_theory_class.{u})
    (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (hT : valid_triple T)
    (hT' : valid_triple (T.pullback_of_structure Y k' q g))
    (hP : boundary_morphism_structure T Y k' q g)
    (htop : (refined_ideal_sheaf T.ideal T.mult T.boundary).comap g = ⊤) :
    (def_reindex_slice T.ideal T.mult T.boundary).join_of_ring_hom_ranges
        (def_reindex_slice (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
          (T.pullback_of_structure Y k' q g).boundary) ∨
      minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary = 0 := by
  by_cases k_nonneg : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary = 0
  · exact Or.inr k_nonneg
  refine Or.inl ?_
  rcases pullback_le_or_zero_invariant h_boundary_class T Y k' q g hT hT' hP with h | hle
  · exact absurd h k_nonneg
  rcases (le_iff_lt_or_eq_chain T.ideal T.mult T.boundary (T.pullback_of_structure Y k' q g).ideal
      (T.pullback_of_structure Y k' q g).mult (T.pullback_of_structure Y k' q g).boundary).mp hle with
    hlt | ⟨exists_orthogonal_nilpotent_element, hmax, homogeneous_submodule_as_span⟩
  · exact hlt
  exfalso
  have hch := characteristic_subvariety_image_under_pullback T Y k' q g homogeneous_submodule_as_span
  have hc := pullback_characteristic_subvariety_eq_comap h_boundary_class T Y k' q g hT hT' hP exists_orthogonal_nilpotent_element.symm hmax.symm hch
  rw [htop] at hc
  exact ideal_sheaf_not_top h_boundary_class hT' k_nonneg hc

theorem main_theorem_from_smooth_pullback (h_boundary_class : boundary_theory_class.{u})
    (H : ∀ (T : torsion_data.{u}), valid_triple T →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
        valid_triple (T.pullback_structure Y q h) →
        boundary_morphism_structure T Y T.base q h) :
    smooth_pullback_ideal_compatibility.{u} := by
  intro T hT Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq hT'
  have : AlgebraicGeometry.Smooth h := aeval_homogeneous_scaling_span_integrality_transcendence
  have iterated_tower_bounds_2 : valid_triple (T.pullback_of_structure Y T.base q h) := by
    rw [torsion_data.pullback_with_base_field_eq_specialized T Y q h]
    exact hT'
  have hP : boundary_morphism_structure T Y T.base q h := H T hT Y q h hq hT'
  refine ⟨pullback_le_or_zero_invariant h_boundary_class T Y T.base q h hT iterated_tower_bounds_2 hP, ?_, ?_⟩
  · rintro ⟨hrank, forall_symmetric_matrix, rank_hypothesis⟩
    have exists_orthogonal_nilpotent_element : minimal_cover_size (T.pullback_of_structure Y T.base q h).ideal (T.pullback_of_structure Y T.base q h).mult
        (T.pullback_of_structure Y T.base q h).boundary = minimal_cover_size T.ideal T.mult T.boundary := hrank.symm
    have hmax : max_invariant_at_min_size (T.pullback_of_structure Y T.base q h).ideal (T.pullback_of_structure Y T.base q h).mult
        (T.pullback_of_structure Y T.base q h).boundary = max_invariant_at_min_size T.ideal T.mult T.boundary := forall_symmetric_matrix.symm
    have hch : optimal_index_set (T.pullback_of_structure Y T.base q h).ideal
        (T.pullback_of_structure Y T.base q h).mult (T.pullback_of_structure Y T.base q h).boundary =
        Finset.image (boundary_index_forward T Y T.base q h) (optimal_index_set T.ideal T.mult T.boundary) :=
      characteristic_subvariety_image_under_pullback T Y T.base q h rank_hypothesis
    exact pullback_characteristic_subvariety_eq_comap h_boundary_class T Y T.base q h hT iterated_tower_bounds_2 hP exists_orthogonal_nilpotent_element hmax hch
  · intro htop
    exact top_comap_implies_ordering_or_zero h_boundary_class T Y T.base q h hT iterated_tower_bounds_2 hP htop

end ideal_sheaf_list_equivalence

end ideal_sheaf_smooth_resolution

end
