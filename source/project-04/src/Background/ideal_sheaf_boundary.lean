import Mathlib
import Background.ideal_sheaf_lifting
import Background.locally_principal_ideal_sheaf
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.flat_ideal_sheaf_pullback
import Background.ideal_sheaf_operations
import Background.saturation_ideal_localization
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.irreducible_decomp_ideal_sheaf
import Background.torsion_triple_reconstruction
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.finset_lex_order_preservation
import Background.boundary_ideal_tower_data
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_list_equiv
import Background.boundary_index_pullback
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

noncomputable abbrev admissible_chart_construction (T : torsion_data.{u}) : torsion_data.{u} :=
  @torsion_data.mk T.base T.instField
    (ideal_sheaf_blowup (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary) ≫ T.stratum_inclusion)
    (twisted_gl_map (T.ideal.comap (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary)))
      ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap
        (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))) T.mult)
    T.mult
    (extend_ideal_sheaf_list (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))
      (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)

private theorem foldr_mul_eq_finprod_ideal_sheaf_ideal_sheaf_smooth_resolution_3 {Y : Scheme.{u}} :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      List.foldr (· * ·) (⊤ : Y.IdealSheafData) (List.ofFn F) = ∏ i, F i := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [List.ofFn_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.prod_empty]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

private theorem comap_distributes_over_finprod_ideal_sheaf {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      (∏ i, F i).comap f = ∏ i, (F i).comap f := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.comap_mul, ih, Fin.prod_univ_succ]

private theorem comap_product_expansion_with_exponent_split {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (W : X'.Opens)
    (a : Fin L.length → ℕ) (d : ℕ) :
    (∏ i : Fin (extend_ideal_sheaf_list π Z L).length,
        (((extend_ideal_sheaf_list π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      = (∏ i : Fin L.length, ((ideal_sheaf_data_ker_of_morphism π Z (L.get i)).comap W.ι) ^ a i)
          * ((ideal_sheaf_data_comap π Z).comap W.ι) ^ d := by
  classical
  have hlen : (extend_ideal_sheaf_list π Z L).length = L.length + 1 := extend_ideal_sheaf_list_length π Z L
  have hg1 : ∀ j : Fin L.length,
      (extend_ideal_sheaf_list π Z L).get (Fin.cast hlen.symm (Fin.castSucc j))
        = ideal_sheaf_data_ker_of_morphism π Z (L.get j) := by
    intro j
    simp [extend_ideal_sheaf_list, List.get_eq_getElem, j.isLt]
  have hg2 : (extend_ideal_sheaf_list π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = ideal_sheaf_data_comap π Z := by
    simp [extend_ideal_sheaf_list, List.get_eq_getElem]
  rw [Fintype.prod_equiv (finCongr hlen)
      (fun i : Fin (extend_ideal_sheaf_list π Z L).length =>
        (((extend_ideal_sheaf_list π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      (fun j : Fin (L.length + 1) =>
        (((extend_ideal_sheaf_list π Z L).get (Fin.cast hlen.symm j)).comap W.ι) ^
          (if hj : (j : ℕ) < L.length then a ⟨j, hj⟩ else d))
      (fun i => by simp)]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro j _
    rw [hg1 j]
    exact congrArg (fun t : ℕ => ((ideal_sheaf_data_ker_of_morphism π Z (L.get j)).comap W.ι) ^ t) (dif_pos j.isLt)
  · rw [hg2, dif_neg (by simp : ¬ ((Fin.last L.length : Fin (L.length + 1)) : ℕ) < L.length)]

private theorem boundary_point_membership_criterion (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (blowup_down : normalized_blowup π Z)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.stratum_inclusion))
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion Z T.boundary)
    (support_subset_vanishing_2 : (↑Z.support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set T.ideal T.mult)
    (h_subscheme_mem : (↑Z.support : Set ↥T.scheme) = ⋃₀ valid_cover_set T.ideal T.mult T.boundary)
    (J : X'.IdealSheafData)
    (left_kernel_of_one_minus_eps : (Z.comap π) ^ T.mult * J = T.ideal.comap π)
    (x' : ↥X') (hx' : x' ∈ ideal_sheaf_vanishing_set J T.mult) :
    ideal_sheaf_list_equivalence.boundary_condition_ideal_sheaf_list_equivalence (extend_ideal_sheaf_list π Z T.boundary) J x' := by
  classical
  have h_compl_support_iff : ∀ y : ↥T.scheme, y ∈ (Z.support.compl : T.scheme.Opens) ↔ y ∉ Z.support :=
    fun y => Iff.rfl
  have coeff_complex_height_bound : π x' ∈ ideal_sheaf_vanishing_set T.ideal T.mult := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · exact support_subset_vanishing_2 (by exact Scheme.IdealSheafData.comap_support_iff.1 hxe)
    · have h1 : (T.mult : ℕ∞) ≤ ideal_sheaf_order J x' := (ideal_sheaf_vanishing_set_mem _ _ _).1 hx'
      have h2 : ideal_sheaf_order J x' ≤ ideal_sheaf_order (T.ideal.comap π) x' := by
        have hmul := ideal_sheaf_order_mul_le_add ((Z.comap π) ^ T.mult) J x'
        rw [left_kernel_of_one_minus_eps] at hmul
        exact le_trans le_add_self hmul
      have h3 : ideal_sheaf_order (T.ideal.comap π) x' = ideal_sheaf_order T.ideal (π x') := by
        refine h_boundary_class.field_cond T hT.valid _ π Z blowup_down x' ?_ T.ideal
        rw [ideal_sheaf_data_comap_eq]
        exact hxe
      exact (ideal_sheaf_vanishing_set_mem _ _ _).2 (by rw [← h3]; exact le_trans h1 h2)
  obtain ⟨U, h_mem_u, a, h_nat_degree_bound_2⟩ := hT.boundary_condition_2 (π x') coeff_complex_height_bound
  have hbt : ∀ i : Fin T.boundary.length, ∃ (V : X'.Opens) (ε : ℕ),
      x' ∈ V ∧ (ε = 0 ∨ ε = 1) ∧
        (ε = 1 ↔ ∃ O : T.scheme.Opens, π x' ∈ O ∧
          (↑Z.support : Set ↥T.scheme) ∩ (↑O : Set ↥T.scheme) ⊆
            (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
        ((T.boundary.get i).comap π).comap V.ι =
          (ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get i)).comap V.ι *
            (ideal_sheaf_data_comap π Z).comap V.ι ^ ε := by
    intro i
    exact h_boundary_class.h_boundary_2 T hT.valid Z aeval_homogeneous_scaling_span_integrality_transcendence h_regular_embedding_2
      _ π blowup_down (T.boundary.get i) (List.getElem_mem i.isLt) x'
  choose canonical_lift eval_shifted hxV h_eval_shifted h_lift_bound lift_shift_bound using hbt
  set e := ∑ i : Fin T.boundary.length, eval_shifted i * a i with euler_eval_def
  have mem_map_witness : T.mult ≤ e := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · have h_z_eq : π x' ∈ Z.support := Scheme.IdealSheafData.comap_support_iff.1 hxe
      obtain ⟨C, hC, hzC⟩ : ∃ C ∈ valid_cover_set T.ideal T.mult T.boundary, π x' ∈ C := by
        have hmem : π x' ∈ ⋃₀ valid_cover_set T.ideal T.mult T.boundary := by
          rw [← h_subscheme_mem]; exact h_z_eq
        exact hmem
      have h_divisibility_2 : C ∈ maximal_irreducible_components T.boundary (optimal_index_set T.ideal T.mult T.boundary) :=
        valid_cover_subset_of_indexed_covers _ _ _ hC
      have add_order_eq_n : irreducible_set_invariant T.ideal C
          = ((∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
        boundary_component_multiplicity_eq_sum h_boundary_class hT h_divisibility_2 hzC U h_mem_u a h_nat_degree_bound_2
      have weight_bound : irreducible_set_invariant T.ideal C = max_invariant_at_min_size T.ideal T.mult T.boundary :=
        ((mem_valid_cover_set_iff T.ideal T.mult T.boundary C).1 hC).2
      have hmax : (T.mult : ℕ∞) ≤ max_invariant_at_min_size T.ideal T.mult T.boundary := by
        have kernel_nonzero : minimal_cover_size T.ideal T.mult T.boundary ≠ 0 := by
          intro h0
          have hemp : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme) :=
            vanishing_locus_empty_when_obstruction_zero h_boundary_class hT h0
          have : π x' ∈ (∅ : Set ↥T.scheme) := by rw [← hemp]; exact coeff_complex_height_bound
          exact this.elim
        exact (max_multiplicity_properties h_boundary_class hT kernel_nonzero).2.2.1
      have hsum : T.mult ≤ ∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
          rw [← add_order_eq_n, weight_bound]; exact hmax
        exact_mod_cast hcast
      have h_eval_shifted_eq_one : ∀ j ∈ optimal_index_set T.ideal T.mult T.boundary, eval_shifted j = 1 := by
        intro j hj
        refine (h_lift_bound j).2 ⟨⊤, trivial, ?_⟩
        intro y hy
        have hy1 : y ∈ (↑Z.support : Set ↥T.scheme) := hy.1
        rw [h_subscheme_mem] at hy1
        obtain ⟨C', hC', h_intro_var_47⟩ := hy1
        exact (boundary_support_iff_index_in_J h_boundary_class hT
          (valid_cover_subset_of_indexed_covers _ _ _ hC') j).2 hj h_intro_var_47
      calc T.mult ≤ ∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j := hsum
        _ = ∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, eval_shifted j * a j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [h_eval_shifted_eq_one j hj, one_mul]
        _ ≤ e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have h_z_eq : π x' ∉ Z.support := fun hc => hxe (Scheme.IdealSheafData.comap_support_iff.2 hc)
      have h_eval_shifted_eq_one : ∀ i : Fin T.boundary.length, eval_shifted i = 1 := by
        intro i
        refine (h_lift_bound i).2 ⟨Z.support.compl, (h_compl_support_iff (π x')).2 h_z_eq, ?_⟩
        intro y hy
        have hy2 : y ∉ Z.support := (h_compl_support_iff y).1 hy.2
        exact absurd hy.1 hy2
      have h_ideal_sheaf_order_4 : ideal_sheaf_order T.ideal (π x')
          = ((∑ j ∈ support_index_finset T.boundary (π x'), a j : ℕ) : ℕ∞) :=
        point_multiplicity_eq_sum h_boundary_class hT (π x') U h_mem_u a h_nat_degree_bound_2
      have h1 : (T.mult : ℕ∞) ≤ ideal_sheaf_order T.ideal (π x') := (ideal_sheaf_vanishing_set_mem _ _ _).1 coeff_complex_height_bound
      have hsum : T.mult ≤ ∑ j ∈ support_index_finset T.boundary (π x'), a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ support_index_finset T.boundary (π x'), a j : ℕ) : ℕ∞) := by
          rw [← h_ideal_sheaf_order_4]; exact h1
        exact_mod_cast hcast
      calc T.mult ≤ ∑ j ∈ support_index_finset T.boundary (π x'), a j := hsum
        _ ≤ ∑ j : Fin T.boundary.length, a j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = e := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [h_eval_shifted_eq_one j, one_mul]
  set W : X'.Opens :=
    ⟨(⋂ i : Fin T.boundary.length, ((canonical_lift i : X'.Opens) : Set ↥X'))
        ∩ ((π ⁻¹ᵁ U : X'.Opens) : Set ↥X'),
      (isOpen_iInter_of_finite fun i => (canonical_lift i).isOpen).inter (π ⁻¹ᵁ U).isOpen⟩ with h_span_2
  have hxW : x' ∈ W := ⟨Set.mem_iInter.2 (fun i => hxV i), h_mem_u⟩
  have hWU : W ≤ π ⁻¹ᵁ U := fun y hy => hy.2
  have main_hypothesis_chain_two_unconditional : ∀ i : Fin T.boundary.length,
      ((T.boundary.get i).comap π).comap W.ι =
        (ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get i)).comap W.ι
          * ((Z.comap π).comap W.ι) ^ eval_shifted i := by
    intro i
    have hle : W ≤ canonical_lift i := fun y hy => Set.mem_iInter.1 hy.1 i
    have jacobian_eq := congrArg (fun A => A.comap (X'.homOfLE hle)) (lift_shift_bound i)
    simpa [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
      ← ideal_sheaf_localization_compat, ideal_sheaf_data_comap_eq] using jacobian_eq
  have hcomp : ((X'.homOfLE hWU) ≫ (π ∣_ U)) ≫ U.ι = W.ι ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hg : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) = (A.comap π).comap W.ι := by
    intro A
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomp]
  rw [foldr_mul_eq_finprod_ideal_sheaf_ideal_sheaf_smooth_resolution_3] at h_nat_degree_bound_2
  have h_comap_eq_2 : (T.ideal.comap π).comap W.ι =
      ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
    calc (T.ideal.comap π).comap W.ι
        = (T.ideal.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) := (hg _).symm
      _ = (∏ i : Fin T.boundary.length, ((T.boundary.get i).comap U.ι) ^ a i).comap
            ((X'.homOfLE hWU) ≫ (π ∣_ U)) := by rw [h_nat_degree_bound_2]
      _ = ∏ i : Fin T.boundary.length,
            (((T.boundary.get i).comap U.ι) ^ a i).comap
              ((X'.homOfLE hWU) ≫ (π ∣_ U)) := comap_distributes_over_finprod_ideal_sheaf _ _
      _ = ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [Scheme.IdealSheafData.comap_pow, hg]
  have H_product_rule : (T.ideal.comap π).comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [h_comap_eq_2]
    have log_height_bound : ∀ i : Fin T.boundary.length,
        (((T.boundary.get i).comap π).comap W.ι) ^ a i
          = ((ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get i)).comap W.ι) ^ a i
              * (((Z.comap π).comap W.ι) ^ (eval_shifted i * a i)) := by
      intro i
      rw [main_hypothesis_chain_two_unconditional i, mul_pow, ← pow_mul]
    rw [Finset.prod_congr rfl (fun i _ => log_height_bound i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have h_locally_principal_4 : locally_principal_ideal ((Z.comap π).comap W.ι) := by
    have h0 : locally_principal_ideal (Z.comap π) := by
      have hc := invertible_pullback blowup_down
      rwa [ideal_sheaf_data_comap_eq] at hc
    exact h0.open_immersion_preserves_gen_generic W.ι
  have comap_mult_eq : ((Z.comap π).comap W.ι) ^ T.mult * J.comap W.ι
      = (T.ideal.comap π).comap W.ι := by
    rw [← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul, left_kernel_of_one_minus_eps]
  have hrw : ((Z.comap π).comap W.ι) ^ T.mult *
      ((∏ i : Fin T.boundary.length,
          ((ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult))
      = (∏ i : Fin T.boundary.length,
          ((ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [← mul_assoc, mul_comm (((Z.comap π).comap W.ι) ^ T.mult), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' mem_map_witness]
  have h_aux_6 : J.comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult) := by
    refine ideal_sheaf_pow_mul_cancel h_locally_principal_4 T.mult ?_
    rw [comap_mult_eq, hrw, H_product_rule]
  refine ⟨W, hxW, fun i => if hi : (i : ℕ) < T.boundary.length then a ⟨i, hi⟩ else e - T.mult, ?_⟩
  rw [foldr_mul_eq_finprod_ideal_sheaf_ideal_sheaf_smooth_resolution_3,
    comap_product_expansion_with_exponent_split π Z T.boundary W a (e - T.mult), ideal_sheaf_data_comap_eq]
  exact h_aux_6

theorem nonvanishing_discriminant_implies_valid_structure (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    ideal_sheaf_list_equivalence.valid_triple (admissible_chart_construction T) := by
  refine ⟨?_, ?_⟩
  · have key := h_boundary_class.torsion_hypothesis_map T hT.valid
      (deformation_data_ideal_sheaf_smooth_resolution.make_tower_data T.stratum_inclusion T.ideal T.mult T.boundary
        (refined_ideal_sheaf T.ideal T.mult T.boundary)
        (ideal_sheaf_subscheme_is_smooth h_boundary_class hT h) (smoothness_property_of_ideal_sheaf h_boundary_class hT h)
        (support_subset_of_nonzero_boundary h_boundary_class hT h)
        (ideal_factorization_via_projection h_boundary_class hT h)).to_ideal_sheaf_data 1
      (by rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq]; exact Nat.le_refl 1)
    exact key
  · intro x' hx'
    refine boundary_point_membership_criterion h_boundary_class hT
      (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))
      (refined_ideal_sheaf T.ideal T.mult T.boundary)
      (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property _)
      (ideal_sheaf_subscheme_is_smooth h_boundary_class hT h)
      (smoothness_property_of_ideal_sheaf h_boundary_class hT h)
      (support_subset_of_nonzero_boundary h_boundary_class hT h)
      (by
        rw [support_equals_target_locus h_boundary_class hT h, target_equals_union_of_valid_covers])
      (twisted_gl_map (T.ideal.comap (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary)))
        ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap
          (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))) T.mult)
      (ideal_quotient_by_power_spec _ _ _ (ideal_factorization_via_projection h_boundary_class hT h))
      x' hx'

private theorem boundary_component_dim_bound (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (d : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hlen : 1 ≤ d.length) :
    scheme_dim (d.obj 1) ≤ T.dim := by
  have key := h_boundary_class.good_hyp_implies T hT.valid d.to_ideal_sheaf_data 1
    (by rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq]; exact hlen)
  rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_obj_eq] at key

theorem constructed_scheme_dim_le_original (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    scheme_dim (admissible_chart_construction T).scheme ≤ T.dim :=
  boundary_component_dim_bound h_boundary_class hT
    (deformation_data_ideal_sheaf_smooth_resolution.make_tower_data T.stratum_inclusion T.ideal T.mult T.boundary
      (refined_ideal_sheaf T.ideal T.mult T.boundary)
      (ideal_sheaf_subscheme_is_smooth h_boundary_class hT h) (smoothness_property_of_ideal_sheaf h_boundary_class hT h)
      (support_subset_of_nonzero_boundary h_boundary_class hT h)
      (ideal_factorization_via_projection h_boundary_class hT h))
    (Nat.le_refl 1)

private theorem ideal_val_agrees_off_support (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (Z : T.scheme.IdealSheafData) (hπ : normalized_blowup π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π) (x' : ↥X')
    (hx' : x' ∉ (Z.comap π).support) :
    ideal_sheaf_order I' x' = ideal_sheaf_order T.ideal (π x') := by
  have h1 : stalk_ideal (Z.comap π) x' = 1 := by
    rw [Ideal.one_eq_top]
    by_contra hc
    exact hx' ((mem_support_iff_stalk_ne_top _ _).2 hc)
  have h2 : stalk_ideal (T.ideal.comap π) x' = stalk_ideal I' x' := by
    rw [← hI', stalk_map_mul, stalk_map_pow, h1, one_pow, one_mul]
  have h3 : ideal_sheaf_order I' x' = ideal_sheaf_order (T.ideal.comap π) x' :=
    multiplicity_depends_on_stalk_ideal h2.symm
  rw [h3]
  exact h_boundary_class.field_cond T hT.valid _ π Z hπ x'
    (by rw [ideal_sheaf_data_comap_eq]; exact hx') T.ideal

private theorem reindex_get_comap_list {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (extend_ideal_sheaf_list π Z L).get (extend_ideal_sheaf_list_index_cast π Z L j) = ideal_sheaf_data_ker_of_morphism π Z (L.get j) := by
  simp [extend_ideal_sheaf_list, List.get_eq_getElem, extend_ideal_sheaf_list_index_cast_val, j.isLt]

private theorem reindex_special_index_gives_comap_Z {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (extend_ideal_sheaf_list π Z L).get (last_index_in_extended_list π Z L) = Z.comap π := by
  have hlen : (extend_ideal_sheaf_list π Z L).length = L.length + 1 :=
    extend_ideal_sheaf_list_length π Z L
  have hg2 : (extend_ideal_sheaf_list π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = ideal_sheaf_data_comap π Z := by
    simp [extend_ideal_sheaf_list, List.get_eq_getElem]
  have hfin : last_index_in_extended_list π Z L = Fin.cast hlen.symm (Fin.last L.length) := by
    apply Fin.val_injective
    simp [last_index_nat_eq_length]
  rw [hfin, hg2, ideal_sheaf_data_comap_eq]

private theorem reindex_map_injective_ideal_sheaf_smooth_resolution {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (extend_ideal_sheaf_list_index_cast π Z L) := by
  intro i j hij
  apply Fin.val_injective
  have h := congrArg (fun z : Fin (extend_ideal_sheaf_list π Z L).length => (z : ℕ)) hij
  simpa [extend_ideal_sheaf_list_index_cast_val] using h

private theorem reindex_map_strict_mono {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : StrictMono (extend_ideal_sheaf_list_index_cast π Z L) := by
  intro i j hij
  rw [Fin.lt_def, extend_ideal_sheaf_list_index_cast_val, extend_ideal_sheaf_list_index_cast_val]
  exact hij

private theorem reindex_preserves_finset_card {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (S : Finset (Fin L.length)) :
    ideal_sheaf_list_equivalence.positions_list (Finset.image (extend_ideal_sheaf_list_index_cast π Z L) S)
      = ideal_sheaf_list_equivalence.positions_list S := by
  rw [ideal_sheaf_list_equivalence.finset_image_sort_formula (extend_ideal_sheaf_list_index_cast π Z L)
    (reindex_map_strict_mono π Z L) S]
  simp only [extend_ideal_sheaf_list_index_cast_val]
  rfl

private theorem reindex_image_erase_special_index {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (extend_ideal_sheaf_list π Z L).length)) :
    Finset.image (extend_ideal_sheaf_list_index_cast π Z L) (filter_indices_via_embedding π Z L J') = J'.erase (last_index_in_extended_list π Z L) := by
  classical
  have hlen : (extend_ideal_sheaf_list π Z L).length = L.length + 1 :=
    extend_ideal_sheaf_list_length π Z L
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_erase.2 ⟨?_, (mem_filter_indices_iff_ideal_sheaf_smooth_resolution_2 π Z L J' j).1 hj⟩
    intro hc
    have h1 : ((extend_ideal_sheaf_list_index_cast π Z L j : Fin (extend_ideal_sheaf_list π Z L).length) : ℕ) = L.length := by
      rw [hc, last_index_nat_eq_length]
    rw [extend_ideal_sheaf_list_index_cast_val] at h1
    exact absurd h1 (Nat.ne_of_lt j.isLt)
  · intro hi
    obtain ⟨kernel_nonzero, hmem⟩ := Finset.mem_erase.1 hi
    have h1 : (i : ℕ) < (extend_ideal_sheaf_list π Z L).length := i.isLt
    have h2 : (i : ℕ) ≠ L.length := by
      intro hc
      exact kernel_nonzero (Fin.val_injective (by rw [hc, last_index_nat_eq_length]))
    have hlt : (i : ℕ) < L.length := by omega
    have fiber_product_construction : extend_ideal_sheaf_list_index_cast π Z L ⟨(i : ℕ), hlt⟩ = i := Fin.val_injective (by rw [extend_ideal_sheaf_list_index_cast_val])
    refine Finset.mem_image.2 ⟨⟨(i : ℕ), hlt⟩, ?_, fiber_product_construction⟩
    exact (mem_filter_indices_iff_ideal_sheaf_smooth_resolution_2 π Z L J' ⟨(i : ℕ), hlt⟩).2 (by rw [fiber_product_construction]; exact hmem)

private theorem boundary_exponent_sum_bound (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) {x : ↥T.scheme} {U : T.scheme.Opens}
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_nat_degree_bound_2 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (S : Finset (Fin T.boundary.length)) (hS : ∀ j ∈ S, x ∈ (T.boundary.get j).support)
    (hcard : S.card < minimal_cover_size T.ideal T.mult T.boundary) :
    ∑ j ∈ S, a j < T.mult := by
  classical
  by_contra hc
  push Not at hc
  have in_ideal_support : x ∈ (↑(sup_ideal_from_list T.boundary S).support : Set ↥T.scheme) :=
    list_sup_ideal_support T.boundary S x hS
  obtain ⟨C, hxC, hC⟩ := support_point_in_topology_member T.boundary S x in_ideal_support
  have add_order_eq_n : irreducible_set_invariant T.ideal C = ((∑ j ∈ S, a j : ℕ) : ℕ∞) :=
    boundary_component_multiplicity_eq_sum h_boundary_class hT hC hxC U hxU a h_nat_degree_bound_2
  have h_valid_cover : valid_cover_condition T.ideal T.mult T.boundary S.card S C :=
    ⟨rfl, hC, by rw [add_order_eq_n]; exact_mod_cast hc⟩
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hp
    · exfalso
      have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
      rw [hS0, Finset.sum_empty] at hc
      have hm1 : 1 ≤ T.mult := hT.valid.one_le_mult
      omega
    · exact hp
  have hle := (minimal_cover_size_properties T.ideal T.mult T.boundary ⟨S.card, house_one_le_one_house_function_and_theta_polynomials, S, C, h_valid_cover⟩).2.2
    S.card house_one_le_one_house_function_and_theta_polynomials S C h_valid_cover
  omega

private theorem boundary_component_lift_existence (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (morphism_evaluation_at_points : Z = ideal_sheaf_data_from_cover T.boundary (optimal_index_set T.ideal T.mult T.boundary)
      (valid_cover_set T.ideal T.mult T.boundary)
      (preimage_of_valid_cover_union_is_open h_boundary_class hT))
    (hπ : normalized_blowup π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π)
    (J' : Finset (Fin (extend_ideal_sheaf_list π Z T.boundary).length))
    (hnew : last_index_in_extended_list π Z T.boundary ∉ J') {C' : Set ↥X'}
    (hC' : C' ∈ maximal_irreducible_components (extend_ideal_sheaf_list π Z T.boundary) J') :
    ∃ C : Set ↥T.scheme,
      C ∈ maximal_irreducible_components T.boundary (filter_indices_via_embedding π Z T.boundary J') ∧
        C ∉ valid_cover_set T.ideal T.mult T.boundary ∧
        irreducible_set_invariant I' C' = irreducible_set_invariant T.ideal C := by
  classical
  have h_zero_locus_prop := (reindex_image_erase_special_index π Z T.boundary J').trans
    (Finset.erase_eq_of_notMem hnew)
  subst morphism_evaluation_at_points
  obtain ⟨hoff, C, hC, h_bound_25, -, hgen⟩ :=
    h_boundary_class.boundary_divisor_field T hT.valid (optimal_index_set T.ideal T.mult T.boundary)
      (valid_cover_set T.ideal T.mult T.boundary)
      (valid_cover_subset_of_indexed_covers _ _ _)
      (preimage_of_valid_cover_union_is_open h_boundary_class hT) X' π hπ
      (filter_indices_via_embedding π _ T.boundary J') C' (by rw [h_zero_locus_prop]; exact hC')
      (sets_are_irreducible hC').genericPoint
      (sets_have_generic_point hC')
  refine ⟨C, hC, h_bound_25, ?_⟩
  have h_pi_generic : π (sets_are_irreducible hC').genericPoint
      = (sets_are_irreducible hC).genericPoint :=
    hgen _ (sets_have_generic_point hC)
  rw [ideal_val_from_irreducible_decomp I' hC', ideal_val_from_irreducible_decomp T.ideal hC,
    ← h_pi_generic]
  refine ideal_val_agrees_off_support h_boundary_class hT π _ hπ I' hI' _ ?_
  rw [ideal_sheaf_data_comap_eq] at hoff
  exact hoff

private theorem boundary_length_bound_with_cover (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : normalized_blowup π (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : ideal_sheaf_list_equivalence.valid_triple (reconstruct_triple_data T π q I'))
    (J' : Finset (Fin (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
      T.boundary).length))
    (hnew : last_index_in_extended_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ maximal_irreducible_components (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
      T.boundary) J')
    (add_order_eq_n : (T.mult : ℕ∞) ≤ irreducible_set_invariant I' C') :
    minimal_cover_size T.ideal T.mult T.boundary
        ≤ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card + 1 ∧
      ((filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card
          < minimal_cover_size T.ideal T.mult T.boundary →
        irreducible_set_invariant I' C' < max_invariant_at_min_size T.ideal T.mult T.boundary) := by
  classical
  have generic_point_prop : IsGenericPoint (sets_are_irreducible hC').genericPoint C' :=
    sets_have_generic_point hC'
  have h_kernel_nonzero : (sets_are_irreducible hC').genericPoint ∈ C' := by
    have h0 : (sets_are_irreducible hC').genericPoint ∈
        closure ({(sets_are_irreducible hC').genericPoint} : Set ↥X') :=
      subset_closure rfl
    rwa [generic_point_prop] at h0
  have log_height_division_bound : ∀ i : Fin (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
      T.boundary).length, i ∈ J' →
      C' ⊆ (↑((extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        T.boundary).get i).support : Set ↥X') := by
    intro i hi
    exact (h_boundary_class.boundary_cover_subsupport_iff (reconstruct_triple_data T π q I') hT'.valid J' C' hC' i).2 hi
  have h_in_subalgebra : (sets_are_irreducible hC').genericPoint ∈
      ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap π).support := by
    have h1 := log_height_division_bound _ hnew
    rw [reindex_special_index_gives_comap_Z] at h1
    exact h1 h_kernel_nonzero
  have h_pi_in_support : π (sets_are_irreducible hC').genericPoint ∈
      (refined_ideal_sheaf T.ideal T.mult T.boundary).support :=
    Scheme.IdealSheafData.comap_support_iff.1 h_in_subalgebra
  have generic_point_mem_2 : π (sets_are_irreducible hC').genericPoint ∈
      (↑(refined_ideal_sheaf T.ideal T.mult T.boundary).support : Set ↥T.scheme) := h_pi_in_support
  rw [support_equals_target_locus h_boundary_class hT h, target_equals_union_of_valid_covers] at generic_point_mem_2
  obtain ⟨C₀, h_valid_cover_2, h_nilpotent_2⟩ := generic_point_mem_2
  have h_generic_point_in : π (sets_are_irreducible hC').genericPoint ∈ ideal_sheaf_vanishing_set T.ideal T.mult :=
    support_subset_of_nonzero_boundary h_boundary_class hT h h_pi_in_support
  obtain ⟨U, hU, a, h_nat_degree_bound_2⟩ := hT.boundary_condition_2 _ h_generic_point_in
  have v_le_bound_expr := multiplicity_additive_formula h_boundary_class hT h π q hπ I' hI' hT' hnew hC'
    U hU a h_nat_degree_bound_2 h_valid_cover_2 h_nilpotent_2
  have h_in_minimal_prime : C₀ ∈ maximal_irreducible_components T.boundary (optimal_index_set T.ideal T.mult T.boundary) :=
    valid_cover_subset_of_indexed_covers _ _ _ h_valid_cover_2
  have h_irred_invariant_2 : irreducible_set_invariant T.ideal C₀
      = ((∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    boundary_component_multiplicity_eq_sum h_boundary_class hT h_in_minimal_prime h_nilpotent_2 U hU a h_nat_degree_bound_2
  have h_irred_set_eq : irreducible_set_invariant T.ideal C₀ = max_invariant_at_min_size T.ideal T.mult T.boundary :=
    ((mem_valid_cover_set_iff _ _ _ C₀).1 h_valid_cover_2).2
  rw [h_irred_invariant_2] at v_le_bound_expr
  obtain ⟨S1, hS1⟩ : ∃ s : ℕ, s = ∑ i ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary)
      T.boundary J', a i := ⟨_, rfl⟩
  obtain ⟨kth_power_subalgebra_galois_action, hS2⟩ : ∃ s : ℕ, s = ∑ j ∈ optimal_index_set T.ideal T.mult T.boundary, a j :=
    ⟨_, rfl⟩
  rw [← hS1, ← hS2] at v_le_bound_expr
  have irred_set_proper : irreducible_set_invariant I' C' < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (le_top : ((S1 : ℕ∞) + (kth_power_subalgebra_galois_action : ℕ∞)) ≤ ⊤) ?_)
    · rw [← v_le_bound_expr]
      exact le_self_add
    · intro hc
      have hcc : ((S1 + kth_power_subalgebra_galois_action : ℕ) : ℕ∞) = ⊤ := by rw [Nat.cast_add]; exact hc
      simp at hcc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt irred_set_proper)
  have hnm : n + T.mult = S1 + kth_power_subalgebra_galois_action := by
    have norm_inv_two_complex_le_one : ((n + T.mult : ℕ) : ℕ∞) = ((S1 + kth_power_subalgebra_galois_action : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_add, hn]
      exact v_le_bound_expr
    exact_mod_cast norm_inv_two_complex_le_one
  have hmn : T.mult ≤ n := by
    have hc3 : ((T.mult : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by rw [hn]; exact add_order_eq_n
    exact_mod_cast hc3
  by_cases hk : (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card
      < minimal_cover_size T.ideal T.mult T.boundary
  · have h_filter_indices : ∀ j ∈ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J',
        π (sets_are_irreducible hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      have h1 := log_height_division_bound _ ((mem_filter_indices_iff_ideal_sheaf_smooth_resolution_2 _ _ _ _ j).1 hj)
      rw [reindex_get_comap_list] at h1
      have h2 : (sets_are_irreducible hC').genericPoint ∈
          (ideal_sheaf_data_ker_of_morphism π (refined_ideal_sheaf T.ideal T.mult T.boundary)
            (T.boundary.get j)).support := h1 h_kernel_nonzero
      have h3 : (sets_are_irreducible hC').genericPoint ∈
          ((T.boundary.get j).comap π).support :=
        Scheme.IdealSheafData.support_antitone (comap_ideal_le_ideal_sheaf_map π _ _) h2
      exact Scheme.IdealSheafData.comap_support_iff.1 h3
    have hp : S1 < T.mult := by
      rw [hS1]
      exact boundary_exponent_sum_bound h_boundary_class hT hU a h_nat_degree_bound_2 _ h_filter_indices hk
    have optimal_index_card : (optimal_index_set T.ideal T.mult T.boundary).card
        = minimal_cover_size T.ideal T.mult T.boundary := minimal_index_card_equals_boundary_count h_boundary_class hT h
    have h_optimal : ∀ j ∈ optimal_index_set T.ideal T.mult T.boundary,
        π (sets_are_irreducible hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      exact (boundary_support_iff_index_in_J h_boundary_class hT h_in_minimal_prime j).2 hj h_nilpotent_2
    obtain ⟨j₀, j_in_optimal_set, h_j0_property⟩ : ∃ j₀ ∈ optimal_index_set T.ideal T.mult T.boundary,
        j₀ ∉ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J' := by
      by_contra hc
      push Not at hc
      have hsub : optimal_index_set T.ideal T.mult T.boundary
          ⊆ filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J' :=
        fun j hj => hc j hj
      have hcc := Finset.card_le_card hsub
      omega
    have h_card_bound_16 : (∑ j ∈ (optimal_index_set T.ideal T.mult T.boundary).erase j₀, a j) < T.mult := by
      refine boundary_exponent_sum_bound h_boundary_class hT hU a h_nat_degree_bound_2 _
        (fun j hj => h_optimal j (Finset.mem_of_mem_erase hj)) ?_
      have hce := Finset.card_erase_of_mem j_in_optimal_set
      omega
    have hsplit : (∑ j ∈ (optimal_index_set T.ideal T.mult T.boundary).erase j₀, a j) + a j₀ = kth_power_subalgebra_galois_action := by
      rw [hS2]
      exact Finset.sum_erase_add _ _ j_in_optimal_set
    have h_mult_bound_sum : T.mult ≤ ∑ j ∈ insert j₀ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        T.boundary J'), a j := by
      rw [Finset.sum_insert h_j0_property, ← hS1]
      omega
    have h_generic_point_mem : π (sets_are_irreducible hC').genericPoint ∈
        (↑(sup_ideal_from_list T.boundary (insert j₀ (filter_indices_via_embedding π
          (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J'))).support : Set ↥T.scheme) := by
      refine list_sup_ideal_support T.boundary _ _ ?_
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj2
      · exact h_optimal _ j_in_optimal_set
      · exact h_filter_indices _ hj2
    obtain ⟨C, hxC, h_max_irred⟩ :=
      support_point_in_topology_member T.boundary _ _ h_generic_point_mem
    have base_change_eq : irreducible_set_invariant T.ideal C
        = ((∑ j ∈ insert j₀ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary)
            T.boundary J'), a j : ℕ) : ℕ∞) :=
      boundary_component_multiplicity_eq_sum h_boundary_class hT h_max_irred hxC U hU a h_nat_degree_bound_2
    have h_valid_cover : valid_cover_condition T.ideal T.mult T.boundary
        (insert j₀ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J')).card
        (insert j₀ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J')) C :=
      ⟨rfl, h_max_irred, by rw [base_change_eq]; exact_mod_cast h_mult_bound_sum⟩
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ (insert j₀ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        T.boundary J')).card := Finset.card_pos.2 ⟨j₀, Finset.mem_insert_self _ _⟩
    have h_cover_property_2 := (minimal_cover_size_properties T.ideal T.mult T.boundary ⟨_, house_one_le_one_house_function_and_theta_polynomials, _, _, h_valid_cover⟩).2.2
      _ house_one_le_one_house_function_and_theta_polynomials _ _ h_valid_cover
    have h_card_sum_3 : (insert j₀ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        T.boundary J')).card
        ≤ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card + 1 :=
      Finset.card_insert_le _ _
    refine ⟨by omega, fun _ => ?_⟩
    rw [← hn, ← h_irred_set_eq, h_irred_invariant_2, ← hS2]
    have hlt : n < kth_power_subalgebra_galois_action := by omega
    exact_mod_cast hlt
  · exact ⟨by omega, fun hc => absurd hc hk⟩

private theorem measure_decreases_under_pullback (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T) (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (h_div_2 : refined_ideal_sheaf T.ideal T.mult T.boundary =
      ideal_sheaf_data_from_cover T.boundary (optimal_index_set T.ideal T.mult T.boundary)
        (valid_cover_set T.ideal T.mult T.boundary)
        (preimage_of_valid_cover_union_is_open h_boundary_class hT))
    (hπ : normalized_blowup π (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : ideal_sheaf_list_equivalence.valid_triple (reconstruct_triple_data T π q I'))
    (h' : minimal_cover_size I' T.mult
      (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) ≠ 0) :
    minimal_cover_size T.ideal T.mult T.boundary
        < minimal_cover_size I' T.mult
          (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) ∨
      (minimal_cover_size T.ideal T.mult T.boundary
          = minimal_cover_size I' T.mult
            (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) ∧
        (max_invariant_at_min_size I' T.mult
              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
            < max_invariant_at_min_size T.ideal T.mult T.boundary ∨
          (max_invariant_at_min_size T.ideal T.mult T.boundary
              = max_invariant_at_min_size I' T.mult
                (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) ∧
            List.Lex (· < ·)
              (ideal_sheaf_list_equivalence.positions_list (optimal_index_set T.ideal T.mult T.boundary))
              (ideal_sheaf_list_equivalence.positions_list
                (optimal_index_set I' T.mult
                  (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
                    T.boundary)))))) := by
  classical
  have hA : ∀ (J' : Finset (Fin (extend_ideal_sheaf_list π
        (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary).length)) (C' : Set ↥X'),
      C' ∈ maximal_irreducible_components (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        T.boundary) J' →
      (T.mult : ℕ∞) ≤ irreducible_set_invariant I' C' → 1 ≤ J'.card →
      minimal_cover_size T.ideal T.mult T.boundary ≤ J'.card := by
    intro J' C' hmem h_house_bound_7 house_one_le_one_house_function_and_theta_polynomials
    by_cases hnew : last_index_in_extended_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary ∈ J'
    · have hx := boundary_length_bound_with_cover h_boundary_class hT h π q hπ I' hI' hT' J' hnew hmem
        h_house_bound_7
      have h_card_erase := Finset.card_erase_of_mem hnew
      have h_zero_locus_prop := reindex_image_erase_special_index π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        T.boundary J'
      have h_card_image_le : (Finset.image (extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
            (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J')).card
          = (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (reindex_map_injective_ideal_sheaf_smooth_resolution π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
      rw [h_zero_locus_prop] at h_card_image_le
      have h1 := hx.1
      omega
    · obtain ⟨C, hC, -, irred_set_eq⟩ :=
        boundary_component_lift_existence h_boundary_class hT π (refined_ideal_sheaf T.ideal T.mult T.boundary)
          h_div_2 hπ I' hI' J' hnew hmem
      have h_zero_locus_prop := (reindex_image_erase_special_index π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
        J').trans (Finset.erase_eq_of_notMem hnew)
      have h_card_image_le : (Finset.image (extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
            (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J')).card
          = (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (reindex_map_injective_ideal_sheaf_smooth_resolution π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
      rw [h_zero_locus_prop] at h_card_image_le
      have h_valid_cover : valid_cover_condition T.ideal T.mult T.boundary
          (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J').card
          (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary J') C :=
        ⟨rfl, hC, by rw [← irred_set_eq]; exact h_house_bound_7⟩
      have one_mem_phi : 1 ≤ (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary)
          T.boundary J').card := by omega
      have hle := (minimal_cover_size_properties T.ideal T.mult T.boundary ⟨_, one_mem_phi, _, _, h_valid_cover⟩).2.2
        _ one_mem_phi _ _ h_valid_cover
      omega
  obtain ⟨J₁, C₁, h_valid_cover_4⟩ := minimal_cover_size_achieved I' T.mult
    (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) h'
  have h_card_eq_min : J₁.card = minimal_cover_size I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) ∧
      C₁ ∈ maximal_irreducible_components (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        T.boundary) J₁ ∧ (T.mult : ℕ∞) ≤ irreducible_set_invariant I' C₁ := h_valid_cover_4
  obtain ⟨h_destruct, h_mem_witness_2, h_ideal_sheaf_bound⟩ := h_card_eq_min
  have h_one_mem : 1 ≤ J₁.card := by
    rw [h_destruct]
    exact Nat.pos_of_ne_zero h'
  have h_single_le_sum : minimal_cover_size T.ideal T.mult T.boundary
      ≤ minimal_cover_size I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) := by
    rw [← h_destruct]
    exact hA J₁ C₁ h_mem_witness_2 h_ideal_sheaf_bound h_one_mem
  rcases lt_or_eq_of_le h_single_le_sum with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, ?_⟩
  have h_exists_set : ∃ C : Set ↥X',
      valid_cover_condition I' T.mult
          (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
          (minimal_cover_size I' T.mult
            (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))
          (optimal_index_set I' T.mult
            (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)) C ∧
        irreducible_set_invariant I' C = max_invariant_at_min_size I' T.mult
          (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) :=
    (minimal_index_exists_and_is_lex_minimal h_boundary_class hT' h').1
  obtain ⟨C', constant_exists, h_c'_bound⟩ := h_exists_set
  have h_factorization_support : (optimal_index_set I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)).card
        = minimal_cover_size I' T.mult
          (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) ∧
      C' ∈ maximal_irreducible_components (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
        (optimal_index_set I' T.mult
          (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)) ∧
      (T.mult : ℕ∞) ≤ irreducible_set_invariant I' C' := constant_exists
  obtain ⟨h_witness_9, h_decomp_9, h_third_comp⟩ := h_factorization_support
  by_cases hnew : last_index_in_extended_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary ∈
      optimal_index_set I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
  · left
    have hx := boundary_length_bound_with_cover h_boundary_class hT h π q hπ I' hI' hT' _ hnew h_decomp_9
      h_third_comp
    have h_card_erase := Finset.card_erase_of_mem hnew
    have h_zero_locus_prop := reindex_image_erase_special_index π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
      (optimal_index_set I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))
    have h_card_image_le : (Finset.image (extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
          (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
            (optimal_index_set I' T.mult
              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
            (optimal_index_set I' T.mult
              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (reindex_map_injective_ideal_sheaf_smooth_resolution π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
    rw [h_zero_locus_prop] at h_card_image_le
    have sep_poly_cond : minimal_cover_size I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary) ≠ 0 := h'
    have hpos : 1 ≤ (optimal_index_set I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)).card := by
      rw [h_witness_9]
      exact Nat.pos_of_ne_zero sep_poly_cond
    have h_max_lt : (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
        (optimal_index_set I' T.mult
          (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))).card
        < minimal_cover_size T.ideal T.mult T.boundary := by omega
    rw [← h_c'_bound]
    exact hx.2 h_max_lt
  · obtain ⟨C, hC, h_bound_25, irred_set_eq⟩ :=
      boundary_component_lift_existence h_boundary_class hT π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        h_div_2 hπ I' hI' _ hnew h_decomp_9
    have reindex_image_erase := (reindex_image_erase_special_index π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
      (optimal_index_set I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))).trans
      (Finset.erase_eq_of_notMem hnew)
    have h_card_image_le : (Finset.image (extend_ideal_sheaf_list_index_cast π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
          (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
            (optimal_index_set I' T.mult
              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
            (optimal_index_set I' T.mult
              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (reindex_map_injective_ideal_sheaf_smooth_resolution π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
    rw [reindex_image_erase] at h_card_image_le
    have n_d1_card_le_g2 : (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
        (optimal_index_set I' T.mult
          (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))).card
        = minimal_cover_size T.ideal T.mult T.boundary := by
      rw [← h_card_image_le, h_witness_9]
      exact heq.symm
    have h_pos_expr_2 : (T.mult : ℕ∞) ≤ irreducible_set_invariant T.ideal C := by
      rw [← irred_set_eq]
      exact h_third_comp
    have valid_cover : valid_cover_condition T.ideal T.mult T.boundary
        (minimal_cover_size T.ideal T.mult T.boundary)
        (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
          (optimal_index_set I' T.mult
            (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))) C :=
      ⟨n_d1_card_le_g2, hC, h_pos_expr_2⟩
    have moller_remainder : max_invariant_at_min_size I' T.mult
        (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary)
        ≤ max_invariant_at_min_size T.ideal T.mult T.boundary := by
      rw [← h_c'_bound, irred_set_eq]
      exact (max_multiplicity_properties h_boundary_class hT h).2.1 _ _ valid_cover
    rcases lt_or_eq_of_le moller_remainder with fatou_component | fatou_component
    · exact Or.inl fatou_component
    refine Or.inr ⟨fatou_component.symm, ?_⟩
    have irred_set_eq_q_bound : irreducible_set_invariant T.ideal C = max_invariant_at_min_size T.ideal T.mult T.boundary := by
      rw [← irred_set_eq, h_c'_bound, fatou_component]
    have optimal_coprime_pair : norm_dominance T.ideal T.mult T.boundary
        (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
          (optimal_index_set I' T.mult
            (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))) :=
      ⟨C, valid_cover, irred_set_eq_q_bound⟩
    have lex_minimal_index := (minimal_index_exists_and_is_lex_minimal h_boundary_class hT h).2 _ optimal_coprime_pair
    have homogeneous_submodule_as_span : ideal_sheaf_list_equivalence.positions_list (optimal_index_set I' T.mult
          (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))
        = ideal_sheaf_list_equivalence.positions_list
          (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
            (optimal_index_set I' T.mult
              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))) := by
      conv_lhs => rw [← reindex_image_erase]
      exact reindex_preserves_finset_card π (refined_ideal_sheaf T.ideal T.mult T.boundary)
        T.boundary _
    rcases trichotomous_of (List.Lex (· < ·))
        (ideal_sheaf_list_equivalence.positions_list (optimal_index_set T.ideal T.mult T.boundary))
        (ideal_sheaf_list_equivalence.positions_list
          (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
            (optimal_index_set I' T.mult
              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))))
      with h_left_kernel_2 | h_eq_symm | h_left_kernel_2
    · rw [homogeneous_submodule_as_span]
      exact h_left_kernel_2
    · exfalso
      have det_bounds_eq : filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
            (optimal_index_set I' T.mult
              (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary))
          = optimal_index_set T.ideal T.mult T.boundary := by
        ext j
        constructor
        · intro hj
          have h1 : (j : ℕ) ∈ ideal_sheaf_list_equivalence.positions_list
              (filter_indices_via_embedding π (refined_ideal_sheaf T.ideal T.mult T.boundary) T.boundary
                (optimal_index_set I' T.mult
                  (extend_ideal_sheaf_list π (refined_ideal_sheaf T.ideal T.mult T.boundary)
                    T.boundary))) := (ideal_sheaf_list_equivalence.mem_sorted_finset_to_nat_list _ _).2 ⟨j, hj, rfl⟩
          rw [← h_eq_symm] at h1
          obtain ⟨j_cusp_form_discriminant_decay, hj2, h_mul_self_sqrt⟩ := (ideal_sheaf_list_equivalence.mem_sorted_finset_to_nat_list _ _).1 h1
          have poly_subst_rename : j_cusp_form_discriminant_decay = j := Fin.val_injective h_mul_self_sqrt
          rwa [poly_subst_rename] at hj2
        · intro hj
          have h1 : (j : ℕ) ∈ ideal_sheaf_list_equivalence.positions_list
              (optimal_index_set T.ideal T.mult T.boundary) :=
            (ideal_sheaf_list_equivalence.mem_sorted_finset_to_nat_list _ _).2 ⟨j, hj, rfl⟩
          rw [h_eq_symm] at h1
          obtain ⟨j_cusp_form_discriminant_decay, hj2, h_mul_self_sqrt⟩ := (ideal_sheaf_list_equivalence.mem_sorted_finset_to_nat_list _ _).1 h1
          have poly_subst_rename : j_cusp_form_discriminant_decay = j := Fin.val_injective h_mul_self_sqrt
          rwa [poly_subst_rename] at hj2
      apply h_bound_25
      refine (mem_valid_cover_set_iff _ _ _ C).2 ⟨⟨?_, ?_, ?_⟩, irred_set_eq_q_bound⟩
      · exact minimal_index_card_equals_boundary_count h_boundary_class hT h
      · rw [← det_bounds_eq]
        exact hC
      · exact h_pos_expr_2
    · exact absurd h_left_kernel_2 lex_minimal_index

theorem boundary_length_zero_or_strictly_smaller (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0) :
    minimal_cover_size (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
        (admissible_chart_construction T).boundary = 0 ∨
      ideal_sheaf_list_equivalence.monomial_key.join_of_ring_hom_ranges (ideal_sheaf_list_equivalence.def_reindex_slice T.ideal T.mult T.boundary)
        (ideal_sheaf_list_equivalence.def_reindex_slice (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
          (admissible_chart_construction T).boundary) := by
  classical
  by_cases h' : minimal_cover_size (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
      (admissible_chart_construction T).boundary = 0
  · exact Or.inl h'
  refine Or.inr ?_
  have hT' : ideal_sheaf_list_equivalence.valid_triple
      (reconstruct_triple_data T (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))
        (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary) ≫ T.stratum_inclusion)
        (twisted_gl_map (T.ideal.comap (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary)))
          ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap
            (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))) T.mult)) :=
    nonvanishing_discriminant_implies_valid_structure h_boundary_class hT h
  have hI' : ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap
        (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))) ^ T.mult *
      twisted_gl_map (T.ideal.comap (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary)))
        ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap
          (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))) T.mult
      = T.ideal.comap (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary)) :=
    ideal_quotient_by_power_spec _ _ _ (ideal_factorization_via_projection h_boundary_class hT h)
  exact measure_decreases_under_pullback h_boundary_class hT h
    (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))
    (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary) ≫ T.stratum_inclusion)
    (ideal_sheaf_equals_constructed_from_covers h_boundary_class hT h) (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property _) _ hI' hT' h'

noncomputable def boundary_multiplicity_count (T : torsion_data.{u}) : ℕ :=
  {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      valid_cover_condition T.ideal T.mult T.boundary (minimal_cover_size T.ideal T.mult T.boundary) p.1 p.2 ∧
        irreducible_set_invariant T.ideal p.2 = max_invariant_at_min_size T.ideal T.mult T.boundary}.ncard

noncomputable def termination_measure (D : ℕ) (T : torsion_data.{u}) :
    Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (D - minimal_cover_size T.ideal T.mult T.boundary,
    toLex ((max_invariant_at_min_size T.ideal T.mult T.boundary).toNat, boundary_multiplicity_count T))

private theorem enat_toNat_strict_mono {a b : ℕ∞} (hab : a < b) (hb : b ≠ ⊤) :
    a.toNat < b.toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hb
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hab)
  subst hn
  subst hm
  have hmn : m < n := by exact_mod_cast hab
  simpa using hmn

private theorem measure_lt_of_component_lt {D : ℕ} {T1 iterated_tower_bounds : torsion_data.{u}}
    (reduce_polynomial_identity_to_S :
      D - minimal_cover_size T1.ideal T1.mult T1.boundary
          < D - minimal_cover_size iterated_tower_bounds.ideal iterated_tower_bounds.mult iterated_tower_bounds.boundary ∨
        (D - minimal_cover_size T1.ideal T1.mult T1.boundary
            = D - minimal_cover_size iterated_tower_bounds.ideal iterated_tower_bounds.mult iterated_tower_bounds.boundary ∧
          ((max_invariant_at_min_size T1.ideal T1.mult T1.boundary).toNat
              < (max_invariant_at_min_size iterated_tower_bounds.ideal iterated_tower_bounds.mult iterated_tower_bounds.boundary).toNat ∨
            ((max_invariant_at_min_size T1.ideal T1.mult T1.boundary).toNat
                = (max_invariant_at_min_size iterated_tower_bounds.ideal iterated_tower_bounds.mult iterated_tower_bounds.boundary).toNat ∧
              boundary_multiplicity_count T1 < boundary_multiplicity_count iterated_tower_bounds)))) :
    termination_measure D T1 < termination_measure D iterated_tower_bounds := by
  have hgen : ∀ {a b c a' b' c' : ℕ},
      (a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c')))) →
      (toLex (a, toLex (b, c)) : Lex (ℕ × Lex (ℕ × ℕ)))
        < toLex (a', toLex (b', c')) := by
    intro a b c a' b' c' hh
    rcases hh with h1 | ⟨rfl, h1⟩
    · exact Prod.Lex.left _ _ h1
    · refine Prod.Lex.right _ ?_
      rcases h1 with h2 | ⟨rfl, h2⟩
      · exact Prod.Lex.left _ _ h2
      · exact Prod.Lex.right _ h2
  exact hgen reduce_polynomial_identity_to_S

theorem measure_decreases_after_transform (h_boundary_class : boundary_theory_class.{u}) {D : ℕ} {T : torsion_data.{u}}
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    (hD : scheme_dim T.scheme ≤ D)
    (h' : minimal_cover_size (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
      (admissible_chart_construction T).boundary ≠ 0) :
    termination_measure D (admissible_chart_construction T) < termination_measure D T := by
  classical
  have h_valid_triple_2 : ideal_sheaf_list_equivalence.valid_triple (admissible_chart_construction T) :=
    nonvanishing_discriminant_implies_valid_structure h_boundary_class hT h
  have boundary_smaller := (boundary_length_zero_or_strictly_smaller h_boundary_class hT h).resolve_left h'
  have h_main_8 :
      minimal_cover_size T.ideal T.mult T.boundary
          < minimal_cover_size (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
              (admissible_chart_construction T).boundary ∨
        (minimal_cover_size T.ideal T.mult T.boundary
            = minimal_cover_size (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
                (admissible_chart_construction T).boundary ∧
          (max_invariant_at_min_size (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
                (admissible_chart_construction T).boundary
              < max_invariant_at_min_size T.ideal T.mult T.boundary ∨
            (max_invariant_at_min_size T.ideal T.mult T.boundary
                = max_invariant_at_min_size (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
                    (admissible_chart_construction T).boundary ∧
              List.Lex (· < ·)
                (ideal_sheaf_list_equivalence.positions_list (optimal_index_set T.ideal T.mult T.boundary))
                (ideal_sheaf_list_equivalence.positions_list
                  (optimal_index_set (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
                    (admissible_chart_construction T).boundary))))) := boundary_smaller
  refine measure_lt_of_component_lt ?_
  rcases h_main_8 with hrank | ⟨hrank, h_prod_bound⟩
  · left
    obtain ⟨J, C, h_valid_cover⟩ :=
      minimal_cover_size_achieved (admissible_chart_construction T).ideal (admissible_chart_construction T).mult
        (admissible_chart_construction T).boundary h'
    unfold valid_cover_condition at h_valid_cover
    obtain ⟨hcard, h_image_in_r, -⟩ := h_valid_cover
    have hlt : J.card < scheme_dim (admissible_chart_construction T).scheme :=
      h_boundary_class.h_boundary (admissible_chart_construction T) h_valid_triple_2.valid J ⟨C, h_image_in_r⟩
    have hdim : scheme_dim (admissible_chart_construction T).scheme ≤ D :=
      le_trans (constructed_scheme_dim_le_original h_boundary_class hT h) hD
    omega
  · right
    refine ⟨by rw [hrank], ?_⟩
    rcases h_prod_bound with complex_sign_to_zmod2 | ⟨complex_sign_to_zmod2, hpos⟩
    · left
      exact enat_toNat_strict_mono complex_sign_to_zmod2 (max_multiplicity_properties h_boundary_class hT h).2.2.2.ne
    · right
      refine ⟨by rw [complex_sign_to_zmod2], ?_⟩
      exact boundary_count_strictly_decreases h_boundary_class hT h
        (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))
        (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary) ≫ T.stratum_inclusion)
        (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property _)
        (twisted_gl_map (T.ideal.comap (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary)))
          ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap
            (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary))) T.mult)
        (ideal_quotient_by_power_spec _ _ _ (ideal_factorization_via_projection h_boundary_class hT h))
        h_valid_triple_2 h' hrank.symm complex_sign_to_zmod2.symm

private theorem flat_base_change_preserves_structure {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (Z' : Y.IdealSheafData) (morphism_evaluation_at_points : Z' = Z.comap g)
    (I : X.IdealSheafData) (m : ℕ) (L : List X.IdealSheafData) (L' : List Y.IdealSheafData)
    (hL : torsion_data.equivalent_non_top (List.map (fun D => D.comap g) L) L')
    (log_height_division_bound : ∃ J : (ideal_sheaf_blowup Z).IdealSheafData,
      (Z.comap (ideal_sheaf_blowup.proj Z)) ^ m * J = I.comap (ideal_sheaf_blowup.proj Z))
    (matrix_entry_decomp : ∃ J : (ideal_sheaf_blowup Z').IdealSheafData,
      (Z'.comap (ideal_sheaf_blowup.proj Z')) ^ m * J = (I.comap g).comap (ideal_sheaf_blowup.proj Z'))
    (hBC : normalized_blowup (CategoryTheory.Limits.pullback.snd (ideal_sheaf_blowup.proj Z) g) (Z.comap g)) :
    ∃ φ : ideal_sheaf_blowup Z' ⟶ ideal_sheaf_blowup Z, AlgebraicGeometry.Flat φ ∧
      φ ≫ ideal_sheaf_blowup.proj Z = ideal_sheaf_blowup.proj Z' ≫ g ∧
        twisted_gl_map ((I.comap g).comap (ideal_sheaf_blowup.proj Z')) (Z'.comap (ideal_sheaf_blowup.proj Z')) m =
            (twisted_gl_map (I.comap (ideal_sheaf_blowup.proj Z)) (Z.comap (ideal_sheaf_blowup.proj Z)) m).comap φ ∧
          torsion_data.equivalent_non_top
            (List.map (fun D => D.comap φ) (extend_ideal_sheaf_list (ideal_sheaf_blowup.proj Z) Z L))
            (extend_ideal_sheaf_list (ideal_sheaf_blowup.proj Z') Z' L') := by
  classical
  have : AlgebraicGeometry.IsNoetherian (ideal_sheaf_blowup Z) :=
    noetherian_of_ideal_condition (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property Z)
  have : AlgebraicGeometry.IsNoetherian (ideal_sheaf_blowup Z') :=
    noetherian_of_ideal_condition (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property Z')
  have blowup_proj_comap : normalized_blowup (ideal_sheaf_blowup.proj Z') (Z.comap g) := by
    rw [← morphism_evaluation_at_points]
    exact ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property Z'
  obtain ⟨e, hsnd⟩ := blowup_proj_comap.admissible_schemes_isomorphic hBC
  obtain ⟨φ, hφ⟩ : ∃ φ : ideal_sheaf_blowup Z' ⟶ ideal_sheaf_blowup Z, φ = e.hom ≫
      CategoryTheory.Limits.pullback.fst (ideal_sheaf_blowup.proj Z) g := ⟨_, rfl⟩
  have hcomm : φ ≫ ideal_sheaf_blowup.proj Z = ideal_sheaf_blowup.proj Z' ≫ g := by
    rw [hφ, Category.assoc, CategoryTheory.Limits.pullback.condition, ← Category.assoc, hsnd]
  have hsq : IsPullback φ (ideal_sheaf_blowup.proj Z') (ideal_sheaf_blowup.proj Z) g := by
    refine IsPullback.of_iso_pullback ⟨hcomm⟩ e ?_ hsnd
    exact hφ.symm
  have hF : (Z.comap (ideal_sheaf_blowup.proj Z)).comap φ = Z'.comap (ideal_sheaf_blowup.proj Z') := by
    have h1 : (Z.comap (ideal_sheaf_blowup.proj Z)).comap φ = (Z.comap g).comap (ideal_sheaf_blowup.proj Z') := by
      simp only [← Scheme.IdealSheafData.comap_comp]
      rw [hcomm]
    rw [h1, ← morphism_evaluation_at_points]
  have hI : (I.comap (ideal_sheaf_blowup.proj Z)).comap φ = (I.comap g).comap (ideal_sheaf_blowup.proj Z') := by
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomm]
  refine ⟨φ, ?_, hcomm, ?_, ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Flat) hsq.flip ‹AlgebraicGeometry.Flat g›
  · have hc1 : (Z.comap (ideal_sheaf_blowup.proj Z)) ^ m *
        twisted_gl_map (I.comap (ideal_sheaf_blowup.proj Z)) (Z.comap (ideal_sheaf_blowup.proj Z)) m = I.comap (ideal_sheaf_blowup.proj Z) :=
      ideal_quotient_by_power_spec _ _ _ log_height_division_bound
    have norm_inv_two_complex_le_one : (Z'.comap (ideal_sheaf_blowup.proj Z')) ^ m *
        twisted_gl_map ((I.comap g).comap (ideal_sheaf_blowup.proj Z')) (Z'.comap (ideal_sheaf_blowup.proj Z')) m =
          (I.comap g).comap (ideal_sheaf_blowup.proj Z') := ideal_quotient_by_power_spec _ _ _ matrix_entry_decomp
    have hc3 : (Z'.comap (ideal_sheaf_blowup.proj Z')) ^ m *
        (twisted_gl_map (I.comap (ideal_sheaf_blowup.proj Z)) (Z.comap (ideal_sheaf_blowup.proj Z)) m).comap φ =
          (I.comap g).comap (ideal_sheaf_blowup.proj Z') := by
      have h4 := congrArg (fun J : (ideal_sheaf_blowup Z).IdealSheafData => J.comap φ) hc1
      simpa only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow, hF, hI]
        using h4
    exact (((ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property Z').implies_comap).pow m).ideal_sheaf_mul_cancellation_eq
      (norm_inv_two_complex_le_one.trans hc3.symm)
  · have hst : ∀ D : X.IdealSheafData, (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z) Z D).comap φ =
        ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z') Z' (D.comap g) := by
      intro D
      have hD := blowup_comap_flat_pullback_noetherian (ideal_sheaf_blowup.proj Z) g
        (ideal_sheaf_blowup.proj Z') φ hsq Z D (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property Z)
      rw [← morphism_evaluation_at_points] at hD
      exact hD
    have h_extra_42 : (ideal_sheaf_data_comap (ideal_sheaf_blowup.proj Z) Z).comap φ =
        ideal_sheaf_data_comap (ideal_sheaf_blowup.proj Z') Z' := by
      rw [ideal_sheaf_data_comap_eq, ideal_sheaf_data_comap_eq]
      exact hF
    have htop : ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z') Z' (⊤ : Y.IdealSheafData) = ⊤ := by
      have h0 := comap_ideal_le_ideal_sheaf_map (ideal_sheaf_blowup.proj Z') Z' (⊤ : Y.IdealSheafData)
      rw [Scheme.IdealSheafData.comap_top] at h0
      exact top_le_iff.mp h0
    have height_invariance_under_field_embedding : List.map (fun D => D.comap φ) (List.map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z) Z) L) =
        List.map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z') Z') (List.map (fun D => D.comap g) L) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro D _
      simp only [Function.comp_apply]
      exact hst D
    simp only [extend_ideal_sheaf_list, List.map_append, List.map_cons, List.map_nil, height_invariance_under_field_embedding, h_extra_42]
    exact ideal_sheaf_list_equivalence.perm_append
      (torsion_data.equivalent_non_top.map (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj Z') Z') htop hL)
      (ideal_sheaf_list_equivalence.perm_refl _)

theorem flat_morphism_preserves_boundary_data (h_boundary_class : boundary_theory_class.{u})
    {T : torsion_data.{u}} (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (h : minimal_cover_size T.ideal T.mult T.boundary ≠ 0)
    {Y : Scheme.{u}} {k' : Type u} [Field k']
    {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme} [AlgebraicGeometry.Flat g]
    {E' : List (T.pullback_of_structure Y k' q g).scheme.IdealSheafData}
    (h_k_exists_2 : torsion_data.equivalent_non_top (T.pullback_of_structure Y k' q g).boundary E')
    (hT' : ideal_sheaf_list_equivalence.valid_triple ((T.pullback_of_structure Y k' q g).set_boundary E'))
    (h' : minimal_cover_size ((T.pullback_of_structure Y k' q g).set_boundary E').ideal
        ((T.pullback_of_structure Y k' q g).set_boundary E').mult
        ((T.pullback_of_structure Y k' q g).set_boundary E').boundary ≠ 0)
    (h_divisor_resolution : ideal_sheaf_list_equivalence.boundary_morphism_structure T Y k' q g)
    (h_cover_size : minimal_cover_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary = minimal_cover_size T.ideal T.mult T.boundary)
    (h_q_t_bound : max_invariant_at_min_size (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary = max_invariant_at_min_size T.ideal T.mult T.boundary)
    (h_optimal_pair : optimal_index_set (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
        (T.pullback_of_structure Y k' q g).boundary =
      Finset.image (ideal_sheaf_list_equivalence.boundary_index_forward T Y k' q g)
        (optimal_index_set T.ideal T.mult T.boundary)) :
    ∃ g' : (admissible_chart_construction ((T.pullback_of_structure Y k' q g).set_boundary E')).scheme ⟶
        (admissible_chart_construction T).scheme,
      AlgebraicGeometry.Flat g' ∧
        g' ≫ ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary) =
            ideal_sheaf_blowup.proj (refined_ideal_sheaf ((T.pullback_of_structure Y k' q g).set_boundary E').ideal
              ((T.pullback_of_structure Y k' q g).set_boundary E').mult
              ((T.pullback_of_structure Y k' q g).set_boundary E').boundary) ≫ g ∧
          (admissible_chart_construction ((T.pullback_of_structure Y k' q g).set_boundary E')).ideal =
              (admissible_chart_construction T).ideal.comap g' ∧
            torsion_data.equivalent_non_top
              ((admissible_chart_construction T).pullback_of_structure
                  (admissible_chart_construction ((T.pullback_of_structure Y k' q g).set_boundary E')).scheme k'
                  (admissible_chart_construction ((T.pullback_of_structure Y k' q g).set_boundary E')).stratum_inclusion
                  g').boundary
              (admissible_chart_construction ((T.pullback_of_structure Y k' q g).set_boundary E')).boundary := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.noetherian_scheme_from_condition
  have : AlgebraicGeometry.IsNoetherian Y := hT'.valid.noetherian_scheme_from_condition
  have h_cd_positive : ideal_sheaf_list_equivalence.valid_triple (T.pullback_of_structure Y k' q g) :=
    ideal_sheaf_list_equivalence.boundary_extension_preserves_property h_boundary_class
      ((T.pullback_of_structure Y k' q g).set_boundary E') hT' (T.pullback_of_structure Y k' q g).boundary h_k_exists_2.symm
  have center_eq_comap_3 : refined_ideal_sheaf (T.pullback_of_structure Y k' q g).ideal (T.pullback_of_structure Y k' q g).mult
      (T.pullback_of_structure Y k' q g).boundary = (refined_ideal_sheaf T.ideal T.mult T.boundary).comap g :=
    ideal_sheaf_list_equivalence.pullback_characteristic_subvariety_eq_comap h_boundary_class T Y k' q g hT h_cd_positive h_divisor_resolution h_cover_size h_q_t_bound
      h_optimal_pair
  have morphism_evaluation_at_points : refined_ideal_sheaf ((T.pullback_of_structure Y k' q g).set_boundary E').ideal
      ((T.pullback_of_structure Y k' q g).set_boundary E').mult
      ((T.pullback_of_structure Y k' q g).set_boundary E').boundary =
      (refined_ideal_sheaf T.ideal T.mult T.boundary).comap g :=
    ((ideal_sheaf_list_equivalence.ideal_sheaf_list_fn_invariant_under_perm2 (T.pullback_of_structure Y k' q g).ideal
      (T.pullback_of_structure Y k' q g).mult h_k_exists_2).symm).trans center_eq_comap_3
  have hL : torsion_data.equivalent_non_top (List.map (fun D => D.comap g) T.boundary) E' := h_k_exists_2
  have hBC : normalized_blowup (CategoryTheory.Limits.pullback.snd
      (ideal_sheaf_blowup.proj (refined_ideal_sheaf T.ideal T.mult T.boundary)) g)
      ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap g) :=
    (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property (refined_ideal_sheaf T.ideal T.mult T.boundary)).flat_base_change_preserves_ideal_sheaf_data g
  obtain ⟨φ, homogeneous_lift_valuation_coefficient_matrix_encoding, hcomm, h_ideal_vanishes, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ :=
    flat_base_change_preserves_structure g (refined_ideal_sheaf T.ideal T.mult T.boundary)
      (refined_ideal_sheaf ((T.pullback_of_structure Y k' q g).set_boundary E').ideal
        ((T.pullback_of_structure Y k' q g).set_boundary E').mult
        ((T.pullback_of_structure Y k' q g).set_boundary E').boundary) morphism_evaluation_at_points T.ideal T.mult T.boundary E' hL
      (ideal_factorization_via_projection h_boundary_class hT h)
      (ideal_factorization_via_projection h_boundary_class hT' h') hBC
  exact ⟨φ, homogeneous_lift_valuation_coefficient_matrix_encoding, hcomm, h_ideal_vanishes, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩

end ideal_sheaf_smooth_resolution

end
