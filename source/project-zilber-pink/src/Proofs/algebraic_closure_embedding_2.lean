import Mathlib
import Proofs.weierstrass_p_lattice_scaling
import Proofs.elliptic_curve_tangent_ratio
import Proofs.namespace_membership
import Proofs.frame_invariants_nonzero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

noncomputable section

section polynomial_data_structure

variable {K : Type} [Field K] [NumberField K]

theorem algebraic_closure_is_algebraic (w : AlgebraicClosure K) : IsAlgebraic ℚ w := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact Algebra.IsAlgebraic.isAlgebraic w

theorem ring_hom_maps_algebraic_to_algebraic (ι : AlgebraicClosure K →+* ℂ) (w : AlgebraicClosure K) : IsAlgebraic ℚ (ι w) := by
  obtain ⟨p, hp0, hp⟩ := algebraic_closure_is_algebraic w
  refine ⟨p, hp0, ?_⟩
  have := Polynomial.aeval_algHom_apply ι.toRatAlgHom w p
  rw [hp, map_zero] at this
  exact this

theorem ring_hom_surjective_on_algebraic (ι : AlgebraicClosure K →+* ℂ) (z : ℂ) (hz : IsAlgebraic ℚ z) :
    ∃ w, ι w = z := by
  obtain ⟨p, hp0, hp⟩ := hz
  set q := p.map (algebraMap ℚ (AlgebraicClosure K)) with hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hroots := hsplit.roots_map ι
  have hqm : q.map ι = p.map (algebraMap ℚ ℂ) := by
    rw [hq, Polynomial.map_map]
    congr 1
    ext r
    simp
  have hz' : z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def]
    exact hp
  rw [← hqm, hroots, Multiset.mem_map] at hz'
  obtain ⟨w, -, hw⟩ := hz'
  exact ⟨w, hw⟩

end polynomial_data_structure

section Transfer

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

def lift_affine_point : (augmented_label l).toAffine.Point →+ (augmented_label (ι l)).toAffine.Point :=
  (elliptic_torsion_conjecture.C.trivial_namespace_membership (AlgebraicClosure K) ℂ ι l).choose

theorem lift_affine_point_injective : Function.Injective (lift_affine_point ι l) :=
  (elliptic_torsion_conjecture.C.trivial_namespace_membership (AlgebraicClosure K) ℂ ι l).choose_spec.1

theorem nonsingular_maps_to_nonsingular (x y : AlgebraicClosure K) (h : (augmented_label l).toAffine.Nonsingular x y) :
    ∃ h' : (augmented_label (ι l)).toAffine.Nonsingular (ι x) (ι y), lift_affine_point ι l (.some x y h) = .some _ _ h' :=
  (elliptic_torsion_conjecture.C.trivial_namespace_membership (AlgebraicClosure K) ℂ ι l).choose_spec.2 x y h

theorem nonsingular_iff_x (x y : AlgebraicClosure K) :
    (augmented_label (ι l)).toAffine.Nonsingular (ι x) (ι y) ↔ (augmented_label l).toAffine.Nonsingular x y := by
  have hW : (augmented_label l).toAffine.map ι = (augmented_label (ι l)).toAffine := by
    ext <;> simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one]
  rw [← hW]
  exact (augmented_label l).toAffine.map_nonsingular ι.injective x y

theorem algebraic_nonsingular_in_range (x y : ℂ) (h : (augmented_label (ι l)).toAffine.Nonsingular x y)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : Point.some x y h ∈ (lift_affine_point ι l).range := by
  obtain ⟨a, rfl⟩ := ring_hom_surjective_on_algebraic ι x hx
  obtain ⟨b, rfl⟩ := ring_hom_surjective_on_algebraic ι y hy
  have hab := (nonsingular_iff_x ι l a b).mp h
  obtain ⟨h', e⟩ := nonsingular_maps_to_nonsingular ι l a b hab
  exact ⟨_, e⟩

theorem range_points_are_algebraic (R : (augmented_label (ι l)).toAffine.Point) (hR : R ∈ (lift_affine_point ι l).range) :
    IsAlgebraic ℚ (witt_index_inr_inr_inr_inl R) ∧ IsAlgebraic ℚ (elliptic_torsion_conjecture.V.point_y_coordinate R) := by
  obtain ⟨Q, rfl⟩ := hR
  rcases Q with _ | ⟨x, y, h⟩
  · show IsAlgebraic ℚ (witt_index_inr_inr_inr_inl (lift_affine_point ι l 0)) ∧ IsAlgebraic ℚ (elliptic_torsion_conjecture.V.point_y_coordinate (lift_affine_point ι l 0))
    rw [map_zero]; exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
  · obtain ⟨h', e⟩ := nonsingular_maps_to_nonsingular ι l x y h
    rw [e]; exact ⟨ring_hom_maps_algebraic_to_algebraic ι x, ring_hom_maps_algebraic_to_algebraic ι y⟩

theorem finite_order_in_range (T : (augmented_label (ι l)).toAffine.Point) (hT : addOrderOf T ≠ 0) :
    T ∈ (lift_affine_point ι l).range := by
  rcases T with _ | ⟨x, y, h⟩
  · exact ⟨0, map_zero _⟩
  · obtain ⟨hx, hy⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.sub_result_instance (ι l) (ring_hom_maps_algebraic_to_algebraic ι l) x y h hT
    exact algebraic_nonsingular_in_range ι l x y h hx hy

theorem is_algebraic_iff_mem_algebraic_closure_period_pair_lattice_structure (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  (mem_algebraicClosure_iff).symm

end Transfer

section prop_decomposition_and_linear_preservation

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : trace_nilpotency_bound L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) = f (ι l)) (β : ℂ)

include hf in
theorem lattice_scalar_in_range (hβ : β ≠ 0) (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (T : (augmented_label (ι l)).toAffine.Point) (hT : T ∈ point_subgroup_from_lattice L (scaled_period_pair_period_pair_lattice_structure L β hβ) (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l))) :
    T ∈ (lift_affine_point ι l).range := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, -⟩ := weierstrass_sigma_additive_surjective (ι l) L hf
  have := quotient_finite_when_sublattice (ι l) L (scaled_period_pair_period_pair_lattice_structure L β hβ) bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function (lattice_submodule_inclusion L β hβ h_lattice_closed_2)
  apply finite_order_in_range ι l T
  have h1 := (isOfFinAddOrder_of_finite (⟨T, hT⟩ : point_subgroup_from_lattice L (scaled_period_pair_period_pair_lattice_structure L β hβ) (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l))))
  have hk := h1.addOrderOf_pos
  have transition_matrix_existence := addOrderOf_nsmul_eq_zero (⟨T, hT⟩ : point_subgroup_from_lattice L (scaled_period_pair_period_pair_lattice_structure L β hβ) (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)))
  have h3 : (addOrderOf (⟨T, hT⟩ : point_subgroup_from_lattice L (scaled_period_pair_period_pair_lattice_structure L β hβ) (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)))) • T = 0 := by
    have := congrArg Subtype.val transition_matrix_existence; simpa using this
  exact (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hk, h3⟩).addOrderOf_pos.ne'

theorem lattice_scalar_is_algebraic (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : β ∈ algebraicClosure ℚ ℂ := by
  rw [← is_algebraic_iff_mem_algebraic_closure_period_pair_lattice_structure]
  exact ((lattice_multiplier_is_integral_period_pair_lattice_structure L β h_lattice_closed_2).tower_top (A := ℚ)).isAlgebraic

theorem scaled_point_in_range (hβ : β ≠ 0) (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (augmented_label l).toAffine.Point) :
    jac_times_prod (ι l) L hf β h_lattice_closed_2 (lift_affine_point ι l Q) ∈ (lift_affine_point ι l).range := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, hsurj⟩ := weierstrass_sigma_additive_surjective (ι l) L hf
  set L' := scaled_period_pair_period_pair_lattice_structure L β hβ with hL'
  have h_reg_cond := lattice_submodule_inclusion L β hβ h_lattice_closed_2
  have := quotient_finite_when_sublattice (ι l) L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond
  have hA : ∀ R ∈ (lift_affine_point ι l).range, witt_index_inr_inr_inr_inl R ∈ algebraicClosure ℚ ℂ ∧
      elliptic_torsion_conjecture.V.point_y_coordinate R ∈ algebraicClosure ℚ ℂ := fun R hR => by
    obtain ⟨a, b⟩ := range_points_are_algebraic ι l R hR
    exact ⟨(is_algebraic_iff_mem_algebraic_closure_period_pair_lattice_structure _).mp a, (is_algebraic_iff_mem_algebraic_closure_period_pair_lattice_structure _).mp b⟩
  have cramer_rule_det := lattice_scalar_in_range ι l L hf β hβ h_lattice_closed_2
  have beta_le_a := lattice_scalar_is_algebraic L β h_lattice_closed_2
  have hermitian_matrix_eq : a_le_t_minus_invR_times_J_t_eq_one (ι l) ∈ algebraicClosure ℚ ℂ := by
    simp only [a_le_t_minus_invR_times_J_t_eq_one]; exact neg_mem (add_mem (one_mem _) ((is_algebraic_iff_mem_algebraic_closure_period_pair_lattice_structure _).mp (ring_hom_maps_algebraic_to_algebraic ι l)))
  have hP : lift_affine_point ι l Q ∈ (lift_affine_point ι l).range := ⟨Q, rfl⟩
  obtain ⟨z, hz⟩ := hsurj (lift_affine_point ι l Q)
  rw [← hz, beta_add_hom_commutes_with_projection]
  by_cases h_lattice_mem_3 : z ∈ L'.lattice
  · rw [(existence_of_differentiable_determinant_function _).mpr ((scaled_lattice_membership_period_pair_lattice_structure_3 L β hβ z).mp h_lattice_mem_3)]; exact ⟨0, map_zero _⟩
  have z_not_in_lattice : z ∉ L.lattice := fun h => h_lattice_mem_3 (h_reg_cond h)
  have h_witness_42 : β * z ∉ L.lattice := fun h => h_lattice_mem_3 ((scaled_lattice_membership_period_pair_lattice_structure_3 L β hβ z).mpr h)
  obtain ⟨h2, e2⟩ := addition_formula_some_case (ι l) L existence_of_differentiable_determinant_function (β * z) h_witness_42
  rw [e2]
  rw [← hz] at hP
  have wronskian_vanishing_membership : ∀ T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)),
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)) z + T ∈ (lift_affine_point ι l).range :=
    fun T hT => add_mem hP (cramer_rule_det T hT)
  apply algebraic_nonsingular_in_range
  · rw [is_algebraic_iff_mem_algebraic_closure_period_pair_lattice_structure]
    have e := weierstrass_p_sublattice_formula (ι l) L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond z h_lattice_mem_3
    have ex : shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (β * z) = β⁻¹ ^ 2 * (PeriodPair.weierstrassP L' z - a_le_t_minus_invR_times_J_t_eq_one (ι l) / 3) +
        β⁻¹ ^ 2 * (a_le_t_minus_invR_times_J_t_eq_one (ι l) / 3) - a_le_t_minus_invR_times_J_t_eq_one (ι l) / 3 := by
      simp only [shifted_weierstrass_p_weierstrass_curve_parametrization]; rw [weierstrass_p_scaling_period_pair_lattice_structure L β hβ z, ← hL']; ring
    rw [ex, e]
    have h3 : (3 : ℂ) ∈ algebraicClosure ℚ ℂ := by
      have : (3 : ℂ) = algebraMap ℚ ℂ 3 := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    refine sub_mem (add_mem (mul_mem (pow_mem (inv_mem beta_le_a) 2) (add_mem (hA _ hP).1
      (sum_mem fun T hT => sub_mem (hA _ (wronskian_vanishing_membership T ?_)).1 (hA _ (cramer_rule_det T ?_)).1)))
      (mul_mem (pow_mem (inv_mem beta_le_a) 2) (div_mem hermitian_matrix_eq h3))) (div_mem hermitian_matrix_eq h3)
    · rw [mem_nonzero_finset_iff] at hT; exact hT.1
    · rw [mem_nonzero_finset_iff] at hT; exact hT.1
  · rw [is_algebraic_iff_mem_algebraic_closure_period_pair_lattice_structure]
    have e := weierstrass_p_finsupp_sum_formula (ι l) L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond z h_lattice_mem_3
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at e
    have eval_mv_poly_map : half_deriv_weierstrass_p_weierstrass_curve_parametrization L (β * z) = β⁻¹ ^ 3 * half_deriv_weierstrass_p_weierstrass_curve_parametrization L' z := by
      simp only [half_deriv_weierstrass_p_weierstrass_curve_parametrization]; rw [deriv_weierstrass_p_scaling L β hβ z, ← hL']; ring
    rw [eval_mv_poly_map, e]
    refine mul_mem (pow_mem (inv_mem beta_le_a) 3) (sum_mem fun T hT => (hA _ (wronskian_vanishing_membership T ?_)).2)
    simpa using hT

def inverse_lift (hβ : β ≠ 0) (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (augmented_label l).toAffine.Point →+ (augmented_label l).toAffine.Point :=
  AddMonoidHom.mk' (fun Q => (scaled_point_in_range ι l L hf β hβ h_lattice_closed_2 Q).choose) (by
    intro P Q
    apply lift_affine_point_injective ι l
    have h1 := (scaled_point_in_range ι l L hf β hβ h_lattice_closed_2 (P + Q)).choose_spec
    have h2 := (scaled_point_in_range ι l L hf β hβ h_lattice_closed_2 P).choose_spec
    have h3 := (scaled_point_in_range ι l L hf β hβ h_lattice_closed_2 Q).choose_spec
    calc _ = jac_times_prod (ι l) L hf β h_lattice_closed_2 (lift_affine_point ι l (P + Q)) := h1
      _ = jac_times_prod (ι l) L hf β h_lattice_closed_2 (lift_affine_point ι l P) + jac_times_prod (ι l) L hf β h_lattice_closed_2 (lift_affine_point ι l Q) := by
          rw [map_add, map_add]
      _ = lift_affine_point ι l (scaled_point_in_range ι l L hf β hβ h_lattice_closed_2 P).choose +
          lift_affine_point ι l (scaled_point_in_range ι l L hf β hβ h_lattice_closed_2 Q).choose := congrArg₂ (· + ·) h2.symm h3.symm
      _ = _ := (map_add _ _ _).symm)

theorem inverse_lift_commutes (hβ : β ≠ 0) (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)
    (Q : (augmented_label l).toAffine.Point) :
    lift_affine_point ι l (inverse_lift ι l L hf β hβ h_lattice_closed_2 Q) = jac_times_prod (ι l) L hf β h_lattice_closed_2 (lift_affine_point ι l Q) :=
  (scaled_point_in_range ι l L hf β hβ h_lattice_closed_2 Q).choose_spec

end prop_decomposition_and_linear_preservation

section section_start_39

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)

theorem lift_preserves_x_coordinate (T : (augmented_label l).toAffine.Point) : witt_index_inr_inr_inr_inl (lift_affine_point ι l T) = ι (witt_index_inr_inr_inr_inl T) := by
  rcases T with _ | ⟨x, y, h⟩
  · show witt_index_inr_inr_inr_inl (lift_affine_point ι l 0) = ι 0; rw [map_zero, map_zero]; rfl
  · obtain ⟨h', e⟩ := nonsingular_maps_to_nonsingular ι l x y h
    rw [e]; rfl

theorem poly_eval_commutes_phi (c : AlgebraicClosure K) : (f (ι l)).eval (ι c) = ι ((f l).eval c) := by
  rw [f_eval, f_eval]; simp

theorem derivative_eval_commutes_with_embedding (c : AlgebraicClosure K) :
    (derivative (f (ι l))).eval (ι c) = ι ((derivative (f l)).eval c) := by
  rw [derivative_f_eval, derivative_f_eval]; simp [map_ofNat]

end section_start_39

section section_scope_28

variable {K : Type} [Field K] [NumberField K] (ι : AlgebraicClosure K →+* ℂ) (l : AlgebraicClosure K)
  (L : PeriodPair) (hf : trace_nilpotency_bound L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) = f (ι l)) (β : ℂ) (hβ : β ≠ 0)
  (h_lattice_closed_2 : ∀ z ∈ L.lattice, β * z ∈ L.lattice)

def torsion_subgroup_comap : AddSubgroup (augmented_label l).toAffine.Point :=
  (point_subgroup_from_lattice L (scaled_period_pair_period_pair_lattice_structure L β hβ) (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l))).comap (lift_affine_point ι l)

include hf h_lattice_closed_2 in
theorem torsion_subgroup_finite_period_pair_lattice_structure : Finite (torsion_subgroup_comap ι l L β hβ) := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, -⟩ := weierstrass_sigma_additive_surjective (ι l) L hf
  have := quotient_finite_when_sublattice (ι l) L (scaled_period_pair_period_pair_lattice_structure L β hβ) bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function (lattice_submodule_inclusion L β hβ h_lattice_closed_2)
  exact Finite.of_injective (fun T : torsion_subgroup_comap ι l L β hβ =>
    (⟨lift_affine_point ι l T, T.2⟩ : point_subgroup_from_lattice L (scaled_period_pair_period_pair_lattice_structure L β hβ) (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l))))
    (fun a b h => Subtype.ext (lift_affine_point_injective ι l (congrArg Subtype.val h)))

def preimage_element : AlgebraicClosure K := (ring_hom_surjective_on_algebraic ι β ((is_algebraic_iff_mem_algebraic_closure_period_pair_lattice_structure β).mpr (lattice_scalar_is_algebraic L β h_lattice_closed_2))).choose

theorem preimage_maps_to_beta : ι (preimage_element ι L β h_lattice_closed_2) = β :=
  (ring_hom_surjective_on_algebraic ι β ((is_algebraic_iff_mem_algebraic_closure_period_pair_lattice_structure β).mpr (lattice_scalar_is_algebraic L β h_lattice_closed_2))).choose_spec

def vanishing_limit_property [Finite (torsion_subgroup_comap ι l L β hβ)] : RatFunc (AlgebraicClosure K) :=
  algebraMap _ (RatFunc (AlgebraicClosure K)) ((preimage_element ι L β h_lattice_closed_2)⁻¹ ^ 2) *
    (elliptic_torsion_conjecture.V.def_height_bounds_and_constructions_4 l (torsion_subgroup_comap ι l L β hβ) + algebraMap _ (RatFunc (AlgebraicClosure K)) (a_le_t_minus_invR_times_J_t_eq_one l / 3)) -
      algebraMap _ (RatFunc (AlgebraicClosure K)) (a_le_t_minus_invR_times_J_t_eq_one l / 3)

def separating_polynomial [Finite (torsion_subgroup_comap ι l L β hβ)] : (AlgebraicClosure K)[X] :=
  ∏ T ∈ (nonzero_points_finite l (torsion_subgroup_comap ι l L β hβ)).toFinset, (X - C (witt_index_inr_inr_inr_inl T))

theorem sum_reindexing [Finite (torsion_subgroup_comap ι l L β hβ)]
    [Finite (point_subgroup_from_lattice L (scaled_period_pair_period_pair_lattice_structure L β hβ) (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)))]
    (cramer_rule_det : ∀ T ∈ point_subgroup_from_lattice L (scaled_period_pair_period_pair_lattice_structure L β hβ) (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)), T ∈ (lift_affine_point ι l).range)
    (g : (augmented_label (ι l)).toAffine.Point → ℂ) :
    ∑ T ∈ (nonzero_points_finite (ι l) (point_subgroup_from_lattice L (scaled_period_pair_period_pair_lattice_structure L β hβ) (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)))).toFinset, g T =
      ∑ T ∈ (nonzero_points_finite l (torsion_subgroup_comap ι l L β hβ)).toFinset, g (lift_affine_point ι l T) := by
  symm
  apply Finset.sum_bij (fun T _ => lift_affine_point ι l T)
  · intro T hT
    rw [mem_nonzero_finset_iff] at hT ⊢
    refine ⟨hT.1, fun h0 => hT.2 (lift_affine_point_injective ι l (by rw [h0, map_zero]))⟩
  · intro a _ b _ h; exact lift_affine_point_injective ι l h
  · intro T hT
    rw [mem_nonzero_finset_iff] at hT
    obtain ⟨T', rfl⟩ := cramer_rule_det T hT.1
    refine ⟨T', ?_, rfl⟩
    rw [mem_nonzero_finset_iff]
    refine ⟨hT.1, fun h0 => hT.2 (by rw [h0, map_zero])⟩
  · intro _ _; rfl

theorem nonsingular_point_existence [Finite (torsion_subgroup_comap ι l L β hβ)] (x y : AlgebraicClosure K)
    (h : (augmented_label l).toAffine.Nonsingular x y)
    (hb : ((vanishing_limit_property ι l L β hβ h_lattice_closed_2).denom * separating_polynomial ι l L β hβ).eval x ≠ 0) :
    ∃ (y' : AlgebraicClosure K) (h' : (augmented_label l).toAffine.Nonsingular
      (((vanishing_limit_property ι l L β hβ h_lattice_closed_2).num * separating_polynomial ι l L β hβ).eval x /
        ((vanishing_limit_property ι l L β hβ h_lattice_closed_2).denom * separating_polynomial ι l L β hβ).eval x) y'),
      inverse_lift ι l L hf β hβ h_lattice_closed_2 (.some x y h) = .some _ _ h' := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, hsurj⟩ := weierstrass_sigma_additive_surjective (ι l) L hf
  set L' := scaled_period_pair_period_pair_lattice_structure L β hβ with hL'
  have h_reg_cond := lattice_submodule_inclusion L β hβ h_lattice_closed_2
  have := quotient_finite_when_sublattice (ι l) L L' bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function h_reg_cond
  set congruent_mod_n := point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)) with strong_kernel_prop
  have cramer_rule_det := lattice_scalar_in_range ι l L hf β hβ h_lattice_closed_2
  rw [eval_mul] at hb
  obtain ⟨hdx, rep_zero_witness⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨h1, e1⟩ := nonsingular_maps_to_nonsingular ι l x y h
  obtain ⟨z, hz⟩ := hsurj (lift_affine_point ι l (.some x y h))
  have z_not_in_lattice : z ∉ L.lattice := by
    intro hm
    rw [(existence_of_differentiable_determinant_function z).mpr hm, e1] at hz
    cases hz
  obtain ⟨h_coeff_eq_15, h_finrank_sum_eq⟩ := addition_formula_some_case (ι l) L existence_of_differentiable_determinant_function z z_not_in_lattice
  have hxz : shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) z = ι x := by
    have := hz; rw [e1, h_finrank_sum_eq] at this; simp only [Point.some.injEq] at this; exact this.1
  have h_lattice_mem_3 : z ∉ L'.lattice := by
    intro hm
    apply rep_zero_witness
    rw [separating_polynomial, eval_prod]
    apply Finset.prod_eq_zero (i := Point.some x y h)
    · rw [mem_nonzero_finset_iff]
      refine ⟨?_, fun h0 => by cases h0⟩
      show lift_affine_point ι l (.some x y h) ∈ congruent_mod_n
      rw [← hz]; exact (mem_image_iff_lattice_preimage (ι l) L L' bound_add_diophantine_approximation_bounds_7 _).mpr ⟨z, hm, rfl⟩
    · simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have h_witness_42 : β * z ∉ L.lattice := fun hm => h_lattice_mem_3 ((scaled_lattice_membership_period_pair_lattice_structure_3 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := addition_formula_some_case (ι l) L existence_of_differentiable_determinant_function (β * z) h_witness_42
  have hspec := inverse_lift_commutes ι l L hf β hβ h_lattice_closed_2 (.some x y h)
  rw [← hz, beta_add_hom_commutes_with_projection, e2] at hspec
  have v_le_bound_expr : ∀ T ∈ (nonzero_points_finite l (torsion_subgroup_comap ι l L β hβ)).toFinset,
      x - algebraMap (AlgebraicClosure K) (AlgebraicClosure K) (witt_index_inr_inr_inr_inl T) ≠ 0 := by
    rw [separating_polynomial, eval_prod, Finset.prod_ne_zero_iff] at rep_zero_witness
    intro T hT
    have := rep_zero_witness T hT
    simpa using this
  have h_adjoin_prop := partial_fraction_expansion l (torsion_subgroup_comap ι l L β hβ) x v_le_bound_expr
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_adjoin_prop
  have h_ratfunc_eval := h_adjoin_prop.ratfunc_eval_pair_correct.1
  obtain ⟨p, q, hq, maps_to_approx, boolean_component_weight, -⟩ := h_adjoin_prop
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hq
  set preimage_elem := preimage_element ι L β h_lattice_closed_2 with preimage_elem_2
  have period_pair_lattice_2 : vanishing_limit_property ι l L β hβ h_lattice_closed_2 = algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K))
      (C (preimage_elem⁻¹ ^ 2) * (p + C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * q) - C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * q) /
        algebraMap (AlgebraicClosure K)[X] (RatFunc (AlgebraicClosure K)) q := by
    rw [vanishing_limit_property, maps_to_approx]
    have := algebra_map_polys_to_ratfunc_nonzero zero_character_bounded_denominator
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have ratfunc_eval_quot := ratfunc_eval_quotient (RingHom.id (AlgebraicClosure K)) x
    (C (preimage_elem⁻¹ ^ 2) * (p + C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * q) - C (a_le_t_minus_invR_times_J_t_eq_one l / 3) * q) q hq
  rw [← period_pair_lattice_2] at ratfunc_eval_quot
  have hab : ((vanishing_limit_property ι l L β hβ h_lattice_closed_2).num * separating_polynomial ι l L β hβ).eval x /
      ((vanishing_limit_property ι l L β hβ h_lattice_closed_2).denom * separating_polynomial ι l L β hβ).eval x = preimage_elem⁻¹ ^ 2 *
        (RatFunc.eval (RingHom.id _) x (elliptic_torsion_conjecture.V.def_height_bounds_and_constructions_4 l (torsion_subgroup_comap ι l L β hβ)) + a_le_t_minus_invR_times_J_t_eq_one l / 3) - a_le_t_minus_invR_times_J_t_eq_one l / 3 := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ rep_zero_witness]
    have g_inverse_lipschitz : RatFunc.eval (RingHom.id _) x (vanishing_limit_property ι l L β hβ h_lattice_closed_2) =
        (vanishing_limit_property ι l L β hβ h_lattice_closed_2).num.eval x / (vanishing_limit_property ι l L β hβ h_lattice_closed_2).denom.eval x := rfl
    rw [← g_inverse_lipschitz, ratfunc_eval_quot, h_ratfunc_eval, boolean_component_weight]
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at hq ⊢
    field_simp
  have hSC : ∀ T ∈ congruent_mod_n, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)) z ≠ elliptic_torsion_conjecture.V.quarter_min (ι l) ℂ T := by
    intro T hT he
    rw [affine_point_invariance_under_operation] at he
    obtain ⟨w, hw, rfl⟩ := (mem_image_iff_lattice_preimage (ι l) L L' bound_add_diophantine_approximation_bounds_7 T).mp hT
    have := (wp_eq_iff_diff_in_lattice (ι l) L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function z w).mp he
    exact h_lattice_mem_3 (by have h3 := L'.lattice.add_mem (h_reg_cond this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, graded_ring_data⟩ := point_sum_identities (ι l) congruent_mod_n (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)) z) hSC
  have h_partial_frac := partial_fraction_expansion (ι l) congruent_mod_n (witt_index_inr_inr_inr_inl (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)) z)) (fun T hT => (graded_ring_data T hT).1)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_partial_frac
  have h_ratfunc_eval_pair := h_partial_frac.ratfunc_eval_pair_correct.1
  have ha := (utility_lemma_3 (ι l) L L' hf h_reg_cond).2 z h_lattice_mem_3
  rw [← (wp_x_and_y_coordinates (ι l) L existence_of_differentiable_determinant_function z z_not_in_lattice).1, h_ratfunc_eval_pair] at ha
  rw [(wp_x_and_y_coordinates (ι l) L existence_of_differentiable_determinant_function z z_not_in_lattice).1, hxz] at ha
  rw [sum_reindexing ι l L β hβ cramer_rule_det] at ha
  simp only [lift_preserves_x_coordinate, derivative_eval_commutes_with_embedding, poly_eval_commutes_phi] at ha
  have h_last_7 : shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (β * z) = ι (preimage_elem⁻¹ ^ 2 *
      (RatFunc.eval (RingHom.id _) x (elliptic_torsion_conjecture.V.def_height_bounds_and_constructions_4 l (torsion_subgroup_comap ι l L β hβ)) + a_le_t_minus_invR_times_J_t_eq_one l / 3) - a_le_t_minus_invR_times_J_t_eq_one l / 3) := by
    rw [h_ratfunc_eval]
    simp only [map_sub, map_mul, map_add, map_pow, map_inv₀, map_div₀, map_sum, map_ofNat]
    rw [preimage_elem_2, preimage_maps_to_beta ι L β h_lattice_closed_2]
    have eventually_property_c_at_top : ι (a_le_t_minus_invR_times_J_t_eq_one l) = a_le_t_minus_invR_times_J_t_eq_one (ι l) := by simp [a_le_t_minus_invR_times_J_t_eq_one]
    rw [eventually_property_c_at_top]
    simp only [shifted_weierstrass_p_weierstrass_curve_parametrization]
    rw [weierstrass_p_scaling_period_pair_lattice_structure L β hβ z, ← hL']
    rw [show PeriodPair.weierstrassP L' z = (PeriodPair.weierstrassP L' z - a_le_t_minus_invR_times_J_t_eq_one (ι l) / 3) + a_le_t_minus_invR_times_J_t_eq_one (ι l) / 3
      by ring, ha]
    try ring
  rcases hQ : inverse_lift ι l L hf β hβ h_lattice_closed_2 (.some x y h) with _ | ⟨x₀, y₀, h₀⟩
  · rw [hQ] at hspec
    change lift_affine_point ι l 0 = _ at hspec
    rw [map_zero] at hspec
    cases hspec
  · rw [hQ] at hspec
    obtain ⟨h₀', e₀⟩ := nonsingular_maps_to_nonsingular ι l x₀ y₀ h₀
    rw [e₀] at hspec
    simp only [Point.some.injEq] at hspec
    have hx0 : x₀ = ((vanishing_limit_property ι l L β hβ h_lattice_closed_2).num * separating_polynomial ι l L β hβ).eval x /
        ((vanishing_limit_property ι l L β hβ h_lattice_closed_2).denom * separating_polynomial ι l L β hβ).eval x := by
      apply ι.injective
      rw [hspec.1, h_last_7, hab]
    subst hx0
    exact ⟨y₀, h₀, rfl⟩

theorem no_integer_torsion (beta_prime_bound : ∀ n : ℤ, β ≠ n) (n : ℤ) :
    ∃ P, inverse_lift ι l L hf β hβ h_lattice_closed_2 P ≠ n • P := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, hsurj⟩ := weierstrass_sigma_additive_surjective (ι l) L hf
  have hm1 : (β - n) * L.ω₁ ∈ L.lattice := by
    rw [sub_mul]
    refine sub_mem (h_lattice_closed_2 _ L.ω₁_mem_lattice) ?_
    rw [← zsmul_eq_mul]; exact L.lattice.smul_mem n L.ω₁_mem_lattice
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hm1
  have h_mul_eq_one : ¬(a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at hab
    rcases mul_eq_zero.mp hab.symm with h | h
    · exact beta_prime_bound n (by linear_combination h)
    · exact period_pair_first_nonzero L h
  set p : ℕ := a.natAbs + b.natAbs + 1 with hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  set w := L.ω₁ / p with hw
  have h_witness_22 : (β - n) * w ∉ L.lattice := by
    intro hm
    obtain ⟨a', b', h'⟩ := PeriodPair.mem_lattice.mp hm
    have e : ((a - p * a' : ℤ) : ℂ) * L.ω₁ + ((b - p * b' : ℤ) : ℂ) * L.ω₂ = 0 := by
      have : (p : ℂ) * ((β - n) * w) = (β - n) * L.ω₁ := by rw [hw]; field_simp
      push_cast
      linear_combination hab - this - (p : ℂ) * h'
    obtain ⟨idempotent_commutes_with_a, prime_bound⟩ := omega1_omega2_independent L _ _ e
    have ha : a.natAbs = p * a'.natAbs := by
      rw [show a = p * a' by omega, Int.natAbs_mul]; simp
    have hb : b.natAbs = p * b'.natAbs := by
      rw [show b = p * b' by omega, Int.natAbs_mul]; simp
    have ha' : a'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ a.natAbs := ha ▸ h1
      have h3 : a.natAbs < p := by rw [hp]; omega
      omega
    have hb' : b'.natAbs = 0 := by
      by_contra hc
      have h1 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hc)
      have h2 : p ≤ b.natAbs := hb ▸ h1
      have h3 : b.natAbs < p := by rw [hp]; omega
      omega
    apply h_mul_eq_one
    exact ⟨Int.natAbs_eq_zero.mp (by rw [ha, ha', mul_zero]),
      Int.natAbs_eq_zero.mp (by rw [hb, hb', mul_zero])⟩
  have h_g_d_c : p • weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)) w = 0 := by
    have := map_nsmul (wp_add_monoid_hom (ι l) L bound_add_diophantine_approximation_bounds_7) p w
    simp only [wp_add_monoid_hom, AddMonoidHom.mk'_apply] at this
    rw [← this, nsmul_eq_mul, hw, mul_div_cancel₀ _ hp0]
    exact (existence_of_differentiable_determinant_function _).mpr L.ω₁_mem_lattice
  have add_order_eq_n_2 : addOrderOf (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one (ι l)) (augmented_label (ι l)) w) ≠ 0 :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, by omega, h_g_d_c⟩).addOrderOf_pos.ne'
  obtain ⟨good_data, hPK⟩ := finite_order_in_range ι l _ add_order_eq_n_2
  refine ⟨good_data, fun heq => h_witness_22 ?_⟩
  have h2 := congrArg (lift_affine_point ι l) heq
  rw [inverse_lift_commutes, hPK, map_zsmul, hPK, beta_add_hom_commutes_with_projection] at h2
  have h3 := map_zsmul (wp_add_monoid_hom (ι l) L bound_add_diophantine_approximation_bounds_7) n w
  simp only [wp_add_monoid_hom, AddMonoidHom.mk'_apply] at h3
  rw [← h3, zsmul_eq_mul, wp_eq_iff_diff_in_lattice (ι l) L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function] at h2
  rw [sub_mul]; exact h2

end section_scope_28

section section_scope_19

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem frame_existence_for_lambda (l : AlgebraicClosure K)
    (transfer_structure_embedding_tower_proportionality : WeierstrassCurve.VariableChange (AlgebraicClosure K))
    (h_proportionality : transfer_structure_embedding_tower_proportionality • W.baseChange (AlgebraicClosure K) = augmented_label l) (h_last_bound_4 : l ≠ 0) (l_ne_one : l ≠ 1) :
    ∃ fr : F.Frame W, fr.lam = l := by
  set u : AlgebraicClosure K := (transfer_structure_embedding_tower_proportionality.u : AlgebraicClosure K) with hu
  have hu0 : u ≠ 0 := transfer_structure_embedding_tower_proportionality.u.ne_zero
  set r := transfer_structure_embedding_tower_proportionality.r with hr
  set φ := algebraMap K (AlgebraicClosure K) with hφ
  have E2 := congrArg WeierstrassCurve.b₂ h_proportionality
  have weight_decomposition_proximity := congrArg WeierstrassCurve.b₄ h_proportionality
  have E6 := congrArg WeierstrassCurve.b₆ h_proportionality
  rw [WeierstrassCurve.variableChange_b₂] at E2
  rw [WeierstrassCurve.variableChange_b₄] at weight_decomposition_proximity
  rw [WeierstrassCurve.variableChange_b₆] at E6
  have extract_binary_predicate : (augmented_label l).b₂ = 4 * a_le_t_minus_invR_times_J_t_eq_one l := by simp [WeierstrassCurve.b₂, augmented_label]
  have aug_b4_eq : (augmented_label l).b₄ = 2 * l := by simp [WeierstrassCurve.b₄, augmented_label]
  have augmented_b6_zero : (augmented_label l).b₆ = 0 := by simp [WeierstrassCurve.b₆, augmented_label]
  rw [extract_binary_predicate] at E2
  rw [aug_b4_eq] at weight_decomposition_proximity
  rw [augmented_b6_zero] at E6
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, Units.val_inv_eq_inv_val] at E2 weight_decomposition_proximity E6
  rw [← hu, ← hr, ← hφ] at E2 weight_decomposition_proximity E6
  have etale_lifting_3 : φ W.b₂ = 4 * a_le_t_minus_invR_times_J_t_eq_one l * u ^ 2 - 12 * r := by
    field_simp at E2; linear_combination E2
  have integrality_adjoint_kernel : φ W.b₄ = 2 * l * u ^ 4 - r * φ W.b₂ - 6 * r ^ 2 := by
    field_simp at weight_decomposition_proximity; linear_combination weight_decomposition_proximity
  have h_dual_bound : φ W.b₆ = -(2 * r * φ W.b₄ + r ^ 2 * φ W.b₂ + 4 * r ^ 3) := by
    field_simp at E6; linear_combination E6
  have root : ∀ ρ : AlgebraicClosure K, ρ * (ρ - 1) * (ρ - l) = 0 →
      4 * (r + u ^ 2 * ρ) ^ 3 + φ W.b₂ * (r + u ^ 2 * ρ) ^ 2 + 2 * φ W.b₄ * (r + u ^ 2 * ρ) +
        φ W.b₆ = 0 := by
    intro ρ hρ
    rw [h_dual_bound, integrality_adjoint_kernel, etale_lifting_3]
    simp only [a_le_t_minus_invR_times_J_t_eq_one]
    linear_combination (4 * u ^ 6) * hρ
  let e : Fin 3 → AlgebraicClosure K := ![r + u ^ 2 * 0, r + u ^ 2 * 1, r + u ^ 2 * l]
  have bounded_integral_power_and_root : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0 := by
    intro i
    simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow,
      aeval_C, aeval_X, map_ofNat]
    fin_cases i
    · exact root 0 (by ring)
    · exact root 1 (by ring)
    · exact root l (by ring)
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hij ⊢
    all_goals first
      | rfl
      | exact absurd (by linear_combination hij) hu2
      | exact absurd (by linear_combination -hij) hu2
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 h_last_bound_4)
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 h_last_bound_4)
      | exact absurd (by linear_combination hij) (mul_ne_zero hu2 (sub_ne_zero.mpr l_ne_one))
      | exact absurd (by linear_combination -hij) (mul_ne_zero hu2 (sub_ne_zero.mpr l_ne_one))
  refine ⟨⟨e, u, bounded_integral_power_and_root, hinj, by simp [e]⟩, ?_⟩
  simp only [F.Frame.lam, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem descent_criterion (fr : F.Frame W)
    (ψ : (augmented_label fr.lam).toAffine.Point →+ (augmented_label fr.lam).toAffine.Point)
    (hn : ∀ n : ℤ, ∃ P, ψ P ≠ n • P) (a b : (AlgebraicClosure K)[X]) (corollary_Q : b ≠ 0)
    (hx : ∀ (x y : AlgebraicClosure K) (h : (augmented_label fr.lam).toAffine.Nonsingular x y), b.eval x ≠ 0 →
      ∃ (y' : AlgebraicClosure K) (h' : (augmented_label fr.lam).toAffine.Nonsingular (a.eval x / b.eval x) y'),
        ψ (.some x y h) = .some _ _ h') : has_rational_isogeny W := by
  obtain ⟨hns, bound_add_diophantine_approximation_bounds_7, hbij⟩ := elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 K W fr
  set e := AddEquiv.ofBijective (AddMonoidHom.mk' fr.scaled_y0 bound_add_diophantine_approximation_bounds_7) hbij with he
  have existence_special_eigenvector : ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
      e (.some x y h) = .some (fr.X x) (fr.Y x y) (hns x y h) := by
    intro x y h
    change fr.scaled_y0 (.some x y h) = _
    classical
    show (if h' : (augmented_label fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (augmented_label fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (hns x y h)]
  have hom : fr.alternating_bilinear_form_siegel_parabolic_covering ≠ 0 := by
    rw [F.Frame.alternating_bilinear_form_siegel_parabolic_covering]; exact elliptic_torsion_conjecture.C.frame_invariants.frame_e_one_minus_e_zero_nonzero fr
  set σ : (AlgebraicClosure K)[X] := C fr.alternating_bilinear_form_siegel_parabolic_covering⁻¹ * (X - C (fr.e 0)) with hσ
  have h_val_ge_one : ∀ x, σ.eval x = fr.X x := by
    intro x; simp only [hσ, eval_mul, eval_C, eval_sub, eval_X, F.Frame.X]; ring
  refine ⟨e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom), ?_, ?_⟩
  · intro n
    obtain ⟨P, hP⟩ := hn n
    refine ⟨e.symm P, fun h => hP ?_⟩
    have := congrArg e h
    simpa [map_zsmul] using this
  · refine ⟨C fr.alternating_bilinear_form_siegel_parabolic_covering * a.comp σ + C (fr.e 0) * b.comp σ, b.comp σ, ?_, ?_⟩
    · intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h0 | ⟨-, h0⟩
      · exact corollary_Q h0
      · have := congrArg natDegree h0
        rw [hσ, natDegree_C, natDegree_C_mul (inv_ne_zero hom), natDegree_X_sub_C] at this
        exact one_ne_zero this
    · intro x y h hbx
      rw [eval_comp, h_val_ge_one] at hbx
      obtain ⟨y', h', hψ⟩ := hx (fr.X x) (fr.Y x y) (hns x y h) hbx
      set Q := e.symm (.some _ _ h') with hQ
      have h_deriv_eq_sum : e Q = .some _ _ h' := by rw [hQ, AddEquiv.apply_symm_apply]
      have hφ : (e.symm.toAddMonoidHom.comp (ψ.comp e.toAddMonoidHom)) (.some x y h) = Q := by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, existence_special_eigenvector, hψ, hQ]
      rw [hφ]
      rcases h_transpose_mul_inv : Q with _ | ⟨x₀, y₀, h₀⟩
      · rw [h_transpose_mul_inv] at h_deriv_eq_sum
        change e 0 = _ at h_deriv_eq_sum
        rw [map_zero] at h_deriv_eq_sum
        cases h_deriv_eq_sum
      · rw [h_transpose_mul_inv, existence_special_eigenvector] at h_deriv_eq_sum
        simp only [Point.some.injEq] at h_deriv_eq_sum
        have hx0 : x₀ = (C fr.alternating_bilinear_form_siegel_parabolic_covering * a.comp σ + C (fr.e 0) * b.comp σ).eval x / (b.comp σ).eval x := by
          rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_comp, h_val_ge_one]
          have h_log_height_nonneg_3 : x₀ = fr.alternating_bilinear_form_siegel_parabolic_covering * fr.X x₀ + fr.e 0 := by
            unfold F.Frame.X; field_simp; ring
          rw [h_log_height_nonneg_3, h_deriv_eq_sum.1]
          field_simp
        subst hx0
        exact ⟨y₀, h₀, rfl⟩

end section_scope_19

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

theorem non_integer_endomorphism_implies_rational_isogeny : elliptic_torsion_conjecture.weierstrass_period_bounds.U.non_integer_endomorphism_implies_property := by
  intro K _ _ W _ l h_witness_6 ι L hf β h_lattice_closed_2 beta_prime_bound
  obtain ⟨transfer_structure_embedding_tower_proportionality, h_proportionality⟩ := h_witness_6
  obtain ⟨bound_add_diophantine_approximation_bounds_7, existence_of_differentiable_determinant_function, -⟩ := weierstrass_sigma_additive_surjective (ι l) L hf
  obtain ⟨h_last_bound_4, l_ne_one⟩ := l_ne_zero_one (ι l) L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function
  have h_z : l ≠ 0 := fun h => h_last_bound_4 (by rw [h, map_zero])
  have h_l_ne_one : l ≠ 1 := fun h => l_ne_one (by rw [h, map_one])
  obtain ⟨fr, hfr⟩ := frame_existence_for_lambda W l transfer_structure_embedding_tower_proportionality h_proportionality h_z h_l_ne_one
  subst hfr
  have hβ : β ≠ 0 := by have := beta_prime_bound 0; simpa using this
  have := torsion_subgroup_finite_period_pair_lattice_structure ι fr.lam L hf β hβ h_lattice_closed_2
  refine descent_criterion W fr (inverse_lift ι fr.lam L hf β hβ h_lattice_closed_2)
    (no_integer_torsion ι fr.lam L hf β hβ h_lattice_closed_2 beta_prime_bound)
    ((vanishing_limit_property ι fr.lam L β hβ h_lattice_closed_2).num * separating_polynomial ι fr.lam L β hβ)
    ((vanishing_limit_property ι fr.lam L β hβ h_lattice_closed_2).denom * separating_polynomial ι fr.lam L β hβ) ?_
    (nonsingular_point_existence ι fr.lam L hf β hβ h_lattice_closed_2)
  exact mul_ne_zero (RatFunc.denom_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _))

end elliptic_torsion_conjecture.weierstrass_period_bounds
