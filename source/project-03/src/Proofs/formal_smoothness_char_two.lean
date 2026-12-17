module
public import Proofs.graded_presentation_atlas
public import Proofs.dual_number_polynomial_geom

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting.polynomial_formal_smoothness

open MvPolynomial TrivSqZeroExt

variable (k : Type) [Field k] [CharP k 2]

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev trivial_polynomial_frame : graded_ring_data k where
  Base := MvPolynomial Unit ℤ
  Red := MvPolynomial Unit k
  reduction_problem_data := Unit
  Func := Unit
  monic_homogeneous_degree_condition := Bool
  Frame := Unit
  Coord := Unit
  dim := 1
  order := 0
  aux_threshold := 1
  rank := 1
  red := map (Int.castRingHom k)
  grade := homogeneousSubmodule Unit k
  frame _ := X
  jacobian _ := 1
  dim_nat := 0
  jacobian_grade _ := by rw [map_one]; exact isHomogeneous_one Unit k
  graded_degree := 0
  helper_composition_qt := 0
  degree_field := 0

noncomputable def pderiv_expansion_polynomial_formal_smoothness : kaehler_derivation_splitting ℤ (X : Unit → MvPolynomial Unit ℤ) 1 where
  part := pderiv
  h_part_identity _ _ := by simp
  expand b := by
    induction b using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp_all [add_smul]
    | mul_X a i ha => simp_all [add_smul, smul_smul, mul_comm]

theorem unit_valued_at_one {B R : Type} [CommRing B] [CommRing R] [CharP R 2] (π : B →+* R) :
    (dual_number_component_extraction π).matrix_column_space 1 := fun z γ => by
  have h : ∀ l j, (dual_number_component_extraction π).form l ((polynomial_dual_number_geometry π).derivation_map_descent_data_morphisms_pole_submodules (z j)) =
      cond l 1 0 * (z j : DualNumber R).snd := fun l j => by
    cases l
    exacts [(zero_mul _).symm, (one_mul _).symm]
  refine (Matrix.det_fin_two _).trans ?_
  simp only [Matrix.of_apply, h]
  ring

noncomputable abbrev to_lifted_data : auxiliary_polynomial_system_height_bound_transcendence (trivial_polynomial_frame k) (MvPolynomial Unit k) where
  poly_system_type := MvPolynomial Unit ℤ
  Lift := Polynomial (MvPolynomial Unit ℤ)
  Total := DualNumber (MvPolynomial Unit k)
  polynomial_dual_number_geometry := polynomial_dual_number_geometry (map (Int.castRingHom k))
  coord := AlgHom.id _ _
  base_eq_coord _ := rfl
  smooth := by
    convert Algebra.instFormallySmoothMvPolynomial (R := ℤ) Unit
    exact Subsingleton.elim _ _
  formally_smooth_2 := inferInstance
  comm_ring_polynomial_derivative_structure _ := pderiv_expansion_polynomial_formal_smoothness
  dual_number_component_extraction := dual_number_component_extraction _
  unit_valued_at_one := unit_valued_at_one _

noncomputable def twist_morphism_char2 {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (polynomial_dual_number_geometry π).morphism_of_descent_data (polynomial_dual_number_geometry π') where
  map_coeff_addHom := φ
  onFun := dual_number_map φ
  matrix := 1
  map_alg_hom_2 r := by ext <;> simp [algebraMap_eq_inl, dual_number_map]
  maps_tpp _ _ _ := trivial
  pole_map_eq _ := map_one _
  field_action_eq b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [polynomial_dual_number_geometry, dual_number_derivation_apply, dual_number_map]

theorem twist_morphism_unit_determinant {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (dual_number_component_extraction π).scaling_condition_determinant_construction_bilinear_forms (dual_number_component_extraction π') (twist_morphism_char2 π π' φ) 1 1 :=
  ⟨fun _ => by ext <;> simp [dual_number_component_extraction, twist_morphism_char2, dual_number_map], fun l ω => by
    cases l <;> simp [dual_number_component_extraction, twist_morphism_char2, dual_number_map, geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.push]⟩

noncomputable def loc_scale {A : Type} [CommRing A] (V : Type) [CommRing V] (ξ : A →+* V) (τ x : V) :
    MvPolynomial Unit A →+* V := eval₂Hom ξ fun _ => τ * x

theorem eval_homogeneous_scaling_polynomial_formal_smoothness {A V : Type} [CommRing A] [CommRing V] (ξ : MvPolynomial Unit A →+* V)
    (τ : V) {d : ℕ} {a : MvPolynomial Unit A} (ha : a.IsHomogeneous d) :
    loc_scale V (ξ.comp C) τ (ξ (X ())) a = τ ^ d * ξ a := by
  induction ha using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial e r he =>
    obtain rfl : e () = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using he
    simp [loc_scale, monomial_eq, Finsupp.prod_fintype, mul_pow, mul_left_comm]

def graded_monomial_set (d : ℤ) : Set (Polynomial (MvPolynomial Unit ℤ)) :=
  {w | ∃ (m j : ℕ) (b : MvPolynomial Unit ℤ),
    d = m ∧ b.IsHomogeneous m ∧ w = Polynomial.monomial j b}

theorem graded_monomials_span (v : Polynomial (MvPolynomial Unit ℤ)) :
    v ∈ AddSubgroup.closure (⋃ d, graded_monomial_set d) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial j b =>
    rw [← sum_homogeneousComponent b, map_sum]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, j, _, rfl, homogeneousComponent_isHomogeneous m b, rfl⟩)

noncomputable def graded_structure_mvpolynomial : (to_lifted_data k).polynomial_dual_number_geometry.graded_torsor_data where
  graded_torsor_sets d := {b : MvPolynomial Unit ℤ | ∃ m : ℕ, d = m ∧ b.IsHomogeneous m}
  degree := graded_monomial_set
  algebraMap_mem _ b := fun ⟨m, hm, hb⟩ => ⟨m, 0, b, hm, hb, rfl⟩
  closure_eq_top_x := top_unique fun (b : MvPolynomial Unit ℤ) _ => by
    rw [← sum_homogeneousComponent b]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, rfl, homogeneousComponent_isHomogeneous m b⟩)
  degrees_span := top_unique fun v _ => graded_monomials_span v
  h_jacobian_alg_hom _ v _ :=
    AddSubgroup.closure_mono (Set.subset_inter le_rfl fun _ _ => trivial) (graded_monomials_span v)
  twist V _ ξ τ := by
    let poly_family : Polynomial (MvPolynomial Unit ℤ) →+* V := ξ
    refine ⟨Polynomial.eval₂RingHom (loc_scale V ((poly_family.comp Polynomial.C).comp C) τ
      (poly_family.comp Polynomial.C (X ()))) (poly_family Polynomial.X), ?_⟩
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change Polynomial.eval₂ _ _ _ = _ * poly_family _
    rw [Polynomial.eval₂_monomial, eval_homogeneous_scaling_polynomial_formal_smoothness _ _ hb, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mul_assoc]

noncomputable def scaling_algebra_automorphism (t : kˣ) : MvPolynomial Unit k →ₐ[k] MvPolynomial Unit k :=
  aeval fun _ => C (t : k) * X ()

omit [CharP k 2] in
theorem scaling_automorphism_homogeneous (t : kˣ) {d : ℕ} {a : MvPolynomial Unit k} (ha : a.IsHomogeneous d) :
    scaling_algebra_automorphism k t a = C ((t : k) ^ d) * a := by
  rw [map_pow]
  exact eval_homogeneous_scaling_polynomial_formal_smoothness (RingHom.id (MvPolynomial Unit k)) (C (t : k)) ha

noncomputable def scaling_twist_compatibility (t : kˣ) : (to_lifted_data k).grading_automorphism (graded_structure_mvpolynomial k) t where
  tomorphism_of_descent_data := twist_morphism_char2 (map (Int.castRingHom k)) (map (Int.castRingHom k))
    (scaling_algebra_automorphism k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  grading_aut := scaling_algebra_automorphism k t
  h_grade_action _ _ ha := by rw [scaling_automorphism_homogeneous k t ha, smul_eq_C_mul]
  coord_map _ := rfl
  h_degree_bound_43 := by
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change dual_number_map _ (Polynomial.eval₂ _ _ _) = C _ • Polynomial.eval₂ _ _ _
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    have h : dual_number_map (scaling_algebra_automorphism k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
        DualNumber.eps = DualNumber.eps := by ext1 <;> simp [dual_number_map]
    rw [h, ← smul_mul_assoc]
    congr 1
    ext1 <;> simp [dual_number_map, algebraMap_eq_inl, scaling_automorphism_homogeneous k t (hb.map _)]
  compatible := by
    simpa only [zpow_zero, map_one] using twist_morphism_unit_determinant (map (Int.castRingHom k))
      (map (Int.castRingHom k)) (scaling_algebra_automorphism k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  det_constraint := by
    rw [zpow_zero, map_one]
    exact Matrix.det_one

noncomputable abbrev trivial_frame_full_instance : extended_polynomial_valuation_conditions (trivial_polynomial_frame k) where
  Gen := MvPolynomial Unit k
  Index := Unit
  Loc _ := MvPolynomial Unit k
  gen := to_lifted_data k
  loc _ := to_lifted_data k
  res _ :=
    { tomorphism_of_descent_data := twist_morphism_char2 (map (Int.castRingHom k)) (map (Int.castRingHom k)) (RingHom.id _)
      onBase := RingHom.id _
      ring_hom_3 := RingHom.id _
      h_base_compat _ := rfl
      red_preserved _ := by ext1 <;> simp [twist_morphism_char2, dual_number_map]
      jacobian_hom_mem _ _ _ := trivial
      base_map_compat_2 _ := rfl
      coord_map _ := rfl
      coeff_map_injective := Function.injective_id
      compatible := twist_morphism_unit_determinant _ _ _
      det_constraint := Matrix.det_one }
  cochain_map_injective := Function.injective_id
  nonzero_fibonacci_coefficient z _ := ⟨z, rfl⟩
  jacobian_coord_is_unit _ := by rw [map_one, map_one]; exact isUnit_one
  split _ := dual_number_span_condition _
  filtered_subalgebra_def := graded_structure_mvpolynomial k
  frame_in_filtered_alg _ i := ⟨1, rfl, isHomogeneous_X ℤ i⟩
  graded_unit_scaling_alg_hom := scaling_twist_compatibility k

theorem mv_polynomial_unit_ring_hom_field {A : Type} [Field A] (x : MvPolynomial Unit k →+* A) :
    (trivial_frame_full_instance k).place_good_condition x := by
  refine ⟨(), x, fun _ => rfl, ⟨x.comp ((fstHom k _ _).toRingHom.comp
    (Subalgebra.val ⊤).toRingHom), fun _ => rfl⟩, fun _ => (), ?_⟩
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h₁ : x 1 = 0 := congrFun h true
  simp at h₁

theorem mv_polynomial_unit_ring_hom_comm_ring {A : Type} [CommRing A] (x : MvPolynomial Unit k →+* A) :
    (trivial_frame_full_instance k).locally_factorable x :=
  ⟨Set.univ, Ideal.span_univ, fun _ _ => ⟨(), (algebraMap A _).comp x, fun _ => rfl⟩⟩

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting.polynomial_formal_smoothness
