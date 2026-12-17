import Mathlib
import Proofs.analytic_growth_lattice
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

variable {g : ℕ}

private def coboundary_map (R : Type) [CommRing R] (γ : multiplicative_submultiplicative g) : matrix_over g R → matrix_over g R :=
  fun b => conjugate_by_gamma_group_action_analytic_solution R γ b - b

private def span_of_group_action_maps (R : Type) [Field R] [CharZero R] (Γ : Subgroup (multiplicative_submultiplicative g)) :
    Submodule ℚ (matrix_over g R → matrix_over g R) :=
  Submodule.span ℚ (coboundary_map R '' (Γ : Set (multiplicative_submultiplicative g)))

private def commutator_adjoint_map (R : Type) [Field R] [CharZero R] (a : matrix_over g ℚ) : matrix_over g R → matrix_over g R :=
  fun b => a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R)

private lemma cast_eq_map_matrix (R : Type) [Field R] [CharZero R] (a : matrix_over g ℚ) :
    a.map (Rat.cast : ℚ → R) = (Rat.castHom R).mapMatrix a := rfl

private lemma norm_mul_group_action_estimates (R : Type) [CommRing R] (γ δ : multiplicative_submultiplicative g) :
    coord_is_special R (γ * δ) = coord_is_special R γ * coord_is_special R δ := by
  show (γ.1 * δ.1).map (Int.castRingHom R) = γ.1.map (Int.castRingHom R) * δ.1.map (Int.castRingHom R)
  exact Matrix.map_mul

private lemma action_mul_apply (R : Type) [CommRing R] (γ δ : multiplicative_submultiplicative g) (b : matrix_over g R) :
    conjugate_by_gamma_group_action_analytic_solution R (γ * δ) b = conjugate_by_gamma_group_action_analytic_solution R γ (conjugate_by_gamma_group_action_analytic_solution R δ b) := by
  simp only [conjugate_by_gamma_group_action_analytic_solution, _root_.mul_inv_rev, norm_mul_group_action_estimates, Matrix.mul_assoc]

private lemma action_additive (R : Type) [CommRing R] (γ : multiplicative_submultiplicative g) (x y : matrix_over g R) :
    conjugate_by_gamma_group_action_analytic_solution R γ (x + y) = conjugate_by_gamma_group_action_analytic_solution R γ x + conjugate_by_gamma_group_action_analytic_solution R γ y := by
  simp only [conjugate_by_gamma_group_action_analytic_solution, Matrix.mul_add, Matrix.add_mul]

private lemma action_smul_compat (R : Type) [Field R] [CharZero R] (γ : multiplicative_submultiplicative g) (q : ℚ) (x : matrix_over g R) :
    conjugate_by_gamma_group_action_analytic_solution R γ (q • x) = q • conjugate_by_gamma_group_action_analytic_solution R γ x := by
  simp only [conjugate_by_gamma_group_action_analytic_solution, ← Rat.cast_smul_eq_qsmul R, Matrix.mul_smul, Matrix.smul_mul]

private lemma coboundary_cocycle_identity (R : Type) [CommRing R] (γ δ : multiplicative_submultiplicative g) :
    coboundary_map R γ ∘ coboundary_map R δ = coboundary_map R (γ * δ) - coboundary_map R γ - coboundary_map R δ := by
  funext b
  simp only [Function.comp_apply, Pi.sub_apply, coboundary_map, action_mul_apply]
  rw [show conjugate_by_gamma_group_action_analytic_solution R γ (conjugate_by_gamma_group_action_analytic_solution R δ b - b) = conjugate_by_gamma_group_action_analytic_solution R γ (conjugate_by_gamma_group_action_analytic_solution R δ b) - conjugate_by_gamma_group_action_analytic_solution R γ b by
    simp only [conjugate_by_gamma_group_action_analytic_solution, Matrix.mul_sub, Matrix.sub_mul]]
  abel

private lemma span_closed_under_composition (R : Type) [Field R] [CharZero R] (Γ : Subgroup (multiplicative_submultiplicative g))
    {f h : matrix_over g R → matrix_over g R} (hf : f ∈ span_of_group_action_maps R Γ) (hh : h ∈ span_of_group_action_maps R Γ) :
    f ∘ h ∈ span_of_group_action_maps R Γ := by
  have generator : ∀ γ ∈ Γ, coboundary_map R γ ∘ h ∈ span_of_group_action_maps R Γ := by
    intro γ hγ
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ, hδ, rfl⟩ := hx
      rw [coboundary_cocycle_identity]
      exact sub_mem (sub_mem (Submodule.subset_span ⟨_, Γ.mul_mem hγ hδ, rfl⟩)
        (Submodule.subset_span ⟨_, hγ, rfl⟩)) (Submodule.subset_span ⟨_, hδ, rfl⟩)
    | zero =>
      have house_zero_eq_zero_house_function_and_theta_polynomials : coboundary_map R γ ∘ (0 : matrix_over g R → matrix_over g R) = 0 := by
        funext b
        simp [coboundary_map, conjugate_by_gamma_group_action_analytic_solution]
      rw [house_zero_eq_zero_house_function_and_theta_polynomials]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have bound_add_diophantine_approximation_bounds_7 : coboundary_map R γ ∘ (x + y) = coboundary_map R γ ∘ x + coboundary_map R γ ∘ y := by
        funext b
        simp only [Function.comp_apply, Pi.add_apply, coboundary_map, action_additive]
        abel
      rw [bound_add_diophantine_approximation_bounds_7]
      exact add_mem hx hy
    | smul q x _ hx =>
      have aeval_scaling_homogeneous_norm_and_integral_dependence : coboundary_map R γ ∘ (q • x) = q • (coboundary_map R γ ∘ x) := by
        funext b
        simp only [Function.comp_apply, Pi.smul_apply, coboundary_map, action_smul_compat, smul_sub]
      rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
      exact Submodule.smul_mem _ q hx
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    exact generator γ hγ
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul q x _ hx => exact Submodule.smul_mem _ q hx

private lemma symplectic_iff_adjoint_in_span (R : Type) [Field R] [CharZero R] (Γ : Subgroup (multiplicative_submultiplicative g)) (a : matrix_over g ℚ) :
    rational_commutator_condition R Γ a ↔ commutator_adjoint_map R a ∈ span_of_group_action_maps R Γ := by
  constructor
  · rintro ⟨s, c, hs, h⟩
    have hsum : commutator_adjoint_map R a = ∑ γ ∈ s, c γ • coboundary_map R γ := by
      funext b
      rw [Finset.sum_apply]
      refine (h b).trans (Finset.sum_congr rfl fun γ _ => ?_)
      rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun γ hγ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hs γ hγ, rfl⟩)
  · intro h
    obtain ⟨l, hl, rank_subset_le⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 h
    refine ⟨l.support, l, fun γ hγ => (Finsupp.mem_supported ℚ l).1 hl (Finset.mem_coe.2 hγ),
      fun b => ?_⟩
    have hb := congrFun rank_subset_le b
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at hb
    refine hb.symm.trans (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
    rfl

private lemma commutator_map_additive (R : Type) [Field R] [CharZero R] (a a' : matrix_over g ℚ) :
    commutator_adjoint_map R (a + a') = commutator_adjoint_map R a + commutator_adjoint_map R a' := by
  funext b
  simp only [commutator_adjoint_map, cast_eq_map_matrix, map_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma commutator_map_smul_symmetric_matrix_foundation (R : Type) [Field R] [CharZero R] (q : ℚ) (a : matrix_over g ℚ) :
    commutator_adjoint_map R (q • a) = q • commutator_adjoint_map R a := by
  have hcast : (q • a).map (Rat.cast : ℚ → R) = (q : R) • a.map (Rat.cast : ℚ → R) := by
    ext i j
    simp
  funext b
  simp only [commutator_adjoint_map, hcast, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Rat.cast_smul_eq_qsmul R]

private lemma commutator_map_lie_bracket (R : Type) [Field R] [CharZero R] (a a' : matrix_over g ℚ) :
    commutator_adjoint_map R (a * a' - a' * a) =
      commutator_adjoint_map R a ∘ commutator_adjoint_map R a' - commutator_adjoint_map R a' ∘ commutator_adjoint_map R a := by
  funext b
  simp only [commutator_adjoint_map, cast_eq_map_matrix, map_sub, map_mul, Function.comp_apply, Pi.sub_apply]
  noncomm_ring

private lemma symplectic_closed_under_bracket {a a' : matrix_over g ℚ} (ha : anti_commuting_with_J a) (ha' : anti_commuting_with_J a') :
    anti_commuting_with_J (a * a' - a' * a) := by
  unfold anti_commuting_with_J at *
  have left : aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a) := eq_neg_of_add_eq_zero_left ha
  have right : a'ᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a') := eq_neg_of_add_eq_zero_left ha'
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, left, right, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, right, left]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private def symplectic_lie_subalgebra (Γ : Subgroup (multiplicative_submultiplicative g)) : LieSubalgebra ℚ (matrix_over g ℚ) where
  carrier := {a | anti_commuting_with_J a ∧ rational_commutator_condition ℚ Γ a}
  add_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    refine ⟨?_, ?_⟩
    · unfold anti_commuting_with_J at *
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add,
        show aᵀ * J (Fin g) ℚ + a'ᵀ * J (Fin g) ℚ + (J (Fin g) ℚ * a + J (Fin g) ℚ * a') =
          (aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a) + (a'ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a') by abel,
        ha, ha', add_zero]
    · rw [symplectic_iff_adjoint_in_span] at *
      rw [commutator_map_additive]
      exact add_mem hs hs'
  zero_mem' := by
    refine ⟨by simp [anti_commuting_with_J], ?_⟩
    rw [symplectic_iff_adjoint_in_span]
    have house_zero_eq_zero_house_function_and_theta_polynomials : commutator_adjoint_map ℚ (0 : matrix_over g ℚ) = 0 := by
      funext b
      simp [commutator_adjoint_map]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    exact zero_mem _
  smul_mem' := by
    rintro q a ⟨ha, hs⟩
    refine ⟨?_, ?_⟩
    · unfold anti_commuting_with_J at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]
    · rw [symplectic_iff_adjoint_in_span] at *
      rw [commutator_map_smul_symmetric_matrix_foundation]
      exact Submodule.smul_mem _ q hs
  lie_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    rw [Ring.lie_def]
    refine ⟨symplectic_closed_under_bracket ha ha', ?_⟩
    rw [symplectic_iff_adjoint_in_span] at *
    rw [commutator_map_lie_bracket]
    exact sub_mem (span_closed_under_composition ℚ Γ hs hs') (span_closed_under_composition ℚ Γ hs' hs)

private lemma action_commutes_with_cast (R : Type) [Field R] [CharZero R] (γ : multiplicative_submultiplicative g) (b : matrix_over g ℚ) :
    (conjugate_by_gamma_group_action_analytic_solution ℚ γ b).map (Rat.cast : ℚ → R) = conjugate_by_gamma_group_action_analytic_solution R γ (b.map (Rat.cast : ℚ → R)) := by
  have exists_integer_valued_element_sharing_kernel : ∀ δ : multiplicative_submultiplicative g, (coord_is_special ℚ δ).map (Rat.cast : ℚ → R) = coord_is_special R δ := by
    intro δ
    ext i j
    simp [coord_is_special]
  simp only [conjugate_by_gamma_group_action_analytic_solution, cast_eq_map_matrix, map_mul] at exists_integer_valued_element_sharing_kernel ⊢
  rw [exists_integer_valued_element_sharing_kernel, exists_integer_valued_element_sharing_kernel]

private lemma membership_preserved_under_field_extension (R : Type) [Field R] [CharZero R] (Γ : Subgroup (multiplicative_submultiplicative g)) (a : matrix_over g ℚ)
    (h : rational_commutator_condition ℚ Γ a) : rational_commutator_condition R Γ a := by
  obtain ⟨s, c, hs, hq⟩ := h
  refine ⟨s, c, hs, fun b => ?_⟩
  set A := a.map (Rat.cast : ℚ → R)
  let F : matrix_over g R →ₗ[R] matrix_over g R := LinearMap.mulLeft R A - LinearMap.mulRight R A -
    ∑ γ ∈ s, (c γ : R) • (LinearMap.mulLeft R (coord_is_special R γ) ∘ₗ LinearMap.mulRight R (coord_is_special R γ⁻¹) -
      LinearMap.id)
  have hF : ∀ x, F x = A * x - x * A - ∑ γ ∈ s, (c γ : R) • (conjugate_by_gamma_group_action_analytic_solution R γ x - x) := by
    intro x
    simp [F, conjugate_by_gamma_group_action_analytic_solution, LinearMap.sum_apply, Matrix.mul_assoc]
  have hunit : ∀ i j, F (single i j 1) = 0 := by
    intro i j
    have hq' := congrArg (Rat.castHom R).mapMatrix (hq (single i j 1))
    have homogeneous_component_id : (Rat.castHom ℚ).mapMatrix a = a := by
      ext k l
      simp
    have sieve_exists : (Rat.castHom R).mapMatrix (single i j (1 : ℚ)) = single i j 1 := by
      ext k l
      simp only [RingHom.mapMatrix_apply, single_apply, Matrix.map_apply]
      split_ifs <;> simp
    have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (q : ℚ) (M : matrix_over g ℚ),
        (Rat.castHom R).mapMatrix (q • M) = (q : R) • (Rat.castHom R).mapMatrix M := by
      intro q M
      ext k l
      simp
    have hconj : ∀ (γ : multiplicative_submultiplicative g) (M : matrix_over g ℚ),
        (Rat.castHom R).mapMatrix (conjugate_by_gamma_group_action_analytic_solution ℚ γ M) = conjugate_by_gamma_group_action_analytic_solution R γ ((Rat.castHom R).mapMatrix M) :=
      fun γ M => action_commutes_with_cast R γ M
    simp only [cast_eq_map_matrix, map_sub, map_mul, map_sum, homogeneous_component_id, Rat.cast_id, aeval_scaling_homogeneous_norm_and_integral_dependence, hconj,
      sieve_exists] at hq'
    rw [hF, sub_eq_zero]
    exact hq'
  have house_zero_eq_zero_house_function_and_theta_polynomials : F b = 0 := by
    rw [Matrix.matrix_eq_sum_single b, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show single i j (b i j) = b i j • single i j (1 : R) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, hunit, smul_zero]
  rw [hF] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact sub_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials

theorem lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_2 : lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3 := by
  intro g Γ
  exact ⟨⟨symplectic_lie_subalgebra Γ, fun a => Iff.rfl⟩,
    fun a ha => ⟨membership_preserved_under_field_extension ℝ Γ a ha, membership_preserved_under_field_extension ℂ Γ a ha⟩⟩

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
