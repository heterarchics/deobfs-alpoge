import Mathlib
import Proofs.analytic_matrix_cocycle

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

variable {g : ℕ}

private def cramer_vector (γ : matrix_over g ℤ) (τ : triplet_structure g) : triplet_structure g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂

private lemma sym_is_symm_inv (τ : triplet_structure g) (hτ : τ.IsSymm) : sym (restrict_upper τ) = τ := by
  ext i j
  by_cases h : i ≤ j
  · simp [sym, restrict_upper, h]
  · simp only [sym, restrict_upper, of_apply]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (hτ.apply j i).symm

private lemma sym_inv_x (v : upper_triangle_function g) : restrict_upper (sym v) = v := by
  funext p
  simp [sym, restrict_upper, p.2]

private lemma sym_is_symmetric_symmetrization_bounds (v : upper_triangle_function g) : (sym v).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.mpr h]
  · rfl
  · simp [sym, h.le, not_le.mpr h]

private lemma scalar_mul_fromRows_identity (γ : multiplicative_submultiplicative g) (τ : triplet_structure g) :
    coord_is_special ℂ γ * fromRows τ (1 : triplet_structure g) = fromRows (cramer_vector γ.1 τ) (den γ.1 τ) := by
  unfold coord_is_special
  conv_lhs => rw [← fromBlocks_toBlocks (γ.1.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows]
  simp [den, cramer_vector]

private lemma conjugate_J_identity (γ : multiplicative_submultiplicative g) :
    (coord_is_special ℂ γ)ᵀ * Matrix.J (Fin g) ℂ * coord_is_special ℂ γ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] at h
  simpa [coord_is_special] using h

private lemma from_rows_transpose_J_mul (X N : triplet_structure g) :
    (fromRows X N)ᵀ * Matrix.J (Fin g) ℂ * fromRows X N = Nᵀ * X - Xᵀ * N := by
  rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg, add_comm]

private lemma den_mul_num_commute (γ : multiplicative_submultiplicative g) (τ : triplet_structure g) (hτ : τ.IsSymm) :
    (den γ.1 τ)ᵀ * cramer_vector γ.1 τ = (cramer_vector γ.1 τ)ᵀ * den γ.1 τ := by
  have e1 := from_rows_transpose_J_mul (cramer_vector γ.1 τ) (den γ.1 τ)
  rw [← scalar_mul_fromRows_identity, transpose_mul] at e1
  set P := fromRows τ (1 : triplet_structure g)
  set G := coord_is_special ℂ γ
  rw [← Matrix.mul_assoc (Pᵀ * Gᵀ * Matrix.J (Fin g) ℂ) G P, Matrix.mul_assoc Pᵀ Gᵀ,
    Matrix.mul_assoc Pᵀ (Gᵀ * Matrix.J (Fin g) ℂ) G, conjugate_J_identity, from_rows_transpose_J_mul, hτ.eq] at e1
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at e1
  exact (sub_eq_zero.mp e1.symm)

private lemma is_symm_symmetric_matrix_foundation (γ : multiplicative_submultiplicative g) (τ : triplet_structure g) (hτ : τ.IsSymm) (hN : (den γ.1 τ).det ≠ 0) :
    (multiplicative_action_instance γ.1 τ).IsSymm := by
  have hu : IsUnit (den γ.1 τ).det := isUnit_iff_ne_zero.mpr hN
  have key := den_mul_num_commute γ τ hτ
  change (cramer_vector γ.1 τ * (den γ.1 τ)⁻¹)ᵀ = cramer_vector γ.1 τ * (den γ.1 τ)⁻¹
  calc (cramer_vector γ.1 τ * (den γ.1 τ)⁻¹)ᵀ
      = ((den γ.1 τ)⁻¹)ᵀ * ((cramer_vector γ.1 τ)ᵀ * den γ.1 τ) * (den γ.1 τ)⁻¹ := by
        rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (den γ.1 τ * (den γ.1 τ)⁻¹)ᵀ * cramer_vector γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [← key, transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = cramer_vector γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]

private lemma scalar_mul_from_rows_identity (γ : multiplicative_submultiplicative g) (τ : triplet_structure g) (hN : (den γ.1 τ).det ≠ 0) :
    coord_is_special ℂ γ * fromRows τ (1 : triplet_structure g) = fromRows (multiplicative_action_instance γ.1 τ) (1 : triplet_structure g) * den γ.1 τ := by
  rw [scalar_mul_fromRows_identity, fromRows_mul, Matrix.one_mul]
  change _ = fromRows (cramer_vector γ.1 τ * (den γ.1 τ)⁻¹ * den γ.1 τ) _
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN), Matrix.mul_one]

private lemma norm_mul_group_action_estimates (γ' γ : multiplicative_submultiplicative g) : coord_is_special ℂ (γ' * γ) = coord_is_special ℂ γ' * coord_is_special ℂ γ :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma scalar_mul_product_from_rows (γ' γ : multiplicative_submultiplicative g) (τ : triplet_structure g) (hN : (den γ.1 τ).det ≠ 0) :
    coord_is_special ℂ (γ' * γ) * fromRows τ (1 : triplet_structure g) =
      fromRows (cramer_vector γ'.1 (multiplicative_action_instance γ.1 τ) * den γ.1 τ) (den γ'.1 (multiplicative_action_instance γ.1 τ) * den γ.1 τ) := by
  rw [norm_mul_group_action_estimates, Matrix.mul_assoc, scalar_mul_from_rows_identity γ τ hN, ← Matrix.mul_assoc,
    scalar_mul_fromRows_identity, fromRows_mul]

private lemma sym_map_analytic_on_set (s : Set (upper_triangle_function g)) : matrix_analytic_on ℂ (fun w : upper_triangle_function g => sym w) s := by
  intro i j w _
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left_of_eq_true (eq_true h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : finset_inr_univ g => ℂ) ⟨(i, j), h⟩).analyticAt w
  · simp only [sym, of_apply, dite_eq_right_of_eq_false (eq_false h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : finset_inr_univ g => ℂ) ⟨(j, i), le_of_not_ge h⟩).analyticAt w

private lemma affine_sym_analytic_on_set (hU : beta_representation_prop) (M K : triplet_structure g) (s : Set (upper_triangle_function g)) :
    matrix_analytic_on ℂ (fun w : upper_triangle_function g => M * sym w + K) s := by
  have hM : matrix_analytic_on ℂ (fun _ : upper_triangle_function g => M) s := fun i j w _ => analyticAt_const
  have hp := ((hU ℂ (upper_triangle_function g) s).1 (Fin g) (Fin g) (Fin g) _ _ hM (sym_map_analytic_on_set s)).1
  intro i j w hw
  exact (hp i j w hw).add analyticAt_const

private lemma analytic_at_gamma (hU : beta_representation_prop) (γ : multiplicative_submultiplicative g) (v : upper_triangle_function g) (hN : (den γ.1 (sym v)).det ≠ 0) :
    AnalyticAt ℂ (extend_action γ) v := by
  have hX := affine_sym_analytic_on_set hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) {v}
  have hD := affine_sym_analytic_on_set hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) {v}
  have hI := ((hU ℂ (upper_triangle_function g) {v}).2.2 (Fin g) _ hD).2.2 (fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hN)
  have hP := ((hU ℂ (upper_triangle_function g) {v}).1 (Fin g) (Fin g) (Fin g) _ _ hX hI).1
  exact analyticAt_pi_iff.mpr fun p => hP p.1.1 p.1.2 v rfl

theorem analytic_implies_group_action_cocycle_proof : analytic_implies_group_action_cocycle := by
  intro hU g v
  refine ⟨?_, fun γ hN => ?_⟩
  · have h1 : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 (sym v) = sym v := by
      have e : ((1 : multiplicative_submultiplicative g).1).map (Int.cast : ℤ → ℂ) = fromBlocks 1 0 0 1 := by
        rw [fromBlocks_one]
        exact Matrix.map_one _ Int.cast_zero Int.cast_one
      simp only [multiplicative_action_instance, den]
      rw [e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      simp
    simp only [extend_action, h1, sym_inv_x]
  have hsym : sym (extend_action γ v) = multiplicative_action_instance γ.1 (sym v) :=
    sym_is_symm_inv _ (is_symm_symmetric_matrix_foundation γ _ (sym_is_symmetric_symmetrization_bounds v) hN)
  refine ⟨analytic_at_gamma hU γ v hN, hsym, ?_, fun γ' => ?_⟩
  · rw [hsym]
    exact scalar_mul_from_rows_identity γ (sym v) hN
  · have e := scalar_mul_product_from_rows γ' γ (sym v) hN
    rw [scalar_mul_fromRows_identity] at e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    refine ⟨by rw [hsym]; exact e2, ?_⟩
    show restrict_upper _ = restrict_upper (multiplicative_action_instance γ'.1 (sym (extend_action γ v)))
    rw [hsym]
    congr 1
    change cramer_vector (γ' * γ).1 (sym v) * (den (γ' * γ).1 (sym v))⁻¹ =
      cramer_vector γ'.1 (multiplicative_action_instance γ.1 (sym v)) * (den γ'.1 (multiplicative_action_instance γ.1 (sym v)))⁻¹
    rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (den γ.1 (sym v)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), Matrix.one_mul]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
