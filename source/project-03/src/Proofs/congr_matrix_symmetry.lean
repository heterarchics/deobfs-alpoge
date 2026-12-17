module
public import Proofs.schur_complement_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem congr_map_involutive (t : upper_triangle_indices g → ℂ) : matrix_to_symmetric_form (matrix_from_symmetric_function t) = t := by
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rcases eq_or_ne i j with rfl | kernel_nonzero
  · simp only [matrix_to_symmetric_form, matrix_entry_formula_gaussian_theta_transformations_3, le_refl, dite_true, ite_true]
    ring
  · have hji : ¬ j ≤ i := fun h => kernel_nonzero (le_antisymm hij h)
    simp [matrix_to_symmetric_form, matrix_entry_formula_gaussian_theta_transformations_3, hij, hji, kernel_nonzero]

private theorem congr_map_additive (x y : extended_domain_as_option g → ℂ) : matrix_from_extended_function (x + y) = matrix_from_extended_function x + matrix_from_extended_function y := by
  simp only [matrix_from_extended_function, matrix_from_symmetric_function, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem congr_map_smul (c : ℂ) (x : extended_domain_as_option g → ℂ) : matrix_from_extended_function (c • x) = c • matrix_from_extended_function x := by
  simp only [matrix_from_extended_function, matrix_from_symmetric_function, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem congr_matrix_additive (A B : Matrix (Fin g) (Fin g) ℂ) :
    matrix_to_symmetric_form (A + B) = matrix_to_symmetric_form A + matrix_to_symmetric_form B := by
  funext p
  simp only [matrix_to_symmetric_form, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

private theorem congr_matrix_smul (c : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    matrix_to_symmetric_form (c • A) = c • matrix_to_symmetric_form A := by
  funext p
  simp only [matrix_to_symmetric_form, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem transpose_conj_preserves_symmetry (V : Matrix (Fin g) (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (Vᵀ * τ * V).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hτ.eq, Matrix.mul_assoc]

private def congr_linear_map (V : Matrix (Fin g) (Fin g) ℂ) : (extended_domain_as_option g → ℂ) →ₗ[ℂ] extended_domain_as_option g → ℂ where
  toFun := extend_action_with_factor (fun τ => Vᵀ * τ * V) (fun _ => 1)
  map_add' x y := by
    funext o
    cases o with
    | none => simp [extend_action_with_factor]
    | some p =>
      simp only [extend_action_with_factor, Option.elim_some, Pi.add_apply, congr_map_additive, Matrix.mul_add, Matrix.add_mul,
        congr_matrix_additive]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [extend_action_with_factor, mul_assoc]
    | some p =>
      simp only [extend_action_with_factor, Option.elim_some, Pi.smul_apply, congr_map_smul, Matrix.mul_smul, Matrix.smul_mul,
        congr_matrix_smul, RingHom.id_apply]

private theorem congr_linear_map_inverse {V W : Matrix (Fin g) (Fin g) ℂ} (h : W * V = 1) :
    (congr_linear_map V).comp (congr_linear_map W) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun o => ?_
  cases o with
  | none => simp [congr_linear_map, extend_action_with_factor]
  | some p =>
    change matrix_to_symmetric_form (Vᵀ * matrix_from_extended_function (extend_action_with_factor (fun τ => Wᵀ * τ * W) (fun _ => 1) x) * V) p = x (some p)
    rw [extend_action_preserves_matrix (fun τ hτ => transpose_conj_preserves_symmetry W hτ)]
    have hc : Vᵀ * (Wᵀ * matrix_from_extended_function x * W) * V = (W * V)ᵀ * matrix_from_extended_function x * (W * V) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hc, h, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, matrix_from_extended_function, congr_map_involutive]

private theorem congr_entry_formula_gaussian_theta_transformations (V : Matrix (Fin g) (Fin g) ℂ) {a b : Fin g} (hab : a ≤ b) (i j : Fin g) :
    (Vᵀ * symmetric_single_entry_matrix ⟨(a, b), hab⟩ * V) i j = V a i * V b j + V b i * V a j := by
  simp only [symmetric_single_entry_matrix, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

private theorem congr_integer_matrix_entry (U : Matrix (Fin g) (Fin g) ℤ) (o q : extended_domain_as_option g) :
    ∃ n : ℤ, LinearMap.toMatrix' (congr_linear_map (U.map ((↑) : ℤ → ℂ))) o q = n := by
  rw [LinearMap.toMatrix'_apply]
  cases q with
  | none =>
    have hB : matrix_from_extended_function (Pi.single (none : extended_domain_as_option g) (1 : ℂ)) = 0 := by
      simp [matrix_from_extended_function, matrix_from_symmetric_function]
    cases o with
    | none => exact ⟨1, by simp [congr_linear_map, extend_action_with_factor]⟩
    | some p => exact ⟨0, by simp [congr_linear_map, extend_action_with_factor, hB, matrix_to_symmetric_form]⟩
  | some q =>
    have hB : matrix_from_extended_function (Pi.single (some q) (1 : ℂ)) = symmetric_single_entry_matrix q := by
      simp [matrix_from_extended_function, matrix_from_symmetric_function, Pi.single_apply]
    cases o with
    | none => exact ⟨0, by simp [congr_linear_map, extend_action_with_factor]⟩
    | some p =>
      obtain ⟨⟨i, j⟩, hij⟩ := p
      obtain ⟨⟨a, b⟩, hab⟩ := q
      have boolean_component_weight : congr_linear_map (U.map ((↑) : ℤ → ℂ)) (Pi.single (some ⟨(a, b), hab⟩) 1) (some ⟨(i, j), hij⟩) =
          matrix_to_symmetric_form ((U.map ((↑) : ℤ → ℂ))ᵀ * symmetric_single_entry_matrix ⟨(a, b), hab⟩ * U.map ((↑) : ℤ → ℂ))
            ⟨(i, j), hij⟩ := by
        change matrix_to_symmetric_form (_ * matrix_from_extended_function (Pi.single (some ⟨(a, b), hab⟩) (1 : ℂ)) * _) ⟨(i, j), hij⟩ = _
        rw [hB]
      rw [boolean_component_weight]
      simp only [matrix_to_symmetric_form]
      split_ifs with h
      · refine ⟨U a i * U b i, ?_⟩
        obtain rfl : i = j := h
        simp only [congr_entry_formula_gaussian_theta_transformations _ hab, Matrix.map_apply]
        push_cast
        ring
      · refine ⟨U a i * U b j + U b i * U a j, ?_⟩
        simp only [congr_entry_formula_gaussian_theta_transformations _ hab, Matrix.map_apply]
        push_cast
        ring

private theorem congr_integer_matrix_det (U : Matrix (Fin g) (Fin g) ℤ) :
    ∃ n : ℤ, LinearMap.det (congr_linear_map (U.map ((↑) : ℤ → ℂ))) = n := by
  choose M hM using congr_integer_matrix_entry U
  refine ⟨(Matrix.of M).det, ?_⟩
  have hA : LinearMap.toMatrix' (congr_linear_map (U.map ((↑) : ℤ → ℂ))) = (Int.castRingHom ℂ).mapMatrix (Matrix.of M) :=
    Matrix.ext fun o q => by simp [hM]
  rw [← LinearMap.det_toMatrix', hA, ← RingHom.map_det]
  rfl

private theorem congr_map_continuous_eq (V : Matrix (Fin g) (Fin g) ℂ) :
    extend_action_with_factor (fun τ => Vᵀ * τ * V) (fun _ => 1) = ⇑(LinearMap.toContinuousLinearMap (congr_linear_map V)) :=
  rfl

theorem congr_integer_map_smooth (U : Matrix (Fin g) (Fin g) ℤ) :
    ContDiff ℂ ∞ (extend_action_with_factor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) := by
  rw [congr_map_continuous_eq]
  exact ContinuousLinearMap.contDiff _

theorem det_fderiv_congruence_is_unit {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (x : extended_domain_as_option g → ℂ) :
    LinearMap.det (fderiv ℂ (extend_action_with_factor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (extended_domain_as_option g → ℂ) →ₗ[ℂ] extended_domain_as_option g → ℂ) = 1 ∨
      LinearMap.det (fderiv ℂ (extend_action_with_factor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (extended_domain_as_option g → ℂ) →ₗ[ℂ] extended_domain_as_option g → ℂ) = -1 := by
  rw [congr_map_continuous_eq, ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap]
  have hWV : (U⁻¹).map ((↑) : ℤ → ℂ) * U.map ((↑) : ℤ → ℂ) = 1 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix (Matrix.nonsing_inv_mul U hU)
    rw [map_mul, map_one] at h
    exact h
  obtain ⟨n, hn⟩ := congr_integer_matrix_det U
  obtain ⟨m, hm⟩ := congr_integer_matrix_det U⁻¹
  have hnm : (n : ℂ) * m = 1 := by
    rw [← hn, ← hm, ← LinearMap.det_comp, congr_linear_map_inverse hWV, LinearMap.det_id]
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  rw [hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h <;> simp [h]

end bounded_height_framework.gaussian_theta_transformations
