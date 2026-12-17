module
public import Proofs.gaussian_theta_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def rational_adjoin_subalgebra (g M : ℕ) : Subalgebra ℚ (localized_ring_gaussian_theta_transformations g) :=
  Algebra.adjoin ℚ (insert (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M)) (insert (scalar_at_none g)
    (Set.range fun p : Multiset (Fin g) × derivation_rank_kernel_structure g M => matrix_function_in_ring p.1 M p.2)))

private def derivation_coefficient (t : extended_domain_as_option g) : ℂ := t.elim 1 fun _ => (2 * Real.pi * I)⁻¹

private def scaled_coordinate_derivation (t : extended_domain_as_option g) : Derivation ℂ (localized_ring_gaussian_theta_transformations g) (localized_ring_gaussian_theta_transformations g) :=
  derivation_coefficient t • smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1)

private theorem det_in_subalgebra {n : Type} [Fintype n] [DecidableEq n] {S : Subalgebra ℚ (localized_ring_gaussian_theta_transformations g)}
    (A : Matrix n n (localized_ring_gaussian_theta_transformations g)) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  have h := RingHom.map_det S.val.toRingHom (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S))
  have hm : S.val.toRingHom.mapMatrix (Matrix.of fun i j => (⟨A i j, hA i j⟩ : S)) = A := by
    ext i j
    rfl
  rw [hm] at h
  rw [← h]
  exact Subtype.property _

private theorem constant_in_adjoin_subalgebra (M : ℕ) : scalar_at_none g ∈ rational_adjoin_subalgebra g M :=
  Algebra.subset_adjoin (Or.inr (Or.inl rfl))

private theorem range_element_in_adjoin_subalgebra (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    matrix_function_in_ring s M c ∈ rational_adjoin_subalgebra g M :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨(s, c), rfl⟩))

private theorem derivation_preserves_subalgebra_gaussian_theta_transformations {M : ℕ} (t : extended_domain_as_option g) {F : localized_ring_gaussian_theta_transformations g} (hF : F ∈ rational_adjoin_subalgebra g M) :
    scaled_coordinate_derivation t F ∈ rational_adjoin_subalgebra g M := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨⟨s, c⟩, rfl⟩
    · rw [scaled_coordinate_derivation, Derivation.smul_apply, Derivation.map_algebraMap, smul_zero]
      exact zero_mem _
    · rw [scaled_coordinate_derivation, Derivation.smul_apply, bilinear_form_delta]
      split_ifs with ht
      · subst ht
        rw [derivation_coefficient, Option.elim_none, one_smul]
        exact one_mem _
      · rw [smul_zero]
        exact zero_mem _
    · cases t with
      | none =>
        rw [scaled_coordinate_derivation, Derivation.smul_apply, bilinear_form_none_single_vanishes, smul_zero]
        exact zero_mem _
      | some p =>
        rw [scaled_coordinate_derivation, Derivation.smul_apply, bilinear_form_some_single_shift, smul_smul, derivation_coefficient,
          Option.elim_some, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
        exact range_element_in_adjoin_subalgebra _ M c
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (localized_ring_gaussian_theta_transformations g), Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem wronskian_determinant_formula_gaussian_theta_transformations (G : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) :
    residue_integral_transform G = scalar_at_none g ^ (2 * g + 3) * (Matrix.of fun s t => scaled_coordinate_derivation t (G s)).det := by
  have hB : (Matrix.of fun s t => scaled_coordinate_derivation t (G s)) = Matrix.of fun s t =>
      (fun t => algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (derivation_coefficient t)) t *
        (Matrix.of fun s t => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (G s)) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, scaled_coordinate_derivation, Derivation.smul_apply,
      Algebra.smul_def]
  rw [hB, Matrix.det_mul_row, Fintype.prod_option, residue_integral_transform, smooth_function_subalgebra_ring_localization_derivation.det_ratio_def]
  simp only [derivation_coefficient, Option.elim_none, Option.elim_some, map_one, one_mul, Finset.prod_const,
    Finset.card_univ, ← map_pow, inv_pow, Algebra.smul_def]
  ring

theorem subalgebra_contains_target (g M : ℕ) : generated_subalgebra_closure g M ≤ rational_adjoin_subalgebra g M := by
  refine sInf_le ⟨Algebra.subset_adjoin (Set.mem_insert _ _), fun c => ?_, fun E => ?_, fun F hF f i => ?_⟩
  · exact mul_mem (constant_in_adjoin_subalgebra M) (range_element_in_adjoin_subalgebra 0 M c)
  · exact mul_mem (pow_mem (constant_in_adjoin_subalgebra M) _)
      (det_in_subalgebra _ fun i j => range_element_in_adjoin_subalgebra {j} M (E i))
  · have hG : ∀ s, Function.update (fun s => theta_series_with_characteristic M (f s)) i F s ∈ rational_adjoin_subalgebra g M := by
      intro s
      rcases eq_or_ne s i with rfl | hs
      · rw [Function.update_self]
        exact hF
      · rw [Function.update_of_ne hs]
        exact mul_mem (constant_in_adjoin_subalgebra M) (range_element_in_adjoin_subalgebra 0 M (f s))
    rw [wronskian_determinant_formula_gaussian_theta_transformations]
    exact mul_mem (pow_mem (constant_in_adjoin_subalgebra M) _)
      (det_in_subalgebra _ fun s t => derivation_preserves_subalgebra_gaussian_theta_transformations t (hG s))

end bounded_height_framework_2.gaussian_theta_transformations
