module
public import Proofs.det_cofactor_eval_comm

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.commutativity_under_representation_2
open MvPolynomial Matrix bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

public theorem cone_ideal_conditions_holds : cone_ideal_conditions := by
  intro g M s T R U hM _ hR _
  have hg : 0 < g := by have := hM.1; omega
  have hmem : ∀ P, T.ρ P = 0 → P ∈ T.cone.I := fun P h => by rw [← T.ker_eq_i]; exact h
  let scaled_element : fraction_ring_of_integral_domain g := (T.c : fraction_ring_of_integral_domain g) * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (scalar_at_none g ^ (g + 2))
  let V : even_indexed_pair_type g M → Fin g → fraction_ring_of_integral_domain g :=
    fun e j => algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (matrix_function_in_ring {j} M e.1)
  have hD : ∀ E : Fin g → (construct_cone_data T R U).E, T.ρ ((construct_cone_data T R U).D E) =
      scaled_element * (Matrix.of fun i j => V (E i) j).det := by
    intro E
    change T.ρ (T.D (Subtype.val ∘ E)) = _
    rw [T.h_rho_eq_scaled_det, frame_determinant_element, map_mul, RingHom.map_det, mul_assoc]
    rfl
  refine ⟨fun E₀ E => hmem _ ?_, fun E₀ i j hij => hmem _ ?_, fun a e e' => hmem _ ?_⟩
  ·
    let A₀ : Matrix (Fin g) (Fin g) (fraction_ring_of_integral_domain g) := Matrix.of fun i j => V (E₀ i) j
    let B : Matrix (Fin g) (Fin g) (fraction_ring_of_integral_domain g) := Matrix.of fun i j => V (E i) j
    have height_bound_bilinear : ∀ i j, (Matrix.of fun i' j' => V (Function.update E₀ j (E i) i') j') = A₀.updateRow j (B i) := by
      intro i j
      ext i' j'
      by_cases h : i' = j
      · subst h
        simp [A₀, B]
      · simp [A₀, B, updateRow_apply, Function.update_apply, h]
    have hC : T.ρ.mapMatrix (Matrix.of fun i j => (construct_cone_data T R U).D (Function.update E₀ j (E i))) =
        scaled_element • Matrix.of fun i j => (A₀.updateRow j (B i)).det := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, hD, height_bound_bilinear, Matrix.smul_apply, of_apply, smul_eq_mul]
    have house_pow_le_pow_house : ∀ y : fraction_ring_of_integral_domain g, y ^ g = y * y ^ (g - 1) := fun y => by
      rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, RingHom.map_det, hC, det_smul, det_of_row_replacement_matrix,
      Fintype.card_fin, hD, hD]
    change (scaled_element * A₀.det) ^ g * (scaled_element * B.det) = scaled_element * A₀.det * (scaled_element ^ g * (B.det * A₀.det ^ (g - 1)))
    rw [mul_pow, house_pow_le_pow_house A₀.det]
    ring
  ·
    rw [hD, Matrix.det_zero_of_row_eq hij, mul_zero]
    ext j'
    simp [Function.update_apply, hij]
  ·
    have hρ : T.ρ (∑ c, (construct_cone_data T R U).R a e e' c * X (.inl c)) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
        (∑ c, eval_option_elim R (T.theta_equiv a) e e' (T.theta_equiv c) * theta_series_with_characteristic M (T.theta_equiv c)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_mul, map_mul, rho_of_eval_option_elim, T.rho_inl_eq_theta]
    rw [hρ]
    convert map_zero (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))
    apply eval_injective_commutativity_under_representation
    intro p
    have hτ : symmetric_positive_definite_complex_matrix (matrix_from_extended_function p.1) := p.2
    have h : ∑ c', aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M)
        (theta_series_zero_linear_term M (matrix_from_extended_function p.1))) (R (T.theta_equiv a) e e' c') * theta_series_zero_linear_term M (matrix_from_extended_function p.1) c' = 0 :=
      ((hR (T.theta_equiv a) e e').2 _ hτ).1
    rw [map_sum, map_zero]
    simp only [map_mul]
    rw [Equiv.sum_comp T.theta_equiv (fun c' => smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (eval_option_elim R (T.theta_equiv a) e e' c') *
      smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (theta_series_with_characteristic M c'))]
    simp only [eval_of_construction]
    have hsum : ∑ c', smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (eval_option_elim R (T.theta_equiv a) e e' c') *
        (p.1 none * theta_series_zero_linear_term M (matrix_from_extended_function p.1) c') = p.1 none ^ 4 * ∑ c', aeval (fun o : Option (derivation_rank_kernel_structure g M) =>
          o.elim (root_of_unity_exponential M) (theta_series_zero_linear_term M (matrix_from_extended_function p.1))) (R (T.theta_equiv a) e e' c') *
            theta_series_zero_linear_term M (matrix_from_extended_function p.1) c' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => by rw [eval_of_eval_option_elim hR p (T.theta_equiv a) e e' c']; ring
    rw [hsum, h, mul_zero]

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.commutativity_under_representation_2
