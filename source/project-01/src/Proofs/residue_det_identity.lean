module
public import Proofs.det_cofactor_eval_comm

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.commutativity_under_representation_2
open MvPolynomial Matrix bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 Complex

private theorem derivation_single_element {g M : ℕ} (p : invertible_matrix_opens g) (c : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (theta_series_with_characteristic M c)) =
      t.elim (theta_series_zero_linear_term M (matrix_from_extended_function p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * rational_point_lattice_term {q.1.1, q.1.2} M (matrix_from_extended_function p.1) 0 c := by
  rw [theta_series_with_characteristic, Derivation.leibniz, bilinear_form_delta]
  cases t with
  | none =>
    rw [bilinear_form_none_single_vanishes, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show rational_point_lattice_term 0 M (matrix_from_extended_function p.1) 0 c = theta_series_zero_linear_term M (matrix_from_extended_function p.1) c
    rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations]
  | some q =>
    rw [bilinear_form_some_single_shift, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * rational_point_lattice_term (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrix_from_extended_function p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * rational_point_lattice_term (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrix_from_extended_function p.1) 0 c
    ring

private theorem det_row_update_identity {g : ℕ} (N : Matrix (Fin g) (Fin g) ℂ) (w w' : Fin g → ℂ) (j k : Fin g) :
    N.det * (w j * w' k + w k * w' j) = ∑ i, (N.updateRow i w).det * (N i j * w' k + N i k * w' j) := by
  have h₁ := det_cofactor_expansion N w j
  have h₂ := det_cofactor_expansion N w k
  calc N.det * (w j * w' k + w k * w' j) = (N.det * w j) * w' k + (N.det * w k) * w' j := by ring
    _ = (∑ i, (N.updateRow i w).det * N i j) * w' k + (∑ i, (N.updateRow i w).det * N i k) * w' j := by
      rw [h₁, h₂]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

public theorem commutativity_under_representation : commutativity_under_rep := by
  intro g M s T R U _ _ hR _ t
  obtain ⟨h_total_degree_5, h_log_bound_28⟩ : ∃ h_total_degree_5 : derivation_rank_kernel_structure g M → localized_ring_gaussian_theta_transformations g,
      ∀ c, h_total_degree_5 c = smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (theta_series_with_characteristic M c) := ⟨_, fun _ => rfl⟩
  have hu : ∀ c, derivation_from_pi_single_element g t (T.ρ (X (.inl c))) =
      algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (h_total_degree_5 (T.theta_equiv c)) := fun c => by
    rw [T.rho_inl_eq_theta, h_log_bound_28]
    exact bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.Derivation.derivation_commutes_with_algebra_map_ring_localization_derivation _ _
  obtain ⟨PB, theta_in_nonunits⟩ : ∃ PB : derivation_rank_kernel_structure g M → (construct_cone_data T R U).E → (construct_cone_data T R U).E → localized_ring_gaussian_theta_transformations g,
      ∀ a e e', PB a e e' = ∑ c, eval_option_elim R a e e' c * h_total_degree_5 c := ⟨_, fun _ _ _ => rfl⟩
  have hP : ∀ (a : T.cone.θ) (e e' : (construct_cone_data T R U).E), (construct_cone_data T R U).swap_properties (fun l => T.ρ (X l)) a
      (fun l => derivation_from_pi_single_element g t (T.ρ (X l))) e e' =
        algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (PB (T.theta_equiv a) e e') := by
    intro a e e'
    rw [theta_in_nonunits, map_sum, ← Equiv.sum_comp T.theta_equiv]
    unfold cone_polynomial_data.swap_properties
    exact Finset.sum_congr rfl fun c _ => by
      rw [← rho_is_aeval, rho_of_eval_option_elim T U a e e' c]
      dsimp only
      rw [hu, map_mul]
  have cone_deriv_property : ∀ (p : invertible_matrix_opens g) (a : derivation_rank_kernel_structure g M) (e e' : (construct_cone_data T R U).E),
      smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (PB a e e') = t.elim 0 fun q => p.1 none ^ 4 * (2 * Real.pi * I) *
        (2 ^ g * theta_series_zero_linear_term M (matrix_from_extended_function p.1) a ^ 2 *
          (eval_even_pair (matrix_from_extended_function p.1) e q.1.1 * eval_even_pair (matrix_from_extended_function p.1) e' q.1.2 +
            eval_even_pair (matrix_from_extended_function p.1) e q.1.2 * eval_even_pair (matrix_from_extended_function p.1) e' q.1.1)) := by
    intro p a e e'
    have hτ : symmetric_positive_definite_complex_matrix (matrix_from_extended_function p.1) := p.2
    have h_weights_transform := (hR a e e').2 _ hτ
    have h₁ : ∑ c, aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M)
        (theta_series_zero_linear_term M (matrix_from_extended_function p.1))) (R a e e' c) * theta_series_zero_linear_term M (matrix_from_extended_function p.1) c = 0 := h_weights_transform.1
    have h₂ : ∀ j k, 2 ^ g * theta_series_zero_linear_term M (matrix_from_extended_function p.1) a ^ 2 *
        (eval_even_pair (matrix_from_extended_function p.1) e j * eval_even_pair (matrix_from_extended_function p.1) e' k +
          eval_even_pair (matrix_from_extended_function p.1) e k * eval_even_pair (matrix_from_extended_function p.1) e' j) =
        ∑ c, aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M)
          (theta_series_zero_linear_term M (matrix_from_extended_function p.1))) (R a e e' c) * rational_point_lattice_term {j, k} M (matrix_from_extended_function p.1) 0 c := h_weights_transform.2
    rw [theta_in_nonunits, map_sum]
    have log_height_bound_2 : ∀ c, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (eval_option_elim R a e e' c * h_total_degree_5 c) = p.1 none ^ 3 *
        (aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M) (theta_series_zero_linear_term M (matrix_from_extended_function p.1)))
          (R a e e' c) * smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (h_total_degree_5 c)) := fun c => by
      rw [map_mul, eval_of_eval_option_elim hR p a e e' c, mul_assoc]
    simp only [log_height_bound_2]
    simp only [h_log_bound_28, derivation_single_element, ← Finset.mul_sum]
    cases t with
    | none =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₁, mul_zero]
    | some q =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₂ q.1.1 q.1.2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  intro a e e'
  refine ⟨?_, fun b => ?_, fun E₀ => ?_⟩
  ·
    rw [hP, hP]
    congr 1
    apply eval_injective_commutativity_under_representation
    intro p
    rw [cone_deriv_property, cone_deriv_property]
    cases t with
    | none => rfl
    | some q => simp only [Option.elim_none, Option.elim_some]; ring
  ·
    have hB : theta_series_with_characteristic M (T.theta_equiv b) ^ 2 * PB (T.theta_equiv a) e e' = theta_series_with_characteristic M (T.theta_equiv a) ^ 2 * PB (T.theta_equiv b) e e' := by
      apply eval_injective_commutativity_under_representation
      intro p
      simp only [map_mul, map_pow, eval_of_construction]
      rw [cone_deriv_property, cone_deriv_property]
      cases t with
      | none => simp
      | some q => simp only [Option.elim_none, Option.elim_some]; ring
    have h := congrArg (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)) hB
    simp only [map_mul, map_pow] at h
    rw [hP, hP]
    show T.ρ (X (.inl b)) ^ 2 * _ = T.ρ (X (.inl a)) ^ 2 * _
    rw [T.rho_inl_eq_theta, T.rho_inl_eq_theta]
    exact h
  ·
    let power_series_map : invertible_matrix_opens g → Matrix (Fin g) (Fin g) ℂ := fun p =>
      Matrix.of fun i j => eval_even_pair (matrix_from_extended_function p.1) (E₀ i) j
    have h_update_col : ∀ (p : invertible_matrix_opens g) j, determinant_of_column_matrix M (matrix_from_extended_function p.1) (Subtype.val ∘ Function.update E₀ j e) =
        ((power_series_map p).updateRow j fun k => eval_even_pair (matrix_from_extended_function p.1) e k).det := by
      intro p j
      unfold determinant_of_column_matrix
      congr 1
      ext i k
      simp only [of_apply, updateRow_apply, Function.comp_apply]
      split_ifs with h
      · subst h
        show rational_point_lattice_term {k} M (matrix_from_extended_function p.1) 0 (Function.update E₀ i e i).1 =
          rational_point_lattice_term {k} M (matrix_from_extended_function p.1) 0 e.1
        simp
      · show rational_point_lattice_term {k} M (matrix_from_extended_function p.1) 0 (Function.update E₀ j e i).1 =
          rational_point_lattice_term {k} M (matrix_from_extended_function p.1) 0 (E₀ i).1
        simp [h]
    have hB : frame_determinant_element M (Subtype.val ∘ E₀) * PB (T.theta_equiv a) e e' =
        ∑ j, frame_determinant_element M (Subtype.val ∘ Function.update E₀ j e) * PB (T.theta_equiv a) (E₀ j) e' := by
      apply eval_injective_commutativity_under_representation
      intro p
      rw [map_mul, map_sum]
      simp only [map_mul, eval_of_family_construction_commutativity_under_representation, h_update_col, cone_deriv_property]
      have hA : determinant_of_column_matrix M (matrix_from_extended_function p.1) (Subtype.val ∘ E₀) = (power_series_map p).det := rfl
      rw [hA]
      cases t with
      | none => simp
      | some q =>
        simp only [Option.elim_none, Option.elim_some]
        have hc := det_row_update_identity (power_series_map p) (fun k => eval_even_pair (matrix_from_extended_function p.1) e k)
          (fun k => eval_even_pair (matrix_from_extended_function p.1) e' k) q.1.1 q.1.2
        calc p.1 none ^ (g + 2) * (power_series_map p).det * (p.1 none ^ 4 * (2 * Real.pi * I) *
              (2 ^ g * theta_series_zero_linear_term M (matrix_from_extended_function p.1) (T.theta_equiv a) ^ 2 *
                (eval_even_pair (matrix_from_extended_function p.1) e q.1.1 * eval_even_pair (matrix_from_extended_function p.1) e' q.1.2 +
                  eval_even_pair (matrix_from_extended_function p.1) e q.1.2 * eval_even_pair (matrix_from_extended_function p.1) e' q.1.1)))
            = (p.1 none ^ (g + 2) * (p.1 none ^ 4 * (2 * Real.pi * I) *
                (2 ^ g * theta_series_zero_linear_term M (matrix_from_extended_function p.1) (T.theta_equiv a) ^ 2))) *
              ((power_series_map p).det * (eval_even_pair (matrix_from_extended_function p.1) e q.1.1 * eval_even_pair (matrix_from_extended_function p.1) e' q.1.2 +
                eval_even_pair (matrix_from_extended_function p.1) e q.1.2 * eval_even_pair (matrix_from_extended_function p.1) e' q.1.1)) := by ring
          _ = _ := by
            rw [hc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [power_series_map, of_apply]; ring
    have h := congrArg (fun z => (T.c : fraction_ring_of_integral_domain g) * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) z) hB
    simp only [map_mul, map_sum, Finset.mul_sum] at h
    have hD : ∀ E : Fin g → (construct_cone_data T R U).E, aeval (fun l => T.ρ (X l)) ((construct_cone_data T R U).D E) =
        T.c * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_determinant_element M (Subtype.val ∘ E)) := fun E => by
      rw [← rho_is_aeval]
      exact T.h_rho_eq_scaled_det _
    simp only [cone_polynomial_data.embed_option_sigma, hD, hP]
    rw [mul_assoc, h]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.commutativity_under_representation_2
