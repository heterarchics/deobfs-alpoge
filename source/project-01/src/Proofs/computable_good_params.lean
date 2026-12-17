import Proofs.theta_matrix_quadratic_forms
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms_2

theorem computable_good_parameters_main_theorem {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : computable_good_parameters) (kernel : homogeneous_derivative_vanishing)
    (bounded_degree_polynomial_representation_height_integrality_etal : height_bounded_proportional_point) (dense : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2) (equations : spec_map_vanishing k) (reduce_to_single_pivot : dual_extension_main_theorem) : main_conjunction_statement := by
  intro e C gauss_norm
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := reduce_to_single_pivot e k
  have main : height_bound_family (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C gauss_norm kernel bounded_degree_polynomial_representation_height_integrality_etal dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact number_field_discriminant_height_bounds.prime_ideal_containment_set.add (by fun_prop) (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have integer_matrix_to_complex : Computable fun g => N g * (m g (N g) + 1) := number_field_discriminant_height_bounds.prime_ideal_containment_set.mul hN (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (cm.comp .id hN) (.const 1))
    have nat_matrix_to_real : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, integer_matrix_to_complex, ?_, main⟩
    exact number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul nat_matrix_to_real (number_field_discriminant_height_bounds.prime_ideal_containment_set.add ((hc.comp .id integer_matrix_to_complex).comp .fst) (.const 1))) .snd)
      (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 nat_matrix_to_real) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end matrix_quadratic_forms_2
