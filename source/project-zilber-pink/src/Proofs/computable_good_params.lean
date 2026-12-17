import Proofs.theta_matrix_quadratic_forms
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms

theorem computable_good_parameters_main_theorem {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : computable_good_parameters) (kernel : homogeneous_derivative_vanishing)
    (opaque_bounded_determinant_and_limit : height_bounded_proportional_point) (dense : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_2) (equations : spec_map_vanishing k) (reduce_to_single_pivot : dual_extension_main_theorem) : computable_bound_existence_matrix_quadratic_forms_2 := by
  intro e C exists_valuation
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := reduce_to_single_pivot e k
  have main : height_bound_family (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C exists_valuation kernel opaque_bounded_determinant_and_limit dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact is_idempotent_adjoint_compatible.has_relatively_compact_range.add (by fun_prop) (is_idempotent_adjoint_compatible.has_relatively_compact_range.computable_nat_list_sum (is_idempotent_adjoint_compatible.has_relatively_compact_range.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have countable_mv_polynomial : Computable fun g => N g * (m g (N g) + 1) := is_idempotent_adjoint_compatible.has_relatively_compact_range.mul hN (is_idempotent_adjoint_compatible.has_relatively_compact_range.add (cm.comp .id hN) (.const 1))
    have nat_matrix_to_real : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, countable_mv_polynomial, ?_, main⟩
    exact is_idempotent_adjoint_compatible.has_relatively_compact_range.add (is_idempotent_adjoint_compatible.has_relatively_compact_range.mul (is_idempotent_adjoint_compatible.has_relatively_compact_range.mul nat_matrix_to_real (is_idempotent_adjoint_compatible.has_relatively_compact_range.add ((hc.comp .id countable_mv_polynomial).comp .fst) (.const 1))) .snd)
      (is_idempotent_adjoint_compatible.has_relatively_compact_range.computable_nat_list_sum (is_idempotent_adjoint_compatible.has_relatively_compact_range.map (is_idempotent_adjoint_compatible.has_relatively_compact_range.nat_finite_imp_finite nat_matrix_to_real) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end matrix_quadratic_forms
