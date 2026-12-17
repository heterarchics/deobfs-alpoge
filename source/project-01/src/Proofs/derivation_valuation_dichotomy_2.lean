import Proofs.spanning_set_filtration
import Proofs.transcendence_basis_transfer_3
import Proofs.power_inequality_bounds
import Proofs.valuation_inequality_char_zero

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.derivation_valuation_bound_inequality
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (dual_basis_structure_galois_valuation_descent to_matrix)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem limsup_ratio (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) : derivation_approximation_framework.pair_containment_implies := by
  intro W R L σ _ _ _ _ _ z s r G H s0 constraint_function vanishing_condition_set D G_composition
  have fr : ∀ {z : σ → L} {D}, tangent_space_structure (k := dual_algebraic_closure_Q) z D → dual_basis_structure_galois_valuation_descent (k := dual_algebraic_closure_Q) z D := fun h => ⟨h.dual, h.tb.1, h.fin, h.adjoin_separable⟩
  obtain ⟨M, quadratic_form_expr, ceil_ratio_k, extended_model⟩ := exists_global_minimizer (fun M : Submodule dual_algebraic_closure_Q L => transcendence_bounded_freeness.char_zero_reduction_valuation.good_basis_data W z s G {r} (fun _ => H) M)
    (transcendence_bounded_freeness.char_zero_reduction_valuation.congruence_bound transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_trace_and_discriminant_foundations_2 W R L σ z D s G {r} (fun _ => H) (fr G_composition) s0 constraint_function fun _ => vanishing_condition_set)
  refine ⟨M, quadratic_form_expr, ceil_ratio_k, fun Ω _ _ _ _ _ U fU prob_ind_bounds => ?_, fun O height_data_distance a β hβ hy g hg => ?_⟩
  · have h := transcendence_bounded_freeness.char_zero_reduction_valuation.step_indicator_diff_orthogonal_pair_lattice_steps W R L σ z D s G {r} (fun _ => H) (fr G_composition) s0 constraint_function (fun _ => vanishing_condition_set) M Ω U quadratic_form_expr fU ceil_ratio_k prob_ind_bounds
    by_contra hc
    refine extended_model (M ⊓ U.restrictScalars dual_algebraic_closure_Q) (lt_of_le_of_ne inf_le_left fun e => hc fun x hx => ?_) h
    have : x ∈ M ⊓ U.restrictScalars dual_algebraic_closure_Q := by rw [e]; exact hx
    exact this.2
  rcases div_valuation_eq_one dual_algebraic_closure_Q L G_composition.fg σ z D G_composition O height_data_distance with h | ⟨u, i, adjugate_times_eval, un⟩
  · have := (((h 1).pow a).mul (h (g / β))).smul (g' := β) (γ' := O.valuation β) (by simp)
    rwa [mul_one, one_pow, one_mul, mul_div_cancel₀ _ hβ] at this
  obtain ⟨⟨D', h_tangent_struct, -⟩, ch⟩ := main_result_6_2 dual_algebraic_closure_Q L G_composition.fg σ u adjugate_times_eval.1
  obtain ⟨left_kernel_of_one_minus_eps, ch⟩ := ch z D G_composition
  have e1 : wronskian_2x2 D z = 1 := by
    rw [wronskian_2x2, ← Matrix.det_one (n := σ) (R := L)]
    exact congrArg _ (Matrix.ext fun a b => (G_composition.dual a b).trans Matrix.one_apply.symm)
  have e2 : to_matrix D' z = (wronskian_2x2 D u)⁻¹ := eq_inv_of_mul_eq_one_right ((ch D' h_tangent_struct z).symm.trans e1)
  have approx_of_leq_R := fun m g γ => (height_function_diameter_properties_from_analyticity dual_algebraic_closure_Q L G_composition.fg σ z D G_composition O height_data_distance).2.1 u i m g γ adjugate_times_eval un
  have transpose_J_identity := (map_ne_zero O.valuation).2 left_kernel_of_one_minus_eps
  have valuation_ne_zero := (map_ne_zero O.valuation).2 hβ
  have valuation_subring_approximation_truncation : transcendence_bounded_freeness.char_zero_reduction_valuation.derivation_structure_standard_etale_charts dual_algebraic_closure_Q O u i := ⟨height_data_distance.2, adjugate_times_eval.2.1, fun P hP => by
    have := adjugate_times_eval.2.2 (MvPolynomial.rename Subtype.val P) (fun e => hP (MvPolynomial.rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, hj⟩ := MvPolynomial.mem_vars_rename _ _ m
      exact j.2 hj
    rwa [MvPolynomial.aeval_rename] at this⟩
  have := transcendence_bounded_freeness.char_zero_reduction_valuation.val dual_algebraic_closure_Q transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_trace_and_discriminant_foundations_2 transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.existence_of_constant_main transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.non_degeneracy_transfer_matrix_transcendence transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.shift_by_neg_mean W R L σ z D s G {r} (fun _ => H) (fr G_composition) s0 constraint_function (fun _ => vanishing_condition_set)
    M O u i D' (wronskian_2x2 D u ^ (s * a) * β ^ s) quadratic_form_expr ceil_ratio_k (fr h_tangent_struct) valuation_subring_approximation_truncation (mul_ne_zero (pow_ne_zero _ left_kernel_of_one_minus_eps) (pow_ne_zero _ hβ)) ?_ g hg
  · rcases this with h | ⟨M', l, p⟩
    · rw [e2] at h
      simp only [map_mul, map_pow, map_inv₀] at h
      have h2 := un.2.2 (g * (wronskian_2x2 D u)⁻¹ * u i / (wronskian_2x2 D u ^ a * β)) (by
        simp only [map_mul, map_pow, map_inv₀, map_div₀]
        exact ratio_less_than_one transpose_J_identity valuation_ne_zero h)
      simp only [map_mul, map_pow, map_inv₀, map_div₀] at h2
      exact (approx_of_leq_R _ _ _).2 (bound_g_by_beta_J transpose_J_identity valuation_ne_zero ((map_ne_zero O.valuation).2 un.1) h2)
    · exact (extended_model M' l p).elim
  · rw [e2]
    simp only [map_mul, map_pow, map_inv₀]
    rcases hy with ⟨γ, l, h⟩ | ⟨h, h'⟩
    · exact .inl fun g hg => term_tail_head transpose_J_identity l ((approx_of_leq_R _ _ _).1 (h g hg))
    · refine .inr ⟨fun g hg => ((approx_of_leq_R _ _ _).1 (h g hg)).trans_eq (mul_comm _ _), fun r' hr η hη => ?_⟩
      rw [Finset.mem_singleton.1 hr]
      exact term_third_head transpose_J_identity valuation_ne_zero un.2.1 s0 ((approx_of_leq_R _ _ _).1 (h' η hη))
end derivation_approximation_framework.derivation_valuation_bound_inequality
