import Proofs.height_bound_nullstellensatz
import Proofs.multivar_poly_construction_2
import Proofs.poly_height_bounds_2
set_option autoImplicit false

namespace parametrization_bound_main_framework.M
end parametrization_bound_main_framework.M
namespace effective_nullstellensatz_2.M
open parametrization_bound_main_framework parametrization_bound_main_framework.M
variable [height_bound_class]
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure hilbert_function_degree_bounds.B.Z
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem spectral_decomposition_core (a b k : ℕ) : T a (T b k) ≤ T (a + b + 1) k := T_inequality_via_sum_indices (a + 1) b (Le.T a (j := 0) (.le_of_le_R le_rfl))
theorem g_field_transfer.map {ι K F K' F' : Type} [Field K] [Field F] [Field K'] [Field F'] {g : ℕ} {β : ι → K} {b : ι → F} (h : g_field_transfer g β b)
    (φ : K →+* K') (ψ : F →+* F') : g_field_transfer g (φ ∘ β) (ψ ∘ b) := by
  refine ⟨fun R => ?_, fun R r => ?_⟩ <;> rw [← eval_analytic_at, ← eval_analytic_at, map_eq_zero φ, map_eq_zero ψ]
  exacts [h.1 R, h.2 R r]
theorem main_theorem_hypotheses_proof : main_theorem_hypotheses_main := fun sc lifted_data fr_implies_property zmod_matrix_is_integer_lift specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz holds_commutation_under_algebra_map matrix_factorization_consequence M κ δ D k G ok hG U G₀ u1 lo equiv_fin_to_finsupp g_at_base => by
  obtain ⟨σ, b, l, lb, anticommuting_kernel_product⟩ := lifted_data M κ δ D k G ok hG U u1 lo
  obtain ⟨hy, hm, approx_of_leq_R⟩ := fr_implies_property M κ δ D σ _ anticommuting_kernel_product
  have id : ∀ x, x ≤ G₀ x := fun x => (shifted_iterate_le_self 60 x).trans (g_at_base x)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ T 30 k := l
  have t1 : 2 * T 30 k + 2 ≤ T 40 k := T_inequality_via_sum_indices 2 30 (.add (.mul (j := 0) .le_of_le_default (.le_of_le_R le_rfl)) .le_of_le_default)
  obtain ⟨k', S, nat_index_eq, pair_two_eq_add, ne, al⟩ := sc G₀^[2] (equiv_fin_to_finsupp.iterate 2) (fun x => (id x).trans (id _)) carrier_type _ b (T 40 k) (by omega)
  have up : ∀ a ≤ 60, T a k' ≤ G₀ k' := fun a h => (shifted_iterate_monotone h le_rfl).trans (g_at_base k')
  rw [Fintype.card_fin] at pair_two_eq_add
  obtain ⟨Ω, _, _, β, top, fg_implies_finite_span, ty⟩ := zmod_matrix_is_integer_lift _ b S k' (T 20 k') (by rw [Fintype.card_fin]; omega) (shifted_iterate_monotone (by omega) le_rfl) al
    fun h => ne (monotone_upper_algebraic_adjoin_dependence h (((spectral_decomposition_core 10 20 k').trans (up _ (by omega))).trans (id _)))
  have a_anticommutes_with_b : σ.Ab β := fun L _ _ _ =>
    have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
    specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz M κ δ σ L dual_algebraic_closure_Q k' _ _ (l'.trans (by omega)) (ty.map _ (algebraMap carrier_type dual_algebraic_closure_Q)) hy
  obtain ⟨I, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, choice_n0_cubic_bound⟩ := holds_commutation_under_algebra_map M κ δ σ Ω β a_anticommutes_with_b
  let ε := S.equivFin.symm
  let S' : Fin S.card ↪ Fin σ.s := ε.toEmbedding.trans (.subtype _)
  have G_composition : ∀ j, T 2 k' ≤ j → B.smooth_nonvanishing_theta_structure j (β ∘ S') β := fun j h => ⟨fg_implies_finite_span.1.comp ε ε.injective, by
    have := fg_implies_finite_span.2.1
    rw [Fintype.card_coe] at this
    rw [Fintype.card_fin]; omega, fun i => precompose_injective (f := Option.map ε.symm) (Option.map_injective ε.symm.injective) (by
      refine Eq.mpr (congrArg (has_small_degree_annihilator _) (funext ?_)) (fg_implies_finite_span.2.2 i)
      rintro (_ | o)
      exacts [rfl, congrArg (fun t : S => β t) (ε.apply_symm_apply o)]) h⟩
  have pair_three_eq_mul := shifted_iterate_le_self 2 k'
  refine ⟨T 30 k', nat_index_eq.trans (shifted_iterate_le_self _ _), ?_, ⟨⟨σ.s, σ.t, _, by omega, b, lb, S', fun h => ne (precompose_injective (t := fun t : S => b t) ε.injective h
    (equiv_fin_to_finsupp (up _ (by omega)))), Ω, β, top, G_composition _ (shifted_iterate_monotone (by omega) le_rfl), I, choice_I2_lower_bound.1, choice_alpha_exponential_bound, choice_lower_bound, σ.f, σ.c, choice_K_times_bound_choice_cardinality_bounds_2, choice_n0_cubic_bound, anticommuting_kernel_product.sp, σ.e, anticommuting_kernel_product.par.ind, _,
    ⟨anticommuting_kernel_product.par.off, _, by omega, hm⟩, fun m => ?_⟩⟩⟩
  · refine ((up _ (by omega)).trans (equiv_fin_to_finsupp (pair_two_eq_add.trans ((equiv_fin_to_finsupp.iterate 2).iterate _ ((shifted_iterate_monotone (by omega) le_rfl).trans (g_at_base k)))))).trans ?_
    rw [← Function.iterate_mul, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' G₀]
    exact Function.monotone_iterate_of_id_le id (le_trans (by omega) (shifted_iterate_monotone (j := 40) (by omega) le_rfl)) k
  obtain ⟨L, _, _, _, _, x, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := matrix_factorization_consequence M κ δ σ Ω β a_anticommutes_with_b I choice_I2_lower_bound _ S' (T 2 k') m (l'.trans (by omega)) (G_composition _ le_rfl)
  exact ⟨L, _, ‹_›, ‹_›, _, x, a1, a2, a3, fun i l => monotone_upper_algebraic_adjoin_dependence (a_le_t_minus_invR_times_J_with_Q i l) ((spectral_decomposition_core 25 2 k').trans (shifted_iterate_monotone (by omega) le_rfl)), fun z h =>
    iterated_double_bound_ackermann_five _ z (ty.map (RingHom.id Ω) (algebraMap carrier_type dual_algebraic_closure_Q)).1 fun i => approx_of_leq_R _ (h i).1 (h i).2.1 (h i).2.2⟩

end effective_nullstellensatz_2.M
