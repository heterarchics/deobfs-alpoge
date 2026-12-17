import Proofs.bounded_growth_height
import Proofs.algebraic_dependence_transfer_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.transcendence_basis_automorphism.frame_homomorphism_existence
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds hiding rho_structure
open approximation_growth_bounds (E)
open fast_growing_bounds_algebraic.bounded_growth_height_transcendence (theta_function_properties_trace_identities_and_valuation_bounds single_index valuation_finsum rename_preserves_coeff_bound)

theorem rational_num_bound {B N M n : ℕ} (hB : approximation_growth_bounds.growth_param_conditions B) (h1 : N ≤ B) (h2 : M ≤ B) (h3 : n ≤ B) : ∃ W main_result_step_three main_result_final, approximation_growth_bounds.growth_param_conditions W ∧ B + 9 ≤ W ∧
    E 1 B + N * M + 1 ≤ W ∧ n ^ n ≤ W ∧ W ≤ main_result_step_three ∧ E 1 W = main_result_step_three ∧ main_result_step_three ≤ E 9 B ∧ E 5 (E 1 B) = main_result_final ∧ main_result_final ≤ E 9 B := by
  have l := approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 B
  have a1 := h1.trans l
  have a2 := h2.trans l
  have a3 := h3.trans l
  refine ⟨E 1 (E 1 B), _, _, (hB.E 1).E 1, single_index (hB.E 1), single_index (hB.E 1), single_index (hB.E 1), approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 _, rfl, ?_, rfl, ?_⟩
  · rw [approximation_growth_bounds.E_add_cancel, approximation_growth_bounds.E_add_cancel]; exact approximation_growth_bounds.E_mono_left (by decide) B
  · rw [approximation_growth_bounds.E_add_cancel]; exact approximation_growth_bounds.E_mono_left (by decide) B
theorem rel {σ L : Type} [Field L] {T : σ → L} {a : L} {N B : ℕ} (hB : approximation_growth_bounds.growth_param_conditions B) (triangular_action_conditions : 0 < N) (hN : N ≤ B) (h : theta_function_properties_trace_identities_and_valuation_bounds T (N * a) B) :
    ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ analytic_path_structure P (E 1 B) ∧ aeval (fun o : Option σ => o.elim a T) P = 0 := by
  obtain ⟨p, u, z⟩ := h
  have ev : ∀ {F : Type} [Field F] (v : F) (w : σ → F), eval_ring_hom_transcendence_valuation_bounds_3 (fun o : Option σ => o.elim v w)
      (p.eval₂ (rename some : _ →ₐ[ℤ] _).toRingHom (C (N : ℤ) * X none)) = p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 w) (N * v) := fun v w => by
    rw [Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun f => aeval_rename _ _ f
    · simp [eval_ring_hom_transcendence_valuation_bounds_3]
  refine ⟨_, fun e => (u.1.map (eval_ring_hom_transcendence_valuation_bounds_3 fun _ : σ => (0 : ℂ))).ne_zero (Polynomial.zero_of_eval_zero _ fun x => ?_), ?_, (ev a T).trans z⟩
  · rw [Polynomial.eval_map, ← mul_div_cancel₀ x (Nat.cast_ne_zero.2 triangular_action_conditions.ne' : (N : ℂ) ≠ 0), ← ev, e, map_zero]
  · rw [Polynomial.eval₂_eq_sum_range]
    refine mv_poly_height_bound_mono (valuation_finsum (X := B) (Y := B + B * (B + 1)) (fun i m => mv_poly_height_bound_mono (mv_poly_height_bound_mul (rename_preserves_coeff_bound some (u.2.2 i))
      (mv_poly_height_bound_pow (mv_poly_height_bound_mul (mv_poly_const_height_bound (hN.trans Nat.lt_two_pow_self.le)) (variable_satisfies none)) i)) ?_) ?_) (single_index hB)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans u.2.1)) _
    · rw [Finset.card_range]
      exact u.2.1.trans_lt Nat.lt_two_pow_self
theorem predicate_monotone_in_radius_v2 {K σ : Type} [Field K] [CharZero K] {N B : ℕ} (hB : approximation_growth_bounds.growth_param_conditions B) (j : K →+* ℂ) (Ψ : Finset K) {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) (m : ∀ r, t r ∈ Ψ) (c : Ψ.card ≤ B) (triangular_action_conditions : 0 < N) (hN : N ≤ B) (h : ∀ ψ ∈ Ψ, theta_function_properties_trace_identities_and_valuation_bounds t (N * ψ) B) :
    ∃ 𝓔 : Finset (MvPolynomial Ψ ℤ), (∀ f ∈ 𝓔, analytic_path_structure f (E 5 (E 1 B)) ∧ aeval Subtype.val f = 0) ∧
      ∀ (F : Type) [Field F] [CharZero F] (_ : F →+* ℂ) (x : Ψ → F), (∀ f ∈ 𝓔, aeval x f = 0) →
        ∀ f : MvPolynomial Ψ ℤ, aeval Subtype.val f = 0 → aeval x f = 0 := by
  obtain ⟨𝓔, a, b⟩ := approximation_growth_bounds.Q.algebraic_dependence_transfer_holds Ψ σ (fun ψ => j ψ) (fun r => ⟨t r, m r⟩) (E 1 B) (hB.E 1)
    ((Fintype.card_coe Ψ).trans_le (c.trans (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 B))) (ht.map' (f := j.toRatAlgHom) j.injective) fun ψ => by
      obtain ⟨P, p, q, r⟩ := rel hB triangular_action_conditions hN (h ψ ψ.2)
      refine ⟨P, p, q, Eq.trans ?_ ((ring_hom_commutes_aeval_valuation_injectivity_ring_hom j _ P).symm.trans (by rw [r, map_zero]))⟩
      exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)
  refine ⟨𝓔, fun f m => ⟨(a f m).1, (map_eq_zero j).1 ((ring_hom_commutes_aeval_valuation_injectivity_ring_hom j _ f).trans (a f m).2)⟩, fun F _ _ J x u f v =>
    (map_eq_zero J).1 ((ring_hom_commutes_aeval_valuation_injectivity_ring_hom J _ f).trans (b _ (fun g m => ?_) f ?_))⟩
  · rw [← ring_hom_commutes_aeval_valuation_injectivity_ring_hom, u g m, map_zero]
  · rw [← ring_hom_commutes_aeval_valuation_injectivity_ring_hom j Subtype.val, v, map_zero]

end almost_complex_lattice_automorphic.H.transcendence_basis_automorphism.frame_homomorphism_existence
