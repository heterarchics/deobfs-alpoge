import Mathlib
import Proofs.hecke_algebraicity_finiteness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.C

noncomputable section

namespace valuation_degree_torsion

open Polynomial IntermediateField

def eval_to_mv_polynomial {r : ℕ} (Ψ : Polynomial (Polynomial algebraic_closure_Q_galois_stabilizer_arithmetic)) : MvPolynomial (Fin r ⊕ Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
    (MvPolynomial.X (Sum.inr 1)) Ψ

theorem mv_aeval_two_var_eval_eval {r : ℕ} (v : Fin r ⊕ Fin 2 → ℂ) (Ψ : Polynomial (Polynomial algebraic_closure_Q_galois_stabilizer_arithmetic)) :
    MvPolynomial.aeval v (eval_to_mv_polynomial Ψ) = evalEval (v (Sum.inr 0)) (v (Sum.inr 1)) (double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
        (MvPolynomial.X (Sum.inr 1)))) =
      (Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
            (MvPolynomial.X (Sum.inr 1)))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [double_polynomial_map]
        · simp [double_polynomial_map]
      exact RingHom.congr_fun h2 q
    · simp [double_polynomial_map]
  have := RingHom.congr_fun key Ψ
  simpa [eval_to_mv_polynomial, Polynomial.coe_evalEvalRingHom] using this

theorem root_of_minpoly_is_integral (h_min_spec : germ_at_zero) (h_refinement_split : abc_analytic_foundation.G.refinement_with_imaginary_split) (left_kernel_of_one_minus_eps : abc_analytic_foundation.J.j_condition_lattice_pair_exists) (c' x : ℂ) (hc' : is_algebraic_conjugate c')
    (hint : IsIntegral ℚ c') (hx : aeval x (minpoly ℚ c') = 0) : is_algebraic_conjugate x := by
  have : FiniteDimensional ℚ ℚ⟮c'⟯ := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic ℚ ℚ⟮c'⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮c'⟯
  have bounded_integral_power_and_root : x ∈ (minpoly ℚ c').aroots ℂ := Polynomial.mem_aroots.2 ⟨minpoly.ne_zero hint, hx⟩
  let ι' : ℚ⟮c'⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨x, bounded_integral_power_and_root⟩
  obtain ⟨σ, hσ⟩ := h_min_spec.1 ℚ ℚ⟮c'⟯ (ℚ⟮c'⟯).val ι'
  have h_derivation_in : σ c' = x := by
    have h1 : σ ((ℚ⟮c'⟯).val (AdjoinSimple.gen ℚ c')) = ι' (AdjoinSimple.gen ℚ c') := by
      exact DFunLike.congr_fun hσ (AdjoinSimple.gen ℚ c')
    have h2 : ι' (AdjoinSimple.gen ℚ c') = x :=
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨x, bounded_integral_power_and_root⟩
    rw [h2] at h1
    simpa using h1
  obtain ⟨N, hN, hm⟩ := (left_kernel_of_one_minus_eps c').1 hc'
  have h2 := h_refinement_split (σ : ℂ →+* ℂ) N c' c' hm
  simp only [RingHom.coe_coe, h_derivation_in] at h2
  exact (left_kernel_of_one_minus_eps x).2 ⟨N, hN, h2⟩

theorem pow_monotone_upper_bound {c κ f M : ℝ} (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (hfM : f ≤ M) :
    c * f ^ κ ≤ c * M ^ κ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hfM (by linarith)) (by linarith)

theorem sq_pow_eq_pow_mul_two (m : ℕ) (κ : ℝ) : ((m : ℝ) ^ 2) ^ κ = (m : ℝ) ^ (2 * κ) := by
  rw [Real.rpow_mul (Nat.cast_nonneg m), Real.rpow_two]

theorem algebraic_closure_element_is_integral (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) : IsIntegral ℚ z :=
  (mem_algebraicClosure_iff.1 hz).isIntegral

end valuation_degree_torsion

open Polynomial IntermediateField in
theorem chain_to_uniform_degree_bound : chain_to_uniform_bound := by
  intro b_le_approximation valuation_bound_4 nonarch_absval_prop h_min_spec h_refinement_split h_lattice_pair_exists effective_transfer_hyp tangent_line_bounds B
  obtain ⟨κ, hκ, h_witness_71⟩ := effective_transfer_hyp B
  refine ⟨κ, hκ, fun A hA1 hU => ?_⟩
  obtain ⟨c, hc, hF⟩ := h_witness_71 A hA1 hU
  refine ⟨c, hc, fun r t ht m => ⟨?_, ?_⟩⟩
  · intro x y N hxa hya hdx hdy h_not_j_invariant_2 infimum_related_value
    classical
    have hfin := b_le_approximation A B hA1 hU m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact h_not_j_invariant_2 (valuation_degree_torsion.root_of_minpoly_is_integral h_min_spec h_refinement_split h_lattice_pair_exists c' x hc'.1 (valuation_degree_torsion.algebraic_closure_element_is_integral c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd infimum_related_value (no_hecke_zero _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := valuation_bound_4 N hN
    have hxy := (hΨ x y).1 infimum_related_value
    obtain ⟨a, x', y', h_dist_bound_5, h_degree_bound_19, h_renamed, hP⟩ := nonarch_absval_prop r t ht m x y hxa hya hdx hdy b hbx
    have h_j_related : j_related_by_hecke N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (valuation_degree_torsion.eval_to_mv_polynomial (Ψ j)) (by
        rw [valuation_degree_torsion.mv_aeval_two_var_eval_eval]
        simpa using hxy j)
      rw [valuation_degree_torsion.mv_aeval_two_var_eval_eval] at h1
      simpa using h1
    have h_not_j_invariant : ¬ is_algebraic_conjugate (x' : ℂ) := by
      intro homogeneous_component_mul_of_homogeneous
      apply h_dist_bound_5
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨homogeneous_component_mul_of_homogeneous, x'.2, h_degree_bound_19⟩
    have hix := valuation_degree_torsion.algebraic_closure_element_is_integral (x' : ℂ) x'.2
    have integral_in_alg_closure := valuation_degree_torsion.algebraic_closure_element_is_integral (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional integral_in_alg_closure
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_not_j_invariant h_j_related
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank integral_in_alg_closure]
      exact Nat.mul_le_mul h_degree_bound_19 h_renamed
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← valuation_degree_torsion.sq_pow_eq_pow_mul_two]
    refine valuation_degree_torsion.pow_monotone_upper_bound hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx homogeneous_component_mul_of_homogeneous
    obtain ⟨theta_nonvanishing_bound, valuation_bound_submodule, hm0⟩ := (h_lattice_pair_exists x).1 homogeneous_component_mul_of_homogeneous
    have h_in_algebraic_closure : x ∈ algebraicClosure ℚ ℂ := tangent_line_bounds theta_nonvanishing_bound valuation_bound_submodule x hm0
    have h_q_in_omega_set := gamma_extension_implies_degree_bound nonarch_absval_prop r t ht m x h_in_algebraic_closure hdx
    have hix := valuation_degree_torsion.algebraic_closure_element_is_integral x h_in_algebraic_closure
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, h_sc_reaches, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) homogeneous_component_mul_of_homogeneous
    refine ⟨N, hN2, h_sc_reaches.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have moller_column_decomposition : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast moller_column_decomposition.trans h_q_in_omega_set
    refine (valuation_degree_torsion.pow_monotone_upper_bound (M := (m : ℝ)) hc hκ (by exact_mod_cast moller_column_decomposition)
      (by exact_mod_cast h_q_in_omega_set)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by linarith)

end

end abc_analytic_foundation.C
