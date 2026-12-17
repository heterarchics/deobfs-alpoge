import Mathlib
import Proofs.hecke_algebraicity_finiteness
import Proofs.complex_embedding_extension
import Proofs.modular_form_representation
import Proofs.sl2_matrix_divisibility

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.C.abc_hecke_finiteness_consequences

open Polynomial

noncomputable section

theorem algebraic_conjugate_set_countable : {x : ℂ | is_algebraic_conjugate x}.Countable := by
  have hsub : {x : ℂ | is_algebraic_conjugate x} ⊆ ⋃ v : ℤ × ℤ × ℤ,
      j_invariant_abc_analytic_foundation '' {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} := by
    rintro x ⟨τ, a, b, c, ha, hq, rfl⟩
    exact Set.mem_iUnion.2 ⟨(a, b, c), τ, ⟨ha, hq⟩, rfl⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun v => ?_)
  refine Set.Countable.image ?_ _
  by_cases ha : v.1 = 0
  · have : {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} = ∅ := by
      ext τ; simp [ha]
    rw [this]; exact Set.countable_empty
  · set P : Polynomial ℂ := C (v.1 : ℂ) * X ^ 2 + C (v.2.1 : ℂ) * X + C (v.2.2 : ℂ) with hP
    have total_coeff_degree : P.natDegree = 2 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := by
      intro h; rw [h] at total_coeff_degree; simp at total_coeff_degree
    have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP0
    refine Set.Countable.mono (s₂ := (fun τ : UpperHalfPlane => (τ : ℂ)) ⁻¹' {z : ℂ | P.IsRoot z}) ?_ ?_
    · rintro τ ⟨-, hq⟩
      show P.IsRoot (τ : ℂ)
      simp [hP, Polynomial.IsRoot, hq]
    · exact (hfin.preimage UpperHalfPlane.coe_injective.injOn).countable

theorem eval_eval_eq_iterated_eval (Φ : Polynomial (Polynomial ℂ)) (x : ℂ) :
    (Φ.eval X).eval x = evalEval x x Φ := by
  have h1 : (Φ.eval X).eval x = eval₂ (evalRingHom x) x Φ := by
    rw [← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_X]
  have h2 : evalEval x x Φ = eval₂ (evalRingHom x) x Φ := by
    rw [Polynomial.evalEval, ← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_C]
  rw [h1, h2]

theorem hecke_finiteness_from_j_lattice (conjecture_main_2 : abc_analytic_foundation.J.class_polynomial_exists) (h_pow_ineq_2 : abc_analytic_foundation.J.j_condition_lattice_pair_exists) : hecke_j_invariant_diagonal_finiteness := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := conjecture_main_2 N (by omega)
  set ψ : Polynomial ℂ := Φ.eval X
  have hψ : ∀ x, ψ.eval x = 0 ↔ j_related_by_hecke N x x := fun x => by
    rw [eval_eval_eq_iterated_eval]; exact hΦ x x
  have psi_zero_eq : ψ ≠ 0 := by
    intro h0
    have huniv : (Set.univ : Set ℂ) ⊆ {x : ℂ | is_algebraic_conjugate x} := fun x _ =>
      (h_pow_ineq_2 x).2 ⟨N, hN, (hψ x).1 (by rw [h0]; simp)⟩
    have hc : (Set.univ : Set ℂ).Countable := Set.Countable.mono huniv algebraic_conjugate_set_countable
    exact not_countable_complex hc
  refine (Polynomial.finite_setOfPred_isRoot psi_zero_eq).subset fun x hx => ?_
  exact (hψ x).2 hx

theorem polynomial_tangent_line_from_finiteness (hfin : hecke_j_invariant_diagonal_finiteness) (spectrum_map_comp_4 : zero_sum_existence) (hst : ring_hom_invariance) : solutions_are_algebraic_abc_hecke_algebraicity_3 := by
  intro N hN x hx
  by_contra hq
  have pred_trace : Transcendental ℚ x := fun h => hq (mem_algebraicClosure_iff.2 h)
  have hmem : ∀ m : ℤ, x + (m : ℂ) ∈ {z : ℂ | j_related_by_hecke N z z} := by
    intro m
    obtain ⟨σ, hσ⟩ := spectrum_map_comp_4 ℚ x pred_trace m
    have := hst N σ.toRingHom x hx
    simpa [hσ] using this
  have hinj : Function.Injective (fun m : ℤ => x + (m : ℂ)) := by
    intro a b h
    simpa using h
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin N hN)

theorem compatible_ring_hom_from_finiteness (hfin : hecke_j_invariant_diagonal_finiteness) (effective_transfer_hyp : bounded_height_exponent_conjecture) : compatible_ring_hom_pair := by
  intro A B hA hU m
  obtain ⟨κ, hκ, h_prod_bound⟩ := effective_transfer_hyp B
  obtain ⟨c, hc, hF⟩ := h_prod_bound A hA hU
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => hfin N hN.1).subset ?_
  rintro x ⟨homogeneous_component_mul_of_homogeneous, hq, total_coeff_degree⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, h_factorial_bound, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) homogeneous_component_mul_of_homogeneous
  rw [IntermediateField.adjoin.finrank hint] at h_factorial_bound
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := h_factorial_bound.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast total_coeff_degree)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

end

end abc_analytic_foundation.C.abc_hecke_finiteness_consequences

namespace abc_analytic_foundation.C

theorem hecke_solution_sets_finite : hecke_j_invariant_diagonal_finiteness := abc_hecke_finiteness_consequences.hecke_finiteness_from_j_lattice abc_analytic_foundation.J.j_invariant_class_polynomial_property_alt abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates

theorem ring_hom_invariance_implies_tangent_line_identity (h : ring_hom_invariance) : solutions_are_algebraic_abc_hecke_algebraicity_3 := abc_hecke_finiteness_consequences.polynomial_tangent_line_from_finiteness hecke_solution_sets_finite mod3_specialization_property_unconditional h

theorem bounded_separating_polynomial_implies_tangent_line_identity (h : abc_analytic_foundation.G.refinement_with_imaginary_split) : solutions_are_algebraic_abc_hecke_algebraicity_3 := ring_hom_invariance_implies_tangent_line_identity (implies_3 h)

theorem finiteness_and_algebraicity_conjunction : hecke_finiteness_and_algebraicity_conjunction := fun conjecture_main_2 h_pow_ineq_2 wronskian_valuation_bounds spectrum_map_comp_4 =>
  ⟨abc_hecke_finiteness_consequences.hecke_finiteness_from_j_lattice conjecture_main_2 h_pow_ineq_2,
    abc_hecke_finiteness_consequences.polynomial_tangent_line_from_finiteness (abc_hecke_finiteness_consequences.hecke_finiteness_from_j_lattice conjecture_main_2 h_pow_ineq_2) spectrum_map_comp_4 (implies_3 wronskian_valuation_bounds)⟩

theorem bounded_height_exponent_implies_compatible_ring_hom (h : bounded_height_exponent_conjecture) : compatible_ring_hom_pair := abc_hecke_finiteness_consequences.compatible_ring_hom_from_finiteness hecke_solution_sets_finite h

theorem finiteness_implies_bounded_fibers_abc_hecke_algebraicity_2 : finiteness_implies_bounded_fibers_abc_hecke_algebraicity_3 := fun hfin effective_transfer_hyp => abc_hecke_finiteness_consequences.compatible_ring_hom_from_finiteness hfin effective_transfer_hyp

end abc_analytic_foundation.C
