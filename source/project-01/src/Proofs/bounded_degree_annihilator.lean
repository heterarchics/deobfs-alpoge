import Proofs.parametrization_bound_framework
import Proofs.partial_deriv_discriminant_bound
import Proofs.bounded_degree_properties
set_option autoImplicit false

namespace parametrization_bound_main_framework.integral_dependence_proof
open MvPolynomial IntermediateField reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
noncomputable section
variable {M κ δ k G : ℕ} {D : diagonal_structure M κ δ} {L : Type} [Field L] [Algebra dual_algebraic_closure_Q L] {x : Fin (M + 1) → L}

theorem top (ok : D.density_condition_good_points_density k G) (hx : witt_ideal dual_algebraic_closure_Q x = D.I) : height_chain_conjectures.K.Top {P ∈ D.I | P.totalDegree ≤ k} x :=
  height_chain_conjectures.K.top_iff_adjoin_eq_top.2 ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 fun _ a => hx.ge a.1⟩, fun Q q _ => hx.le.trans (le_trans (by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := dual_algebraic_closure_Q)]
    exact fun P a y hy => ok.cut y (fun P a b => hy P (Ideal.subset_span ⟨a, b⟩)) a) (q.1.radical_le_iff.2 q.2))⟩
theorem nonvanishing_of_condition (ok : D.density_condition_good_points_density k G) (hx : witt_ideal dual_algebraic_closure_Q x = D.I) : ∃ l, x l ≠ 0 := by
  obtain ⟨p, ⟨p0, morphism_lift_with_section, -⟩, -⟩ := ok.dense 1 ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, G.zero_le, isHomogeneous_one _ _⟩
  exact (Function.ne_iff.1 p0).imp fun l integral_operator_analytic z => integral_operator_analytic ((aeval_X (R := dual_algebraic_closure_Q) p l).symm.trans
    (morphism_lift_with_section (hx.le ((aeval_X (R := dual_algebraic_closure_Q) x l).trans z))))
theorem bounded_degree_annihilator_existence (ok : D.density_condition_good_points_density k G) (hx : witt_ideal dual_algebraic_closure_Q x = D.I) (prod_type_decidable : reduction_norm_bound.Top dual_algebraic_closure_Q x) : ∃ Δ : tangent_space_structure M dual_algebraic_closure_Q, Δ.totalDegree ≤ T 20 k ∧ aeval x Δ ≠ 0 ∧
    ∀ a, (∀ O : ValuationSubring L, Over dual_algebraic_closure_Q O → ∃ j, O.valuation a ≤ O.valuation (x j)) → ∃ A : tangent_space_structure M dual_algebraic_closure_Q, aeval x Δ * a = aeval x A := by
  have l := ok.le
  have t2 := D.two
  obtain ⟨J, -, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := height_chain_conjectures.K.alg_indep_extend_to_maximal (k := dual_algebraic_closure_Q) x (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, c1, it⟩ := height_chain_conjectures.K.index_type_main.main_theorem_4_bounded_degree_properties (Fin (M + 1)) J
  obtain ⟨c', c2, g2⟩ := height_chain_conjectures.K.index_type_main.main_theorem_2_bounded_degree_properties (Fin (M + 1)) (Option J)
  obtain ⟨r, r1, r2, real_inequality_convexity, -⟩ := it k _ L x Subtype.val 1 (by omega) (fun _ a => a.2) (top ok hx) j_cusp_form_discriminant_decay
    (totalDegree_one.trans_le k.zero_le) (by simp)
  simp only [Fintype.card_fin] at c1 c2
  refine (index_type_constructor prod_type_decidable Subtype.val aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay r2 (fun O o d j => (O.valuation_le_one_iff _).1 ((real_inequality_convexity j O o).trans (pow_le_one' (max_le le_rfl
    (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (d i))) _))) (d := k ^ c + k) (N := (k ^ c + k) ^ c') (by omega)
    fun q near_quadratic_approximation_theorem => g2 _ _ L x q (le_add_left (by omega)) (fun P a => a.2.trans (Nat.le_add_left _ _)) (top ok hx) near_quadratic_approximation_theorem).imp
      fun Δ h => ⟨h.1.trans ?_, h.2⟩
  have hk : ∀ j, Le j (T 0 k) k := fun j => Le.le_of_le_R (shifted_iterate_le_self 0 k)
  have hc : ∀ a ≤ 8 * k, Le 1 (T 0 k) a := fun a u => (Le.mul Le.le_of_le_default (hk 0)).Le_antitone u
  have hd : Le 4 (T 0 k) (k ^ c + k) := ((hk 1).pow (hc c (by omega))).add (hk 3)
  exact T_inequality_via_sum_indices 8 0 (((hd.pow ((hc c' (by omega)).mono (k := 4))).mul (hd.mono (k := 6))).add (hd.mono (k := 7)))

theorem ite_2 : homogeneous_extension_property := fun M κ δ D k G ok => by
  obtain ⟨L₁, _, _, _, x₁, h₁⟩ := reduction_valuation_roth.D.evaluation_2 D.prime
  have hx := reduction_norm_bound.kernel_up_eq_kernel.trans h₁
  have prod_type_decidable := reduction_norm_bound.top_up_generates (k := dual_algebraic_closure_Q) (x := x₁)
  generalize reduction_norm_bound.up dual_algebraic_closure_Q x₁ = x at hx prod_type_decidable
  obtain ⟨l, xl⟩ := nonvanishing_of_condition ok hx
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, xl⟩
  have hh : Hom (witt_ideal dual_algebraic_closure_Q x) := hx.symm ▸ D.hom
  obtain ⟨Δ, d1, d0, h⟩ := bounded_degree_annihilator_existence ok hx prod_type_decidable
  obtain ⟨e, e1, e0⟩ : ∃ e ∈ Finset.range (Δ.totalDegree + 1), aeval x (homogeneousComponent e Δ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine ⟨e, (Finset.mem_range_succ_iff.1 e1).trans d1, homogeneousComponent e Δ, fun m => e0 (hx.ge m),
    homogeneousComponent_isHomogeneous _ _, fun L _ _ y a hy m v => ?_⟩
  obtain ⟨ψ, hψ⟩ := prod_type_decidable.top_extend_algebra_hom (hy.trans hx.symm)
  obtain rfl : (fun i => ψ (x i)) = y := funext hψ
  obtain ⟨b, rfl⟩ : ∃ b, ψ b = a := let ⟨P, Q, u⟩ := (mem_adjoin_range_iff dual_algebraic_closure_Q _ a).1 m
    ⟨aeval x P / aeval x Q, by rw [map_div₀, comp_aeval_apply x ψ, comp_aeval_apply x ψ, u]⟩
  have hb := reduction_norm_bound.alg_equiv_reflects_bounded (j := 1) ψ x0 fun O o => (v O o).trans_eq (pow_one _).symm
  obtain ⟨A, s⟩ := h b fun O o => (reduction_norm_bound.bounded_valuation_bound x0 hb O o).imp fun j t => t.trans_eq (congrArg _ (pow_one _))
  have := reduction_norm_bound.toPoly_scaling_proportionality (x := x) (G := A) (H := Δ * X l) (β := b / x l)
    ((Set.finite_singleton (0 : dual_algebraic_closure_Q)).infinite_compl.image (algebraMap dual_algebraic_closure_Q _).injective.injOn) (by
      rintro _ ⟨c, c0, rfl⟩
      obtain ⟨f, hf⟩ := prod_type_decidable.loc_scale hh c0
      have := congrArg f s
      rw [map_mul, comp_aeval_apply x f, comp_aeval_apply x f, funext hf, prod_type_decidable.alg_equiv_scales_bounded_element hh xl f ((map_ne_zero _).2 c0) hf hb] at this
      rw [← this, map_mul, aeval_X, pow_one, mul_left_comm (b / x l), mul_left_comm (b / x l), div_mul_cancel₀ _ xl])
  have ce : homogeneousComponent (e + 1) (Δ * X l) = homogeneousComponent e Δ * X l := by
    rw [← grading_map_coeff_equals_homogeneous_component, ← grading_map_coeff_equals_homogeneous_component, map_mul, grading_map_homogeneous_formula (isHomogeneous_X _ l), ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]
  refine ⟨homogeneousComponent (e + 1) A, homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← comp_aeval_apply x ψ, ← comp_aeval_apply x ψ, ← map_mul, ← reduction_norm_bound.coeff_eq_aeval_homogeneous_component A, this, Polynomial.coeff_C_mul, reduction_norm_bound.coeff_eq_aeval_homogeneous_component, ce,
    map_mul (aeval x), aeval_X, mul_left_comm, div_mul_cancel₀ _ xl]

end
end parametrization_bound_main_framework.integral_dependence_proof
