module
public import Proofs.derivation_extension_bounds
public import Proofs.fast_growing_iterate_bounds
public import Proofs.mv_poly_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

variable {σ : Type}

private def main_theorem_41 {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem eval_option_mv_spec {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (main_theorem_41 y H).eval x = aeval (fun o : Option σ => o.elim x y) H := by
  have key : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) = (aeval fun o : Option σ => o.elim x y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun key H

private theorem nonzero_preserved_under_eval {K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : main_theorem_41 y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ))
  intro h
  apply hH
  apply (optionEquivLeft ℤ σ).injective
  rw [map_zero]
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_zero]
  exact h

private theorem nat_degree_bound_by_g {K : Type} [Field K] (y : σ → K) {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : bounded_height_number_field_structure g H) : (main_theorem_41 y H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans (polynomial_l1_norm_height.g_tightness_option_equiv hH).1

private def bivariate_monomial_exponent (g : ℕ) (m : σ → Fin (g + 1)) [Finite σ] : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

private theorem coeff_natAbs_bounded_by_2_pow_e {g : ℕ} {H : MvPolynomial σ ℤ} (hH : bounded_height_number_field_structure g H) (d : σ →₀ ℕ) :
    (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.mp hd]
    simp

private theorem bounded_degree_polynomials_finite_and_counted (g : ℕ) [Fintype σ] [DecidableEq σ] :
    {H : MvPolynomial σ ℤ | bounded_height_number_field_structure g H}.Finite ∧
      {H : MvPolynomial σ ℤ | bounded_height_number_field_structure g H}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ card σ := by
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (bivariate_monomial_exponent g m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | bounded_height_number_field_structure g H}, ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (bivariate_monomial_exponent g m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast coeff_natAbs_bounded_by_2_pow_e hH (bivariate_monomial_exponent g m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | bounded_height_number_field_structure g H} := by
    intro H hH H' h_apply_4 h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : bivariate_monomial_exponent g (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [bivariate_monomial_exponent]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, bounded_height_number_field_structure g P → P.coeff d = 0 := by
        intro P hP
        apply notMem_support_iff.mp
        intro hmem
        have := (polynomial_l1_norm_height.support_exponent_le_total_degree_polynomial_l1_norm_height P hmem i).trans hP.1
        omega
      rw [zero H hH, zero H' h_apply_4]
  have hT : (T : Set ((σ → Fin (g + 1)) → ℤ)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_finite_image (hT.subset (Set.image_subset_iff.mpr maps)) inj, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn ψ maps inj hT).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
    Fintype.card_fun, Fintype.card_fin]
  congr 1
  have h2 : (2 : ℤ) ^ g = ((2 ^ g : ℕ) : ℤ) := by push_cast; rfl
  rw [h2]
  omega

private theorem bounded_function_finite_and_counted (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (hτ : card E.τ ≤ g) :
    {f | bounded_dependence_with_constant g E.y f}.Finite ∧ {f | bounded_dependence_with_constant g E.y f}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
  classical
  obtain ⟨hB, hcard⟩ := bounded_degree_polynomials_finite_and_counted (σ := Option E.τ) g
  set R : Finset E.K := hB.toFinset.biUnion fun H => (main_theorem_41 E.y H).roots.toFinset
  have sub : {f | bounded_dependence_with_constant g E.y f} ⊆ R := by
    rintro f ⟨H, h_alg_indep_apply, hH, hf⟩
    simp only [R, Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion, Finset.mem_coe,
      Multiset.mem_toFinset, exists_prop]
    refine ⟨H, hH, (Polynomial.mem_roots (nonzero_preserved_under_eval E.indep h_alg_indep_apply)).mpr ?_⟩
    rw [Polynomial.IsRoot.def, eval_option_mv_spec]
    exact hf
  refine ⟨R.finite_toSet.subset sub, ?_⟩
  calc {f | bounded_dependence_with_constant g E.y f}.ncard ≤ R.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard sub R.finite_toSet
    _ ≤ ∑ H ∈ hB.toFinset, (main_theorem_41 E.y H).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ hB.toFinset.card * g := by
        rw [← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro H hH
        rw [Set.Finite.mem_toFinset] at hH
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (nat_degree_bound_by_g E.y hH))
    _ ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
        apply Nat.mul_le_mul_right
        rw [← Set.ncard_eq_toFinset_card _ hB]
        refine hcard.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ?_))
        rw [Fintype.card_option]
        omega

private theorem count_scaled {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g ≤ G^[6] g := by
  have l1 : g ≤ G^[1] g := hG.le_iterate_self 1 g
  have one_le_I1 : 1 ≤ G^[1] g := by have := hG.iterate_growth_bound_growing_function_iteration_bounds 1 g; omega
  have t2 : 2 ≤ G^[2] g := by have := hG.iterate_growth_bound_growing_function_iteration_bounds 2 g; omega
  have p2 : 2 ^ g ≤ G^[2] g := hG.two_pow_leq_growth l1
  have implication_chain_3 : 2 * 2 ^ g ≤ G^[3] g := hG.entropy_subadditive t2 p2
  have a_le_t_minus_invR_times_J_with_Q : 2 * 2 ^ g + 1 ≤ G^[4] g := hG.c_plus_8_le_C implication_chain_3 (hG.up one_le_I1 (by norm_num))
  have s2 : g + 1 ≤ G^[2] g := hG.c_plus_8_le_C l1 one_le_I1
  have four_arg_typed_product : (g + 1) ^ (g + 1) ≤ G^[4] g := hG.up (hG.two_pow_q_le_C s2 s2) (by norm_num)
  exact hG.entropy_subadditive (hG.two_pow_q_le_C a_le_t_minus_invR_times_J_with_Q four_arg_typed_product) (hG.le_iterate_self 5 g)

theorem lift_preserves_finiteness : lift_preserves_property_a_approximation_derivation_extension := fun _ _ hL E g hτ =>
  ⟨(bounded_function_finite_and_counted E g hτ).1, (bounded_function_finite_and_counted E g hτ).2.trans (hL.le (count_scaled hL.1 g) (by norm_num))⟩

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
