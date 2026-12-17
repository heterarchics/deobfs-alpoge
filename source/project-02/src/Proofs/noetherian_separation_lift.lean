import Proofs.hensel_dvr_implications

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

open MvPolynomial IsLocalRing

private lemma aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : A) (x : σ → A) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    total_coeff_degree]
  ring

private lemma inverse_series_map_injective {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : quotient_etale_pderiv_vanishing A) : gen_element_of_index_schanuel_main_existence Δ (map f G) = f (gen_element_of_index_schanuel_main_existence Δ G) := by
  simp only [gen_element_of_index_schanuel_main_existence, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma noetherian_separation {k L ι : Type} [Field k] [Field L] [Algebra k L] [Finite ι]
    (v : ι → L) (Q : MvPolynomial ι k) (hQ : aeval v Q ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Module.Finite k K)
      (f : MvPolynomial ι k →ₐ[k] K), (∀ P, aeval v P = 0 → f P = 0) ∧ f Q ≠ 0 := by
  let w : Option ι → L := fun o => o.elim (aeval v Q)⁻¹ v
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal
    (RingHom.ker (aeval w : MvPolynomial (Option ι) k →ₐ[k] L))
    (by rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker]; simp)
  let _ := Ideal.Quotient.field M
  have : Algebra.FiniteType k (MvPolynomial (Option ι) k ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M)
      (Ideal.Quotient.mkₐ_surjective k M)
  have existence_of_differentiable_determinant_function : ∀ P, aeval w P = 0 → Ideal.Quotient.mkₐ k M P = 0 := fun P hP =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (RingHom.mem_ker.mpr hP))
  have hw : ∀ P : MvPolynomial ι k, aeval w (rename (Option.some : ι → Option ι) P) = aeval v P := fun P => by
    rw [aeval_rename]; congr 1
  refine ⟨_, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing k _,
    (Ideal.Quotient.mkₐ k M).comp (rename (R := k) (Option.some : ι → Option ι)), fun P hP => existence_of_differentiable_determinant_function _ ((hw P).trans hP), fun h0 => ?_⟩
  have h1 := existence_of_differentiable_determinant_function (X none * rename (Option.some : ι → Option ι) Q - 1) (by simp [hw, w, hQ])
  have k_nonneg : Ideal.Quotient.mkₐ k M (rename (Option.some : ι → Option ι) Q) = 0 := h0
  rw [map_sub, map_mul, k_nonneg, mul_zero, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

private lemma local_ring_lift {O : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
    (K : Type) [Field K] [Algebra (ResidueField O) K] [Module.Finite (ResidueField O) K] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (ψ : R →+* K), Function.Surjective ψ ∧
      ψ.comp (algebraMap O R) = (algebraMap (ResidueField O) K).comp (residue O) ∧
      RingHom.ker ψ ≤ (maximalIdeal O).map (algebraMap O R) ∧
      ∀ a : O, algebraMap O R a ∈ (maximalIdeal O ^ 2).map (algebraMap O R) →
        a ∈ maximalIdeal O ^ 2 := by
  have : Finite K := Module.finite_of_finite (ResidueField O)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top (ResidueField O) K
  have hint : IsIntegral (ResidueField O) θ := .of_finite _ θ
  obtain ⟨h, is_unit_preserved_under_ring_map, total_coeff_degree, h_nat_degree_bound_3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective residue_surjective _) (minpoly.monic hint)
  let ψ : AdjoinRoot h →+* K := AdjoinRoot.lift ((algebraMap _ K).comp (residue O)) θ (by
    rw [← Polynomial.eval₂_map, is_unit_preserved_under_ring_map, ← Polynomial.aeval_def]; exact minpoly.aeval _ θ)
  have hψ : ∀ q, ψ (AdjoinRoot.mk h q) = Polynomial.aeval θ (q.map (residue O)) := fun q => by
    rw [AdjoinRoot.lift_mk, Polynomial.aeval_def, Polynomial.eval₂_map]
  refine ⟨AdjoinRoot h, inferInstance, inferInstance, ψ, fun z => ?_, ?_, fun r hr => ?_, ?_⟩
  · have hz : z ∈ Algebra.adjoin (ResidueField O) {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hθ]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, rfl⟩ := hz
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ residue_surjective p
    exact ⟨AdjoinRoot.mk h q, hψ q⟩
  · ext a; simp [ψ, AdjoinRoot.algebraMap_eq]
  · obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective r
    have hq : AdjoinRoot.mk h q = AdjoinRoot.mk h (q %ₘ h) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div q h]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [RingHom.mem_ker, hq, hψ] at hr
    have house_zero_eq_zero_house_function_and_theta_polynomials : (q %ₘ h).map (residue O) = 0 := by
      by_contra kernel_nonzero
      have h1 := minpoly.degree_le_of_ne_zero (ResidueField O) θ kernel_nonzero hr
      have h2 := (Polynomial.degree_map_le (f := residue O) (p := q %ₘ h)).trans_lt
        (Polynomial.degree_modByMonic_lt q h_nat_degree_bound_3)
      rw [Polynomial.degree_eq_natDegree h_nat_degree_bound_3.ne_zero, total_coeff_degree,
        ← Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)] at h2
      exact absurd (h1.trans_lt h2) (lt_irrefl _)
    rw [hq, ← AdjoinRoot.aeval_eq, Polynomial.aeval_eq_sum_range]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, house_zero_eq_zero_house_function_and_theta_polynomials, Polynomial.coeff_zero]
  · intro a ha
    let pb := AdjoinRoot.powerBasis' h_nat_degree_bound_3
    have hpos : 0 < pb.dim := by
      rw [AdjoinRoot.powerBasis'_dim, total_coeff_degree]; exact minpoly.natDegree_pos hint
    let π : AdjoinRoot h →ₗ[O] O := (Finsupp.lapply ⟨0, hpos⟩).comp pb.basis.repr.toLinearMap
    have hπ : π (algebraMap O (AdjoinRoot h) a) = a := by
      have h1 : (1 : AdjoinRoot h) = pb.basis ⟨0, hpos⟩ := by simp [PowerBasis.coe_basis]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]
      simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have hle : (maximalIdeal O ^ 2) • (⊤ : Submodule O (AdjoinRoot h)) ≤
        Submodule.comap π (maximalIdeal O ^ 2) :=
      Submodule.smul_le.mpr fun r hr n _ => by
        rw [Submodule.mem_comap, map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hr
    have ha' : algebraMap O (AdjoinRoot h) a ∈ (maximalIdeal O ^ 2) • (⊤ : Submodule O _) := by
      rw [Ideal.smul_top_eq_map]; exact ha
    have := hle ha'
    rwa [Submodule.mem_comap, hπ] at this

theorem main_result_237 : gradient_vanishing_implies_residue_nondegeneracy := by
  intro h_bilinear_bound_3 δ Δ hδ hΔ O _ _ _ G hG complex_sign_to_zmod2 L _ _ x y i hxi hyi scaled_denominator_result log_height_eq_2 h_hypothesis_10
  by_contra hy
  obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ : ∃ drop_first_var_aeval, y drop_first_var_aeval ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  have h_drop_var_ne : drop_first_var_aeval ≠ i := fun h => transition_matrix_existence (h ▸ hyi)
  set G' : quotient_etale_pderiv_vanishing (ResidueField O) := map (residue O) G with hG'
  have h_exists_subgroup : G'.IsHomogeneous δ := hG.map _
  let v : Fin 3 ⊕ Fin 3 → L := Sum.elim x y
  have frame_derivative_formula : ∀ P : MvPolynomial (Fin 3) (ResidueField O),
      aeval v (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) = aeval x P :=
    fun P => by rw [aeval_rename]; rfl
  obtain ⟨K, _, _, _, f, hf, lin_indep⟩ := noetherian_separation v
    (X (Sum.inl i) * X (Sum.inr drop_first_var_aeval) : MvPolynomial (Fin 3 ⊕ Fin 3) (ResidueField O))
    (by simpa [v] using mul_ne_zero hxi transition_matrix_existence)
  let x' : Fin 3 → K := fun j => f (X (Sum.inl j))
  let y' : Fin 3 → K := fun j => f (X (Sum.inr j))
  have hx' : ∀ P, aeval x' P = f (rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) P) := fun P => by
    conv_rhs => rw [aeval_unique f, aeval_rename]
    rfl
  have h_x_ne_zero_2 : x' i ≠ 0 := fun h => lin_indep (by simp [map_mul, x'] at h ⊢; exact Or.inl h)
  have h_y_prime_nonzero : y' drop_first_var_aeval ≠ 0 := fun h => lin_indep (by simp [map_mul, y'] at h ⊢; exact Or.inr h)
  have y_prime_zero : y' i = 0 := hf _ (by simpa [v] using hyi)
  have wronskian_valuation_bounds : aeval x' G' = 0 := by rw [hx']; exact hf _ (by rw [frame_derivative_formula]; exact scaled_denominator_result)
  have term_rlfrrq : ∀ j, aeval x' (pderiv j G') = 0 := fun j => by
    rw [hx']; exact hf _ (by rw [frame_derivative_formula]; exact congrFun log_height_eq_2 j)
  have field_descent_to_valuation : ∀ j ≠ i, ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k = 0 := fun j hj => by
    have := hf (∑ k, rename (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) (pderiv k (pderiv j G')) * X (Sum.inr k))
      (by simpa [frame_derivative_formula, v] using h_hypothesis_10 j hj)
    simpa [hx', y'] using this
  set c := (x' i)⁻¹
  set d := (y' drop_first_var_aeval)⁻¹
  let x'' := c • x'
  let y'' := d • y'
  have x_double_prime_eq_one : x'' i = 1 := by simp [x'', c, h_x_ne_zero_2]
  have h_y_double_prime_zero : y'' i = 0 := by simp [y'', y_prime_zero]
  have drop_first_aeval_one : y'' drop_first_var_aeval = 1 := by simp [y'', d, h_y_prime_nonzero]
  have one_le_h : aeval x'' G' = 0 := by simp [x'', aeval_homogeneous_scaling_valuation_subring_evaluation_bounds h_exists_subgroup, wronskian_valuation_bounds]
  have h_coeff_vanishes_3 : ∀ j, aeval x'' (pderiv j G') = 0 := fun j => by
    simp [x'', aeval_homogeneous_scaling_valuation_subring_evaluation_bounds h_exists_subgroup.pderiv, term_rlfrrq j]
  have h_ge_three : ∀ j ≠ i, ∑ k, aeval x'' (pderiv k (pderiv j G')) * y'' k = 0 := fun j hj => by
    simp only [x'', y'', aeval_homogeneous_scaling_valuation_subring_evaluation_bounds h_exists_subgroup.pderiv.pderiv, Pi.smul_apply, smul_eq_mul]
    calc ∑ k, c ^ (δ - 1 - 1) * aeval x' (pderiv k (pderiv j G')) * (d * y' k)
        = c ^ (δ - 1 - 1) * d * ∑ k, aeval x' (pderiv k (pderiv j G')) * y' k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [field_descent_to_valuation j hj, mul_zero]
  obtain ⟨R, _, _, ψ, hsurj, hcomp, existence_of_differentiable_determinant_function, h_vf_bound⟩ := local_ring_lift (O := O) K
  have pred_trace : ∀ (P : MvPolynomial (Fin 3) O) (z : Fin 3 → R),
      ψ (eval z (map (algebraMap O R) P)) = aeval (ψ ∘ z) (map (residue O) P) := fun P z => by
    rw [eval_map, hom_eval₂, hcomp, aeval_def, eval₂_map]; rfl
  let I := (maximalIdeal O).map (algebraMap O R)
  have hmem : ∀ t, ψ t = 0 → t ∈ I := fun t ht => existence_of_differentiable_determinant_function (RingHom.mem_ker.mpr ht)
  let eval_option_sum : Fin 3 → R := fun j => if j = i then 1 else Function.surjInv hsurj (x'' j)
  let opaque_satisfies_relation_at_tau : Fin 3 → R := fun j =>
    if j = i then 0 else if j = drop_first_var_aeval then 1 else Function.surjInv hsurj (y'' j)
  have hxt : ψ ∘ eval_option_sum = x'' := funext fun j => by
    by_cases hj : j = i
    · subst hj; simp [eval_option_sum, x_double_prime_eq_one]
    · simp [eval_option_sum, hj, Function.surjInv_eq hsurj]
  have specialization_transfer_preservation_polynomial_evaluation_and_n : ∀ k, ψ (opaque_satisfies_relation_at_tau k) = y'' k := fun k => by
    by_cases hk : k = i
    · subst hk; simp [opaque_satisfies_relation_at_tau, h_y_double_prime_zero]
    · by_cases hk' : k = drop_first_var_aeval
      · subst hk'; simp [opaque_satisfies_relation_at_tau, hk, drop_first_aeval_one]
      · simp [opaque_satisfies_relation_at_tau, hk, hk', Function.surjInv_eq hsurj]
  set algebraic_group_decomposition : quotient_etale_pderiv_vanishing R := map (algebraMap O R) G
  have h_braid_in_ideal : ∀ j, braid_vector algebraic_group_decomposition eval_option_sum j ∈ I := fun j => by
    apply hmem
    change ψ (eval eval_option_sum (pderiv j (map (algebraMap O R) G))) = 0
    rw [pderiv_map, pred_trace, hxt, ← pderiv_map]
    exact h_coeff_vanishes_3 j
  have h_eval_in_ideal : eval eval_option_sum algebraic_group_decomposition ∈ I := hmem _ (by rw [pred_trace, hxt]; exact one_le_h)
  have h_sum_in_ideal : ∀ j ≠ i, ∑ k, eval eval_option_sum (pderiv k (pderiv j algebraic_group_decomposition)) * opaque_satisfies_relation_at_tau k ∈ I := fun j hj => by
    apply hmem
    simp only [map_sum, map_mul, specialization_transfer_preservation_polynomial_evaluation_and_n, algebraic_group_decomposition, pderiv_map, pred_trace, hxt]
    simp only [← pderiv_map]
    exact h_ge_three j hj
  have hsq := (h_bilinear_bound_3 δ Δ hδ hΔ R algebraic_group_decomposition eval_option_sum i I (hG.map _) (by simp [eval_option_sum]) h_braid_in_ideal).2 opaque_satisfies_relation_at_tau drop_first_var_aeval h_eval_in_ideal
    (by simp [opaque_satisfies_relation_at_tau]) (by simp [opaque_satisfies_relation_at_tau, h_drop_var_ne]) h_sum_in_ideal
  rw [inverse_series_map_injective] at hsq
  have hsq_sum : algebraMap O R (gen_element_of_index_schanuel_main_existence Δ G) ∈ (maximalIdeal O ^ 2).map (algebraMap O R) := by
    rw [Ideal.map_pow]; exact hsq
  exact complex_sign_to_zmod2 (h_vf_bound _ hsq_sum)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
