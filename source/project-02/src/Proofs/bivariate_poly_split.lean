import Proofs.aeval_regularity

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting

open bounded_height_framework.reduced_basis_valuation

private theorem fin_two_eq_zero_of_ne_one {i lt val_le_sup : Fin 2} (kernel_nonzero : lt ≠ val_le_sup) (hi : i ≠ val_le_sup) : i = lt := by
  fin_cases i <;> fin_cases lt <;> fin_cases val_le_sup <;> simp_all

private theorem eval2_univariate_eq_aeval {k A : Type} [Field k] [CommRing A] [Algebra k A] {lt val_le_sup : Fin 2}
    (kernel_nonzero : lt ≠ val_le_sup) (w : Fin 2 → A) (g : MvPolynomial (Fin 2) k) :
    (partial_aeval_to_polynomial val_le_sup g).eval₂ (Polynomial.aeval (w lt)).toRingHom (w val_le_sup) = MvPolynomial.aeval w g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [partial_aeval_to_polynomial, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [partial_aeval_to_polynomial, map_add, Polynomial.eval₂_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [partial_aeval_to_polynomial, map_mul, Polynomial.eval₂_mul, MvPolynomial.aeval_X] at *
    rw [ih]
    congr 1
    by_cases hi : i = val_le_sup
    · subst hi
      simp
    · have zero_set_degree_bound_degree_bounds_and_linear_dependence := fin_two_eq_zero_of_ne_one kernel_nonzero hi
      subst zero_set_degree_bound_degree_bounds_and_linear_dependence
      simp [hi]

private theorem derivative_commutes_with_split {k : Type} [Field k] (val_le_sup : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (partial_aeval_to_polynomial val_le_sup g) = partial_aeval_to_polynomial val_le_sup (MvPolynomial.pderiv val_le_sup g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [partial_aeval_to_polynomial, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [partial_aeval_to_polynomial, map_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [partial_aeval_to_polynomial, map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.aeval_X] at *
    rw [ih]
    by_cases hi : i = val_le_sup
    · subst hi
      simp
    · simp [hi, MvPolynomial.pderiv_X]

private theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]
    (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k K) {x : K} (hx : P.upper_tail_sup 0 x) (q : Polynomial k) :
    P.upper_tail_sup 0 (Polynomial.aeval x q) ∧ P.val (Polynomial.aeval x q) = q.eval (P.val x) := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Polynomial.eval_C]
    exact ⟨P.zero_algebraMap hL.trivial_on_base c, P.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx c⟩
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add,
      P.val_add_height_bound_valuation_framework hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx hp.1 hq.1, hp.2, hq.2]
    exact ⟨hL.multiplicative_to_additive_valuation k K P 0 _ _ hp.1 hq.1, rfl⟩
  | monomial n c ih =>
    have e : Polynomial.C c * Polynomial.X ^ (n + 1) =
        Polynomial.C c * Polynomial.X ^ n * Polynomial.X := by ring
    rw [e, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      P.valuation_val_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx ih.1 hx, ih.2]
    exact ⟨by simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio ih.1 hx, rfl⟩

theorem main_two_var_result {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (hL : conjecture_bundle_reduced_basis_valuation) (lt val_le_sup : Fin 2) (kernel_nonzero : lt ≠ val_le_sup) (v : Fin 2 → F)
    (g : MvPolynomial (Fin 2) k) (hg : MvPolynomial.aeval v g = 0) (h_nat_degree_bound_3 : (partial_aeval_to_polynomial val_le_sup g).Monic)
    (total_coeff_degree : ((partial_aeval_to_polynomial val_le_sup g).natDegree : ℤ) = (property_closed_under_division k (v lt)).derivation_negativity_degree)
    (hgen : IntermediateField.adjoin k {v lt, v val_le_sup} = ⊤)
    (hreg : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q.upper_tail_sup 0 (v lt) → Q.upper_tail_sup 0 (v val_le_sup))
    (hnc : ∀ c : k, v lt ≠ algebraMap k F c) (p : Fin 2 → k) (hp : MvPolynomial.eval p g = 0) :
    (∃ Q : valuation_subring_data_reduced_basis_valuation k F, ∀ i, Q.upper_tail_sup 1 (v i - algebraMap k F (p i))) ∧
    ∀ Q : valuation_subring_data_reduced_basis_valuation k F, (∀ i, Q.upper_tail_sup 1 (v i - algebraMap k F (p i))) →
      (∀ Q' : valuation_subring_data_reduced_basis_valuation k F, (∀ i, Q'.upper_tail_sup 1 (v i - algebraMap k F (p i))) → Q' = Q) →
      MvPolynomial.eval p (MvPolynomial.pderiv val_le_sup g) = 0 →
      Q.upper_tail_sup 2 (v lt - algebraMap k F (p lt)) := by
  classical
  have hF0 : IntermediateField.adjoin k {v lt} ≠ ⊥ := by
    intro h
    have hmem : v lt ∈ IntermediateField.adjoin k {v lt} :=
      IntermediateField.mem_adjoin_simple_self k (v lt)
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hnc c hc.symm
  obtain ⟨h_obtain_pair, h_span_finite⟩ := hL.intermediate_field k F _ hF0
  obtain ⟨-, hpd⟩ := hL.derivation_negativity_degree k F (v lt) hnc
  set ackermann_13 : IntermediateField k F := IntermediateField.adjoin k {v lt} with h_adjoin_def
  have := h_obtain_pair
  have := h_span_finite
  obtain ⟨t0, height_of_finite_family_nonneg⟩ : ∃ t0 : ackermann_13, algebraMap ackermann_13 F t0 = v lt :=
    ⟨_, IntermediateField.AdjoinSimple.algebraMap_gen k (v lt)⟩
  have hn : (partial_aeval_to_polynomial val_le_sup g).natDegree = Module.finrank ackermann_13 F := by exact_mod_cast total_coeff_degree.trans hpd
  obtain ⟨H, h_height_def⟩ : ∃ H : Polynomial ackermann_13, H = (partial_aeval_to_polynomial val_le_sup g).map (Polynomial.aeval (R := k) t0).toRingHom :=
    ⟨_, rfl⟩
  obtain ⟨h0, h_second_component_15⟩ :
      ∃ h0 : Polynomial k, h0 = (partial_aeval_to_polynomial val_le_sup g).map (Polynomial.aeval (p lt)).toRingHom := ⟨_, rfl⟩
  have h_monic_3 : H.Monic := h_height_def ▸ h_nat_degree_bound_3.map _
  have h_property_2 : H.natDegree = Module.finrank ackermann_13 F := by rw [h_height_def, h_nat_degree_bound_3.natDegree_map, hn]
  have hcomp : (algebraMap ackermann_13 F).comp (Polynomial.aeval (R := k) t0).toRingHom =
      (Polynomial.aeval (v lt)).toRingHom := by
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← height_of_finite_family_nonneg]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k ackermann_13 F) t0 q).symm
  have hHs : Polynomial.aeval (v val_le_sup) H = 0 := by
    rw [h_height_def, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, eval2_univariate_eq_aeval kernel_nonzero v g, hg]
  have h_aeval_zero_9 : ∀ f : MvPolynomial (Fin 2) k, MvPolynomial.aeval p f = MvPolynomial.eval p f := by
    intro f
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  have eval_at_zero : h0.eval (p val_le_sup) = 0 := by
    rw [h_second_component_15, Polynomial.eval_map, eval2_univariate_eq_aeval kernel_nonzero p g, h_aeval_zero_9, hp]
  have h_pderiv_eval_zero : MvPolynomial.eval p (MvPolynomial.pderiv val_le_sup g) = 0 →
      (Polynomial.derivative h0).eval (p val_le_sup) = 0 := by
    intro hd
    rw [h_second_component_15, Polynomial.derivative_map, derivative_commutes_with_split, Polynomial.eval_map,
      eval2_univariate_eq_aeval kernel_nonzero p, h_aeval_zero_9, hd]
  have hint : IsIntegral ackermann_13 (v val_le_sup) := Algebra.IsIntegral.isIntegral _
  have htop : IntermediateField.adjoin ackermann_13 {v val_le_sup} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k {v lt, v val_le_sup} := by rw [hgen]; trivial
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hx
    exact hx
  have exists_orthogonal_nilpotent_element : (minpoly ackermann_13 (v val_le_sup)).natDegree = Module.finrank ackermann_13 F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have h_minpoly_eq : H = minpoly ackermann_13 (v val_le_sup) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_monic_3
      (minpoly.dvd ackermann_13 _ hHs) (by rw [h_property_2, exists_orthogonal_nilpotent_element])
  have hχs : Polynomial.aeval (v val_le_sup) (LinearMap.mulLeft ackermann_13 (v val_le_sup)).charpoly = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft ackermann_13 (v val_le_sup))
    have h2 := Polynomial.aeval_algHom_apply (Algebra.lmul ackermann_13 F) (v val_le_sup)
      (LinearMap.mulLeft ackermann_13 (v val_le_sup)).charpoly
    have h3 := congrArg (fun f : Module.End ackermann_13 F => f 1) (h2.symm.trans h1)
    simpa using h3
  have h_charpoly_eq : (LinearMap.mulLeft ackermann_13 (v val_le_sup)).charpoly = H := by
    rw [h_minpoly_eq]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (LinearMap.charpoly_monic _) (minpoly.dvd ackermann_13 _ hχs)
      (by rw [LinearMap.charpoly_natDegree, exists_orthogonal_nilpotent_element])
  obtain ⟨u0, h_u0_def⟩ : ∃ u0 : ackermann_13, u0 = t0 - algebraMap k ackermann_13 (p lt) := ⟨_, rfl⟩
  have h_alg_map_eq_2 : algebraMap ackermann_13 F u0 = v lt - algebraMap k F (p lt) := by
    rw [h_u0_def, map_sub, height_of_finite_family_nonneg, ← IsScalarTower.algebraMap_apply]
  have hu : v lt - algebraMap k F (p lt) ≠ 0 := by
    intro h
    exact hnc (p lt) (sub_eq_zero.mp h)
  have hu0 : u0 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_alg_map_eq_2
    exact hu h_alg_map_eq_2.symm
  have h_sorted_bound : t0 ≠ 0 := by
    intro h
    rw [h, map_zero] at height_of_finite_family_nonneg
    exact hnc 0 (by rw [map_zero, height_of_finite_family_nonneg])
  have h_equiv : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q.upper_tail_sup 1 (v lt - algebraMap k F (p lt)) → (Q.restrict_2 ackermann_13).upper_tail_sup 1 u0 := by
    intro Q hQ
    have h1 := (Q.iff_le_valuation hu).mp hQ
    rw [← h_alg_map_eq_2, hL.valuation_compat_ext k ackermann_13 F Q u0 hu0] at h1
    refine Or.inr ?_
    by_contra hlt
    have ho : (Q.restrict_2 ackermann_13).to_fin_conversion u0 ≤ 0 := by omega
    nlinarith [(Nat.cast_nonneg (Q.restricted_degree ackermann_13) : (0 : ℤ) ≤ _)]
  have bound_monotone_exponent : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, (Q.restrict_2 ackermann_13).upper_tail_sup 1 u0 → Q.restricted_degree ackermann_13 ≠ 0 →
      Q.upper_tail_sup 1 (v lt - algebraMap k F (p lt)) := by
    intro Q hP hr
    refine Or.inr ?_
    rw [← h_alg_map_eq_2, hL.valuation_compat_ext k ackermann_13 F Q u0 hu0]
    have h1 := ((Q.restrict_2 ackermann_13).iff_le_valuation hu0).mp hP
    have h2 : (1 : ℤ) ≤ Q.restricted_degree ackermann_13 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    nlinarith
  have hP0 : ∀ P0 : valuation_subring_data_reduced_basis_valuation k ackermann_13, P0.upper_tail_sup 1 u0 → P0.upper_tail_sup 0 t0 ∧ P0.val t0 = p lt := by
    intro P0 h
    rw [h_u0_def] at h
    refine ⟨?_, P0.val_one_eq hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx h⟩
    have e : t0 = (t0 - algebraMap k ackermann_13 (p lt)) + algebraMap k ackermann_13 (p lt) := by ring
    rw [e]
    exact hL.multiplicative_to_additive_valuation k ackermann_13 P0 0 _ _ (P0.val_mono_valuation_algebraic_properties_3 (by norm_num) h) (P0.zero_algebraMap hL.trivial_on_base _)
  have smul_regular_quotient : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, (Q.restrict_2 ackermann_13).upper_tail_sup 1 u0 → Q.upper_tail_sup 0 (v val_le_sup) := by
    intro Q hP
    apply hreg
    have h1 := (((Q.restrict_2 ackermann_13).iff_le_valuation h_sorted_bound).mp (hP0 _ hP).1)
    refine Or.inr ?_
    rw [← height_of_finite_family_nonneg, hL.valuation_compat_ext k ackermann_13 F Q t0 h_sorted_bound]
    exact mul_nonneg (Nat.cast_nonneg _) h1
  have hLHS : ∀ P0 : valuation_subring_data_reduced_basis_valuation k ackermann_13, P0.upper_tail_sup 1 u0 →
      ∑ i ∈ Finset.range (H.natDegree + 1),
        Polynomial.C (P0.val (H.coeff i)) * Polynomial.X ^ i = h0 := by
    intro P0 hP
    obtain ⟨independent_on_Z, complex_sign_to_zmod2⟩ := hP0 P0 hP
    have hc : ∀ i, P0.val (H.coeff i) = h0.coeff i := by
      intro i
      have h1 := (valuation_commutes_with_aeval_algebraic_independence_derivations_2 hL P0 independent_on_Z ((partial_aeval_to_polynomial val_le_sup g).coeff i)).2
      rw [complex_sign_to_zmod2] at h1
      rw [h_height_def, h_second_component_15, Polynomial.coeff_map, Polynomial.coeff_map]
      simpa [Polynomial.coe_aeval_eq_eval] using h1
    simp_rw [hc, Polynomial.C_mul_X_pow_eq_monomial]
    refine (Polynomial.as_sum_range' h0 _ ?_).symm
    have : h0.natDegree ≤ H.natDegree := by
      rw [h_second_component_15, h_height_def, h_nat_degree_bound_3.natDegree_map, h_nat_degree_bound_3.natDegree_map]
    omega
  have h_witness_52 : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q.upper_tail_sup 1 (v lt - algebraMap k F (p lt)) →
      Q.upper_tail_sup 1 (v val_le_sup - algebraMap k F (p val_le_sup)) → ∀ i, Q.upper_tail_sup 1 (v i - algebraMap k F (p i)) := by
    intro Q h1 h2 i
    by_cases hi : i = val_le_sup
    · subst hi
      exact h2
    · rw [fin_two_eq_zero_of_ne_one kernel_nonzero hi]
      exact h1
  have h_log_factorial_bound : ∀ P0 : valuation_subring_data_reduced_basis_valuation k ackermann_13, P0.upper_tail_sup 1 u0 → ∃ S : Finset (valuation_subring_data_reduced_basis_valuation k F),
      (∀ Q, Q.restrict_2 ackermann_13 = P0 ↔ Q ∈ S) ∧
      h0 = ∏ Q ∈ S, (Polynomial.X - Polynomial.C (Q.val (v val_le_sup))) ^ Q.restricted_degree ackermann_13 := by
    intro P0 hP
    obtain ⟨S, hS, -, H_product_rule⟩ := hL.charpoly_product_over_places k ackermann_13 F P0 (v val_le_sup)
      (fun Q hQ => smul_regular_quotient Q (by rw [hQ]; exact hP))
    rw [h_charpoly_eq, hLHS P0 hP] at H_product_rule
    exact ⟨S, hS, H_product_rule⟩
  refine ⟨?_, ?_⟩
  ·
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∃ Q : valuation_subring_data_reduced_basis_valuation k F, Q.upper_tail_sup 1 (v lt - algebraMap k F (p lt)) := by
      by_contra hno
      push Not at hno
      have hle : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q.to_fin_conversion (v lt - algebraMap k F (p lt)) ≤ 0 := by
        intro Q
        have h := hno Q
        simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, not_or, not_le] at h
        omega
      have degree_bound_eq_2 : ∃ Q : valuation_subring_data_reduced_basis_valuation k F, Q.to_fin_conversion (v lt - algebraMap k F (p lt)) < 0 := by
        by_contra h
        push Not at h
        obtain ⟨c, hc⟩ := hL.valuation_ring_implies_base_2 k F _ (fun Q => Or.inr (h Q))
        exact hnc (c + p lt) (by rw [map_add, ← hc]; ring)
      obtain ⟨vandermonde_and_nonvanishing, h_log_height_nonneg_2⟩ := degree_bound_eq_2
      have total_degree_nonneg := hL.valuation_sep k F _ hu
      simp only [divisor_data.degree_2, Finsupp.sum] at total_degree_nonneg
      have hmem : vandermonde_and_nonvanishing ∈ (property_closed_under_division k (v lt - algebraMap k F (p lt))).support := by
        rw [Finsupp.mem_support_iff, valuation_agrees_with hL.valuation_finite_support_3 hu vandermonde_and_nonvanishing]
        omega
      rw [← Finset.add_sum_erase _ _ hmem, valuation_agrees_with hL.valuation_finite_support_3 hu vandermonde_and_nonvanishing] at total_degree_nonneg
      have h_prod_bound : ∑ x ∈ (property_closed_under_division k (v lt - algebraMap k F (p lt))).support.erase vandermonde_and_nonvanishing,
          (property_closed_under_division k (v lt - algebraMap k F (p lt))) x ≤ 0 :=
        Finset.sum_nonpos fun Q _ => by rw [valuation_agrees_with hL.valuation_finite_support_3 hu Q]; exact hle Q
      omega
    obtain ⟨product_manifold_block_decomposition, h_q_plus_one_bound⟩ := house_zero_eq_zero_house_function_and_theta_polynomials
    have hP := h_equiv product_manifold_block_decomposition h_q_plus_one_bound
    obtain ⟨S, hS, H_product_rule⟩ := h_log_factorial_bound _ hP
    have h := congrArg (Polynomial.eval (p val_le_sup)) H_product_rule
    rw [eval_at_zero, Polynomial.eval_prod] at h
    obtain ⟨Q, h_q_lt_two_pow, hQ⟩ := Finset.prod_eq_zero_iff.mp h.symm
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hQ
    have hr : Q.restricted_degree ackermann_13 ≠ 0 := by
      intro h'
      rw [h', pow_zero] at hQ
      exact one_ne_zero hQ
    have frame_derivative_formula : Q.val (v val_le_sup) = p val_le_sup := (sub_eq_zero.mp ((pow_eq_zero_iff hr).mp hQ)).symm
    have hPQ : (Q.restrict_2 ackermann_13).upper_tail_sup 1 u0 := by rw [(hS Q).mpr h_q_lt_two_pow]; exact hP
    refine ⟨Q, h_witness_52 Q (bound_monotone_exponent Q hPQ hr) ?_⟩
    have h2 := Q.val_residue_exists hL.val_residue_approx (smul_regular_quotient Q hPQ)
    rwa [frame_derivative_formula] at h2
  ·
    intro Q hQ huniq homogeneous_poly_deriv_at_zero
    have hP := h_equiv Q (hQ lt)
    obtain ⟨S, hS, H_product_rule⟩ := h_log_factorial_bound _ hP
    have h_q_lt_two_pow : Q ∈ S := (hS Q).mp rfl
    have h_zmod2 : Q.val (v val_le_sup) = p val_le_sup :=
      Q.val_one_eq hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (hQ val_le_sup)
    rw [← Finset.mul_prod_erase S _ h_q_lt_two_pow, h_zmod2] at H_product_rule
    have hR : (∏ Q' ∈ S.erase Q,
        (Polynomial.X - Polynomial.C (Q'.val (v val_le_sup))) ^ Q'.restricted_degree ackermann_13).eval (p val_le_sup) ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro Q' hQ'
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hr : Q'.restricted_degree ackermann_13 = 0
      · rw [hr, pow_zero]
        exact one_ne_zero
      apply pow_ne_zero
      intro frame_derivative_formula
      have hv' : Q'.val (v val_le_sup) = p val_le_sup := (sub_eq_zero.mp frame_derivative_formula).symm
      obtain ⟨hne', mem_erase_right⟩ := Finset.mem_erase.mp hQ'
      have hPQ : (Q'.restrict_2 ackermann_13).upper_tail_sup 1 u0 := by rw [(hS Q').mpr mem_erase_right]; exact hP
      have h2 := Q'.val_residue_exists hL.val_residue_approx (smul_regular_quotient Q' hPQ)
      rw [hv'] at h2
      exact hne' (huniq Q' (h_witness_52 Q' (bound_monotone_exponent Q' hPQ hr) h2))
    have norm_inv_two_real_le_one : 2 ≤ Q.restricted_degree ackermann_13 := by
      by_contra hlt
      have p_j_eq_two_false : Q.restricted_degree ackermann_13 = 0 ∨ Q.restricted_degree ackermann_13 = 1 := by omega
      rcases p_j_eq_two_false with h | h
      · rw [h, pow_zero, one_mul] at H_product_rule
        rw [H_product_rule] at eval_at_zero
        exact hR eval_at_zero
      · have hd := h_pderiv_eval_zero homogeneous_poly_deriv_at_zero
        rw [H_product_rule, h, pow_one] at hd
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          add_zero] at hd
        exact hR hd
    refine Or.inr ?_
    rw [← h_alg_map_eq_2, hL.valuation_compat_ext k ackermann_13 F Q u0 hu0]
    have h1 := ((Q.restrict_2 ackermann_13).iff_le_valuation hu0).mp hP
    have h2 : (2 : ℤ) ≤ Q.restricted_degree ackermann_13 := by exact_mod_cast norm_inv_two_real_le_one
    nlinarith

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_lattice_point_counting
