module
public import Proofs.polynomial_height_bounds
public import Proofs.transcendence_degree_bound
public import Proofs.derivation_extension_kernel
public import Proofs.growing_function_iterates

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace minor_nonvanishing_approximation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.growth_degree_bounds

variable {k : Type} [Field k] {r : ℕ}

private theorem exists_nonvanishing_2x2_minor {L : Type} [Field L] [Algebra k L] {n t N : ℕ}
    (d : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (R : Fin N → MvPolynomial (Fin (r + 1)) k)
    (x : Fin (r + 1) → L) (h_gen_diff_nonzero : LinearIndependent L fun i l => aeval x (d i l))
    (hcard : ∀ (ι₀ : Type) [Fintype ι₀] (v : ι₀ → Fin (r + 1) → L), LinearIndependent L v →
      (∀ q m, ∑ l, aeval x (pderiv l (R m)) * v q l = 0) → Fintype.card ι₀ ≤ t)
    (alternative_bound_from_bundle_holds : t + 2 ≤ n) :
    ∃ m₁ m₂ i j, aeval x (∑ l, d i l * pderiv l (R m₁)) * aeval x (∑ l, d j l * pderiv l (R m₂)) -
      aeval x (∑ l, d j l * pderiv l (R m₁)) * aeval x (∑ l, d i l * pderiv l (R m₂)) ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  by_cases hA : ∀ m i, aeval x (∑ l, d i l * pderiv l (R m)) = 0
  · have h := hcard (Fin n) (fun i l => aeval x (d i l)) h_gen_diff_nonzero fun i m => by
      have := hA m i
      simpa [map_sum, map_mul, mul_comm] using this
    simp at h
    omega
  push_neg at hA
  obtain ⟨m₀, p, hp⟩ := hA
  obtain ⟨c, h_c_def⟩ : ∃ c : Fin n → L, ∀ i, c i = aeval x (∑ l, d i l * pderiv l (R m₀)) := ⟨_, fun _ => rfl⟩
  have hc : c p ≠ 0 := fun h => hp ((h_c_def p).symm.trans h)
  let W : {q // q ≠ p} → Fin n → L := fun q => Pi.single q.1 (c p) - Pi.single p (c q.1)
  have hW : ∀ q q' : {q // q ≠ p}, W q' q.1 = if q' = q then c p else 0 := fun q q' => by
    by_cases h : q' = q
    · subst h
      simp [W, q'.2.symm]
    · have h1 : q'.1 ≠ q.1 := fun e => h (Subtype.ext e)
      simp [W, Pi.single_apply, h, Ne.symm q.2, h1.symm]
  have h_lin_indep_5 : LinearIndependent L W := by
    rw [Fintype.linearIndependent_iff]
    intro α hα q
    have h := congrFun hα q.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hW, Pi.zero_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact (mul_eq_zero.1 h).resolve_right hc
  let v : {q // q ≠ p} → Fin (r + 1) → L := fun q l => ∑ i, W q i * aeval x (d i l)
  have h_val_le_one_4 : LinearIndependent L v := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ
    have h1 : ∑ i, (∑ q, β q * W q i) • (fun l => aeval x (d i l)) = 0 := by
      funext l
      have := congrFun hβ l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this ⊢
      rw [← this]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => by ring
    have h2 := Fintype.linearIndependent_iff.1 h_gen_diff_nonzero _ h1
    refine Fintype.linearIndependent_iff.1 h_lin_indep_5 β ?_
    funext i
    simpa [Finset.sum_apply] using h2 i
  have zero_le_w_mul_d : ∀ q l, v q l = c p * aeval x (d q.1 l) - c q.1 * aeval x (d p l) := fun q l => by
    simp [v, W, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have h := hcard {q // q ≠ p} v h_val_le_one_4 fun q m => by
    have hM := hcon m₀ m p q.1
    have e : ∑ l, aeval x (pderiv l (R m)) * v q l =
        c p * aeval x (∑ l, d q.1 l * pderiv l (R m)) - c q.1 * aeval x (∑ l, d p l * pderiv l (R m)) := by
      simp only [zero_le_w_mul_d, map_sum, map_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, h_c_def, h_c_def]
    exact hM
  have : Fintype.card {q // q ≠ p} = n - 1 := by simp [Fintype.card_subtype_compl]
  omega

private theorem derivation_product_valuation_bound_minor_nonvanishing_approximation {K : Type} [Field K] [Algebra k K] {O : ValuationSubring K}
    (D₁ D₂ : Derivation k K K) {w u' : K} (hu' : O.valuation u' < 1) (h₁ : D₁ w ∈ O) (h₂ : D₂ w ∈ O)
    (h₁' : D₁ u' ∈ O) (h₂' : D₂ u' ∈ O) :
    O.valuation (D₁ (w * u') * D₂ u' - D₂ (w * u') * D₁ u') < 1 := by
  have e : D₁ (w * u') * D₂ u' - D₂ (w * u') * D₁ u' = u' * (D₁ w * D₂ u' - D₂ w * D₁ u') := by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have hmem : D₁ w * D₂ u' - D₂ w * D₁ u' ∈ O := sub_mem (mul_mem h₁ h₂') (mul_mem h₂ h₁')
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hmem)) hu'

private theorem ratio_of_growing_elements {G : ℕ → ℕ} (hR : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {m : ℕ} (hm : 1 ≤ m) {a b : E.K}
    (ha : bounded_dependence_with_constant m E.y a) (hb : bounded_dependence_with_constant m E.y b) (corollary_Q : b ≠ 0) :
    bounded_dependence_with_constant (G m) E.y (a / b) ∧ bounded_dependence_with_constant (G m) E.y (1 + a / b) := by
  have hw : ∀ l, bounded_dependence_with_constant m E.y (![a, b] l) := fun l => by fin_cases l <;> simpa
  have h2 : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
  have hX : ∀ l : Fin 2, bounded_height_number_field_structure m (X l : MvPolynomial (Fin 2) ℤ) := fun l =>
    ⟨by rw [totalDegree_X]; exact hm, (coeff_sum_X_le_one l).trans (by omega)⟩
  have hS : bounded_height_number_field_structure m (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) := by
    refine ⟨(totalDegree_add _ _).trans (max_le (hX 0).1 (hX 1).1), ?_⟩
    show sum_abs_coeffs_bounded_complexity_framework _ ≤ _
    have := nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    have := coeff_sum_X_le_one (σ := Fin 2) 0
    have := coeff_sum_X_le_one (σ := Fin 2) 1
    omega
  have hb1 : aeval ![a, b] (X 1 : MvPolynomial (Fin 2) ℤ) = b := by simp
  have ha0 : aeval ![a, b] (X 0 : MvPolynomial (Fin 2) ℤ) = a := by simp
  refine ⟨(hR E m (Fin 2)).1 ![a, b] _ hw ⟨X 0, X 1, hX 0, hX 1, by rw [hb1]; exact corollary_Q, ?_⟩,
    (hR E m (Fin 2)).1 ![a, b] _ hw ⟨X 0 + X 1, X 1, hS, hX 1, by rw [hb1]; exact corollary_Q, ?_⟩⟩
  · rw [hb1, ha0]
    field_simp
  · rw [map_add, hb1, ha0]
    field_simp
    ring

end minor_nonvanishing_approximation

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.growth_degree_bounds transcendence_degree_linear_independence minor_nonvanishing_approximation in
theorem is_derivation_height_main_2 : minor_nonvanishing_approximation := by
  intro G G' G'' left_kernel_of_one_minus_eps hJ' hT hC hL g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hΛ hb ι' _ τ h_scaling_factor h_tendsto_4 pred_trace O hk hx h_val_eq_shift
  obtain ⟨d, hd⟩ := derivation_sum_decomposition Φ hΛ
  have h_g_dominates : g ≤ G' g := by
    have := hJ'.1.2 g
    have := Nat.le_self_pow (by omega : g + 2 ≠ 0) (g + 2)
    omega
  obtain ⟨L, _, _, z, N, R, hspec, hm, h_nonvanish_2, hR, htan, hF⟩ := special_inverse_set.grid_element_is_image G G' G'' left_kernel_of_one_minus_eps hJ' hT hC hL Φ hΦ
    hb d hd O hk hx τ h_scaling_factor (fun i => special_inverse_set.evaluation_divisibility_monotone h_g_dominates (h_tendsto_4 i)) h_val_eq_shift
  by_contra hcon
  push_neg at hcon
  have hint : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ O := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx l)
  have derivation_pair : ∀ i (p : MvPolynomial (Fin (r + 1)) k), Φ.D i (aeval (fun l => ξ l / ξ b) p) ∈ O := by
    intro i p
    rw [derivation_extension_and_kernel_structure.module_end_int_poly_commute]
    refine sum_mem fun l _ => ?_
    simp only [smul_eq_mul, hd]
    exact mul_mem (hint _) (hint _)
  have h_denominator_bound : ∀ (w : K) a, bounded_dependence_with_constant (G'' g) (vars_avoiding_subgroup c U ξ T) w →
      bounded_dependence_with_constant (G'' g) (vars_avoiding_subgroup c U ξ T) (1 + w) → w ∈ O → Φ.D a w ∈ O := by
    intro w a hw hw1 h_w_bound
    by_cases hinv : w⁻¹ ∈ O
    · exact hcon w a hw h_w_bound hinv
    have hlt : O.valuation w < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff w).mpr h_w_bound) fun h =>
      hinv ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, h, inv_one]))
    have h1 : O.valuation (1 + w) = 1 := Valuation.map_one_add_of_lt _ hlt
    have h := hcon (1 + w) a hw1 (add_mem (one_mem O) h_w_bound)
      ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, h1, inv_one]))
    rwa [map_add, Derivation.map_one_eq_zero, zero_add] at h
  have iterate_lower_bound_3 : 1 ≤ G'^[9] g := by
    have e : G'^[9] g = G' (G'^[8] g) := Function.iterate_succ_apply' G' 8 g
    have := hJ'.1.2 (G'^[8] g)
    have := Nat.one_le_pow (G'^[8] g + 2) (G'^[8] g + 2) (by omega)
    omega
  have hq : ∀ a a' : K, bounded_dependence_with_constant (G'^[9] g) (vars_avoiding_subgroup c U ξ T) a →
      bounded_dependence_with_constant (G'^[9] g) (vars_avoiding_subgroup c U ξ T) a' → a' ≠ 0 →
      bounded_dependence_with_constant (G'' g) (vars_avoiding_subgroup c U ξ T) (a / a') ∧ bounded_dependence_with_constant (G'' g) (vars_avoiding_subgroup c U ξ T) (1 + a / a') := by
    intro a a' ha ha' ha0
    obtain ⟨h1, h2⟩ := ratio_of_growing_elements hT.1.2.1 (special_inverse_set.phi_to_algebraic_indep_data hΦ) iterate_lower_bound_3 ha ha' ha0
    exact ⟨special_inverse_set.evaluation_divisibility_monotone (special_inverse_set.lift_iterate_monotone left_kernel_of_one_minus_eps hJ' g).2 h1,
      special_inverse_set.evaluation_divisibility_monotone (special_inverse_set.lift_iterate_monotone left_kernel_of_one_minus_eps hJ' g).2 h2⟩
  have h_det_formula : ∀ m₁ m₂ i j, O.valuation
      (Φ.D i (aeval (fun l => ξ l / ξ b) (R m₁)) * Φ.D j (aeval (fun l => ξ l / ξ b) (R m₂)) -
        Φ.D j (aeval (fun l => ξ l / ξ b) (R m₁)) * Φ.D i (aeval (fun l => ξ l / ξ b) (R m₂))) < 1 := by
    intro m₁ m₂ i j
    by_cases ha0 : aeval (fun l => ξ l / ξ b) (R m₁) = 0
    · simp [ha0]
    by_cases corollary_Q : aeval (fun l => ξ l / ξ b) (R m₂) = 0
    · simp [corollary_Q]
    rcases O.mem_or_inv_mem (aeval (fun l => ξ l / ξ b) (R m₁) / aeval (fun l => ξ l / ξ b) (R m₂)) with hab | hab
    · obtain ⟨s1, s2⟩ := hq _ _ (hR m₁).1 (hR m₂).1 corollary_Q
      have h := derivation_product_valuation_bound_minor_nonvanishing_approximation (Φ.D i) (Φ.D j) (hm _ (hR m₂).2) (h_denominator_bound _ i s1 s2 hab) (h_denominator_bound _ j s1 s2 hab)
        (derivation_pair i _) (derivation_pair j _)
      rwa [div_mul_cancel₀ _ corollary_Q] at h
    · rw [inv_div] at hab
      obtain ⟨s1, s2⟩ := hq _ _ (hR m₂).1 (hR m₁).1 ha0
      have h := derivation_product_valuation_bound_minor_nonvanishing_approximation (Φ.D j) (Φ.D i) (hm _ (hR m₁).2) (h_denominator_bound _ j s1 s2 hab) (h_denominator_bound _ i s1 s2 hab)
        (derivation_pair j _) (derivation_pair i _)
      rw [div_mul_cancel₀ _ ha0] at h
      convert h using 2
      ring
  have hA : ∀ i m, aeval z (∑ l, d i l * pderiv l (R m)) = ∑ l, aeval z (pderiv l (R m)) * aeval z (d i l) := by
    intro i m
    simp [map_sum, map_mul, mul_comm]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ m₁ m₂ i j, aeval z ((∑ l, d i l * pderiv l (R m₁)) * (∑ l, d j l * pderiv l (R m₂)) -
      (∑ l, d j l * pderiv l (R m₁)) * (∑ l, d i l * pderiv l (R m₂))) = 0 := by
    intro m₁ m₂ i j
    have h1 : ∀ p q : Fin N × Fin Φ.n, sum_abs_coeffs_bounded_complexity_framework (X p * X q : MvPolynomial (Fin N × Fin Φ.n) ℤ) ≤ 1 := fun p q =>
      (maxCoeff_mul_le _ _).trans (by simpa using Nat.mul_le_mul (coeff_sum_X_le_one p) (coeff_sum_X_le_one q))
    have hB : bounded_height_number_field_structure 2 (X (m₁, i) * X (m₂, j) - X (m₁, j) * X (m₂, i) : MvPolynomial (Fin N × Fin Φ.n) ℤ) := by
      refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
      · show sum_abs_coeffs_bounded_complexity_framework _ ≤ 2 ^ 2
        have := coeff_sum_sub_le (X (m₁, i) * X (m₂, j) : MvPolynomial (Fin N × Fin Φ.n) ℤ) (X (m₁, j) * X (m₂, i))
        have := h1 (m₁, i) (m₂, j)
        have := h1 (m₁, j) (m₂, i)
        omega
    have h := hF _ hB (by simpa using h_det_formula m₁ m₂ i j)
    rw [map_sub, map_mul, map_mul, hA, hA, hA, hA]
    simpa using h
  set J : Ideal (MvPolynomial (Fin (r + 1)) k) := RingHom.ker (aeval z : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)
    with def_j_eq
  haveI : J.IsPrime := RingHom.ker_isPrime _
  have h_mem_iff_alg : ∀ p, aeval (variables_in_fraction_ring J) p = 0 ↔ aeval z p = 0 := fun p =>
    (aeval_vanishes_iff_in_ideal J p).trans RingHom.mem_ker
  have h_substitution_equiv_2 : def_specialization k (fun l => ξ l / ξ b) (variables_in_fraction_ring J) := fun q hq => (h_mem_iff_alg q).2 (hspec q hq)
  have h_trace_eq_rank := pred_trace (fraction_ring_of_quotient J) (variables_in_fraction_ring J) h_substitution_equiv_2 fun i => (h_mem_iff_alg _).2 (h_nonvanish_2 i)
  have hfin : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (variables_in_fraction_ring J))) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans h_trace_eq_rank) Cardinal.natCast_lt_aleph0
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 hfin
  rw [ht] at h_trace_eq_rank
  have alternative_bound_from_bundle_holds : t + 2 ≤ Φ.n := by exact_mod_cast h_trace_eq_rank
  let φ : fraction_ring_of_quotient J →+* L := IsFractionRing.lift
    (g := (Ideal.kerLiftAlg (aeval z : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)).toRingHom)
    (Ideal.kerLiftAlg_injective _)
  have hφ : ∀ p, φ (aeval (variables_in_fraction_ring J) p) = aeval z p := fun p => by
    rw [aeval_equals_quotient_map, IsFractionRing.lift_algebraMap]
    exact Ideal.kerLiftAlg_mk _ _
  have forall_valued : ∀ V : Fin (r + 1) → fraction_ring_of_quotient J,
      (∀ m, ∑ l, aeval (variables_in_fraction_ring J) (pderiv l (R m)) * V l = 0) →
      ∀ s ∈ J, ∑ l, aeval (variables_in_fraction_ring J) (pderiv l s) * V l = 0 := by
    intro V hV s hs
    apply φ.injective
    have h := htan (fun l => φ (V l)) (fun m => by simpa [map_sum, map_mul, hφ] using congrArg φ (hV m)) s
      (RingHom.mem_ker.mp hs)
    simpa [map_sum, map_mul, hφ] using h
  obtain ⟨m₁, m₂, i, j, kernel_nonzero⟩ := exists_nonvanishing_2x2_minor d R (variables_in_fraction_ring J)
    (linear_indep_of_polynomial_evals hρ Φ hΛ hb hd h_substitution_equiv_2) (fun ι₀ _ v boolean_component_weight hv' => by
      have h := card_bound_by_transcendence_degree J v boolean_component_weight fun q s hs => forall_valued (v q) (hv' q) s hs
      rw [ht] at h
      exact_mod_cast h) alternative_bound_from_bundle_holds
  apply kernel_nonzero
  have h := (h_mem_iff_alg _).2 (house_zero_eq_zero_house_function_and_theta_polynomials m₁ m₂ i j)
  rwa [map_sub, map_mul, map_mul] at h

end valuation_height_bounds_4.derivation_height_main
