import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace derivation_valuation_subring

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem derivation_determinant_formula_derivation_valuation_subring (d : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    multiplicity_limsup d u = witness_determinant d u * ∏ k, (u k)⁻¹ := by
  unfold multiplicity_limsup witness_determinant
  rw [← Matrix.det_transpose (Matrix.of fun i j => d j (u i)), ← Matrix.det_diagonal,
    ← Matrix.det_mul]
  congr 1
  ext a k
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

theorem aeval_t_in_adjoin_t {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : rationals_and_elements_in_valuation_subring O t)
    (p : MvPolynomial ι ℚ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_ratCast]; exact hO.1 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO.2 j)

omit [CharZero K] in
theorem aeval_integer_polynomial_in_valuation_subring {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : ∀ j, t j ∈ O)
    (p : MvPolynomial ι ℤ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO j)

theorem derivation_polynomial_valuation_bound (D : Fin n → Derivation ℚ K K) (t : Fin n → K) (h : dual_derivations_lift_preservation_main_theorems D t)
    (i : Fin n) (p : MvPolynomial (Fin n) ℚ) : D i (aeval t p) = aeval t (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, pderiv_C, map_zero]; exact (D i).map_algebraMap a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h i j, Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

theorem existence_formal_derivations_fraction_ring (q : MvPolynomial (Fin n) ℚ) (hq : Prime q) :
    ∃ i, pderiv i q ≠ 0 ∧ degreeOf i q ≠ 0 := by
  have total_coeff_degree : q.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hq.not_isUnit
    have hc : q.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at h0; exact hq.ne_zero h0
    rw [h0]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ q.support, ∃ x, m x ≠ 0 := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    exact total_coeff_degree ((totalDegree_eq_zero_iff _ q).mpr kernel_nonzero)
  refine ⟨i, ?_, ?_⟩
  · intro h0
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h0]; simp
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact (mem_support_iff.mp hm) h
    · exact absurd h (by positivity)
  · rw [← mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_mem_support]
    exact ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩

omit [CharZero K] in
theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K) (h : ∀ a b, M a b ∈ O) :
    M.det ∈ O := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem O _) (prod_mem fun k _ => h _ _)

theorem derivated_element_in_valuation_subring (a_jl_decomposition : derivation_valuation_transfer_lift_preservation_main_theorems) (O : ValuationSubring K) (z : Fin n → K)
    (D : Fin n → Derivation ℚ K K) (i : Fin n) (hz : IsTranscendenceBasis ℚ z)
    (hD : dual_derivations_lift_preservation_main_theorems D z) (ha : uniformly_small_element_all O z i) (u : Fin n → K) : z i * multiplicity_limsup D u ∈ O := by
  have hb := fun x => a_jl_decomposition K O n z D i hz hD ha x
  unfold multiplicity_limsup
  set M := Matrix.of fun a k => D a (u k) / u k with hM
  have det_bound_divisibility : z i * M.det = (M.updateRow i (z i • M i)).det := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [det_bound_divisibility]
  apply det_mem_valuation_subring_intermediate_field_integral_subalgebra
  intro a k
  by_cases hai : a = i
  · subst hai
    have h1 := (hb (u k)).1.1
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc] at h1
    simpa [hM] using (O.valuation_le_one_iff _).mp h1
  · rw [Matrix.updateRow_ne hai]
    exact (O.valuation_le_one_iff _).mp ((hb (u k)).2 a hai).1

theorem extend_derivations_to_adjoin (hF : jacobian_factorization_lift_preservation_main_theorems) (D : Fin n → Derivation ℚ K K) (z : Fin n → K)
    (hj : witness_determinant D z ≠ 0) : AlgebraicIndependent ℚ z ∧ ∃ D' : Fin n → Derivation ℚ K K,
      dual_derivations_lift_preservation_main_theorems D' z ∧ ∀ u, multiplicity_limsup D u = multiplicity_limsup D' u * witness_determinant D z := by
  obtain ⟨h1, D', h2, h3⟩ := (hF K n D z).2 hj
  refine ⟨h1, D', h2, fun u => ?_⟩
  rw [derivation_determinant_formula_derivation_valuation_subring, derivation_determinant_formula_derivation_valuation_subring, h3]
  ring

theorem algebraic_independence_transfer_to_transcendence_basis (τ z : Fin n → K) (hB : IsTranscendenceBasis ℚ τ) (hz : AlgebraicIndependent ℚ z) :
    IsTranscendenceBasis ℚ z :=
  hz.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge

theorem update_transcendence_basis_valuation_condition (O : ValuationSubring K) (τ : Fin n → K) (q : MvPolynomial (Fin n) ℚ)
    (i : Fin n) (h_inv_ge_one : degreeOf i q ≠ 0) (hC : rationals_and_elements_in_valuation_subring O τ)
    (hlt : O.valuation (aeval τ q) < 1)
    (hu : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval τ c) = 1) :
    uniformly_small_element_all O (Function.update τ i (aeval τ q)) i := by
  set z := Function.update τ i (aeval τ q) with z_def
  have h_xj_in_o : ∀ j, z j ∈ O := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [z] using aeval_t_in_adjoin_t O τ hC q
    · simpa [z, hj] using hC.2 j
  have hzi : z i = aeval τ q := by simp [z]
  intro h
  refine ⟨⟨hC.1, h_xj_in_o⟩, by rw [hzi]; exact hlt, fun c _ hc => ?_⟩
  set b := c.modMonomial (Finsupp.single i 1) with b_def_3
  set a := c.divMonomial (Finsupp.single i 1) with ha_def
  have hcab : c = X i * a + b := (divMonomial_add_modMonomial_single c i).symm
  have corollary_Q : b ≠ 0 := fun h0 => hc (X_dvd_iff_modMonomial_eq_zero.mpr h0)
  have main_hypothesis_chain_two_unconditional : ∀ m ∈ b.support, m i = 0 := by
    intro m hm
    by_contra hmi
    apply mem_support_iff.mp hm
    exact coeff_modMonomial_of_le c (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmi))
  have hbz : aeval z b = aeval τ (map (algebraMap ℤ ℚ) b) := by
    rw [aeval_map_algebraMap, aeval_def, aeval_def]
    apply eval₂_congr
    intro j m hj hm
    have hji : j ≠ i := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) (main_hypothesis_chain_two_unconditional m (mem_support_iff.mpr hm))
    simp [z, hji]
  have product_rule_arg : ¬ q ∣ map (algebraMap ℤ ℚ) b := by
    rintro ⟨r, hr⟩
    have hbq : map (algebraMap ℤ ℚ) b ≠ 0 := by
      intro h0
      apply corollary_Q
      exact map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm)
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hbq hr
    have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; rw [zero_mul] at hr; exact hbq hr
    have h1 := degreeOf_mul_eq (n := i) zero_character_bounded_denominator hr0
    rw [← hr] at h1
    have h2 : degreeOf i (map (algebraMap ℤ ℚ) b) = 0 := by
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      exact (main_hypothesis_chain_two_unconditional m (support_map_subset _ _ hm)).le
    omega
  have hvb : O.valuation (aeval z b) = 1 := by rw [hbz]; exact hu _ product_rule_arg
  have hva : O.valuation (aeval z (X i * a)) < 1 := by
    rw [map_mul, aeval_X, map_mul]
    have imaginary_part_inequality := (O.valuation_le_one_iff _).mpr (aeval_integer_polynomial_in_valuation_subring O z h_xj_in_o a)
    calc _ ≤ O.valuation (z i) * 1 := mul_le_mul' le_rfl imaginary_part_inequality
      _ < 1 := by rw [mul_one, hzi]; exact hlt
  rw [hcab, map_add, Valuation.map_add_eq_of_lt_right _ (by rw [hvb]; exact hva)]
  exact hvb

end derivation_valuation_subring

theorem derivation_valuation_subring : main_implication_chain_lift_preservation_main_theorems := by
  intro hAD a_jl_decomposition hF d X O
  have hτ : AlgebraicIndependent ℚ X.τ := X.basis.1
  have h_matrix_identity_2 : dual_derivations_lift_preservation_main_theorems (⇑X.D) X.τ := X.dual
  constructor
  · intro q hq hC hlt hu
    obtain ⟨i, hpi, hdi⟩ := derivation_valuation_subring.existence_formal_derivations_fraction_ring q hq
    set z := Function.update X.τ i (aeval X.τ q) with z_def
    have det_ratio_eq : witness_determinant (⇑X.D) z = aeval X.τ (pderiv i q) := by
      rw [(hF X.K X.n X.D X.τ).1 h_matrix_identity_2 i _, derivation_valuation_subring.derivation_polynomial_valuation_bound _ _ h_matrix_identity_2]
    have h_wronskian_ne_zero_3 : witness_determinant (⇑X.D) z ≠ 0 := by
      rw [det_ratio_eq]; intro h0; exact hpi (hτ (h0.trans (map_zero _).symm))
    obtain ⟨hzi, D', hD', hrel⟩ := derivation_valuation_subring.extend_derivations_to_adjoin hF _ z h_wronskian_ne_zero_3
    have product_valuation_bound_relation_valuation_construction := derivation_valuation_subring.algebraic_independence_transfer_to_transcendence_basis X.τ z X.basis hzi
    have h_second_8 := derivation_valuation_subring.update_transcendence_basis_valuation_condition O X.τ q i hdi hC hlt hu
    have h_witness_93 : z i = aeval X.τ q := by simp [z]
    have norm_nonneg_z : z i ≠ 0 := by
      rw [h_witness_93]; intro h0; exact hq.ne_zero (hτ (h0.trans (map_zero _).symm))
    refine ⟨hAD X.K O X.n z i norm_nonneg_z h_second_8, fun u => ?_⟩
    have hmem := derivation_valuation_subring.derivated_element_in_valuation_subring a_jl_decomposition O z D' i product_valuation_bound_relation_valuation_construction hD' h_second_8 u
    rw [hrel u, det_ratio_eq, ← h_witness_93, ← mul_assoc]
    exact mul_mem hmem (derivation_valuation_subring.aeval_t_in_adjoin_t O X.τ hC _)
  · intro l hl
    set z := Function.update X.τ l (X.τ l)⁻¹ with z_def
    have equiv_witness : X.τ l ≠ 0 := hτ.ne_zero l
    have h_eval_vanishes : z l = (X.τ l)⁻¹ := by simp [z]
    have det_ratio_eq : witness_determinant (⇑X.D) z = -(z l) ^ 2 := by
      rw [(hF X.K X.n X.D X.τ).1 h_matrix_identity_2 l _, Derivation.leibniz_inv, h_matrix_identity_2 l l, h_eval_vanishes]
      simp
    have norm_nonneg_z : z l ≠ 0 := by rw [h_eval_vanishes]; exact inv_ne_zero equiv_witness
    have h_wronskian_ne_zero_3 : witness_determinant (⇑X.D) z ≠ 0 := by rw [det_ratio_eq]; simp [norm_nonneg_z]
    obtain ⟨hzi, D', hD', hrel⟩ := derivation_valuation_subring.extend_derivations_to_adjoin hF _ z h_wronskian_ne_zero_3
    have product_valuation_bound_relation_valuation_construction := derivation_valuation_subring.algebraic_independence_transfer_to_transcendence_basis X.τ z X.basis hzi
    refine ⟨hAD X.K O X.n z l norm_nonneg_z hl, fun u => ?_⟩
    have hmem := derivation_valuation_subring.derivated_element_in_valuation_subring a_jl_decomposition O z D' l product_valuation_bound_relation_valuation_construction hD' hl u
    have h_xj_in_o : z l ∈ O := (hl 0).1.2 l
    rw [hrel u, det_ratio_eq]
    have he : multiplicity_limsup (fun a => D' a) u * -z l ^ 2 = (z l * multiplicity_limsup D' u) * (-(z l)) := by
      ring
    rw [he]
    exact mul_mem hmem (O.neg_mem _ h_xj_in_o)

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
