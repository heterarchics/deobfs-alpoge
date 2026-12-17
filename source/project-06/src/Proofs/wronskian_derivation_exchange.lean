module
public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_over_ideal
open MvPolynomial

theorem derivation_chain_rule_mv_polynomial_polynomial_eliminability {K : Type} [Field K] [CharZero K] {E : IntermediateField ℚ K} {τ : Type} [Fintype τ]
    (D : Derivation ℚ K K) (hD : ∀ y ∈ E, D y = 0) (x : τ → K) (P : MvPolynomial τ E) :
    D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hD _ a.2]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have aux : ∑ j, D (x j) * aeval x (pderiv j (X i : MvPolynomial τ E)) = D (x i) := by
      classical
      rw [Finset.sum_eq_single i]
      · simp [pderiv_X]
      · intro j _ hj
        simp [pderiv_X, Pi.single_apply, Ne.symm hj]
      · simp
    have e : ∀ j, D (x j) * ((aeval x) p * (aeval x) ((pderiv j) (X i)) + x i * (aeval x) ((pderiv j) p)) =
        aeval x p * (D (x j) * aeval x (pderiv j (X i : MvPolynomial τ E))) + x i * (D (x j) * aeval x (pderiv j p)) := fun j => by
      ring
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc]
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, aux]
    ring

private theorem nonzero_derivatives_imply_nonzero_entries {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    {u : Fin s → K} (hu : wronskian_determinant_diophantine_approximation_framework_2_2 D u ≠ 0) (i : Fin s) : u i ≠ 0 := by
  intro h0
  apply hu
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem wronskian_dependent_entry_relation {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (η η' : Fin s → K) (i₀ : Fin s) (hη : wronskian_determinant_diophantine_approximation_framework_2_2 D η ≠ 0) (eta_bound : wronskian_determinant_diophantine_approximation_framework_2_2 D η' ≠ 0) (heq : ∀ i ≠ i₀, η' i = η i)
    (g : Option (Fin s) → K) (hg : ∀ a, ∑ j, g j * D a ((fun o : Option (Fin s) => o.elim (η' i₀) η) j) = 0) :
    wronskian_determinant_diophantine_approximation_framework_2_2 D η' * η' i₀ * g none = -(wronskian_determinant_diophantine_approximation_framework_2_2 D η * η i₀ * g (some i₀)) ∧ (g none = 0 → ∀ j, g j = 0) := by
  have h_cc_nonzero := nonzero_derivatives_imply_nonzero_entries D hη
  have h_eta_pos_2 := nonzero_derivatives_imply_nonzero_entries D eta_bound i₀
  set N : Matrix (Fin s) (Fin s) K := Matrix.of fun a i => D a (η i) / η i with hN
  set v : Fin s → K := fun a => D a (η' i₀) / η' i₀ with boolean_component_weight
  set h : Fin s → K := fun i => g (some i) * η i with hh
  have hmul : N.mulVec h = (-(g none * η' i₀)) • v := by
    funext a
    have := hg a
    rw [Fintype.sum_option] at this
    simp only [Option.elim] at this
    simp only [Matrix.mulVec, dotProduct, hN, hh, boolean_component_weight, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    have e1 : ∀ i, D a (η i) / η i * (g (some i) * η i) = g (some i) * D a (η i) := fun i => by
      field_simp [h_cc_nonzero i]
    have e2 : g none * D a (η' i₀) = g none * η' i₀ * (D a (η' i₀) / η' i₀) := by
      field_simp [h_eta_pos_2]
    simp only [e1]
    linear_combination this - e2
  have hcol : (Matrix.of fun a i => D a (η' i) / η' i) = N.updateCol i₀ v := by
    ext a i
    by_cases hi : i = i₀
    · subst hi; simp [hN, boolean_component_weight]
    · simp [hN, Matrix.updateCol_apply, hi, heq i hi]
  have det_blocks_11 : N.det = wronskian_determinant_diophantine_approximation_framework_2_2 D η := rfl
  have hdet' : (N.updateCol i₀ v).det = wronskian_determinant_diophantine_approximation_framework_2_2 D η' := by rw [← hcol]; rfl
  have h_basis_ext : (N.updateCol i₀ (N.mulVec h)).det = N.det * h i₀ := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [Matrix.smul_mulVec]
  rw [hmul, Matrix.det_updateCol_smul, hdet', det_blocks_11] at h_basis_ext
  have hhi : h i₀ = g (some i₀) * η i₀ := rfl
  rw [hhi] at h_basis_ext
  refine ⟨by linear_combination -h_basis_ext, fun h0 j => ?_⟩
  have hz : N.mulVec h = 0 := by rw [hmul, h0]; simp
  have hz' := Matrix.eq_zero_of_mulVec_eq_zero (by rw [det_blocks_11]; exact hη) hz
  cases j with
  | none => exact h0
  | some i =>
    have := congrFun hz' i
    simp only [hh, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right (h_cc_nonzero i)

theorem exchange_implies_main_polynomial_eliminability_2 : congruence_condition_b := by
  intro hsep hint X γ c hκ η η' i₀ hη eta_bound heq
  have not_indep_x : ¬ AlgebraicIndependent X.κ (fun o : Option (Fin X.s) => o.elim (η' i₀) η) := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  rw [hκ] at not_indep_x
  obtain ⟨P, hP0, j, hj⟩ := hsep _ X.K (Option (Fin X.s)) _ not_indep_x
  obtain ⟨q, P', hq, hP'⟩ := hint X.K γ (Option (Fin X.s)) c P
  have hD : ∀ a, ∀ y ∈ IntermediateField.adjoin ℚ (Set.range c), X.D a y = 0 := fun a y hy =>
    X.vertical a y (hκ ▸ hy)
  have chain : ∀ a, ∑ j, aeval (fun o : Option (Fin X.s) => o.elim (η' i₀) η) (pderiv j P) *
      X.D a ((fun o : Option (Fin X.s) => o.elim (η' i₀) η) j) = 0 := fun a => by
    rw [← derivation_chain_rule_mv_polynomial_polynomial_eliminability (X.D a) (hD a), hP0, map_zero]
  obtain ⟨fiber_product_construction, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := wronskian_dependent_entry_relation X.D η η' i₀ hη eta_bound heq _ chain
  have hx := hP' (fun o : Option (Fin X.s) => o.elim (η' i₀) η)
  have hnone : aeval (fun o : Option (Fin X.s) => o.elim (η' i₀) η) (pderiv none P) ≠ 0 :=
    fun h0 => hj (house_zero_eq_zero_house_function_and_theta_polynomials h0 j)
  have hsome : aeval (fun o : Option (Fin X.s) => o.elim (η' i₀) η) (pderiv (some i₀) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at fiber_product_construction
    exact hnone ((mul_eq_zero.mp fiber_product_construction).resolve_left
      (mul_ne_zero eta_bound (nonzero_derivatives_imply_nonzero_entries X.D eta_bound i₀)))
  refine ⟨P', ?_, ?_, ?_, ?_⟩
  · rw [hx.1, hP0, mul_zero]
  · rw [hx.2]; exact mul_ne_zero hq hnone
  · rw [hx.2]; exact mul_ne_zero hq hsome
  · rw [hx.2, hx.2]; linear_combination q * fiber_product_construction

end bounded_height_framework.V.integral_over_ideal
