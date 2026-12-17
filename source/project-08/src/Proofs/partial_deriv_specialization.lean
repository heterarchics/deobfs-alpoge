module
public import Proofs.algebraic_independence_bounding
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

namespace exists_nonzero_deriv_poly

open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_coefficient_sum_abs)

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

theorem pderiv_total_degree_bound_pderiv_degree_vanishing {R σ : Type} [CommSemiring R] (p : MvPolynomial σ R) (i : σ)
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨m, hm, total_coeff_degree⟩ := Finset.exists_mem_eq_sup (pderiv i p).support (support_nonempty.mpr h)
    (fun m => m.sum fun _ e => e)
  have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    apply mem_support_iff.mp hm
    rw [coeff_pderiv, h0, zero_mul]
  have hle := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  have : (pderiv i p).totalDegree = m.sum fun _ e => e := total_coeff_degree
  omega

theorem constant_if_zero_derivatives {K ι : Type} [Field K] [CharZero K] (F : MvPolynomial ι K)
    (h : ∀ i, pderiv i F = 0) : F = C (F.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hm (Finsupp.ext fun j => (hcon j).symm)
    have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have h1 : (pderiv i F).coeff (m - Finsupp.single i 1) = 0 := by simp [h i]
    rw [coeff_pderiv, hm'] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exfalso
      exact absurd h2 (Nat.cast_add_one_ne_zero _)

variable {K ι β : Type} [Field K] [CharZero K] (b : β → K) (z : ι → K)

omit [CharZero K] in
theorem aeval_aeval_compose_iterated_pderiv_height (H : MvPolynomial (ι ⊕ β) ℤ) :
    aeval z (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = aeval (Sum.elim z b) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v h =>
    rw [map_mul, map_mul, map_mul, h, aeval_X, aeval_X]
    cases v <;> simp

theorem aeval_injective_for_algebraically_independent_partial_derivatives_and_aeval_injectivity (hb : AlgebraicIndependent ℚ b) :
    Function.Injective (aeval (Sum.elim X (C ∘ b)) : MvPolynomial (ι ⊕ β) ℤ →ₐ[ℤ] MvPolynomial ι K) := by
  have h_in_span : Function.Injective (aeval b : MvPolynomial β ℤ →ₐ[ℤ] K) :=
    hb.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have heq : ∀ H : MvPolynomial (ι ⊕ β) ℤ,
      aeval (Sum.elim X (C ∘ b)) H = map (aeval b).toRingHom (sumRingEquiv ℤ ι β H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v h => cases v <;> simp [h, sumRingEquiv_X_inl, sumRingEquiv_X_inr]
  intro H H' hH
  rw [heq, heq] at hH
  exact (sumRingEquiv ℤ ι β).injective (map_injective _ h_in_span hH)

theorem nonvanishing_partial_derivative_or_specialization (H : MvPolynomial (ι ⊕ β) ℤ) (hψ : (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0)
    (hw : aeval (Sum.elim z b) H = 0) : (∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0) ∨
      ∃ i, (aeval (Sum.elim X (C ∘ b)) (pderiv (Sum.inl i) H) : MvPolynomial ι K) ≠ 0 ∧
        aeval (Sum.elim z b) (pderiv (Sum.inl i) H) = 0 := by
  by_cases hex : ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) H) ≠ 0
  · exact Or.inl hex
  push Not at hex
  right
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  have hz : ∀ i, pderiv i (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) = 0 := fun i => by
    rw [← aeval_sumElim_pderiv_inl]
    by_contra kernel_nonzero
    exact cubic_diophantine_bound_for_helper_fn i kernel_nonzero (hex i)
  have hC := constant_if_zero_derivatives _ hz
  have hcomp := aeval_aeval_compose_iterated_pderiv_height b z H
  rw [hw, hC, aeval_C] at hcomp
  apply hψ
  rw [hC]
  simpa using hcomp

theorem nonzero_poly_has_nonzero_pderiv (n : ℕ) : ∀ H : MvPolynomial (ι ⊕ β) ℤ, H.totalDegree ≤ n →
    (aeval (Sum.elim X (C ∘ b)) H : MvPolynomial ι K) ≠ 0 → aeval (Sum.elim z b) H = 0 →
      ∃ Q : MvPolynomial (ι ⊕ β) ℤ, Q.totalDegree ≤ n ∧ mv_polynomial_coefficient_sum_abs Q ≤ n ^ n * mv_polynomial_coefficient_sum_abs H ∧
        aeval (Sum.elim z b) Q = 0 ∧ ∃ i, aeval (Sum.elim z b) (pderiv (Sum.inl i) Q) ≠ 0 := by
  induction n with
  | zero =>
    intro H total_coeff_degree hψ hw
    rcases nonvanishing_partial_derivative_or_specialization b z H hψ hw with hex | ⟨i, hψ', -⟩
    · exact ⟨H, total_coeff_degree, by simp, hw, hex⟩
    · exfalso
      have kernel_nonzero : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have := pderiv_total_degree_bound_pderiv_degree_vanishing H _ kernel_nonzero
      omega
  | succ n ih =>
    intro H total_coeff_degree hψ hw
    rcases nonvanishing_partial_derivative_or_specialization b z H hψ hw with hex | ⟨i, hψ', hw'⟩
    · exact ⟨H, total_coeff_degree, le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.succ_pos n)), hw, hex⟩
    · have kernel_nonzero : pderiv (Sum.inl i) H ≠ 0 := fun h0 => hψ' (by rw [h0, map_zero])
      have hlt := pderiv_total_degree_bound_pderiv_degree_vanishing H _ kernel_nonzero
      obtain ⟨Q, hq_exists, h_intro_37, h_lies_over, hQi⟩ := ih _ (by omega) hψ' hw'
      refine ⟨Q, hq_exists.trans (Nat.le_succ n), ?_, h_lies_over, hQi⟩
      calc mv_polynomial_coefficient_sum_abs Q ≤ n ^ n * mv_polynomial_coefficient_sum_abs (pderiv (Sum.inl i) H) := h_intro_37
        _ ≤ n ^ n * ((n + 1) * mv_polynomial_coefficient_sum_abs H) := Nat.mul_le_mul_left _
            ((bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.max_coeff_pderiv_le H _).trans (Nat.mul_le_mul_right _ total_coeff_degree))
        _ ≤ (n + 1) ^ (n + 1) * mv_polynomial_coefficient_sum_abs H := by
            rw [← mul_assoc, pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) n))

theorem injective_rename_preserves_height {σ τ : Type} {φ : σ → τ} (hφ : Function.Injective φ) (Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename φ Q).support, ((rename φ Q).coeff a).natAbs = mv_polynomial_coefficient_sum_abs Q := by
  classical
  rw [support_rename_of_injective hφ, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hφ h]
  simp only [coeff_rename_mapDomain φ hφ]
  rfl

theorem algebraic_independence_over_adjoin_partial_derivatives_and_aeval_injectivity {K ι γ : Type} [Field K] [CharZero K] (c : γ → K) (z : ι → K) (B : Set K)
    (hc : ∀ j, IsAlgebraic (Algebra.adjoin ℚ B) (c j)) (hz : AlgebraicIndependent (Algebra.adjoin ℚ B) z) :
    AlgebraicIndependent (gen c) z := by
  rw [gen, IntermediateField.algebraicIndependent_adjoin_iff]
  have hS : AlgebraicIndependent (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K) z :=
    hz.subalgebraAlgebraicClosure
  have hle : Algebra.adjoin ℚ (Set.range c) ≤
      (Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K).restrictScalars ℚ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hc j
  rw [algebraicIndependent_iff] at hS ⊢
  intro p hp
  let φ : Algebra.adjoin ℚ (Set.range c) →+* Subalgebra.algebraicClosure (Algebra.adjoin ℚ B) K :=
    (Subalgebra.inclusion hle).toRingHom
  have hφ : Function.Injective φ := Subalgebra.inclusion_injective hle
  have h0 := hS (map φ p) (by rw [aeval_def, eval₂_map]; exact hp)
  exact map_injective φ hφ (by rw [h0, map_zero])

theorem lift_function_inequalities {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (2 * g) ≤ G' g ∧ G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ 2 ^ G' g := by
  obtain ⟨⟨hmono, size_bound_2⟩, hlift⟩ := hL
  have hsq : ∀ x, (x + 2) ^ 2 ≤ G x := fun x =>
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ x + 2)).trans (size_bound_2 x)
  have fiber_product_construction : ∀ x, x ≤ G x := fun x => le_trans (by nlinarith) (hsq x)
  have h3 : G^[3] g ≤ G' g := by
    refine le_trans ?_ (hlift g)
    rw [show 99 = 3 + 96 from rfl, Function.iterate_add_apply]
    exact (hmono.iterate 3) (Function.id_le_iterate_of_id_le fiber_product_construction 96 g)
  have he : G (G (2 * g)) ≤ G^[3] g := hmono (hmono (le_trans (by nlinarith) (hsq g)))
  have hee : G (2 * g) * G (2 * g) + G (2 * g) ≤ G (G (2 * g)) := le_trans (by nlinarith) (hsq _)
  refine ⟨(fiber_product_construction _).trans (he.trans h3), ?_⟩
  calc G (2 * g) ^ G (2 * g) * 2 ^ G (2 * g) ≤ (2 ^ G (2 * g)) ^ G (2 * g) * 2 ^ G (2 * g) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (G (2 * g) * G (2 * g) + G (2 * g)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right two_pos (hee.trans (he.trans h3))

end exists_nonzero_deriv_poly

open exists_nonzero_deriv_poly in
theorem main_result_4 : lift_preserves_prop_c_bounded_complexity_framework := by
  intro G G' hL hD E g γ ι _ _ c z hc hz not_indep_x
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range c)
  obtain ⟨h_basis_2, bound_witness, h_is_basis⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have : Finite B := ((Set.finite_range c).subset bound_witness).to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  choose f hf using fun a : B => bound_witness a.2
  have hfinj : Function.Injective f := fun a a' h => Subtype.ext (by rw [← hf a, ← hf a', h])
  have hb : AlgebraicIndependent ℚ (Subtype.val : B → E.K) := h_basis_2
  have not_algebraic_indep : ¬ AlgebraicIndependent ℚ (Sum.elim z (Subtype.val : B → E.K)) := by
    intro hw
    rw [AlgebraicIndependent.sumElim_iff, Subtype.range_coe] at hw
    exact not_indep_x (algebraic_independence_over_adjoin_partial_derivatives_and_aeval_injectivity c z B (fun j => h_is_basis _ ⟨j, rfl⟩) hw.2)
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (2 * g) (Sum.elim z (Subtype.val : B → E.K)) := by
    refine ⟨by have := hz.1; omega, ?_, fun l => ?_⟩
    · rw [Fintype.card_sum]
      have := Fintype.card_le_of_injective (α := {x // x ∈ B}) f hfinj
      have := hz.2.1
      have := hc.2.1
      omega
    · rcases l with i | a
      · exact approximation_monotone_in_degree_approximation_ring_operations (by omega) (hz.2.2 i)
      · show bounded_dependence_with_constant _ _ (a : E.K)
        rw [← hf a]
        exact approximation_monotone_in_degree_approximation_ring_operations (by omega) (hc.2.2 (f a))
  obtain ⟨H, h_alg_indep_apply, h_second_component_10, split_factor⟩ := hD E (2 * g) (ι ⊕ B) _ weighted_monomial_function not_algebraic_indep
  have hψ : (aeval (Sum.elim X (C ∘ (Subtype.val : B → E.K))) H : MvPolynomial ι E.K) ≠ 0 := fun h0 =>
    h_alg_indep_apply (aeval_injective_for_algebraically_independent_partial_derivatives_and_aeval_injectivity _ hb (h0.trans (map_zero _).symm))
  obtain ⟨Q, hq_exists, h_intro_37, h_lies_over, i, hQi⟩ := nonzero_poly_has_nonzero_pderiv _ z _ H h_second_component_10.1 hψ split_factor
  set φ : ι ⊕ B → γ ⊕ ι := Sum.elim Sum.inr (Sum.inl ∘ f) with phi_def
  have hφ : Function.Injective φ :=
    Sum.inr_injective.sumElim (Sum.inl_injective.comp hfinj) fun _ _ => Sum.inr_ne_inl
  have hcomp : Sum.elim c z ∘ φ = Sum.elim z (Subtype.val : B → E.K) := by
    funext v
    cases v <;> simp [φ, hf]
  obtain ⟨total_coeff_degree, hnorm⟩ := lift_function_inequalities hL g
  refine ⟨rename φ Q, ⟨(totalDegree_rename_le φ Q).trans (hq_exists.trans total_coeff_degree), ?_⟩, ?_, i, ?_⟩
  · rw [injective_rename_preserves_height hφ]
    exact h_intro_37.trans ((Nat.mul_le_mul_left _ h_second_component_10.2).trans hnorm)
  · rw [aeval_rename, hcomp]
    exact h_lies_over
  · rw [show (Sum.inr i : γ ⊕ ι) = φ (Sum.inl i) from rfl, pderiv_rename hφ, aeval_rename, hcomp]
    exact hQi

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
