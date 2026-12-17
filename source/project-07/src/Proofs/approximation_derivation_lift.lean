module
public import Proofs.derivation_extension_bounds
public import Proofs.fast_growing_iterate_bounds
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field MvPolynomial

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

private theorem aeval_option_decompose_approximation_derivation_extension {γ K : Type} [CommRing K] (c : Option γ → K) (P : MvPolynomial (Option γ) ℤ) :
    aeval c P = ((optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom).eval (c none) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem poly_eval_factored_form {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : Polynomial K) (x : K)
    (S : Finset K) (hS : p.roots.toFinset ⊆ S) :
    p.eval x = p.leadingCoeff * ∏ b ∈ S, (x - b) ^ p.roots.count b := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_multiset_map_count p.roots (fun b => x - b)]
  congr 1
  refine Finset.prod_subset hS fun b _ hb => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hb
  simp [hb]

theorem lift_preserves_factorization_transcendental : lift_preserves_property_e_approximation_derivation_extension := by
  intro G G' hL hS hR E _ g γ _ c f hc hf rational_in_zmultiples_implies_zero bilinear_form_sub_left
  classical
  have hG := hL.1
  obtain ⟨h_extra_19, h_intro_var_28, -, -, hQ, -⟩ := hS
  obtain ⟨A, B, hA, hB, h_b_stable, hAB⟩ := hQ E g (Option γ) c f hc bilinear_form_sub_left hf
  set L := gen (c ∘ some)
  let ψ : MvPolynomial γ ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun i => ⟨c (some i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hψ : ∀ q, algebraMap L E.K (ψ q) = aeval (c ∘ some) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C n => simp [ψ]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [ψ]
  have hw : ∀ l, bounded_dependence_with_constant (G g) E.y ((c ∘ some) l) := fun l => approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup g).le (hc.2.2 (some l))
  have key : ∀ P : MvPolynomial (Option γ) ℤ, main_estimates_and_descent (G g) P → aeval c P ≠ 0 →
      ∃ p : Polynomial E.K, p.eval (c none) = aeval c P ∧ p ≠ 0 ∧ p.natDegree ≤ G g ∧
        bounded_dependence_with_constant (G (G g)) E.y p.leadingCoeff ∧ p.leadingCoeff ∈ L ∧
        ∀ b ∈ p.roots, bounded_dependence_with_constant (G (G (G g))) E.y b ∧ IsAlgebraic L b := by
    intro P hP hP0
    have hPb := polynomial_l1_norm_height.gheight_optionEquivLeft hP
    set q := (optionEquivLeft ℤ γ P).map ψ
    have is_unit_preserved_under_ring_map : q.map (algebraMap L E.K) = (optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext hψ
    have hcoeff : ∀ k, (q.map (algebraMap L E.K)).coeff k = aeval (c ∘ some) ((optionEquivLeft ℤ γ P).coeff k) := by
      intro k
      rw [is_unit_preserved_under_ring_map, Polynomial.coeff_map]
      rfl
    have hsize : ∀ k, bounded_dependence_with_constant (G (G g)) E.y ((q.map (algebraMap L E.K)).coeff k) := by
      intro k
      refine (h_intro_var_28 E (G g) γ).1 (c ∘ some) _ hw ⟨_, 1, hPb.2 k, ?_, by simp, by rw [hcoeff]; simp⟩
      simpa using polynomial_l1_norm_height.int_coeff_bounded (σ := γ) (g := G g) (m := 1) (by simp [Nat.one_le_two_pow])
    have homogeneous_form_eval_diophantine_approximation_main_2 : (q.map (algebraMap L E.K)).eval (c none) = aeval c P := by
      rw [is_unit_preserved_under_ring_map, aeval_option_decompose_approximation_derivation_extension]
    have hp0 : q.map (algebraMap L E.K) ≠ 0 := fun h => hP0 (by rw [← homogeneous_form_eval_diophantine_approximation_main_2, h, Polynomial.eval_zero])
    have total_coeff_degree : (q.map (algebraMap L E.K)).natDegree ≤ G g :=
      (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_map_le.trans hPb.1)
    refine ⟨q.map (algebraMap L E.K), homogeneous_form_eval_diophantine_approximation_main_2, hp0, total_coeff_degree, hsize _, ?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
      exact (q.coeff _).2
    · have bounded_integral_power_and_root := (Polynomial.mem_roots hp0).1 hb
      exact hR E (G (G g)) _ b (hc.1.trans ((hG.lower_tail_sup g).le.trans (hG.lower_tail_sup _).le)) hp0
        (total_coeff_degree.trans (hG.lower_tail_sup _).le) hsize bounded_integral_power_and_root
    · refine ⟨q, fun h => hp0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hp0).1 hb
  have h_result_3 : aeval c A ≠ 0 := by rw [← hAB]; exact mul_ne_zero h_b_stable rational_in_zmultiples_implies_zero
  obtain ⟨analytic_apply_shift, eval_general, h_eval_shift, dA, lambda_slope, h_analytic_component, valuation_module⟩ := key A hA h_result_3
  obtain ⟨pB, mv_eval_with_integer_and_ring_vars, integral_closure_subset_bot_proof, d_a_param, h_lin_indep_4, key_decomposition, growth_factor_expr⟩ := key B hB h_b_stable
  set x := c none
  set R := analytic_apply_shift.roots.toFinset ∪ pB.roots.toFinset
  have kernel_nonzero : ∀ b ∈ R, x - b ≠ 0 := by
    intro b hb h
    rw [sub_eq_zero] at h
    rcases Finset.mem_union.1 hb with hb | hb
    · have bounded_integral_power_and_root := (Polynomial.mem_roots h_eval_shift).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, eval_general] at bounded_integral_power_and_root
      exact h_result_3 bounded_integral_power_and_root
    · have bounded_integral_power_and_root := (Polynomial.mem_roots integral_closure_subset_bot_proof).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, mv_eval_with_integer_and_ring_vars] at bounded_integral_power_and_root
      exact h_b_stable bounded_integral_power_and_root
  have h_factorization_8 : ∀ p : Polynomial E.K, p.natDegree ≤ G g → ∀ b, p.roots.count b ≤ G g := fun p hp b =>
    (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans hp)
  have hcard : ∀ p : Polynomial E.K, p.natDegree ≤ G g → p.roots.toFinset.card ≤ G g := fun p hp =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp)
  refine ⟨analytic_apply_shift.leadingCoeff * pB.leadingCoeff⁻¹, R, fun b => (analytic_apply_shift.roots.count b : ℤ) - pB.roots.count b, ?_,
    ⟨?_, fun b hb => ?_⟩, ?_, ?_, fun b hb => ⟨?_, ?_⟩⟩
  · have hf' : f = aeval c A / aeval c B := eq_div_of_mul_eq h_b_stable (by rw [mul_comm]; exact hAB)
    rw [hf', ← eval_general, ← mv_eval_with_integer_and_ring_vars, poly_eval_factored_form analytic_apply_shift x R Finset.subset_union_left,
      poly_eval_factored_form pB x R Finset.subset_union_right, mul_div_mul_comm, div_eq_mul_inv analytic_apply_shift.leadingCoeff,
      ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [zpow_sub₀ (kernel_nonzero b hb), zpow_natCast, zpow_natCast]
  · calc R.card ≤ analytic_apply_shift.roots.toFinset.card + pB.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ G g + G g := add_le_add (hcard analytic_apply_shift dA) (hcard pB d_a_param)
      _ ≤ G' g := hL.le (hG.c_plus_8_le_C (i := 1) le_rfl le_rfl) (by norm_num)
  · have log_height_upper_bound_height_bounds_and_monotonicity : bounded_dependence_with_constant (G (G (G g))) E.y b := by
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (valuation_module b (Multiset.mem_toFinset.1 hb)).1
      · exact (growth_factor_expr b (Multiset.mem_toFinset.1 hb)).1
    exact approximation_monotone_in_degree_approximation_ring_operations (hL.le (i := 3) le_rfl (by norm_num)) log_height_upper_bound_height_bounds_and_monotonicity
  · have hinv := (h_extra_19 E _ _ _ h_lin_indep_4 h_lin_indep_4).2.2.2.1
    have hlead := approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup _).le lambda_slope
    exact approximation_monotone_in_degree_approximation_ring_operations (hL.le (i := 4) le_rfl (by norm_num)) (h_extra_19 E _ _ _ hlead hinv).2.1
  · exact isAlgebraic_algebraMap (⟨_, mul_mem h_analytic_component (inv_mem key_decomposition)⟩ : L)
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact (valuation_module b (Multiset.mem_toFinset.1 hb)).2
    · exact (growth_factor_expr b (Multiset.mem_toFinset.1 hb)).2
  · have h1 := h_factorization_8 analytic_apply_shift dA b
    have h2 := h_factorization_8 pB d_a_param b
    have h3 : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
    simp only
    omega

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
