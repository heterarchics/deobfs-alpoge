import Mathlib
import Proofs.gamma_transform_vanishing
import Proofs.frechet_derivative_ideal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I

open scoped MatrixGroups

namespace cross_product_quadratic_form_action

theorem prop_on_basis_implies_all (P : (Fin 3 → ℚ) → Prop) (bound_add_diophantine_approximation_bounds_7 : ∀ p q, P p → P q → P (p + q))
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (t : ℚ) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact bound_add_diophantine_approximation_bounds_7 _ _ (bound_add_diophantine_approximation_bounds_7 _ _ (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ h0) (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ h1)) (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ h2)

theorem cross_product_zero_left_cross_product_brilinear_form (p : Fin 3 → ℚ) : commutator_x p 0 = 0 := by
  ext j; fin_cases j <;> simp [commutator_x]

theorem cross_product_zero_right_cross_product_brilinear_form (p : Fin 3 → ℚ) : commutator_x 0 p = 0 := by
  ext j; fin_cases j <;> simp [commutator_x]

theorem cross_product_e1_e2_cross_product_quadratic_form_action_2 : commutator_x ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [commutator_x]

theorem half_cross_product_e1_e3 : (1 / 2 : ℚ) • commutator_x ![1, 0, 0] ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [commutator_x]

theorem neg_cross_product_e3_e2 : (-1 : ℚ) • commutator_x ![0, 0, 1] ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [commutator_x]

theorem neg_half_cross_product_e3_e1 : (-1 / 2 : ℚ) • commutator_x ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [commutator_x]

theorem prop_with_cross_product_implies_all (P : (Fin 3 → ℚ) → Prop) (bound_add_diophantine_approximation_bounds_7 : ∀ p q, P p → P q → P (p + q))
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (t : ℚ) p, P p → P (t • p)) (commutator_in_r : ∀ r p, P p → P (commutator_x r p)) (p : Fin 3 → ℚ)
    (hp : P p) (kernel_nonzero : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply kernel_nonzero; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : ℚ) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ hp
      · have e : ((p 1)⁻¹ : ℚ) • commutator_x ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [commutator_x, h1, h2]
        rw [← e]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (commutator_in_r _ _ hp)
    · have e : ((2 * p 2)⁻¹ : ℚ) • commutator_x ![1, 0, 0] (commutator_x ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [commutator_x]; field_simp
      rw [← e]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (commutator_in_r _ _ (commutator_in_r _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← neg_half_cross_product_e3_e1]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (commutator_in_r _ _ he0)
  have e2_intertwining : P ![0, 0, 1] := by
    rw [← neg_cross_product_e3_e2]; exact aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (commutator_in_r _ _ he1)
  exact prop_on_basis_implies_all P bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence he0 he1 e2_intertwining

theorem no_proper_invariant_submodule_via_first_proof : no_proper_invariant_submodule_theta_vanishing_modular_invariance := by
  intro J left_kernel_of_one_minus_eps kernel_nonzero
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  rw [eq_top_iff]
  intro q _
  exact prop_with_cross_product_implies_all (· ∈ J) (fun _ _ => J.add_mem) (fun t _ h => J.smul_mem t h) left_kernel_of_one_minus_eps p hp hp0 q

end cross_product_quadratic_form_action

theorem no_proper_invariant_submodule_via_alternative_proof : no_proper_invariant_submodule_theta_vanishing_modular_invariance := cross_product_quadratic_form_action.no_proper_invariant_submodule_via_first_proof

end abc_analytic_foundation.I

namespace abc_analytic_foundation.I

open scoped MatrixGroups

namespace cross_product_quadratic_form_action

theorem pderiv_degree_drops_cross_product_quadratic_form_action {σ : Type} (b : σ) (Q : MvPolynomial σ ℂ) (h : MvPolynomial.pderiv b Q ≠ 0) :
    (MvPolynomial.pderiv b Q).totalDegree < Q.totalDegree := by
  classical
  have hsup : ∀ m ∈ (MvPolynomial.pderiv b Q).support,
      (m.sum fun _ e => e) + 1 ≤ Q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single b 1 ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hm
      rw [h0, zero_mul]
    have := MvPolynomial.le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have h1 : 1 ≤ Q.totalDegree :=
    le_trans (Nat.le_add_left 1 _) (hsup m (MvPolynomial.mem_support_iff.mpr hm))
  have h2 : (MvPolynomial.pderiv b Q).totalDegree ≤ Q.totalDegree - 1 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m' hm'
    have := hsup m' hm'
    unfold MvPolynomial.totalDegree at this
    omega
  omega

theorem all_pderivs_zero_implies_constant_cross_product_quadratic_form_action {σ : Type} (Q : MvPolynomial σ ℂ)
    (h : ∀ b, MvPolynomial.pderiv b Q = 0) : Q = MvPolynomial.C (Q.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨b, hb⟩ : ∃ b, m b ≠ 0 := by
      by_contra hh
      apply hm
      ext x
      by_contra hx
      exact hh ⟨x, fun h0 => hx (by rw [h0]; rfl)⟩
    have hle : Finsupp.single b 1 ≤ m := by
      intro x
      by_cases hx : x = b
      · subst hx; simp only [Finsupp.single_eq_same]; omega
      · simp [Ne.symm hx]
    have e := MvPolynomial.coeff_pderiv (i := b) Q (m - Finsupp.single b 1)
    rw [h b, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (Nat.cast_add_one_ne_zero _)

theorem derivation_closed_ideal_is_zero {σ : Type} (I : Set (MvPolynomial σ ℂ))
    (hd : ∀ Q ∈ I, ∀ b, MvPolynomial.pderiv b Q ∈ I)
    (hc : ∀ c : ℂ, MvPolynomial.C c ∈ I → c = 0) : ∀ Q ∈ I, Q = 0 := by
  intro Q
  induction total_coeff_degree : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    intro hQ
    have hp : ∀ b, MvPolynomial.pderiv b Q = 0 := by
      intro b
      by_contra kernel_nonzero
      exact kernel_nonzero (ih _ (total_coeff_degree ▸ pderiv_degree_drops_cross_product_quadratic_form_action b Q kernel_nonzero) _ rfl (hd Q hQ b))
    have e := all_pderivs_zero_implies_constant_cross_product_quadratic_form_action Q hp
    have hQ' : MvPolynomial.C (Q.coeff 0) ∈ I := e ▸ hQ
    rw [e, hc _ hQ', map_zero]

theorem from_cross_product_quadratic_form_action (b_norm_bound : subalgebra_closure_property) : independence_from_surjectivity := by
  intro n X hsurj hN
  classical
  obtain ⟨h0, bound_add_diophantine_approximation_bounds_7, aeval_scaling_homogeneous_norm_and_integral_dependence, diophantine_bound_2⟩ := b_norm_bound n X.α0 X.S0
  have valuation_data_from_singletons : ∀ a b : X.S0, a ≠ b → ∀ p, ∃ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ a = 0 ∧ ξ b = p := by
    intro a b hab
    obtain ⟨h_k_witness_3, xi_ne_zero, h_distinct_image, h_remainder_11⟩ := hN a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    have eval_zero_3 : h_k_witness_3 a = 0 := h_distinct_image
    have b_ne_zero_2 : h_k_witness_3 b ≠ 0 := h_remainder_11
    refine prop_with_cross_product_implies_all (fun q => ∃ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ a = 0 ∧ ξ b = q) ?_ ?_ ?_ (h_k_witness_3 b)
      ⟨h_k_witness_3, xi_ne_zero, eval_zero_3, rfl⟩ b_ne_zero_2
    · rintro p q ⟨ξ, hξ, ha, hb⟩ ⟨index_map_2, neg_varpi_le_xi, ha', hb'⟩
      exact ⟨ξ + index_map_2, bound_add_diophantine_approximation_bounds_7 _ hξ _ neg_varpi_le_xi, by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨ξ, hξ, ha, hb⟩
      exact ⟨t • ξ, aeval_scaling_homogeneous_norm_and_integral_dependence t _ hξ, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨ξ, hξ, ha, hb⟩
      obtain ⟨η, hη, h_weight_bounded⟩ := hsurj b.1 b.2 r
      have eta_eq_r : η b = r := h_weight_bounded
      refine ⟨pointwise_cross_product_derivation_bracket_main_results η ξ, diophantine_bound_2 _ hη _ hξ, ?_, ?_⟩
      · simp only [pointwise_cross_product_derivation_bracket_main_results, ha, cross_product_zero_left_cross_product_brilinear_form]
      · simp only [pointwise_cross_product_derivation_bracket_main_results, hb, eta_eq_r]
  have step_at : ∀ (A : Finset X.S0) (b : X.S0), b ∉ A → ∀ p, ∃ ξ ∈ lie_algebra_subspace X.α0 X.S0,
      ξ b = p ∧ ∀ a ∈ A, ξ a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨ξ, hξ, h⟩ := hsurj b.1 b.2 p
      exact ⟨ξ, hξ, h, by simp⟩
    | @insert a A h_succ_le_pow_two ih =>
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
      have bound_le_t : b ∉ A := fun h => hb (Finset.mem_insert_of_mem h)
      have key : ∀ r s, ∃ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ b = commutator_x r s ∧ ∀ x ∈ insert a A, ξ x = 0 := by
        intro r s
        obtain ⟨η, hη, h_weight_bounded, h_trace_eq_2⟩ := ih b bound_le_t r
        obtain ⟨ζ, hζ, diophantine_homogeneity, h_transitive⟩ := valuation_data_from_singletons a b (Ne.symm hba) s
        refine ⟨pointwise_cross_product_derivation_bracket_main_results η ζ, diophantine_bound_2 _ hη _ hζ, by simp only [pointwise_cross_product_derivation_bracket_main_results, h_weight_bounded, h_transitive], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [pointwise_cross_product_derivation_bracket_main_results, diophantine_homogeneity, cross_product_zero_left_cross_product_brilinear_form]
        · simp only [pointwise_cross_product_derivation_bracket_main_results, h_trace_eq_2 x hx, cross_product_zero_right_cross_product_brilinear_form]
      refine prop_on_basis_implies_all (fun q => ∃ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ b = q ∧ ∀ x ∈ insert a A, ξ x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨ξ, hξ, hb1, hb2⟩ ⟨index_map_2, neg_varpi_le_xi, h_eq_5, hb2'⟩
        exact ⟨ξ + index_map_2, bound_add_diophantine_approximation_bounds_7 _ hξ _ neg_varpi_le_xi, by simp [hb1, h_eq_5],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨ξ, hξ, hb1, hb2⟩
        exact ⟨t • ξ, aeval_scaling_homogeneous_norm_and_integral_dependence t _ hξ, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨ξ, hξ, hb1.trans cross_product_e1_e2_cross_product_quadratic_form_action_2, hb2⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : ℚ) • ξ, aeval_scaling_homogeneous_norm_and_integral_dependence _ _ hξ, by rw [Pi.smul_apply, hb1, half_cross_product_e1_e3],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : ℚ) • ξ, aeval_scaling_homogeneous_norm_and_integral_dependence _ _ hξ, by rw [Pi.smul_apply, hb1, neg_cross_product_e3_e2],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  have homogeneous_poly_deriv_at_zero : ∀ b : X.S0, ∃ ξ ∈ lie_algebra_subspace X.α0 X.S0, shift_deriv ξ = MvPolynomial.pderiv b := by
    intro b
    obtain ⟨ξ, hξ, hb, hz⟩ := step_at (Finset.univ.erase b) b (by simp) ![1, 0, 0]
    refine ⟨ξ, hξ, ?_⟩
    apply MvPolynomial.derivation_ext
    intro x
    rw [shift_deriv, MvPolynomial.mkDerivation_X]
    by_cases hx : x = b
    · subst hx
      rw [hb, MvPolynomial.pderiv_X_self]
      simp [to_mv_polynomial_single_var]
    · rw [hz x (by simp [hx]), MvPolynomial.pderiv_X_of_ne hx]
      simp [to_mv_polynomial_single_var]
  have hd : ∀ Q ∈ ideal_of_variety X.α0 X.S0, ∀ b, MvPolynomial.pderiv b Q ∈ ideal_of_variety X.α0 X.S0 := by
    intro Q hQ b
    obtain ⟨ξ, hξ, he⟩ := homogeneous_poly_deriv_at_zero b
    rw [← he]
    exact hξ Q hQ
  have hc : ∀ c : ℂ, MvPolynomial.C c ∈ ideal_of_variety X.α0 X.S0 → c = 0 := by
    intro c hc
    have := hc Complex.I (by show (0 : ℝ) < Complex.I.im; simp)
    simpa using this
  intro Q hQ
  exact derivation_closed_ideal_is_zero _ hd hc Q hQ

theorem linear_dependence_via_isomorphism_from_subalgebra_closure (b_norm_bound : subalgebra_closure_property) : linear_dependence_via_isomorphism := by
  intro n X hsurj i hi k hk _ existence_of_differentiable_determinant_function
  classical
  obtain ⟨_, bound_add_diophantine_approximation_bounds_7, aeval_scaling_homogeneous_norm_and_integral_dependence, diophantine_bound_2⟩ := b_norm_bound n X.α0 X.S0
  have hsub : ∀ ξ ∈ lie_algebra_subspace X.α0 X.S0, ∀ index_map_2 ∈ lie_algebra_subspace X.α0 X.S0, ξ - index_map_2 ∈ lie_algebra_subspace X.α0 X.S0 := by
    intro ξ hξ index_map_2 neg_varpi_le_xi
    have := bound_add_diophantine_approximation_bounds_7 ξ hξ _ (aeval_scaling_homogeneous_norm_and_integral_dependence (-1) index_map_2 neg_varpi_le_xi)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  choose F hFg hFi using fun p => hsurj i hi p
  have key : ∀ ξ ∈ lie_algebra_subspace X.α0 X.S0, F (ξ ⟨i, hi⟩) ⟨k, hk⟩ = ξ ⟨k, hk⟩ := by
    intro ξ hξ
    have hd := hsub _ (hFg (ξ ⟨i, hi⟩)) ξ hξ
    have := existence_of_differentiable_determinant_function _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun p => F p ⟨k, hk⟩
      map_add' := fun p q => by
        have := key _ (bound_add_diophantine_approximation_bounds_7 _ (hFg p) _ (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (aeval_scaling_homogeneous_norm_and_integral_dependence t _ (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p ⟨k, hk⟩ := fun _ => rfl
  have h_surjective_4 : Function.Surjective L := by
    intro q
    obtain ⟨ξ, hξ, h_surj_witness⟩ := hsurj k hk q
    exact ⟨ξ ⟨i, hi⟩, by rw [hL, key ξ hξ, h_surj_witness]⟩
  have h_injective_7 : Function.Injective L := LinearMap.injective_iff_surjective.mpr h_surjective_4
  have hbij : Function.Bijective L := ⟨h_injective_7, h_surjective_4⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p r => ?_, fun ξ hξ => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (diophantine_bound_2 _ (hFg p) _ (hFg r))
    simp only [pointwise_cross_product_derivation_bracket_main_results, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key ξ hξ).symm

end cross_product_quadratic_form_action

theorem independence_from_surjectivity_exists : independence_from_surjectivity := cross_product_quadratic_form_action.from_cross_product_quadratic_form_action ideal_property

theorem linear_dependence_via_isomorphism_exists : linear_dependence_via_isomorphism := cross_product_quadratic_form_action.linear_dependence_via_isomorphism_from_subalgebra_closure ideal_property

end abc_analytic_foundation.I
