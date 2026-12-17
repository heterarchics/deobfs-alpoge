import Mathlib
import Proofs.variety_coordinate_decomposition
import Proofs.exponential_analytic_properties
import Proofs.discriminant_cusp_form
import Proofs.modular_form_representation
import Proofs.sl2_matrix_divisibility

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.E.iterated_derivative_bounds

open Metric

noncomputable section

theorem upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane : IsOpen bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const Complex.continuous_im

theorem upper_half_plane_is_preconnected_analytic_germ_fundamentals : IsPreconnected bounded_coefficient_condition_bounded_growth_radical := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem imaginary_unit_in : Complex.I ∈ bounded_coefficient_condition_bounded_growth_radical := by
  show (0 : ℝ) < Complex.I.im
  simp

theorem indep_empty_set {n : ℕ} (P : analytic_data_structure n) : Indep P ∅ := by
  intro Q hQ
  have : IsEmpty (↥(∅ : Finset (Fin n))) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  have h0 := hQ Complex.I imaginary_unit_in
  rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
  rw [MvPolynomial.eval_C] at h0
  rw [h0, map_zero]

def min_gap_nnreal {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) : MvPolynomial (Fin n) ℂ :=
  Φ.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k)) (MvPolynomial.X i)

theorem eval_eval_substitution {n : ℕ} (a : Polynomial ℂ) (k : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X k) a) = a.eval (x k) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m c => simp [Polynomial.eval₂_monomial]

theorem eval_compose_polynomial_eval {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (min_gap_nnreal Φ k i) = Polynomial.evalEval (x k) (x i) Φ := by
  unfold min_gap_nnreal
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m a =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, eval_eval_substitution]

def linear_combination_of_evaluations {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) K :=
  ∑ m ∈ Ψ.support, MvPolynomial.monomial m (ℓ (Ψ.coeff m))

theorem eval_commutes_with_dual_map {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) (z : Fin n → K) :
    MvPolynomial.eval z (linear_combination_of_evaluations ℓ Ψ) = ℓ (MvPolynomial.eval (toC z) Ψ) := by
  rw [MvPolynomial.eval_eq' (toC z) Ψ]
  unfold linear_combination_of_evaluations
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have h : (∏ j, toC z j ^ m j) = algebraMap K ℂ (∏ j, z j ^ m j) := by
    simp [toC, map_prod, map_pow]
  have h2 : Ψ.coeff m * algebraMap K ℂ (∏ j, z j ^ m j) = (∏ j, z j ^ m j) • Ψ.coeff m := by
    rw [Algebra.smul_def, mul_comm]
  rw [h, h2, map_smul, smul_eq_mul, mul_comm]

theorem aeval_eq_algebraMap_eval {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K)
    (F : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (toC y) F = algebraMap K ℂ (MvPolynomial.eval y F) := by
  unfold toC
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem imaginary_unit_in_range_of_alg_closed (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Complex.I ∈ Set.range (algebraMap K ℂ) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  have h : (algebraMap K ℂ t) ^ 2 = -1 := by rw [← map_pow, ht, map_neg, map_one]
  have h2 : (algebraMap K ℂ t - Complex.I) * (algebraMap K ℂ t + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨t, sub_eq_zero.1 h3⟩
  · refine ⟨-t, ?_⟩
    rw [map_neg]
    linear_combination -h3

theorem range_algebra_map_dense (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Dense (Set.range (algebraMap K ℂ)) := by
  obtain ⟨ι, hι⟩ := imaginary_unit_in_range_of_alg_closed K
  let g : ℝ × ℝ → ℂ := fun r => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hgs : Function.Surjective g := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hq : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hd : DenseRange (g ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := hgs.denseRange.comp hq hg
  apply Dense.mono _ hd
  rintro _ ⟨q, rfl⟩
  refine ⟨(q.1 : K) + (q.2 : K) * ι, ?_⟩
  simp [g, map_add, map_mul, map_ratCast, hι]

theorem open_infinite_meets_dense_infinite {W D : Set ℂ} (hW : IsOpen W) (hinf : W.Infinite) (hD : Dense D) :
    (W ∩ D).Infinite := by
  intro hfin
  rcases (W \ (W ∩ D)).eq_empty_or_nonempty with h | h
  · exact hinf (hfin.subset (Set.sdiff_eq_empty.1 h))
  · obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (hW.sdiff hfin.isClosed) h
    exact hx.2 ⟨hx.1, hxD⟩

theorem image_of_open_is_open (hJ1 : abc_analytic_foundation.P.galois_sum_bound) (hJ2 : abc_analytic_foundation.P.s_unit_equation_bound) : ∀ s ⊆ bounded_coefficient_condition_bounded_growth_radical, IsOpen s → IsOpen (upper_half_part '' s) := by
  have han : AnalyticOnNhd ℂ upper_half_part bounded_coefficient_condition_bounded_growth_radical := hJ1.1.1.analyticOnNhd upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane
  rcases han.is_constant_or_isOpen upper_half_plane_is_preconnected_analytic_germ_fundamentals with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := hJ2 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [j_invariant_coeq, hτ] at this
    simp at this
  · exact h

theorem jacobian_differentiable : Differentiable ℂ exp_decay_factor := fun _ =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I)).cexp)

theorem coordinate_map_image_open_and_infinite {n : ℕ} (hJ1 : abc_analytic_foundation.P.galois_sum_bound) (hJ2 : abc_analytic_foundation.P.s_unit_equation_bound) (C : step_function_structure_matrix_step_filtration_foundations n) (P : analytic_data_structure n)
    (hP : Over P C) (k : Fin n) (hk : k ∈ C.S) :
    IsOpen ((fun u => upper_half_part (P.β u k)) '' bounded_coefficient_condition_bounded_growth_radical) ∧ ((fun u => upper_half_part (P.β u k)) '' bounded_coefficient_condition_bounded_growth_radical).Infinite := by
  have h1 : DifferentiableOn ℂ (fun u : ℂ => (P.e k : ℂ) * u) bounded_coefficient_condition_bounded_growth_radical :=
    (differentiable_id.const_mul _).differentiableOn
  have h2 : DifferentiableOn ℂ (fun u => P.φ k (exp_decay_factor u)) bounded_coefficient_condition_bounded_growth_radical :=
    (P.diff k).comp jacobian_differentiable.differentiableOn
      (fun _ hu => abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.mobius_in_unit_ball hu)
  have hd : DifferentiableOn ℂ (fun u => P.β u k) bounded_coefficient_condition_bounded_growth_radical := h1.add h2
  rcases (hd.analyticOnNhd upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane).is_constant_or_isOpen upper_half_plane_is_preconnected_analytic_germ_fundamentals with
    ⟨w, hw⟩ | ho
  · exact absurd ⟨w, hw⟩ (hP.2.2 k hk)
  have hV : IsOpen ((fun u => P.β u k) '' bounded_coefficient_condition_bounded_growth_radical) := ho bounded_coefficient_condition_bounded_growth_radical subset_rfl upper_half_plane_is_open_polynomial_evaluation_and_upper_half_plane
  have hVs : (fun u => P.β u k) '' bounded_coefficient_condition_bounded_growth_radical ⊆ bounded_coefficient_condition_bounded_growth_radical := by
    rintro _ ⟨u, hu, rfl⟩
    exact abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu k
  have hVn : ((fun u => P.β u k) '' bounded_coefficient_condition_bounded_growth_radical).Nonempty := ⟨_, Complex.I, imaginary_unit_in, rfl⟩
  have heq : (fun u => upper_half_part (P.β u k)) '' bounded_coefficient_condition_bounded_growth_radical = upper_half_part '' ((fun u => P.β u k) '' bounded_coefficient_condition_bounded_growth_radical) :=
    (Set.image_image upper_half_part (fun u => P.β u k) bounded_coefficient_condition_bounded_growth_radical).symm
  rw [heq]
  exact ⟨image_of_open_is_open hJ1 hJ2 _ hVs hV, abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.j1_image_of_open_set_infinite hJ1 hV hVs hVn⟩

theorem index_type_constructor {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] {n : ℕ}
    (analytic_bound : abc_analytic_foundation.I.good_uniformization_hypotheses) (h_class_poly_exists : abc_analytic_foundation.J.class_polynomial_exists) (matrix_action_rel : abc_analytic_foundation.J.relation_from_matrix_action) (hJ1 : abc_analytic_foundation.P.galois_sum_bound) (hJ2 : abc_analytic_foundation.P.s_unit_equation_bound)
    (nonvanishing_comb_ext : finite_rational_points_property) (p : Ideal (MvPolynomial (Fin n) K)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) (T : Finset (Fin n))
    (h_contradiction : generic_coordinates T p) (C : step_function_structure_matrix_step_filtration_foundations n) (h_exists_20 : C.V = complex_affine_variety p) (P : analytic_data_structure n) (hP : Over P C) :
    Indep P (C.S ∩ T) := by
  classical
  rcases (C.S ∩ T).eq_empty_or_nonempty with h0 | kernel_nonzero
  · rw [h0]
    exact indep_empty_set P
  rcases analytic_bound n C P (C.S ∩ T) hP kernel_nonzero Finset.inter_subset_left with h | ⟨i, hi, k, hk, hik, g, hg⟩
  · exact h
  exfalso
  have h_mem_subring : i ∈ T := (Finset.mem_inter.1 hi).2
  have h_length_bound_4 : k ∈ T := (Finset.mem_inter.1 hk).2
  have h_local_property : k ∈ C.S := (Finset.mem_inter.1 hk).1
  obtain ⟨N, hrel⟩ : ∃ N : ℕ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, j_related_by_hecke N (upper_half_part (P.β u k)) (upper_half_part (P.β u i)) :=
    ⟨_, fun u hu => matrix_action_rel g _ _ (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu k) (hg u hu)⟩
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h0 =>
    no_hecke_zero _ _ (h0 ▸ hrel Complex.I imaginary_unit_in))
  obtain ⟨Φ, -, hΦ⟩ := h_class_poly_exists N hN
  obtain ⟨y, hy, hny⟩ := h_contradiction.2 k h_length_bound_4 i h_mem_subring N (Ne.symm hik)
  have hc0 : Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ ≠ 0 :=
    fun h => hny ((hΦ _ _).1 h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K ℂ,
      ℓ (Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ) ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hc0 ((Module.forall_dual_apply_eq_zero_iff K _).1 hc)
  have h_normalized_ratio : ∀ z : Fin n → K, MvPolynomial.eval z (linear_combination_of_evaluations ℓ (min_gap_nnreal Φ k i)) =
      ℓ (Polynomial.evalEval (algebraMap K ℂ (z k)) (algebraMap K ℂ (z i)) Φ) := by
    intro z
    rw [eval_commutes_with_dual_map, eval_compose_polynomial_eval]
    rfl
  have h_point_map_additive : linear_combination_of_evaluations ℓ (min_gap_nnreal Φ k i) ∉ p := fun h => hℓ (by rw [← h_normalized_ratio]; exact hy _ h)
  have hfin := (nonvanishing_comb_ext K n p hp hdim _ h_point_map_additive).1
  obtain ⟨h_is_open_w, h_surj_3⟩ := coordinate_map_image_open_and_infinite hJ1 hJ2 C P hP k h_local_property
  apply open_infinite_meets_dense_infinite h_is_open_w h_surj_3 (range_algebra_map_dense K)
  apply (hfin.image (fun x => x k)).subset
  rintro a ⟨⟨u, hu, rfl⟩, a', ha'⟩
  have hxV : componentwise_lift (P.β u) ∈ complex_affine_variety p := h_exists_20 ▸ hP.1 u hu
  have hnp : MvPolynomial.X k - MvPolynomial.C a' ∉ p := by
    intro hmem
    apply h_surj_3
    apply (Set.finite_singleton (algebraMap K ℂ a')).subset
    rintro b ⟨u', hu', rfl⟩
    have h3 := (h_exists_20 ▸ hP.1 u' hu' : componentwise_lift (P.β u') ∈ complex_affine_variety p) _ hmem
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h3
    exact h3
  have hx0 : componentwise_lift (P.β u) ∈ variety_with_polynomial_zero_set p (MvPolynomial.X k - MvPolynomial.C a') := by
    refine ⟨hxV, ?_⟩
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero]
    exact ha'.symm
  obtain ⟨y', -, hxy⟩ := (nonvanishing_comb_ext K n p hp hdim _ hnp).2 _ hx0
  refine ⟨componentwise_lift (P.β u), ⟨hxV, ?_⟩, rfl⟩
  have h1 : algebraMap K ℂ (y' k) = upper_half_part (P.β u k) := (congrFun hxy k).symm
  have h2 : algebraMap K ℂ (y' i) = upper_half_part (P.β u i) := (congrFun hxy i).symm
  rw [hxy, aeval_eq_algebraMap_eval, h_normalized_ratio, h1, h2, (hΦ _ _).2 (hrel u hu), map_zero, map_zero]

end

end abc_analytic_foundation.E.iterated_derivative_bounds

namespace abc_analytic_foundation.E

theorem lemma_chain_to_independence_holds : lemma_chain_to_independence := by
  intro analytic_bound h_class_poly_exists h_extra_47 _ hJ1 hJ2 nonvanishing_comb_ext K _ _ _ n p hp hdim T h_contradiction C h_exists_20 P hP
  exact iterated_derivative_bounds.index_type_constructor analytic_bound h_class_poly_exists h_extra_47.1 hJ1 hJ2 nonvanishing_comb_ext p hp hdim T h_contradiction C h_exists_20 P hP

theorem holds_independence_and_growth_bounds (analytic_bound : abc_analytic_foundation.I.good_uniformization_hypotheses) (nonvanishing_comb_ext : finite_rational_points_property) : grid_pair :=
  lemma_chain_to_independence_holds analytic_bound abc_analytic_foundation.J.j_invariant_class_polynomial_property_alt abc_analytic_foundation.J.smith_normal_form_main_result_d abc_analytic_foundation.J.hecke_relation_axioms_hold abc_analytic_foundation.J.bad_event_condition_holds
    abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 nonvanishing_comb_ext

end abc_analytic_foundation.E
