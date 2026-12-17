import Proofs.polynomial_vanishing_invariance
import Proofs.height_growth_bounds_2
set_option autoImplicit false
noncomputable section
namespace good_triples_height.H
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra Filter Topology
open MvPolynomial (aeval eval X)
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (local_section_membership_in_twisted algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport

theorem aeval_weighted_homogeneous_scaling_height_growth_bounds_2 {μ κ : Type} [Fintype μ] [Fintype κ] (a : μ → ℂ) (x : κ → ℂ) (s : ℂ) {F : MvPolynomial (μ ⊕ κ) ℤ} {k : ℕ}
    (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) :
    aeval (Sum.elim a (s • x)) F = s ^ k * aeval (Sum.elim a x) F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at this
  simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_zero, mul_one, Finset.sum_const_zero, zero_add] at this
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem int_to_rat_map_preserves_subharmonic {σ : Type} {P : MvPolynomial σ ℤ} {N : ℕ} (h : linear_recurrence_and_polynomial_bounds.integer_matrix_properties P N (2 ^ N)) :
    sqrt_trace_subharmonic N (MvPolynomial.map (Int.castRingHom ℚ) P) := ⟨2 ^ N * P, by rw [map_mul, map_pow, map_ofNat], fun t ρ h1 h2 => by
  rw [map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ρ h1 h2) (by positivity)⟩

theorem main_perturbation_stability (transfer_integral_closure : orbit_stabilizer_axioms) {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} (D : cell_lifting_data g r M 𝔲) {R : ℕ} (hR : growth_param_conditions R) (hD : parameter_size_constraints_complexity_degree_bounds D R) {μ : ℕ}
    (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)) (c₀ : optional_ordered_pair r → separating_model_data g M) (h_tower_exists : valuation_matrix_data R 𝒢) :
    ∃ e : Fin D.n → optional_ordered_pair r → ℤ, (∀ i, eigenvector_equation 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a, (∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : triplet_structure (g + r)) (S : triplet_structure r),
      Δ.IsSymm → delta_i Δ = 0 → S.IsSymm → local_section_membership_in_twisted 𝔲 (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) T →
      (∀ f : MvPolynomial (Fin μ ⊕ coefficient_sum_type g r M ⊕ Fin D.n) ℤ, linear_recurrence_and_polynomial_bounds.integer_matrix_properties f (iterated_power_tower_bounded_height_finiteness 2 R) (2 ^ iterated_power_tower_bounded_height_finiteness 2 R) →
        aeval (Sum.elim a (combined_gauge_map c₀ e T)) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (combined_gauge_map c₀ e (perturbed_matrix T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → optional_ordered_pair r → ℤ), (∀ χ, eigenvector_equation 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), combined_gauge_map c₀ e' (perturbed_matrix T Δ S s) j = combined_gauge_map c₀ e' T j := by
  classical
  rcases isEmpty_or_nonempty (Fin D.n) with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => h0.elim i, fun a T hT => absurd (Subsingleton.elim _ _) (D.model.ne T hT.1)⟩
  let b : Fin D.n → optional_ordered_pair r → ℕ := fun i o => ∑ c, D.α i (o, c)
  have dg : ∀ i, ∑ k, D.α i k ≤ R := fun i => Finsupp.degree_eq_sum (D.α i) ▸ hD.2.2.1 i
  have h_block_diag_support : ∀ i o, b i o ≤ R := fun i o => le_trans (by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := b i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) (dg i)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => ⟨?_, fun o => by have := h_block_diag_support i o; have := h_block_diag_support i₀ o; beta_reduce; omega⟩,
    fun a T hT kernel_nonzero Δ S h1 h2 h3 hN h𝒢 Y e' coroot_commutes_with_other_e j => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [quadratic_form_via_standard_basis, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have ac := perturbed_co_factorization (M := M) hT.1 h1 h2 h3
  have relation_monotone_zero_level : ∀ p : coefficient_sum_type g r M, Differentiable ℂ fun s => theta_series_lie_algebra.co M (perturbed_matrix T Δ S s) p := fun ⟨o, c⟩ => by
    simp only [fun s => (ac s).2 o c]
    exact (differentiable_ultrametric_germ_davenport hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  have h_exp_conj_bounds : ∀ (T : triplet_structure (g + r)) i, D.θ T i = ∏ k, theta_series_lie_algebra.co M T k ^ D.α i k := fun T i =>
    Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have integral_element_in_V_integral_coefficients_and_valuation_membership : ∀ F ∈ 𝒢, ∀ s, aeval (Sum.elim a (D.θ (perturbed_matrix T Δ S s))) F = 0 := by
    intro F hF
    obtain ⟨p2, k, p1⟩ := h_tower_exists F hF
    let G : Fin μ ⊕ Fin D.n → MvPolynomial (Fin μ ⊕ coefficient_sum_type g r M ⊕ Fin D.n) ℤ :=
      Sum.elim (fun i => X (.inl i)) fun i => (∏ k, X (.inr (.inl k)) ^ D.α i k) * X (.inr (.inr i))
    have key : ∀ T : triplet_structure (g + r), (∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) →
        (aeval (Sum.elim a (combined_gauge_map c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)) (MvPolynomial.bind₁ G F) = 0 ↔
          aeval (Sum.elim a (D.θ T)) F = 0) := by
      intro T kernel_nonzero
      have n1 : ∀ i, ∏ o, theta_series_lie_algebra.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i =>
        Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (kernel_nonzero o)
      have a1 : (fun i => aeval (Sum.elim a (combined_gauge_map c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)) (G i)) =
          Sum.elim a ((∏ o, theta_series_lie_algebra.co M T (o, c₀ o) ^ b i₀ o)⁻¹ • D.θ T) := by
        funext i
        rcases i with i | i
        · exact MvPolynomial.aeval_X _ _
        have shift_two : ∏ k : coefficient_sum_type g r M, theta_series_lie_algebra.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, theta_series_lie_algebra.co M T (o, c₀ o) ^ b i o := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (theta_series_lie_algebra.co M T (o, c₀ o))
        simp only [G, Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, combined_gauge_map, Sum.elim_inl,
          Sum.elim_inr, div_pow, zpow_sub₀ (kernel_nonzero _), zpow_natCast, Finset.prod_div_distrib, h_exp_conj_bounds, shift_two]
        rw [div_mul_div_cancel₀ (n1 i), div_eq_inv_mul]
      rw [MvPolynomial.aeval_bind₁, a1, aeval_weighted_homogeneous_scaling_height_growth_bounds_2 _ _ _ p1, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero (n1 i₀)))]
    have sz : linear_recurrence_and_polynomial_bounds.integer_matrix_properties (MvPolynomial.bind₁ G F) (iterated_power_tower_bounded_height_finiteness 2 R) (2 ^ iterated_power_tower_bounded_height_finiteness 2 R) := fun t ρ r1 r2 => by
      rw [MvPolynomial.aeval_bind₁]
      refine (p2 _ (ρ ^ (R + 1)) (one_le_pow₀ r1) ?_).trans ?_
      · rintro (i | i)
        · simp only [G, Sum.elim_inl, MvPolynomial.aeval_X]
          exact (r2 _).trans (le_self_pow₀ r1 (Nat.succ_ne_zero _))
        · simp only [G, Sum.elim_inr, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have height_zero_real := zero_le_one.trans r1
          rw [pow_succ]
          refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ r1 (dg i))) (r2 _) (norm_nonneg _) (pow_nonneg height_zero_real _)
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (norm_nonneg _) _) fun k _ =>
            pow_le_pow_left₀ (norm_nonneg _) (r2 _) _
      · rw [← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ one_le_two (approximation_growth_bounds.iterate_extensive 2 R)) (pow_le_pow_right₀ r1
          (((approximation_growth_bounds.Le.le_of_le_R le_rfl).add (approximation_growth_bounds.Le.rational_num_bound (j := 0))).mul (approximation_growth_bounds.Le.le_of_le_R le_rfl) hR))
          (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
    have a2 : AnalyticOnNhd ℂ (fun s => aeval (Sum.elim a (D.θ (perturbed_matrix T Δ S s))) F) Set.univ := fun s _ => by
      simp only [← MvPolynomial.aeval_map_algebraMap ℂ _ F]
      refine AnalyticAt.aeval_mvPolynomial ?_ _
      rintro (i | i)
      · exact analyticAt_const
      · simp only [h_exp_conj_bounds, Sum.elim_inr]
        exact Finset.analyticAt_fun_prod _ fun k _ => ((relation_monotone_zero_level k).analyticAt s).fun_pow _
    refine congrFun (a2.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (z₀ := 0) ?_)
    filter_upwards [h𝒢 _ sz ((key T kernel_nonzero).2 (hT.2 F hF)), eventually_all.2 fun o =>
      (relation_monotone_zero_level (o, c₀ o)).continuous.continuousAt.eventually_ne (by rw [perturbed_at_zero_s]; exact kernel_nonzero o)] with s s1 s2
    exact (key _ s2).1 s1
  have jet_implies : smooth_decay_condition (matrix_eq_entrywise (perturbed_matrix T Δ S)) := fun p => Differentiable.differentiableOn (by
    simp only [matrix_eq_entrywise, perturbed_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop)
  have := hN (perturbed_matrix T Δ S) ⟨jet_implies, fun t _ => (ac t).1⟩ (perturbed_at_zero_s _ _ _) (fun t _ => ⟨(ac t).1, fun f hf => integral_element_in_V_integral_coefficients_and_valuation_membership f hf t⟩)
    fun j => (bivariate_polynomial_vanishing fun i => .C (T (j i).1 (j i).2) + .X * .C (Δ (j i).1 (j i).2) +
      .X ^ 2 * .C (corner_pair g S (j i).1 (j i).2)).imp fun P hP => ⟨hP.1, fun t _ => by
        rw [← hP.2 t]
        simp only [matrix_eq_entrywise, perturbed_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]⟩
  rw [(((transfer_integral_closure g r).2.2 T hT.1).2.2.2.2.2 𝔲 D.symm).2.2.2] at this
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs
  obtain ⟨S', a1, a2⟩ := this s hs
  rw [a2, invariance_under_symmetric_addition D.symm hT.1 a1 c₀ coroot_commutes_with_other_e]

theorem orbit_stabilizer_implies_polynomial_consistency (transfer_integral_closure : orbit_stabilizer_axioms) : polynomial_substitution_consistency := fun _ _ _ _ D _ hR hD _ 𝒢 c₀ h => (main_perturbation_stability transfer_integral_closure D hR hD 𝒢 c₀ h).imp fun _ x =>
  ⟨x.1, fun a T hT n Δ S h1 h2 h3 hN H => x.2 a T hT n Δ S h1 h2 h3 hN fun f s z =>
    (H _ ⟨int_to_rat_map_preserves_subharmonic s, (MvPolynomial.aeval_map_algebraMap ℚ _ f).trans z⟩).mono fun _ y =>
      (MvPolynomial.aeval_map_algebraMap ℚ _ f).symm.trans y⟩

end good_triples_height.H
