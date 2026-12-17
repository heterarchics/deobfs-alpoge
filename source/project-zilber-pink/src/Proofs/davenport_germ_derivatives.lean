import Proofs.ultrafilter_limit_taylor
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

theorem complex_linear_rearrangement {e w w' a b c : ℂ} (h : a - b = w) (h' : w' = w) : e * w' + e * (b + c) = e * (a + c) := by
  rw [h', ← h]; ring
abbrev has_base_supp (g r M : ℕ) (X : Type) := (optional_ordered_pair r × Bool × Option (Fin 4 × separating_model_data g M)) ⊕ X ⊕ X ⊕ X
section
variable (c₀ : optional_ordered_pair r → separating_model_data g M) (e : X → optional_ordered_pair r → ℤ)
def matrix_map_subtype (T Δ : triplet_structure (g + r)) (S : triplet_structure r) (s : ℂ) : has_base_supp g r M X → ℂ :=
  Sum.elim (fun p => option_eval_selector (epsilon_M M) (growth_factor_growth_sequence_moments M (c₀ none) (delta_i T)) (cond p.2.1 (coercion_difference M (delta_i T) (c₀ none) 0 (cross_block_apply Δ p.1)) 0)
      (fun c => poly_size_bound M (delta_i T) c (cross_block_apply T p.1 + s • cross_block_apply Δ p.1) / poly_size_bound M (delta_i T) (c₀ p.1) (cross_block_apply T p.1 + s • cross_block_apply Δ p.1)) p.2.2)
    (Sum.elim (fun χ => combined_gauge_map c₀ e (perturbed_matrix T Δ S s) (.inr χ)) (Sum.elim (fun χ => ∑ o, e χ o * bracket_scaled M T Δ (c₀ o) o (imag_det_def S o) s)
      fun χ => ∑ o, e χ o * (two_pow_d_le_D M (delta_i T) (c₀ none) 0 (cross_block_apply Δ o) + 2 * Real.pi * I * (2 * imag_det_def S o))))
def shifted_value (𝒟 : separating_model_data g M → separating_model_data g M → separating_model_data g M → bounded_by_power_of_scheme g M) (W : separating_model_data g M → bounded_by_power_of_scheme g M) : has_base_supp g r M X → MvPolynomial (has_base_supp g r M X) ℚ :=
  Sum.elim (fun p => p.2.2.elim 0 fun i => ![0, 0, 0, ∑ b, MvPolynomial.rename (fun j => .inl (p.1, false, j))
      (𝒟 (c₀ p.1) i.2 b) * MvPolynomial.X (.inl (p.1, true, some (2, b)))] i.1)
    (Sum.elim (fun χ => MvPolynomial.X (.inr (.inl χ)) * MvPolynomial.X (.inr (.inr (.inl χ))))
      (Sum.elim (fun χ => ∑ o, e χ o * MvPolynomial.rename (fun j => .inl (o, true, j)) (W (c₀ o)) +
        MvPolynomial.X (.inr (.inr (.inr χ)))) fun _ => 0))
def inv_apply_2 : coefficient_sum_type g r M ⊕ X → has_base_supp g r M X := Sum.elim (fun p => .inl (p.1, true, some (3, p.2))) fun χ => .inr (.inl χ)
variable {T Δ : triplet_structure (g + r)} {S : triplet_structure r} (hT : T ∈ extended_siegel_domain g r) (hΔ : Δ.IsSymm ∧ delta_i Δ = 0) (hS : S.IsSymm)
include hT hΔ hS
omit [Fintype X] in
theorem evaluation_composition_identity_ultrametric_germ_davenport (s : ℂ) : matrix_map_subtype c₀ e T Δ S s ∘ inv_apply_2 = combined_gauge_map c₀ e (perturbed_matrix T Δ S s) := by
  funext j
  rcases j with ⟨o, c⟩ | χ
  · exact (coefficient_ratio_equals_theta_quotient_ratio hT hΔ hS s o c _).symm
  · rfl
omit [Fintype X] hΔ hS in
theorem has_deriv_at_single_term {s : ℂ} {o : optional_ordered_pair r} {c : separating_model_data g M} (h : poly_size_bound M (delta_i T) c (cross_block_apply T o + s • cross_block_apply Δ o) ≠ 0) (a : ℂ) :
    HasDerivAt (bracket_scaled M T Δ c o a) (two_pow_d_le_D M (delta_i T) c (cross_block_apply T o + s • cross_block_apply Δ o) (cross_block_apply Δ o) + 2 * Real.pi * I * (2 * a)) s :=
  (log_derivative_has_derivative_at_shift hT.2 _ _ h).add ((((((hasDerivAt_id s).const_mul 2).mul_const a).const_add _).const_mul _).congr_deriv
    (by rw [mul_one]))
omit [Fintype X] in
theorem has_deriv_at_character_sum {s : ℂ} (h : ∀ o, poly_size_bound M (delta_i T) (c₀ o) (cross_block_apply T o + s • cross_block_apply Δ o) ≠ 0) (χ : X) :
    HasDerivAt (fun s => combined_gauge_map c₀ e (perturbed_matrix T Δ S s) (.inr χ))
      (combined_gauge_map c₀ e (perturbed_matrix T Δ S s) (.inr χ) * ∑ o, e χ o * bracket_scaled M T Δ (c₀ o) o (imag_det_def S o) s) s :=
  hasDerivAt_finite_product_powers Finset.univ (fun o s => theta_series_lie_algebra.co M (perturbed_matrix T Δ S s) (o, c₀ o)) (e χ) _
    (fun o => by rw [(perturbed_co_factorization hT hΔ.1 hΔ.2 hS s).2]; exact mul_ne_zero (h o) (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)) fun o => coefficient_has_derivative_under_symmetric_perturbation hT hΔ hS (h o)
omit [Fintype X] in
theorem ode_submodule_invariance {𝒟 W} (cons_vector_def : valuation_order_structure (delta_i T) (c₀ none) 𝒟 W) {s : ℂ} (h : ∀ o, poly_size_bound M (delta_i T) (c₀ o) (cross_block_apply T o + s • cross_block_apply Δ o) ≠ 0) (j) :
    HasDerivAt (fun s => matrix_map_subtype c₀ e T Δ S s j) (aeval (matrix_map_subtype c₀ e T Δ S s) (shifted_value c₀ e 𝒟 W j)) s := by
  have z := (map_zero (aeval (R := ℚ) (matrix_map_subtype c₀ e T Δ S s))).symm
  rcases j with ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ
  · exact (hasDerivAt_const s _).congr_deriv z
  · fin_cases i
    iterate 3 exact (hasDerivAt_const s _).congr_deriv z
    refine (theta_quotient_has_deriv_at_point hT.2 _ _ (h o) c).congr_deriv (((cons_vector_def _ _ _ (h o)).1 c).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun b _ => ?_)).symm)
    rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
    rfl
  · refine (has_deriv_at_character_sum c₀ e hT hΔ hS h χ).congr_deriv ((map_mul _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  · refine (HasDerivAt.fun_sum fun o _ => (has_deriv_at_single_term hT (h o) _).const_mul _).congr_deriv ((map_add _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename]
    exact complex_linear_rearrangement (cons_vector_def _ _ (cross_block_apply Δ o) (h o)).2 (congrArg (fun x => aeval x (W (c₀ o))) (funext fun _ => rfl))
  · exact (hasDerivAt_const s _).congr_deriv z
end

variable {S : number_field_growth_data} {D : quaternion_structure S (optional_ordered_pair r) (separating_model_data g M) X} {T : ℕ → triplet_structure (g + r)} {𝒟 : separating_model_data g M → separating_model_data g M → separating_model_data g M → bounded_by_power_of_scheme g M}
  {δ : D.is_derivation_subring_filter_adjoin} {Δ : ℕ → triplet_structure (g + r)}
theorem germ_data_structure.main_result_step_one (L : germ_data_structure D T 𝒟) (G : structure_main_conditions T δ Δ) (h1 : ∀ o b, δ (D.saturation_set δ o b) = 0) (h2 : ∀ χ, δ (D.commutation_with δ χ) = 0) :
    ∃ Z : ℕ → triplet_structure r, (∀ m, (Z m).IsSymm) ∧ ∀ j, (fun s m => matrix_map_subtype D.c₀ D.e (T m) (Δ m) (Z m) s j) ∈ structure_morphism_data δ := by
  have k : ∀ o, ∃ a : ℕ → ℂ, (o = none → a = 0) ∧
      δ (degree_sequence S.𝒰 fun m => bracket_scaled M (T m) (Δ m) (D.c₀ o) o 0 0 - bracket_scaled M (T m) (Δ m) (D.c₀ none) none 0 0) = degree_sequence S.𝒰 fun m =>
        two_pow_d_le_D M (delta_i (T m)) (D.c₀ o) (cross_block_apply (T m) o) (cross_block_apply (Δ m) o) + 2 * Real.pi * I * (2 * a m) -
          two_pow_d_le_D M (delta_i (T m)) (D.c₀ none) (cross_block_apply (T m) none) (cross_block_apply (Δ m) none) := fun o => by
    by_cases e : o = none
    · subst e
      refine ⟨0, fun _ => rfl, ?_⟩
      simp only [Pi.zero_apply, mul_zero, add_zero, sub_self]
      exact map_zero δ
    · obtain ⟨κ, hκ⟩ := Quot.exists_rep
        (δ (degree_sequence S.𝒰 fun m => bracket_scaled M (T m) (Δ m) (D.c₀ o) o 0 0 - bracket_scaled M (T m) (Δ m) (D.c₀ none) none 0 0))
      refine ⟨fun m => (2 * Real.pi * I)⁻¹ * (κ m - two_pow_d_le_D M (delta_i (T m)) (D.c₀ o) (cross_block_apply (T m) o) (cross_block_apply (Δ m) o) +
        two_pow_d_le_D M (delta_i (T m)) (D.c₀ none) (cross_block_apply (T m) none) (cross_block_apply (Δ m) none)) / 2, fun h => absurd h e,
        hκ.symm.trans (congrArg (degree_sequence S.𝒰) (funext fun m => ?_))⟩
      rw [mul_div_cancel₀ _ two_ne_zero, mul_inv_cancel_left₀ two_pi_I_ne_zero]
      ring
  choose a a0 ha using k
  choose Z one_point_weighted_sum_probabilistic_independence_bounds hq using fun m => exists_symmetric_matrix_for_orbit_form (a · m) (congrFun (a0 none rfl) m)
  have z : ∀ m o, poly_size_bound M (delta_i (T m)) (D.c₀ o) (cross_block_apply (T m) o + (0 : ℂ) • cross_block_apply (Δ m) o) ≠ 0 :=
    fun m o => by rw [zero_smul, add_zero]; exact L.nonzero_iff_co_nonzero.2 (L.ne m o)
  have ackermann_13 : ∀ χ, degree_sequence S.𝒰 (fun m => ∑ o, D.e χ o * bracket_scaled M (T m) (Δ m) (D.c₀ o) o (imag_det_def (Z m) o) 0) = D.evaluate_group_homomorphism_at_point δ (D.l χ) := fun χ => by
    rw [L.evaluate_group_homomorphism_at_point G, ← ultrafilter_limit_of_integer_weighted_finite_sum]
    refine congrArg _ (funext fun m => ?_)
    rw [weighted_sum_shift_by_constant_when_exponents_sum_zero _ (L.sum χ)]
    simp only [bracket_scaled, mul_zero, zero_mul]
  have solve_linear_system : ∀ χ, δ (D.evaluate_group_homomorphism_at_point δ (D.l χ)) = degree_sequence S.𝒰 fun m => ∑ o, D.e χ o *
      (two_pow_d_le_D M (delta_i (T m)) (D.c₀ o) (cross_block_apply (T m) o) (cross_block_apply (Δ m) o) + 2 * Real.pi * I * (2 * imag_det_def (Z m) o)) := fun χ => by
    rw [L.evaluate_group_homomorphism_at_point G, map_sum]
    simp only [quaternion_structure.dft_sum, ha, hq]
    rw [← ultrafilter_limit_of_integer_weighted_finite_sum]
    exact congrArg _ (funext fun m => weighted_sum_shift_by_constant_when_exponents_sum_zero _ (L.sum χ) _ _)
  refine ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, ?_⟩
  rintro (⟨o, b, i⟩ | χ | χ | χ)
  · refine L.ratio_function_in_under_vanishing G o (fun m => cond b (coercion_difference M (delta_i (T m)) (D.c₀ none) 0 (cross_block_apply (Δ m) o)) 0) (fun c => ?_) i
    cases b
    · exact map_zero δ
    · exact (congrArg δ (L.alternating_bilinear_form_siegel_parabolic_covering G o c)).symm.trans (h1 o c)
  · have e : germ_eval_ring_hom S (D.l χ) = degree_sequence S.𝒰 fun m => combined_gauge_map D.c₀ D.e (perturbed_matrix (T m) (Δ m) (Z m) 0) (.inr χ) :=
      E_g_eq_algebraMap fun m => by rw [perturbed_at_zero_s]; exact L.l χ m
    have n : germ_eval_ring_hom S (D.l χ) ≠ 0 := (E_g_eq_algebraMap (L.l χ)).trans_ne
      (ultrafilter_limit_nonzero_if_all_terms_nonzero fun m => Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (L.ne m o))
    refine ⟨_, (congrArg δ e).symm.trans ?_, .of_forall fun m => has_deriv_at_character_sum _ _ (L.mem m) (G.1 m) (one_point_weighted_sum_probabilistic_independence_bounds m) (z m) χ⟩
    refine Eq.trans ?_ (map_mul (degree_sequence S.𝒰) _ _).symm
    rw [← e, ackermann_13, quaternion_structure.evaluate_group_homomorphism_at_point, mul_inv_cancel_left₀ n]
  · refine ⟨_, (congrArg δ (ackermann_13 χ)).trans (solve_linear_system χ), .of_forall fun m =>
      (HasDerivAt.fun_sum fun o _ => (has_deriv_at_single_term (L.mem m) (z m o) _).const_mul _).congr_deriv ?_⟩
    simp only [zero_smul, add_zero]
  · suffices e : degree_sequence S.𝒰 (fun m => ∑ o, D.e χ o * (two_pow_d_le_D M (delta_i (T m)) (D.c₀ none) 0 (cross_block_apply (Δ m) o) +
        2 * Real.pi * I * (2 * imag_det_def (Z m) o))) = D.commutation_with δ χ from
      ⟨0, ((congrArg δ e).trans (h2 χ)).trans (map_zero _).symm, .of_forall fun m => hasDerivAt_const _ _⟩
    rw [quaternion_structure.commutation_with, solve_linear_system]
    simp only [fun o => L.main_result_lp G o (L.ne · o)]
    rw [← ultrafilter_limit_of_integer_weighted_finite_sum, ← map_sub]
    refine congrArg _ (funext fun m => ?_)
    rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring

theorem germ_data_structure.aeval_is_ad_invariant (L : germ_data_structure D T 𝒟) (G : structure_main_conditions T δ Δ) (flow : analytic_ideal_preservation) (K : Subfield ℂ) (hK : ∀ a ∈ K, degree_sequence S.𝒰 (fun _ => a) ∈ D.k₀)
    (h1 : ∀ o b, δ (D.saturation_set δ o b) = 0) (h2 : ∀ χ, δ (D.commutation_with δ χ) = 0) : ∃ Z : ℕ → triplet_structure r, (∀ m, (Z m).IsSymm) ∧
      (∀ j, (fun s m => combined_gauge_map D.c₀ D.e (perturbed_matrix (T m) (Δ m) (Z m) s) j) ∈ structure_morphism_data δ) ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ),
        ∀ f : MvPolynomial (coefficient_sum_type g r M ⊕ X) K, (∀ m, aeval (combined_gauge_map D.c₀ D.e (T m)) f = 0) →
          ∀ᶠ s in 𝓝 (0 : ℂ), aeval (combined_gauge_map D.c₀ D.e (perturbed_matrix (T m) (Δ m) (Z m) s)) f = 0 := by
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, tr⟩ := L.main_result_step_one G h1 h2
  have ci := fun m => evaluation_composition_identity_ultrametric_germ_davenport D.c₀ D.e (L.mem m) (G.1 m) (one_point_weighted_sum_probabilistic_independence_bounds m)
  have col_defect_vanishes : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (matrix_map_subtype D.c₀ D.e (T m) (Δ m) (Z m)) (fun j =>
      aeval (matrix_map_subtype D.c₀ D.e (T m) (Δ m) (Z m) s) (MvPolynomial.map (algebraMap ℚ K) (shifted_value D.c₀ D.e 𝒟 D.W j))) s := fun m =>
    (eventually_all.2 fun o => unit_eigenvalue_nonzero (L.mem m).2 _ (cross_block_apply (Δ m) o) (L.nonzero_iff_co_nonzero.2 (L.ne m o))).mono fun s hs =>
      hasDerivAt_pi.2 fun j => (ode_submodule_invariance _ _ (L.mem m) (G.1 m) (one_point_weighted_sum_probabilistic_independence_bounds m) (L.cons_vector_def m) hs j).congr_deriv
        (MvPolynomial.aeval_map_algebraMap K _ _).symm
  refine ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, fun j => ?_, (flow S.𝒰 K _ (fun m => matrix_map_subtype D.c₀ D.e (T m) (Δ m) (Z m) 0) _ (δ.restrictScalars ℤ)
    {f | ∀ m, aeval (matrix_map_subtype D.c₀ D.e (T m) (Δ m) (Z m) 0) f = 0} (fun a ha => quaternion_structure.derivation_vanishes_on_k0 δ (hK a ha))
    (fun j => subring_membership_gives_germ_deriv (tr j) (.of_forall fun m => hasDerivAt_pi.1 (col_defect_vanishes m).self_of_nhds j)) fun _ h => h).mono
      fun m hm f hf => ?_⟩
  · simp only [← ci]
    exact tr (inv_apply_2 j)
  · refine (hm _ (analyticAt_iff_eventually_differentiableAt.2 ((col_defect_vanishes m).mono fun s h => h.differentiableAt)) rfl (col_defect_vanishes m)
      (MvPolynomial.rename inv_apply_2 f) fun m => ?_).mono fun s h => ?_
    · rw [MvPolynomial.aeval_rename, ci, perturbed_at_zero_s, hf]
    · rwa [MvPolynomial.aeval_rename, ci] at h

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
