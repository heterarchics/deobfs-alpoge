import Mathlib
import Proofs.multivariate_system_framework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.multivariate_system_framework.analytic_linear_factor_bounds

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.multivariate_system_framework

theorem imaginary_part_of_rational_linear_combination {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem log_squared_bound_by_power_analytic_linear_factor_bounds {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := Real.log_le_rpow_div height_of_finite_family_nonneg (half_pos hη)
  calc Real.log t ^ 2 ≤ (t ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 / η ^ 2 * (t ^ (η / 2)) ^ 2 := by field_simp; ring
    _ = 4 / η ^ 2 * t ^ η := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul height_of_finite_family_nonneg]
        congr 1
        push_cast
        ring

theorem eval_bind_one_composition {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem bind_one_degree_bound_analytic_linear_factor_bounds {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (φ : MvPolynomial σ ℂ) :
    (MvPolynomial.bind₁ f φ).totalDegree ≤ φ.totalDegree := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc d i * (f i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = d i := mul_one _

theorem linear_factor_vars_subset_analytic_linear_factor_bounds {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v ratio_le_sum_cross
  have h1 := MvPolynomial.vars_mul _ _ ratio_le_sum_cross
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem linear_factor_degree_le_one {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

theorem analytic_comp_linear_map_analytic_linear_factor_bounds {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : ℂ → E} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem analytic_component {prime_ideal_with_homogeneous_conditions ℓ : ℕ} (j : Fin prime_ideal_with_homogeneous_conditions) {u : ℂ → X prime_ideal_with_homogeneous_conditions ℓ} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analytic_comp_linear_map_analytic_linear_factor_bounds ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin prime_ideal_with_homogeneous_conditions → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

section frame

variable {M : cone_data_transcendence_cone_existence} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M}

theorem pull_membership_iff_analytic_linear_factor_bounds {S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ} {m : ℕ} {x : X M.K 0} :
    x ∈ dual_basis_structure_galois_valuation_descent.pull S S' m ↔ x ∈ S m ∧ dual_basis_structure_galois_valuation_descent.emb m x ∈ S' m := by
  unfold embedding_data_multivariate_system_framework.pull
  exact Finset.mem_filter

theorem image_membership_iff_analytic_linear_factor_bounds {m : ℕ} {y : X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ} : y ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m ↔ ∃ x ∈ S m, dual_basis_structure_galois_valuation_descent.emb m x = y := by
  unfold embedding_data_multivariate_system_framework.pushforward_3
  exact Finset.mem_image

theorem image_card_eq (hF : dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm) (m : ℕ) : (dual_basis_structure_galois_valuation_descent.pushforward_3 S m).card = (S m).card := by
  classical
  unfold embedding_data_multivariate_system_framework.pushforward_3
  convert Finset.card_image_of_injOn (hF.inj m)

theorem pull_card_lower_bound {S' : ultrafilter_limit_homomorphism dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ} (hS' : subset_sequence S' (dual_basis_structure_galois_valuation_descent.pushforward_3 S)) (m : ℕ) :
    (S' m).card ≤ (dual_basis_structure_galois_valuation_descent.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((dual_basis_structure_galois_valuation_descent.pull S S' m).image (dual_basis_structure_galois_valuation_descent.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := image_membership_iff_analytic_linear_factor_bounds.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (pull_membership_iff_analytic_linear_factor_bounds.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem g_component_formula (hF : dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    int_to_complex_embedding_multivariate_system_framework (g m x) e = (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg e) := by
  rw [← hF.gal_lift_eq_embedding m x hx]
  exact hF.h_gal_lift_eq_2 m _ e

theorem emb_second_component_formula (hF : dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin dual_basis_structure_galois_valuation_descent.ℓ) :
    (dual_basis_structure_galois_valuation_descent.emb m x).2 i = ∑ j, ((dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.coefficient_identity_for_G m (dual_basis_structure_galois_valuation_descent.emb m x), hF.zeta_emb_eq m x hx]

theorem local_diophantine_approximation_char {n : ℕ} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism n 0} {μ : Fin n → ℚ} :
    μ ∈ ideal_geometry_conjectures.GL.Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in graded_data_structure, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem reduction_preserves_structure_result : ideal_geometry_conjectures.multivariate_system_framework.encoding_pullback_properties := by
  intro M T S g Λ Pm dual_basis_structure_galois_valuation_descent hT hF
  refine ⟨fun hB => ?_, fun k h_k_bound_3 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (pull_membership_iff_analytic_linear_factor_bounds.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [image_card_eq hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := image_membership_iff_analytic_linear_factor_bounds.mp hy
    intro i
    refine ⟨g m x (h_k_bound_3 i) - dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i), ?_⟩
    have h1 := g_component_formula hF hx (h_k_bound_3 i)
    have h2 : int_to_complex_embedding_multivariate_system_framework (g m x) (h_k_bound_3 i) = ((g m x (h_k_bound_3 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast pull_card_lower_bound hS' m

theorem locality_transfer_result : ideal_geometry_conjectures.multivariate_system_framework.encoding_local_membership := by
  intro M T S g Λ Pm dual_basis_structure_galois_valuation_descent hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i, hF.not_in_lambda κ hκ, ?_⟩
  rw [local_diophantine_approximation_char]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, analytic_linear_factor_bound⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (dual_basis_structure_galois_valuation_descent.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i) j : ℚ) : ℂ) * x.1 j := by
    simp only [emb_second_component_formula hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ analytic_linear_factor_bound
  rw [e1, imaginary_part_of_rational_linear_combination] at h3
  exact h3.trans (log_squared_bound_by_power_analytic_linear_factor_bounds (hT.2 m) hη)

theorem concentration_implies_locality_result : ideal_geometry_conjectures.multivariate_system_framework.concentration_implies_locality := by
  intro M T S g Λ Pm dual_basis_structure_galois_valuation_descent hT hF l_ne_one hl S' hS' h_extra_74
  set i0 : Fin dual_basis_structure_galois_valuation_descent.ℓ := ⟨0, hl⟩ with kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have kernel_nonzero : (Pi.single i0 (1 : ℚ) : Fin dual_basis_structure_galois_valuation_descent.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin dual_basis_structure_galois_valuation_descent.ℓ → ℚ) i • dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i) = dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i0 := by
    simp [Pi.single_apply]
  have ratio_le_sum_cross := hF.not_in_lambda _ kernel_nonzero
  rw [hs] at ratio_le_sum_cross
  refine ⟨dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i0, ratio_le_sum_cross, ?_⟩
  obtain ⟨C0, valuation_compat_3⟩ := hF.h_bound l_ne_one
  rw [local_diophantine_approximation_char]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [valuation_compat_3, hF.h_eventually_equal, h_extra_74 C0] with m hb hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨t0, height_of_finite_family_nonneg⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  rcases (S' m).eq_empty_or_nonempty with he | ⟨h_nonempty_witness, h_nonempty_6⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [pull_membership_iff_analytic_linear_factor_bounds, he] at hx
  refine ⟨(h_nonempty_witness.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx
  have e0 : ∑ j, ((dual_basis_structure_galois_valuation_descent.lie_algebra_homomorphism_structure i0 j : ℚ) : ℝ) * (x.1 j).im = ((dual_basis_structure_galois_valuation_descent.emb m x).2 i0).im := by
    rw [emb_second_component_formula hF hxS, imaginary_part_of_rational_linear_combination]
  rw [e0]
  have hh : dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) = dual_basis_structure_galois_valuation_descent.h m h_nonempty_witness := hc _ (hS' m hy) _ (hS' m h_nonempty_6)
  have hb' := hb (dual_basis_structure_galois_valuation_descent.emb m x) h_nonempty_witness
  rw [hh, sub_self, norm_zero, add_zero] at hb'
  have flat_subproperty_from_valuation_separation := height_of_finite_family_nonneg _ hy
  have height_of_pair_u_one := height_of_finite_family_nonneg _ h_nonempty_6
  have analytic_approx_2 : 1 ≤ T m := hT.2 m
  have h_t_pos_2 : 0 < T m := by linarith
  have hd : ‖(dual_basis_structure_galois_valuation_descent.emb m x).1 - h_nonempty_witness.1‖ ≤ 2 * T m ^ (-C0) := by
    calc ‖(dual_basis_structure_galois_valuation_descent.emb m x).1 - h_nonempty_witness.1‖ = ‖((dual_basis_structure_galois_valuation_descent.emb m x).1 - t0) - (h_nonempty_witness.1 - t0)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(dual_basis_structure_galois_valuation_descent.emb m x).1 - t0‖ + ‖h_nonempty_witness.1 - t0‖ := norm_sub_le _ _
      _ ≤ 2 * T m ^ (-C0) := by linarith
  have H_product_rule : T m ^ C0 * (2 * T m ^ (-C0)) = 2 := by
    rw [mul_left_comm, ← Real.rpow_add h_t_pos_2, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE : ‖(dual_basis_structure_galois_valuation_descent.emb m x).2 - h_nonempty_witness.2‖ ≤ 2 :=
    hb'.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos h_t_pos_2 C0).le).trans H_product_rule.le)
  have hi : |((dual_basis_structure_galois_valuation_descent.emb m x).2 i0).im - (h_nonempty_witness.2 i0).im| ≤ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm ((dual_basis_structure_galois_valuation_descent.emb m x).2 - h_nonempty_witness.2) i0).trans hE)
  have h1 := Real.one_le_rpow analytic_approx_2 hη.le
  linarith

theorem pullback_polynomial_vanishing_result : ideal_geometry_conjectures.multivariate_system_framework.encoding_degree_bound_transfer := by
  intro M T S g Λ Pm dual_basis_structure_galois_valuation_descent hT hF k h_k_bound_3 left_kernel_of_one_minus_eps S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, h_min_spec, h_log_height_bound_17, h_last_component_7⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (h_k_bound_3 i) - MvPolynomial.C ((dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_k_bound_3 i) - ((dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply h_min_spec
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_k_bound_3
      (fun i => ((dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind_one_composition, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, left_kernel_of_one_minus_eps.extend_apply, hcan]
  · intro v ratio_le_sum_cross
    have h1 := MvPolynomial.vars_bind₁ σ G ratio_le_sum_cross
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := linear_factor_vars_subset_analytic_linear_factor_bounds (h_k_bound_3 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (bind_one_degree_bound_analytic_linear_factor_bounds σ (fun i => linear_factor_degree_le_one _ _ _) G).trans h_log_height_bound_17
  · intro x hx
    obtain ⟨hxS, analytic_linear_factor_bound⟩ := pull_membership_iff_analytic_linear_factor_bounds.mp hx
    rw [eval_bind_one_composition, ← h_last_component_7 _ analytic_linear_factor_bound]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, g_component_formula hF hxS, hcan]

theorem analytic_zeta_polynomial_dependence_holds : ideal_geometry_conjectures.multivariate_system_framework.form_preservation_diophantine := by
  intro M T S g Λ Pm dual_basis_structure_galois_valuation_descent hF
  obtain ⟨C, hz⟩ := hF.laurent_exists
  filter_upwards [hF.encode, hz] with m h_range_encard obtain_decomp
  obtain ⟨obtain_laurent, power_series_to_laurent, hζ, -⟩ := obtain_decomp
  intro x hx y hy hy0 aeval_homogeneous_scaling_independence_valuation hnc hH
  have hx' : dual_basis_structure_galois_valuation_descent.emb m x ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (dual_basis_structure_galois_valuation_descent.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨fun s => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s), fun s => dual_basis_structure_galois_valuation_descent.zeta m (y s), ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e) = fun s =>
        (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (dual_basis_structure_galois_valuation_descent.eg e) :=
      funext fun s => hF.h_gal_lift_eq_2 m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (analytic_component _ hy))
  · have e1 : (fun s => dual_basis_structure_galois_valuation_descent.zeta m (y s)) = fun s => obtain_laurent + power_series_to_laurent (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (analytic_comp_linear_map_analytic_linear_factor_bounds power_series_to_laurent hy)
  · show dual_basis_structure_galois_valuation_descent.zeta m (y 0) = x.1
    rw [hy0, hF.zeta_emb_eq m x hx]
  · filter_upwards [ht.eventually (h_range_encard _ hx'), aeval_homogeneous_scaling_independence_valuation] with s h1 h2
    exact h1 h2.1 h2.2

end

end ideal_geometry_conjectures.multivariate_system_framework.analytic_linear_factor_bounds
