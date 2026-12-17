import Mathlib
import Proofs.galois_matrix_data

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.GL.polynomial_pullback_structure

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.GL

theorem imag_part_rational_linear_combination {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem log_bound_by_cubic {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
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

theorem eval_bind1_composition_polynomial_pullback_structure {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem bind1_degree_bound_polynomial_pullback_structure {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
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

theorem linear_factor_vars_subset_polynomial_pullback_structure {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v boolean_component_weight
  have h1 := MvPolynomial.vars_mul _ _ boolean_component_weight
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem linear_factor_total_degree_le_one {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

section frame

variable {D : quaternion_structure} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : finite_set_sequence_pair D.n 0} {g : gl_poly_matrix D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : holomorphic_function D.n → ℕ → MvPolynomial (holomorphic_function D.n) ℂ} {period_domain_seminorm_axiom_bundle : embedding_data_multivariate_system_framework D}

theorem pull_mem_iff {S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ} {m : ℕ} {x : X D.n 0} :
    x ∈ period_domain_seminorm_axiom_bundle.pull S S' m ↔ x ∈ S m ∧ period_domain_seminorm_axiom_bundle.emb m x ∈ S' m := by
  unfold embedding_data_multivariate_system_framework.pull
  exact Finset.mem_filter

theorem image_membership_characterization_evaluation_construction_data {m : ℕ} {y : X period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ} : y ∈ period_domain_seminorm_axiom_bundle.pushforward_x S m ↔ ∃ x ∈ S m, period_domain_seminorm_axiom_bundle.emb m x = y := by
  unfold embedding_data_multivariate_system_framework.pushforward_x
  exact Finset.mem_image

theorem image_card_eq_source_card (hF : period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm) (m : ℕ) : (period_domain_seminorm_axiom_bundle.pushforward_x S m).card = (S m).card := by
  classical
  unfold embedding_data_multivariate_system_framework.pushforward_x
  convert Finset.card_image_of_injOn (hF.inj m)

theorem pull_card_ge_image_card {S' : finite_set_sequence_pair period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ} (hS' : good_decomposition_data_basis_existence_decomposition S' (period_domain_seminorm_axiom_bundle.pushforward_x S)) (m : ℕ) :
    (S' m).card ≤ (period_domain_seminorm_axiom_bundle.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((period_domain_seminorm_axiom_bundle.pull S S' m).image (period_domain_seminorm_axiom_bundle.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := image_membership_characterization_evaluation_construction_data.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (pull_mem_iff.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem g_evaluation_formula (hF : period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (e : holomorphic_function D.n) :
    gl_matrix_entry_extraction (g m x) e = (period_domain_seminorm_axiom_bundle.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (period_domain_seminorm_axiom_bundle.emb m x).1 (period_domain_seminorm_axiom_bundle.eg e) := by
  unfold gl_matrix_entry_extraction
  rw [← hF.gal_lift_eq_embedding m x hx]
  exact hF.h_gal_lift_eq_2 m _ e

theorem embedding_coordinate_formula (hF : period_domain_seminorm_axiom_bundle.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (i : Fin period_domain_seminorm_axiom_bundle.ℓ) :
    (period_domain_seminorm_axiom_bundle.emb m x).2 i = ∑ j, ((period_domain_seminorm_axiom_bundle.compatible_embedding_structure i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.ad_single_basis_image m (period_domain_seminorm_axiom_bundle.emb m x), hF.zeta_emb_eq m x hx]

theorem loc_t_semi_norm_characterization {n : ℕ} {T : ℕ → ℝ} {S : finite_set_sequence_pair n 0} {μ : Fin n → ℚ} :
    μ ∈ Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in good_element_structure_graded_factorization_step, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem reduction_preserves_structure_result : ideal_geometry_conjectures.GL.encoding_pullback_properties := by
  intro D T N S g Λ Pm period_domain_seminorm_axiom_bundle hT hF
  refine ⟨fun hB => ?_, fun k h_k_bound_2 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (pull_mem_iff.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [image_card_eq_source_card hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := image_membership_characterization_evaluation_construction_data.mp hy
    intro i
    refine ⟨g m x (h_k_bound_2 i).1 (h_k_bound_2 i).2.1 (h_k_bound_2 i).2.2 - period_domain_seminorm_axiom_bundle.g_at_base m (h_k_bound_2 i), ?_⟩
    have h1 := g_evaluation_formula hF hx (h_k_bound_2 i)
    have h2 : gl_matrix_entry_extraction (g m x) (h_k_bound_2 i) = ((g m x (h_k_bound_2 i).1 (h_k_bound_2 i).2.1 (h_k_bound_2 i).2.2 : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast pull_card_ge_image_card hS' m

theorem locality_transfer_result : ideal_geometry_conjectures.GL.encoding_local_membership := by
  intro D T N S g Λ Pm period_domain_seminorm_axiom_bundle hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • period_domain_seminorm_axiom_bundle.compatible_embedding_structure i, hF.not_in_lambda κ hκ, ?_⟩
  rw [loc_t_semi_norm_characterization]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, analytic_linear_factor_bound⟩ := pull_mem_iff.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (period_domain_seminorm_axiom_bundle.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • period_domain_seminorm_axiom_bundle.compatible_embedding_structure i) j : ℚ) : ℂ) * x.1 j := by
    simp only [embedding_coordinate_formula hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ analytic_linear_factor_bound
  rw [e1, imag_part_rational_linear_combination] at h3
  exact h3.trans (log_bound_by_cubic (hT.2 m) hη)

theorem concentration_implies_locality_result : ideal_geometry_conjectures.GL.concentration_implies_locality := by
  intro D T N S g Λ Pm period_domain_seminorm_axiom_bundle hT hF l_ne_one hl S' hS' h_extra_56
  set i0 : Fin period_domain_seminorm_axiom_bundle.ℓ := ⟨0, hl⟩ with kernel_preservation_bounded_height_polynomials_and_eigenform_existence
  have kernel_nonzero : (Pi.single i0 (1 : ℚ) : Fin period_domain_seminorm_axiom_bundle.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin period_domain_seminorm_axiom_bundle.ℓ → ℚ) i • period_domain_seminorm_axiom_bundle.compatible_embedding_structure i) = period_domain_seminorm_axiom_bundle.compatible_embedding_structure i0 := by
    simp [Pi.single_apply]
  have boolean_component_weight := hF.not_in_lambda _ kernel_nonzero
  rw [hs] at boolean_component_weight
  refine ⟨period_domain_seminorm_axiom_bundle.compatible_embedding_structure i0, boolean_component_weight, ?_⟩
  obtain ⟨C0, valuation_compat_2⟩ := hF.h_bound l_ne_one
  rw [loc_t_semi_norm_characterization]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [valuation_compat_2, hF.h_eventually_equal, h_extra_56 C0] with m hb hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  obtain ⟨t0, height_of_finite_family_nonneg⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  rcases (S' m).eq_empty_or_nonempty with he | ⟨h_nonempty_witness, h_nonempty_5⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [pull_mem_iff, he] at hx
  refine ⟨(h_nonempty_witness.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := pull_mem_iff.mp hx
  have e0 : ∑ j, ((period_domain_seminorm_axiom_bundle.compatible_embedding_structure i0 j : ℚ) : ℝ) * (x.1 j).im = ((period_domain_seminorm_axiom_bundle.emb m x).2 i0).im := by
    rw [embedding_coordinate_formula hF hxS, imag_part_rational_linear_combination]
  rw [e0]
  have hh : period_domain_seminorm_axiom_bundle.h m (period_domain_seminorm_axiom_bundle.emb m x) = period_domain_seminorm_axiom_bundle.h m h_nonempty_witness := hc _ (hS' m hy) _ (hS' m h_nonempty_5)
  have hb' := hb (period_domain_seminorm_axiom_bundle.emb m x) h_nonempty_witness
  rw [hh, sub_self, norm_zero, add_zero] at hb'
  have main_hypothesis_bundle_instance := height_of_finite_family_nonneg _ hy
  have height_of_pair_u_one := height_of_finite_family_nonneg _ h_nonempty_5
  have analytic_approx_3 : 1 ≤ T m := hT.2 m
  have h_t_pos_2 : 0 < T m := by linarith
  have hd : ‖(period_domain_seminorm_axiom_bundle.emb m x).1 - h_nonempty_witness.1‖ ≤ 2 * T m ^ (-C0) := by
    calc ‖(period_domain_seminorm_axiom_bundle.emb m x).1 - h_nonempty_witness.1‖ = ‖((period_domain_seminorm_axiom_bundle.emb m x).1 - t0) - (h_nonempty_witness.1 - t0)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(period_domain_seminorm_axiom_bundle.emb m x).1 - t0‖ + ‖h_nonempty_witness.1 - t0‖ := norm_sub_le _ _
      _ ≤ 2 * T m ^ (-C0) := by linarith
  have H_product_rule : T m ^ C0 * (2 * T m ^ (-C0)) = 2 := by
    rw [mul_left_comm, ← Real.rpow_add h_t_pos_2, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE : ‖(period_domain_seminorm_axiom_bundle.emb m x).2 - h_nonempty_witness.2‖ ≤ 2 :=
    hb'.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos h_t_pos_2 C0).le).trans H_product_rule.le)
  have hi : |((period_domain_seminorm_axiom_bundle.emb m x).2 i0).im - (h_nonempty_witness.2 i0).im| ≤ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm ((period_domain_seminorm_axiom_bundle.emb m x).2 - h_nonempty_witness.2) i0).trans hE)
  have h1 := Real.one_le_rpow analytic_approx_3 hη.le
  linarith

theorem pullback_polynomial_vanishing_result : ideal_geometry_conjectures.GL.encoding_degree_bound_transfer := by
  intro D T N S g Λ Pm period_domain_seminorm_axiom_bundle hT hF k h_k_bound_2 left_kernel_of_one_minus_eps S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, h_min_spec, h_log_height_bound_11, h_last_component_5⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial (holomorphic_function D.n) ℂ := fun i =>
    (MvPolynomial.X (h_k_bound_2 i) - MvPolynomial.C ((period_domain_seminorm_axiom_bundle.g_at_base m (h_k_bound_2 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : holomorphic_function D.n → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_k_bound_2 i) - ((period_domain_seminorm_axiom_bundle.g_at_base m (h_k_bound_2 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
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
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_k_bound_2
      (fun i => ((period_domain_seminorm_axiom_bundle.g_at_base m (h_k_bound_2 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind1_composition_polynomial_pullback_structure, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, left_kernel_of_one_minus_eps.extend_apply, hcan]
  · intro v boolean_component_weight
    have h1 := MvPolynomial.vars_bind₁ σ G boolean_component_weight
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := linear_factor_vars_subset_polynomial_pullback_structure (h_k_bound_2 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (bind1_degree_bound_polynomial_pullback_structure σ (fun i => linear_factor_total_degree_le_one _ _ _) G).trans h_log_height_bound_11
  · intro x hx
    obtain ⟨hxS, analytic_linear_factor_bound⟩ := pull_mem_iff.mp hx
    rw [eval_bind1_composition_polynomial_pullback_structure, ← h_last_component_5 _ analytic_linear_factor_bound]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, g_evaluation_formula hF hxS, hcan]

end

end ideal_geometry_conjectures.GL.polynomial_pullback_structure
