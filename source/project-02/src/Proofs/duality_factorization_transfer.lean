import Proofs.twisted_coeff_curve_equiv
import Proofs.separable_deformation
import Proofs.continuous_poly_solutions

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem aux_prop_analytic_shift_and_subalgebra : aux_prop_duality_transfer := by
  intro cl product_gaussian_measure pf sc nm sp curry_pair g k d N e C C' a y hg hd hM hb hy
  obtain ⟨hN, r, hr, hc, hC', Φ, hΦ, hiso⟩ := hM
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨s₀, hs₀⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
  have hμ : ∀ n : ℤ, ContinuousOn (fun s : ℂ => s ^ n) (ball 0 r \ {0}) := fun n =>
    continuousOn_id.zpow₀ n fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, μ = s ^ e ∧ (C (s ^ N)).matroid_isomorphism (C' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have hyp : ∀ s, shift_compatibility_discriminant_fiber_algebra (C s) a 0 (y s) := fun s φ f hφ hf => (hy s).2.2 φ f hφ (hf.trans (shift_zero_is_id _ _))
  have hκ : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ^ (-e) ≠ 0 := fun s hs => zpow_ne_zero _ hs.2
  have line := continuous_family_of_polynomial_solutions pf hk hg' hd hO ⟨s₀, hs₀⟩ (C := C') (G := (C' 0).cardinality_delta_norm_bounds)
    (fun s hs => (hC' s hs.1).symm) (fun j w => (hc j w).continuousOn.mono sdiff_subset)
    (twisted_coeff_continuous (C := fun s => C (s ^ N)) hΦ (hμ e) a)
    (twisted_coeff_continuous (C := fun s => C (s ^ N)) hΦ (hμ e) (0 : Fin (k + 1) → ℂ))
  have start : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∀ v : integral_data k d, shift_compatibility_discriminant_fiber_algebra (C' s)
      (twisted_coeff (Φ s) (s ^ e) k (shift (C (s ^ N)) k a))
      (twisted_coeff (Φ s) (s ^ e) (k + 1) (shift (C (s ^ N)) (k + 1) 0)) v →
        v.loc_scale (s ^ (-e)) = y (s ^ N) ∧ (pad_with_N v.2).Separable := fun s hs v frame_derivative_formula => by
    obtain ⟨μ, hμ, hI⟩ := hI s hs
    have h := shift_compatibility_discriminant_fiber_algebra.smoothness_transfer_discriminant_fiber_algebra cl sc (hy _).1 (hC' s hs.1).2 hI hk hg' (hμ ▸ frame_derivative_formula)
    have h₁ : v.loc_scale (s ^ (-e)) = y (s ^ N) := by
      rw [zpow_neg, ← hμ]
      exact shift_compatibility_discriminant_fiber_algebra.unique_2 cl pf (hy _).1 hk hg' hd h (hyp _)
    refine ⟨h₁, (sc k d _ v (hκ s hs) hk).1.1 ?_⟩
    rw [h₁]
    exact (hy _).2.1.2
  obtain ⟨v₀, hv₀⟩ := line a
  have h₀ := (hv₀ s₀ hs₀ 0).2
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  obtain ⟨b, u, hu, hcusp, bound_monotone_exponent, hsep⟩ :=
    nontrivial_separable_deformation cl product_gaussian_measure pf sp curry_pair hg hd hr hc hC' hb hs₀.1 h₀ (start s₀ hs₀ _ h₀).2
  obtain ⟨v, frame_derivative_formula⟩ := line b
  refine ⟨u, ⟨hN, hu, fun p => (v p).loc_scale (p.1 ^ (-e)), ?_⟩, hcusp,
    (bound_monotone_exponent 0 (mem_ball_self hr)).integrally_closed_iff_condition cl product_gaussian_measure nm (hC' 0 (mem_ball_self hr)).2 hk hg'⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, hsep] with s hs hsep
  have complex_sign_to_zmod2 := (hC' s hs.1).2
  have hn : IsIntegrallyClosed (C' s).ring := (integrally_closed_invariant (hI s hs).choose_spec.2).1
    (((hyp _).integrally_closed_iff_condition cl product_gaussian_measure nm (hy _).1 hk hg').1 (hy _).2.1.1)
  have hnorm : ∀ l, ((v (s, l)).loc_scale (s ^ (-e))).sub_equiv_mapped_inductive := fun l =>
    (sc k d _ _ (hκ s hs) hk).2.1.2 (((frame_derivative_formula s hs l).2.integrally_closed_iff_condition cl product_gaussian_measure nm complex_sign_to_zmod2 hk hg').2 hn)
  have h₀ := (frame_derivative_formula s hs 0).2
  have h₁ := (frame_derivative_formula s hs 1).2
  simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at h₀ h₁
  refine ⟨fun l => ⟨continuous_at_scaled_coefficient_composition ?_ (frame_derivative_formula s hs l).1, hnorm l⟩, ?_, (start s hs _ h₀).1, ?_,
    ((bound_monotone_exponent s hs.1).integrally_closed_iff_condition cl product_gaussian_measure nm complex_sign_to_zmod2 hk hg').2 hn, hsep⟩
  · exact ((hμ (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl
  · refine (finite_non_separable_set cl pf complex_sign_to_zmod2 hk hg' hd (fun l => (frame_derivative_formula s hs l).2) (start s hs _ h₀).2).subset ?_
    exact fun l hl h => hl ⟨hnorm l, (sc k d _ _ (hκ s hs) hk).1.2 h⟩
  · rw [shift_compatibility_discriminant_fiber_algebra.unique_2 cl pf complex_sign_to_zmod2 hk hg' hd h₁ (bound_monotone_exponent s hs.1)]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
