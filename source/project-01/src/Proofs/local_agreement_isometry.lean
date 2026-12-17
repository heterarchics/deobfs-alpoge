import Proofs.local_analytic_factorization
import Proofs.matrix_prod_vec_norm
import Proofs.directional_deriv_polynomial
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace homogeneous_generation_property
theorem sup_2 {Ψ ker_cod_restrict : ℂ → ℝ} {t₀ : ℂ} {κ : ℝ} (h : local_lower_bound_via_analytic Ψ t₀ κ) (e : ∀ᶠ t in 𝓝 t₀, Ψ t = ker_cod_restrict t) : local_lower_bound_via_analytic ker_cod_restrict t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  exact ⟨g, C, a, b.trans e.self_of_nhds, (c.and e).mono fun _ h => h.1.trans_eq h.2⟩
theorem gt_implies_trivial_gt {k m : ℕ} (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] lp_two_complex) (u : Fin m → EuclideanSpace ℂ (Fin k)) :
    gram_determinant_derivation_frame_existence (fun a => ι (u a)) = gram_determinant_derivation_frame_existence u :=
  congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M.det.re) (Matrix.ext fun _ _ => ι.inner_map_map _ _)
end homogeneous_generation_property

open matrix_product_vector homogeneous_generation_property in
theorem degeneracy_and_first_order_nonvanishing_from_extended_bundle : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.last_active_index J D.ϑ ∧ approx_def.first J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy j m v z pos w => ?_, fun p U G G' P hc y hy n0 w => ?_⟩
  all_goals
    obtain ⟨k, O, θ, x, measurable_option_wrap, hi, h⟩ := o.cardinality_degree_inequality σ J J' D hD p U G G' P hc y hy
    obtain ⟨-, -, ι, hι⟩ := h y measurable_option_wrap
  · have e0 : y + (0 : ℂ) • w = y := by simp
    simp only [hι, gt_implies_trivial_gt] at pos
    refine sup_2 (o.main_rank_bound _ _ k O θ _ (o.C1 _ _ k O θ _ hi).1 m (fun t => y + t • w) 0
      (fun a t => (List.ofFn fun i => θ t (v a i)).prod *ᵥ x t) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (by simpa only [e0] using measurable_option_wrap) (fun a => ⟨matrix_product_vector.gen θ x _ j (v a), fun v₀ => ?_⟩) (by simpa only [e0] using pos))
      ((directional_deriv_poly_homogeneous.of_target hi.isOpen measurable_option_wrap w).mono fun t ht => ?_)
    · have q := z a v₀
      rw [hι, computable_succ_computable_function_closure_5] at q
      simp only [e0]
      exact congrArg WithLp.ofLp (ι.injective (q.trans (map_zero ι).symm))
    · obtain ⟨-, -, ι, hι⟩ := h _ ht
      simp only [hι, gt_implies_trivial_gt]
  · have x0 : x y ≠ 0 := fun e => n0 (by
      rw [hι, zero_2, e]
      exact map_zero ι)
    have s := o.gramian_implies_concavity _ _ k O θ _ hi y measurable_option_wrap x rfl x0 w
    rw [hι, hι, computable_succ_computable_function_closure_5, zero_2, zero_2, LinearIsometry.norm_map, LinearIsometry.norm_map, ← squared_norm_equals_ev_norm_sq, ← squared_norm_equals_ev_norm_sq]
    refine sup_2 s ((directional_deriv_poly_homogeneous.of_target hi.isOpen measurable_option_wrap w).mono fun t ht => ?_)
    obtain ⟨-, -, ι, hι⟩ := h _ ht
    simp only [hι, zero_2, LinearIsometry.norm_map, squared_norm_equals_ev_norm_sq]

end ideal_saturation_main_theorems.spectral_sl2_analytic
