import Proofs.lie_theoretic_analytic_solution
import Proofs.linear_map_frechet_deriv
import Proofs.analytic_subfield_closure
import Proofs.torus_integral_analyticity

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.Q
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses

theorem differentiable_implies_analytic_opaque : differentiable_implies_analytic_good_uniformization_hypotheses := fun _ _ f D ho hf => differentiable_on_implies_analytic_on f D ho hf

theorem polynomial_factorization_with_bezout_opaque : nonsingular_extension_property := by
  intro d ι _ K P hP
  obtain ⟨Q, h, h0, h1, h2⟩ := family_bdz_with_common_elementary_h (K := K) P hP
  exact ⟨⟨Q, h, h0, fun j => (h2 j).1, fun j => let ⟨u, v, _, _, e⟩ := (h2 j).2.2.2; ⟨u, v, e⟩⟩, h1,
    fun j => (h2 j).2⟩

theorem noetherian_implies_factorization_opaque : noetherian_implies_factorization := fun _ _ _ _ K a ha =>
  ⟨K_analytic_subring K a, fun _ => Iff.rfl, fun _ h => constant_function_in_class h, coordinate_projection_in_class, fun _ h =>
    ⟨partial_fderiv_in_class ha h, K_analytic_inv h, analytic_vanishing_on_neighborhood ha h, derivation_analytic_function ha h⟩⟩

theorem noetherian_implies_matrix_connection_opaque : noetherian_implies_matrix_connection_good_uniformization_hypotheses := fun _ _ _ _ _ _ _ ω ha h => local_frame_decomposition_analytic_subfield_coefficients ha ω h

theorem analytic_iff_local_analyticity {d : Type} [Fintype d] {a : d → ℂ} {ψ : (d → ℂ) → ℂ} :
    ψ ∈ K_analytic_subring ⊤ a ↔ AnalyticAt ℂ ψ a ∧ ∃ D ∈ 𝓝 a, algebraic_dependence_identity D ψ :=
  and_congr_right fun _ => ⟨fun ⟨P, h0, _, h⟩ => ⟨_, h, P, h0, fun _ k => k⟩,
    fun ⟨_, hD, P, h0, h⟩ => ⟨P, h0, fun _ _ => trivial, mem_of_superset hD h⟩⟩

theorem taylor_determinant : noetherian_implies_local_constancy_good_uniformization_hypotheses := fun _ _ _ _ _ _ _ ha hξ hC _ h1 h2 h3 => constant_if_directional_derivatives_vanish ha hξ hC (analytic_iff_local_analyticity.2 ⟨h1, h2⟩) h3

theorem kernel_decomposition_rows {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    {w : d → ℂ} (h : (c w).det ≠ 0) (z : d → ℂ) : ∑ i, z i • alternating_bilinear_form_siegel_parabolic_covering c i w = 0 ↔ matrix_fderiv ℂ c w z = 0 := by
  have e : ∑ i, z i • alternating_bilinear_form_siegel_parabolic_covering c i w = matrix_fderiv ℂ c w z * (c w)⁻¹ := by
    simp only [alternating_bilinear_form_siegel_parabolic_covering, ← Matrix.smul_mul, ← Finset.sum_mul]
    congr 1
    ext p q
    rw [Matrix.sum_apply]
    exact (scalar_fderiv_basis_expansion (fderiv ℂ (fun y => c y p q) w) z).symm
  rw [e]
  refine ⟨fun k => ?_, fun k => by rw [k, Matrix.zero_mul]⟩
  rw [← nonsing_inv_mul_cancel_right (c w) (matrix_fderiv ℂ c w z) h.isUnit, k, Matrix.zero_mul]

theorem matrix_eval_at_one : implies_density_from_prior := by
  intro u1 _ _ d n ι _ _ _ _ K a c D s μ ha hK hc h0 hr hμ hD ψ h1 h2 h3
  refine constant_under_derivation_vanishing ha D hK (alternating_bilinear_form_siegel_parabolic_covering c) s μ hr hμ (fun j => (kernel_decomposition_rows c h0 _).2 (hD j)) (analytic_iff_local_analyticity.2 ⟨h1, h2⟩) ?_
  filter_upwards [h3, (((u1 ℂ _ {a}).2.2 n c hc).1 a rfl).continuousAt.eventually_ne h0] with w matrix_right_inverse matrix_left_inverse z hz
  exact matrix_right_inverse z ((kernel_decomposition_rows c matrix_left_inverse z).1 hz)

theorem analytic_span_implication_opaque : analytic_span_implication := by
  intro _ _ _ symmetric_matrix_foundation d n _ _ _ _ c D a s μ ho hc ha analytic h0 hN hr hμ hD
  obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := symmetric_matrix_foundation d n c D ho analytic h0
  have mem : ∀ w ∈ D, ∀ j, alternating_bilinear_form_siegel_parabolic_covering c j w ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a) := by
    intro w hw j
    refine submodule_membership_via_dual _ _ fun ν hν => ?_
    have := dual_vanishing_propagation (alternating_bilinear_form_siegel_parabolic_covering c) s μ (fun l i => by
      simp only [linear_map_matrix_expansion_symmetric_matrix_foundation_3 l (alternating_bilinear_form_siegel_parabolic_covering c i _)]
      exact finite_sum_closed _ fun p => finite_sum_closed _ fun q => norm_mul_close_to_one (analytic_iff_local_analyticity.2 ⟨bound_iterated i p q a ha, hN i p q⟩) (constant_function_in_class trivial))
      (mem_of_superset (ho.mem_nhds ha) fun y hy l i => ⟨(analytic_comp_linear_map_analytic_matrix_operations l fun p q => bound_iterated i p q y hy).differentiableAt,
        fun k => by
          rw [fderiv_linear_map_composition l fun p q => (bound_iterated k p q y hy).differentiableAt,
            fderiv_linear_map_composition l fun p q => (bound_iterated i p q y hy).differentiableAt, ← map_sub, k_leq_R_bound y hy]⟩) hr hμ
      (fun ψ h1 h2 => hD ψ (analytic_iff_local_analyticity.1 h1).1 (analytic_iff_local_analyticity.1 h1).2 (by
        filter_upwards [h2, ho.mem_nhds ha] with y matrix_right_inverse matrix_left_inverse z hz
        exact matrix_right_inverse z ((kernel_decomposition_rows c (h0 y matrix_left_inverse) z).2 hz))) ν fun i => hν _ (Submodule.subset_span ⟨i, rfl⟩)
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun y => ν (alternating_bilinear_form_siegel_parabolic_covering c j y))
      (fun y hy => analytic_comp_linear_map_analytic_matrix_operations ν fun p q => bound_iterated j p q y hy) hc ha (this.mono fun y k => k j) hw
  refine ⟨?_, mem⟩
  have good_dim : ∀ j z, matrix_fderiv ℂ (alternating_bilinear_form_siegel_parabolic_covering c j) a z ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a) := fun j z =>
    derivative_in_submodule_locally _ (fun p q => (bound_iterated j p q a ha).differentiableAt) 0
      (mem_of_superset (ho.mem_nhds ha) fun y hy => by simpa using mem y hy j) z
  have k : ∀ x : Matrix n n ℂ, (∀ j, x * alternating_bilinear_form_siegel_parabolic_covering c j a - alternating_bilinear_form_siegel_parabolic_covering c j a * x ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a)) →
      ∀ y ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a),
        x * y - y * x ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a) := fun x h =>
    show Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a) ≤ Submodule.comap
        (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) (Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a)) from
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
  refine fun x hx => k x fun j => ?_
  have := neg_mem (k (alternating_bilinear_form_siegel_parabolic_covering c j a) (fun i => k_leq_R_bound a ha j i ▸ sub_mem (good_dim _ _) (good_dim _ _)) x hx)
  rwa [neg_sub] at this

end theta_series_lie_algebra.good_uniformization_hypotheses.Q
