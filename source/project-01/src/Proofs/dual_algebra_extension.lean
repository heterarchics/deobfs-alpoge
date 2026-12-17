import Proofs.covering_structure_spectral
import Proofs.local_homeomorphism_fiber

noncomputable section
open Filter Topology
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem extended_hypotheses_imply_dual_algebra_extension : extended_hypotheses_spectral_sl2_analytic_3 → dual_map_properties := by
  intro _ n a Z Γ Y π Ω v
  have ex : ∀ (c : refined_local_solution_data n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ le_pow_two π c' c := fun c y m => matrix_determinant_diophantine_approximation.measurable_sigma_exists_fiber (v.fin2_decompose y) (mem_chart_source _ y) m
  have fb := fun x => matrix_determinant_diophantine_approximation.ef (π := π) (x := x) v.matrix_determinant_polynomial_ideal_saturation_main_theorems.1 (v.matrix_determinant_polynomial_ideal_saturation_main_theorems.2 x).1 (fun y e => (v.pow y).trans (congrArg Γ e)) (v.bij x)
  have ho : ∀ c' (c : refined_local_solution_data n Z.M), le_pow_two π c' c → complex_differentiable_chart c → complex_differentiable_chart c' := fun c' c h k y₀ y m => by
    obtain ⟨p, q⟩ := k (π y₀) (π y) ⟨(h y m.1).1, (v.fin2_decompose y₀ y m.2).1⟩
    rw [← (h y m.1).2] at p
    rw [← (v.fin2_decompose y₀ y m.2).2] at q
    exact ⟨p.congr_of_eventuallyEq (matrix_determinant_diophantine_approximation.flat_exists_with_properties h (v.fin2_decompose y₀) m.1 m.2), q.congr_of_eventuallyEq (matrix_determinant_diophantine_approximation.flat_exists_with_properties (v.fin2_decompose y₀) h m.2 m.1)⟩
  have tg : ∀ c' (c : refined_local_solution_data n Z.M), le_pow_two π c' c → ∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ continuous_linear_map c' z = continuous_linear_map c z := fun c' c h z m => by
    obtain ⟨p, q⟩ := matrix_determinant_diophantine_approximation.special_degree h m
    have a1 := (matrix_determinant_diophantine_approximation.flat_exists_with_properties h (v.fin2_decompose _) (c'.map_target m) (mem_chart_source _ _)).fderiv_eq (𝕜 := ℝ)
    have a2 := (matrix_determinant_diophantine_approximation.flat_exists_with_properties (v.fin2_decompose _) h (mem_chart_source _ _) (c'.map_target m)).fderiv_eq (𝕜 := ℝ)
    rw [c'.right_inv m] at a1
    refine ⟨p, q, ?_, ?_⟩
    · rw [toP, toP, ← q]
      exact a1
    · rw [continuous_linear_map, continuous_linear_map, ← q, ← (v.fin2_decompose _ _ (mem_chart_source _ (c'.symm z))).2]
      exact a2
  have nb : ∀ (c' : refined_local_solution_data n Y.M), ∀ y ∈ c'.source, ∀ᶠ z in 𝓝 (c' y), z ∈ c'.target := fun c' y m => c'.open_target.mem_nhds (c'.map_source m)
  have li : ∀ c' (c : refined_local_solution_data n Z.M), le_pow_two π c' c → ∀ μ W W', ∀ y ∈ c'.source, W' =ᶠ[𝓝 (c' y)] W → schanuel_constants μ c W (π y) → schanuel_constants (μ ∘ π) c' W' y := fun c' c h μ W W' y m e k => by
    refine ⟨ho c' c h k.1, m, ?_⟩
    have w := k.2.2
    rw [← (h y m).2] at w
    filter_upwards [w, nb c' y m, e.eventuallyEq_nhds] with z p q r
    obtain ⟨-, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := tg c' c h z q
    refine ⟨p.1.congr_of_eventuallyEq r, ?_⟩
    rw [r.fderiv_eq, ← p.2, pullback_endomorphism, pullback_endomorphism, t2, bound_on_bind_one_pow_height_bound_parameters, Function.comp_apply, t1]
  refine ⟨continuous_iff_continuousAt.2 fun y => matrix_determinant_diophantine_approximation.matrix_content (v.fin2_decompose y) (mem_chart_source _ y), fun x => (fb x).elim fun f p => ⟨f ⟨0, v.matrix_determinant_polynomial_ideal_saturation_main_theorems.1⟩, p.1 (Set.mem_univ _)⟩, ex,
    fun c' c h => ⟨ho c' c h, tg c' c h, fun μ W y m => li c' c h μ W W y m EventuallyEq.rfl⟩, fun μ => ⟨fun k y => ?_, fun ⟨w, k⟩ => ⟨w ∘ π, fun y => ?_⟩, fun k y => ?_⟩,
    fun c x m => matrix_determinant_diophantine_approximation.analytic_solution_set fb (ex c) m⟩
  · obtain ⟨c, W, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    exact ⟨c', W, li c' c h μ W W y m EventuallyEq.rfl p⟩
  · obtain ⟨c, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    refine ⟨c', li c' c h μ _ _ y m ((nb c' y m).mono fun z q => ?_) p⟩
    obtain ⟨-, t1, -, bound_on_bind_one_pow_height_bound_parameters⟩ := tg c' c h z q
    rw [pullback_vector_field, pullback_vector_field, bound_on_bind_one_pow_height_bound_parameters, Function.comp_apply, t1]
  · obtain ⟨c, W, θ, φ, p, q, r⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    have e : ∀ᶠ z in 𝓝 (c' y), pull_map Y.g c' z = pull_map Z.g c z := (nb c' y m).mono fun z u => by
      obtain ⟨-, t1, t2, -⟩ := tg c' c h z u
      rw [pull_map, pull_map, t2, v.g, t1]
    rw [← (h y m).2] at q r
    refine ⟨c', W, θ, φ, li c' c h μ W W y m EventuallyEq.rfl p, (e.and q).mono fun z u => ?_, (e.and r).mono fun z u => ?_⟩
    · rw [u.1]
      exact u.2
    · rw [u.1]
      exact u.2

end ideal_saturation_main_theorems.spectral_sl2_analytic
