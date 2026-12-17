import Proofs.pullback_linearity_determinant_ratio
import Proofs.chart_transition_composition
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace pullback_positivity_and_local_frame_existence
variable {n : ℕ}

theorem posSemidef_2 (A : E n →L[ℝ] E n) {g : sq_matrix n} (h : g.PosSemidef) : (pull A g).PosSemidef := by
  have e : (to_matrix A)ᵀ = ((to_matrix A).map (starRingEnd ℂ))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [pull, e]
  exact h.conjTranspose_mul_mul_same _

theorem add_posdef_to_possemidef {g g' : sq_matrix n} (h : g.PosSemidef) (h' : g'.PosDef) {ε : ℝ} (hε : 0 < ε) : (g + (ε : ℂ) • g').PosDef :=
  Matrix.PosDef.posSemidef_add h (h'.smul (by exact_mod_cast hε))

theorem linear_map_preserves_reduction {φ ψ : E n → ℂ} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (a : ℂ) (k : Fin n) :
    power_basis_from_adjoin k (fun z => φ z + a * ψ z) y = power_basis_from_adjoin k φ y + a * power_basis_from_adjoin k ψ y ∧
      primrec_list_int_get k (fun z => φ z + a * ψ z) y = primrec_list_int_get k φ y + a * primrec_list_int_get k ψ y := by
  have e : fderiv ℝ (fun z => φ z + a * ψ z) y = fderiv ℝ φ y + a • fderiv ℝ ψ y :=
    (hφ.hasFDerivAt.add (hψ.hasFDerivAt.const_mul a)).fderiv
  simp only [power_basis_from_adjoin, primrec_list_int_get, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  constructor <;> ring

theorem property_closed_under_linear_combination_pullback_positivity_and_local_frame_existence {g g' : E n → sq_matrix n} {θ θ' : E n → Fin n → ℂ} {y : E n} (p : local_smooth_frame_condition g θ y) (p' : local_smooth_frame_condition g' θ' y) (a : ℂ) :
    local_smooth_frame_condition (fun z => g z + a • g' z) (fun z => θ z + a • θ' z) y := by
  filter_upwards [p, p'] with z q q'
  have d := fun j k => linear_map_preserves_reduction (((contDiffAt_pi.1 q.1) j).differentiableAt (by simp))
    (((contDiffAt_pi.1 q'.1) j).differentiableAt (by simp)) a k
  refine ⟨q.1.add (q'.1.const_smul a), fun j k => ⟨(d j k).1.trans ?_, (d j k).2.trans (Eq.trans ?_ (d k j).2.symm)⟩⟩
  · rw [(q.2 j k).1, (q'.2 j k).1]
    rfl
  · rw [(q.2 j k).2, (q'.2 j k).2]

theorem differentiable_local_congr {g g' : E n → sq_matrix n} {θ : E n → Fin n → ℂ} {y : E n} (p : local_smooth_frame_condition g θ y) (e : g =ᶠ[𝓝 y] g') :
    local_smooth_frame_condition g' θ y := by
  filter_upwards [p, e] with z q h
  rw [← h]
  exact q

theorem differentiable_implies_continuous_at (L : base_hypotheses_spectral_sl2_analytic_3) {g : E n → sq_matrix n} {θ : E n → Fin n → ℂ} {y : E n} (p : local_smooth_frame_condition g θ y) : ContinuousAt g y := by
  obtain ⟨m, ⟨G⟩⟩ := L.ideal_dimension_formula n
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 g θ y p).self_of_nhds.1 j k).continuousAt

variable {Z X : compact_riemannian_manifold_data n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c : refined_local_solution_data n Z.M} {c' : refined_local_solution_data n X.M} {z : Z.M}

theorem rep (C : extended_hypotheses_spectral_sl2_analytic_3) (hψ : homogeneous_system_with_derivations ψ F) (h : Pair ψ c c' z) :
    pull (fderiv ℝ (implies_loc ψ c c') (c z)) (pull_map X.g c' (implies_loc ψ c c' (c z))) =
      pull_map (fun z => pull (ring_hom_prod_det_eq ψ z) (X.g (ψ z))) c (c z) := by
  rw [inductive_hypothesis.chart_map_at_point h.2.2.1, pull_map, pull_map, c.left_inv h.2.2.1, c'.left_inv h.2.2.2,
    ← (((C.germ_at_zero n).1 _ (inductive_hypothesis.toP_is_polar C h.2.1 h.2.2.2)).2.2.2.2.2 _).1, ← (((C.germ_at_zero n).1 _ (inductive_hypothesis.is_polar C hψ z)).2.2.2.2.2 _).1,
    inductive_hypothesis.F_b_relation C hψ h]

theorem energy_functional (C : extended_hypotheses_spectral_sl2_analytic_3) (P : pullback_metric_transformation) (hψ : homogeneous_system_with_derivations ψ F) (hc : complex_differentiable_chart c) (hz : z ∈ c.source) :
    ∃ θ, local_smooth_frame_condition (pull_map (fun z => pull (ring_hom_prod_det_eq ψ z) (X.g (ψ z))) c) θ (c z) := by
  obtain ⟨c', θ, h1, h2, h3⟩ := X.energy_functional (ψ z)
  have h : Pair ψ c c' z := ⟨hc, h1, hz, h2⟩
  rw [← inductive_hypothesis.chart_map_at_point (c := c) hz] at h3
  exact ⟨_, differentiable_local_congr (P n _ θ _ _ (inductive_hypothesis.c_prime_is_valid C hψ h) h3) (inductive_hypothesis.eventually_eq_composition_chart hz ((inductive_hypothesis.eval_polynomial_at hψ.1 h).mono fun _ q => rep C hψ q))⟩

end pullback_positivity_and_local_frame_existence

theorem implication_chain : extended_hypotheses_spectral_sl2_analytic_3 → transfer_property_spectral_sl2_analytic → pullback_metric_transformation → continuous_determinant_ratio → strict_positivity_under_perturbation := fun C _ P D n Z X ψ F hψ => by
  refine ⟨fun ε hε => ⟨fun z => pullback_positivity_and_local_frame_existence.add_posdef_to_possemidef (pullback_positivity_and_local_frame_existence.posSemidef_2 _ (X.pos _).posSemidef) (Z.pos z) hε, fun z => ?_⟩,
    D n Z (fun z => pull (ring_hom_prod_det_eq ψ z) (X.g (ψ z))) fun z => ?_⟩
  · obtain ⟨c, θ, h1, h2, h3⟩ := Z.energy_functional z
    obtain ⟨θ', h4⟩ := pullback_positivity_and_local_frame_existence.energy_functional C P hψ h1 h2
    exact ⟨c, _, h1, h2, pullback_positivity_and_local_frame_existence.differentiable_local_congr (pullback_positivity_and_local_frame_existence.property_closed_under_linear_combination_pullback_positivity_and_local_frame_existence h4 h3 ε) (Eventually.of_forall fun y => (pullback_linearity.rep_add _ _ _ c y).symm)⟩
  · obtain ⟨θ, h⟩ := pullback_positivity_and_local_frame_existence.energy_functional C P hψ (Z.c_prime_is_valid z) (mem_chart_source _ z)
    exact ⟨_, Z.c_prime_is_valid z, mem_chart_source _ z, pullback_positivity_and_local_frame_existence.differentiable_implies_continuous_at C.tobase_hypotheses_spectral_sl2_analytic_3 h⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
