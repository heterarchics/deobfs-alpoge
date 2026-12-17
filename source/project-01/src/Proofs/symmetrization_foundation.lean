import Mathlib
import Proofs.theta_series_modular_2
set_option autoImplicit false
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

open Module Topology

variable {g : ℕ}

private theorem sym_is_symmetric_symmetrization_bounds (z : upper_triangle_function g) : (sym z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sym, Matrix.of_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · obtain rfl := le_antisymm h2 h1
    rfl
  · simp only [h1, h2, dite_true, dite_false]
  · simp only [h1, h2, dite_true, dite_false]
  · exact absurd (le_total i j) (by tauto)

private theorem sym_is_linear (v z : upper_triangle_function g) (t : ℂ) : sym v + t • sym z = sym (v + t • z) := by
  ext i j
  simp only [sym, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> rfl

private theorem sym_eval_eq_original (z : upper_triangle_function g) (p : finset_inr_univ g) : sym z p.1.1 p.1.2 = z p := by
  simp [sym, p.2]

private theorem finite_subset_dual_separating {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have h_deformation : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, h_deformation])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ

theorem injective_fderiv_from_hypotheses_symmetric_matrix_foundation_3 : injective_fderiv_from_hypotheses_symmetric_matrix_foundation_2 := by
  intro _ rational_point_growth g M 𝒯 hL c₀ v ratio_le_sum_cross h0
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  let N : extended_index_type_sieve_bilinear_intersection_axioms g M → upper_triangle_function g → ℂ := fun c y => rational_theta_series M (sym y) c
  have hA : ∀ c, AnalyticAt ℂ (N c) v := fun c => (rational_point_growth g fun i => ((c i : ℕ) : ℚ) / M).1.1 v ratio_le_sum_cross
  have hR : ∀ c, DifferentiableAt ℂ (fun y => boltzmann_factor M c₀ (sym y) c) v := fun c => by
    simp only [boltzmann_factor, div_eq_mul_inv]
    exact (hA c).differentiableAt.mul ((hA c₀).differentiableAt.inv h0)
  have existence_of_differentiable_determinant_function : ∀ z : upper_triangle_function g, (∀ c, fderiv ℂ (fun y => boltzmann_factor M c₀ (sym y) c) v z = 0) → z = 0 := by
    intro z hz
    let ℓ : ℂ → upper_triangle_function g := fun t => v + t • z
    have hℓ : HasDerivAt ℓ z 0 := by
      simpa [ℓ] using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add v
    have nonneg_l : ℓ 0 = v := by simp [ℓ]
    have valuation_bound_submodule : HasDerivAt (fun t => N c₀ (ℓ t)) (fderiv ℂ (N c₀) v z) 0 :=
      (hA c₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ nonneg_l.symm
    have hsym : sym z = 0 := by
      refine hB.injective_linear_preserves_rank (sym v) ratio_le_sum_cross (sym z) (fderiv ℂ (N c₀) v z / N c₀ v) (sym_is_symmetric_symmetrization_bounds z) fun c => ?_
      have growth_factor_deriv_zero : HasDerivAt (fun t => boltzmann_factor M c₀ (sym (ℓ t)) c) 0 0 := by
        have := (hR c).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ nonneg_l.symm
        rw [hz c] at this
        exact this
      have aeval_homogeneous_scaling_independence_valuation : (fun t => N c (ℓ t)) =ᶠ[𝓝 0] fun t => boltzmann_factor M c₀ (sym (ℓ t)) c * N c₀ (ℓ t) :=
        (valuation_bound_submodule.continuousAt.eventually_ne (by simpa [nonneg_l, N] using h0)).mono fun t ht =>
          (div_mul_cancel₀ _ ht).symm
      have h_n_ne_zero := (growth_factor_deriv_zero.mul valuation_bound_submodule).congr_of_eventuallyEq aeval_homogeneous_scaling_independence_valuation
      have h_sum_elim_eq : (fun t : ℂ => rational_theta_series M (sym v + t • sym z) c) = fun t => N c (ℓ t) := by
        funext t
        simp only [N, ℓ, sym_is_linear]
      rw [h_sum_elim_eq, h_n_ne_zero.deriv, nonneg_l]
      simp only [N, boltzmann_factor]
      field_simp
      ring
    funext p
    rw [← sym_eval_eq_original z p, hsym]
    rfl
  obtain ⟨f, hf⟩ := finite_subset_dual_separating
    (fun c => (fderiv ℂ (fun y => boltzmann_factor M c₀ (sym y) c) v : upper_triangle_function g →ₗ[ℂ] ℂ)) existence_of_differentiable_determinant_function
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  refine (injective_iff_map_eq_zero _).mpr fun z hz => hf z fun p => ?_
  simpa using congrFun hz p

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
