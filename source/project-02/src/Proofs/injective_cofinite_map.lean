import Proofs.poly_derivative_closure
import Proofs.fiber_bijection_interpolation
import Proofs.analytic_function_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.derivative_map_closure
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type} [TopologicalSpace Y]

structure injective_cofinite_map_structure (φ : A) (U : structure_with_polynomial_data Y 1) (x : Y → A →ₐ[ℂ] ℂ) : Prop where
  prime_homogeneous_ideal_from_evaluation : U.connected_branch_chart
  proj : ∀ z ∈ U.Ω, x z φ = U.p z 0
  injOn : InjOn x U.Ω
  cofinite : (x '' U.Ω)ᶜ.Finite
  exists_ne_zero : ∀ y : A, y ≠ 0 → ∃ z ∈ U.Ω, x z y ≠ 0
  weakly_differentiable_of_norm_bounded : ∀ y : A, U.polynomial_growth_holomorphic fun z => x z y
  finite_zero_set_of_homomorphisms : ∀ h, U.polynomial_growth_holomorphic h → (∃ z ∈ U.Ω, h z ≠ 0) → {z ∈ U.Ω | h z = 0}.Finite

private theorem binary_valued_implies_preconnected {n : ℕ} {U : structure_with_polynomial_data Y n}
    (H : ∀ h : Y → ℂ, U.monodromy_around_circle h → (∀ z, h z = 0 ∨ h z = 1) → (∀ z ∈ U.Ω, h z = 0) ∨ ∀ z ∈ U.Ω, h z = 1) :
    IsPreconnected U.Ω := by
  classical
  intro U₁ U₂ hU₁ hU₂ hsub ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
  by_contra kernel_nonzero
  have V_smoothness_transfer : U.monodromy_around_circle fun z => if z ∈ U₁ then 1 else 0 := by
    intro O σ hσ ξ hξ
    have hcont : ContinuousAt σ ξ := hσ.2.1.continuousAt (hσ.1.mem_nhds hξ)
    have key : ∀ᶠ η in 𝓝 ξ, (σ η ∈ U₁ ↔ σ ξ ∈ U₁) := by
      rcases hsub (hσ.2.2 ξ hξ).1 with h | h
      · filter_upwards [hcont.preimage_mem_nhds (hU₁.mem_nhds h)] with η hη using iff_of_true hη h
      · filter_upwards [hcont.preimage_mem_nhds (hU₂.mem_nhds h), hσ.1.mem_nhds hξ] with η hη hO
        exact iff_of_false (fun h' => kernel_nonzero ⟨σ η, (hσ.2.2 η hO).1, h', hη⟩) fun h' => kernel_nonzero ⟨σ ξ, (hσ.2.2 ξ hξ).1, h', h⟩
    refine ((differentiableAt_const (if σ ξ ∈ U₁ then (1 : ℂ) else 0)).congr_of_eventuallyEq
      (key.mono fun η hη => ?_)).differentiableWithinAt
    simp only [Function.comp, hη]
  rcases H _ V_smoothness_transfer (fun z => by split_ifs <;> simp) with h | h
  · simpa [h₁] using h z₁ hz₁
  · have n : z₂ ∉ U₁ := fun h' => kernel_nonzero ⟨z₂, hz₂, h', h₂⟩
    simpa [n] using h z₂ hz₂

private theorem polynomial_growth_bound_derivative_map_closure {U : structure_with_polynomial_data Y 1} {h : Y → ℂ} (hh : U.polynomial_growth_holomorphic h) : ∃ a : ℕ, ∀ β : ℂ, ∃ M : ℝ,
    ∀ z ∈ U.Ω, U.p z 0 ∈ ball β 1 → ‖MvPolynomial.eval (U.p z) U.Δ ^ a * h z‖ ≤ M := by
  obtain ⟨a, C, hC, H⟩ := (submodule_generation_predicate.analytic_on_growth_bound_eventually hh).exists
  refine ⟨a, fun β => ⟨C * (1 + (‖β‖ + 1) ^ 2) ^ (a * (U.Δ.totalDegree + 1)), fun z hz hβ => ?_⟩⟩
  have hn : ‖U.p z 0‖ ≤ ‖β‖ + 1 := (norm_lt_of_mem_ball hβ).le
  have hq : squared_norm_sum_main_multivariable_approximation (U.p z) ≤ (‖β‖ + 1) ^ 2 := by
    rw [squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_one]
    gcongr
  have h0 := submodule_generation_predicate.cone_squared_norm_nonnegativity (U.p z)
  rw [norm_mul, norm_pow]
  refine (H z hz).trans ?_
  gcongr

theorem integral_closure_decomposition (E : core_hypotheses_bundle) {γ : ℕ} (hA : order_gap_property A γ) (hc : IsIntegrallyClosed A) :
    ∃ (k : ℕ) (φ : A) (b : Fin k → A) (U : structure_with_polynomial_data (ℂ × ℂ) 1) (x : ℂ × ℂ → A →ₐ[ℂ] ℂ),
      φ.1.order < 0 ∧ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b ∧ injective_cofinite_map_structure φ U x := by
  obtain ⟨k, hk, hγ⟩ : ∃ k, 0 < k ∧ 2 * γ ≤ k := ⟨2 * γ + 1, by omega, by omega⟩
  obtain ⟨hj, -⟩ := E.subalgebra_genus_properties_2.2 A γ hA
  obtain ⟨φ, hφA, hφ⟩ := hj k hγ
  obtain ⟨f, hfA, hf⟩ := hj (k + 1) (by omega)
  lift φ to A using hφA
  lift f to A using hfA
  obtain ⟨⟨b, hb⟩, ⟨c, hc0, -⟩, hfin, hF⟩ := E.disc_and_sep A γ k φ f hA hk hφ hf
  let u : integral_data k 0 := (c, fun i => i.elim0)
  obtain ⟨Δ, x, homogeneous_submodule_as_span, -, hx, hinj, infimum_related_value⟩ := E.section_space_on_open A γ k 0 φ f u hA hk hφ hf hc0 hc
  have H := interpolation_property_with_conditions E.disc_and_sep hA hk hφ hf (u := u) hc0 hb hx
  have hsep := (hF 0 u hc0).1
  have kernel_nonzero : ∀ y : A, y ≠ 0 → ∃ z ∈ u.def_X univ, x z y ≠ 0 := fun y hy => by
    by_contra! h
    exact hy (hinj y h)
  have hxi : InjOn x (u.def_X univ) := fun z hz z' hz' e =>
    Prod.ext (by rw [← (hx z hz).1, ← (hx z' hz').1, e]) (by rw [← (hx z hz).2, ← (hx z' hz').2, e])
  refine ⟨k, φ, b, convex_hull_of_map u Δ, x, by rw [hφ.hahn_order_preserved]; omega, hb, ⟨homogeneous_submodule_as_span, ?_, ?_⟩, fun z hz => (hx z hz).1, hxi, ?_, kernel_nonzero,
    fun y => ((infimum_related_value _).1 ⟨y, fun _ _ => rfl⟩).1, fun h hh ⟨z₀, hz₀, h₀⟩ => ?_⟩
  · obtain ⟨z, hz, -⟩ := kernel_nonzero 1 one_ne_zero
    exact ⟨z, hz⟩
  · refine binary_valued_implies_preconnected fun h V_smoothness_transfer height_zero_one_bound => ?_
    have hle : ∀ z, ‖h z‖ ≤ 1 := fun z => by rcases height_zero_one_bound z with e | e <;> simp [e]
    obtain ⟨e, he⟩ := (infimum_related_value h).2 ⟨⟨V_smoothness_transfer, 0, 1, fun z _ => by simpa using hle z⟩,
      fun β => ⟨1, one_pos, 1, fun z _ => hle z⟩⟩
    have hee : e * (e - 1) = 0 := hinj _ fun z hz => by
      rw [map_mul, map_sub, map_one, ← he z hz]
      rcases height_zero_one_bound z with e | e <;> simp [e]
    refine (mul_eq_zero.1 hee).imp (fun h0 z hz => ?_) fun h1 z hz => ?_
    · rw [he z hz, h0, map_zero]
    · rw [he z hz, sub_eq_zero.1 h1, map_one]
  · refine ((eventually_cofinite.1 hsep).biUnion fun T _ => hfin T).subset fun w hw => ?_
    exact mem_biUnion (x := w φ) (fun hs => hw ⟨_, H.algebraic_map_in_universe hs⟩) rfl
  · obtain ⟨a, ha⟩ := polynomial_growth_bound_derivative_map_closure hh
    obtain ⟨y, hy⟩ := (infimum_related_value fun z => MvPolynomial.eval ((convex_hull_of_map u Δ).p z) Δ ^ a * h z).2
      ⟨submodule_generation_predicate.bounded_product_v2 (submodule_generation_predicate.power_of_bounded_function_is_bounded (submodule_generation_predicate.mvpoly_eval_preserves_differentiability Δ) a) hh, fun β =>
        (ha β).elim fun M hM => ⟨1, one_pos, M, fun z hz => hM z ⟨mem_univ _, hz.2⟩ hz.1⟩⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact mul_ne_zero (pow_ne_zero a (homogeneous_submodule_as_span.2.1 z₀ hz₀)) h₀ ((hy z₀ hz₀).trans (map_zero _))
    refine Finite.of_finite_image (f := x) ((finite_zero_set_of_homomorphisms hb hfin y hy0).subset ?_) (hxi.mono fun z hz => hz.1)
    rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩
    exact (hy z hz).symm.trans (by rw [h0, mul_zero])

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.derivative_map_closure
