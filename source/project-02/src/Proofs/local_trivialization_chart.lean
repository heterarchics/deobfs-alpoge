import Proofs.analytic_root_selection
import Proofs.covering_map_trivialization
import Proofs.monic_poly_decomposition

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.analytic_root_trivialization
open submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : structure_with_polynomial_data B 1} {u : B → integral_data k d} {Δ : MvPolynomial (Fin 2) ℂ}
  {O : Set (lifting_data_valuation_ring_axioms 2)} {O₁ : Set (lifting_data_valuation_ring_axioms 1)} {σ : Fin U.degree_2 → lifting_data_valuation_ring_axioms 1 → B} {g : Fin U.degree_2 → Fin k → lifting_data_valuation_ring_axioms 2 → ℂ}

structure good_parametrization_structure (u : B → integral_data k d) (Δ : MvPolynomial (Fin 2) ℂ) (O : Set (lifting_data_valuation_ring_axioms 2)) (O₁ : Set (lifting_data_valuation_ring_axioms 1))
    (σ : Fin U.degree_2 → lifting_data_valuation_ring_axioms 1 → B) (g : Fin U.degree_2 → Fin k → lifting_data_valuation_ring_axioms 2 → ℂ) : Prop where
  isOpen : IsOpen O
  basis_element_in_submodule : ∀ ζ ∈ O, lift_to_extended_index ζ ∈ O₁
  eval_ne : ∀ ζ ∈ O, MvPolynomial.eval ζ Δ ≠ 0
  lintegral_tsum_ite_eq_change_of_vars : ∀ i, U.local_section O₁ (σ i)
  bijOn : ∀ v ∈ O₁, BijOn (fun i => σ i v) univ (U.fiber_of_p v)
  roots : ∀ i, ∀ ζ ∈ O, BijOn (fun j => g i j ζ) univ {Y | ((u (σ i (lift_to_extended_index ζ))).F (ζ 1)).IsRoot Y}
  differentiableOn : ∀ i j, DifferentiableOn ℂ (g i j) O

def unit_graph_submodule (σ : Fin U.degree_2 → lifting_data_valuation_ring_axioms 1 → B) (g : Fin U.degree_2 → Fin k → lifting_data_valuation_ring_axioms 2 → ℂ) (a : Fin U.degree_2 × Fin k)
    (ζ : lifting_data_valuation_ring_axioms 2) : B × ℂ × ℂ := (σ a.1 (lift_to_extended_index ζ), ζ 1, g a.1 a.2 ζ)

theorem analytic_eval_on_curve (l : entropy_admissibility) (hu : ∀ p, U.monodromy_around_circle fun x => (u x).1 p) {τ : lifting_data_valuation_ring_axioms 1 → B} (hτ : U.local_section O₁ τ)
    {ξ : lifting_data_valuation_ring_axioms 2} (hξ : lift_to_extended_index ξ ∈ O₁) (Y : ℂ) :
    AnalyticAt ℂ (fun v : lifting_data_valuation_ring_axioms 2 × ℂ => ((u (τ (lift_to_extended_index v.1))).F (v.1 1)).eval v.2) (ξ, Y) := by
  have h1 : AnalyticAt ℂ (fun v : lifting_data_valuation_ring_axioms 2 × ℂ => v.1 1) (ξ, Y) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt ξ).comp_of_eq analyticAt_fst rfl
  have h2 : ∀ p, AnalyticAt ℂ (fun v : lifting_data_valuation_ring_axioms 2 × ℂ => (u (τ (lift_to_extended_index v.1))).1 p) (ξ, Y) := fun p =>
    (((l.pole_instance.complex_analytic_subalgebra_discriminant_fiber_algebra 1 O₁ hτ.1).1 _ (hu p O₁ τ hτ)).1 _ hξ).comp_of_eq
      ((projection_analytic ξ).comp_of_eq analyticAt_fst rfl) rfl
  simp only [integral_data.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  exact ((analyticAt_snd.pow _).sub (h1.pow _)).add (Finset.analyticAt_fun_sum _ fun p _ =>
    ((h2 p).mul (h1.pow _)).mul (analyticAt_snd.pow _))

theorem exists_interpolation_data (l : entropy_admissibility) (hk : 0 < k) (hU : U.valid_branch_chart) (hu : ∀ p, U.monodromy_around_circle fun x => (u x).1 p)
    (hΔ : discriminant_separability_condition U u Δ) {ξ : lifting_data_valuation_ring_axioms 2} (hξ : MvPolynomial.eval ξ Δ ≠ 0) :
    ∃ O O₁, ∃ (σ : Fin U.degree_2 → lifting_data_valuation_ring_axioms 1 → B) (g : Fin U.degree_2 → Fin k → lifting_data_valuation_ring_axioms 2 → ℂ), ξ ∈ O ∧ good_parametrization_structure u Δ O O₁ σ g := by
  obtain ⟨h0, hs⟩ := hΔ ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant l.lintegral_tsum_ite_eq_change_of_vars hU h0
  have hm := mem_ball_self (x := lift_to_extended_index ξ) hr
  choose g hg hroots using fun i => analytic_root_bijection (P := fun ζ => (u (σ i (lift_to_extended_index ζ))).F (ζ 1))
    (analytic_eval_on_curve l hu (h1 i) hm) (fun ζ => discriminant_fiber_algebra.F_T_monic hk _ _) (fun ζ => discriminant_fiber_algebra.transformed_poly_degree hk _ _)
    (hs _ ((h2 _ hm).mapsTo (mem_univ i)))
  obtain ⟨O, hO, hopen, h_ball_exists⟩ := _root_.eventually_nhds_iff.1
    ((projection_continuous_analytic_root_trivialization.continuousAt.eventually (ball_mem_nhds _ hr)).and
      (((mv_polynomial_nonzero_set_open Δ).eventually_mem hξ).and ((eventually_all.2 hroots).and
        (eventually_all.2 fun i => eventually_all.2 fun j => (hg i j).eventually_analyticAt))))
  exact ⟨O, _, σ, g, h_ball_exists, hopen, fun ζ h => (hO ζ h).1, fun ζ h => (hO ζ h).2.1, h1, h2,
    fun i ζ h => (hO ζ h).2.2.1 i, fun i j ζ h => ((hO ζ h).2.2.2 i j).differentiableAt.differentiableWithinAt⟩

omit [TopologicalSpace B] in
theorem projection_composes_to_base (z : B × ℂ × ℂ) : lift_to_extended_index ((discriminant_root_set U u Δ).p z) = U.p z.1 := projection_first_component _ _

theorem continuous_on_projection (l : entropy_admissibility) (hU : U.valid_branch_chart) : ContinuousOn (discriminant_root_set U u Δ).p (discriminant_root_set U u Δ).Ω := by
  have h : ContinuousOn (fun z : B × ℂ × ℂ => U.p z.1) (discriminant_root_set U u Δ).Ω :=
    (l.lintegral_tsum_ite_eq_change_of_vars 1 B U hU).1.comp continuous_fst.continuousOn fun z hz => hz.1
  exact continuousOn_pi.2 (Fin.forall_fin_two.2
    ⟨continuousOn_pi.1 h 0, (continuous_fst.comp continuous_snd).continuousOn⟩)

namespace good_parametrization_structure

theorem chart_map_inverts_projection (h : good_parametrization_structure u Δ O O₁ σ g) (a : Fin U.degree_2 × Fin k) {ζ : lifting_data_valuation_ring_axioms 2} (hζ : ζ ∈ O) :
    (discriminant_root_set U u Δ).p (unit_graph_submodule σ g a ζ) = ζ :=
  funext (Fin.forall_fin_two.2 ⟨congrFun ((h.lintegral_tsum_ite_eq_change_of_vars a.1).2.2 _ (h.basis_element_in_submodule ζ hζ)).2 0, rfl⟩)

theorem chart_map_maps_into_domain (h : good_parametrization_structure u Δ O O₁ σ g) (a : Fin U.degree_2 × Fin k) : (discriminant_root_set U u Δ).local_section O (unit_graph_submodule σ g a) := by
  refine ⟨h.isOpen, ((h.lintegral_tsum_ite_eq_change_of_vars a.1).2.1.comp projection_continuous_analytic_root_trivialization.continuousOn h.basis_element_in_submodule).prodMk
    ((continuous_apply 1).continuousOn.prodMk (h.differentiableOn _ _).continuousOn), fun ζ hζ =>
      ⟨⟨((h.lintegral_tsum_ite_eq_change_of_vars a.1).2.2 _ (h.basis_element_in_submodule ζ hζ)).1, ?_, (h.roots a.1 ζ hζ).mapsTo (mem_univ a.2)⟩, h.chart_map_inverts_projection a hζ⟩⟩
  exact (congrArg (MvPolynomial.eval · Δ) (h.chart_map_inverts_projection a hζ)).trans_ne (h.eval_ne ζ hζ)

theorem surjectivity_of_chart_covering (h : good_parametrization_structure u Δ O O₁ σ g) {z : B × ℂ × ℂ} (hz : z ∈ (discriminant_root_set U u Δ).Ω)
    (hO : (discriminant_root_set U u Δ).p z ∈ O) {i : Fin U.degree_2} (hi : σ i (U.p z.1) = z.1) :
    ∃ j, unit_graph_submodule σ g (i, j) ((discriminant_root_set U u Δ).p z) = z := by
  obtain ⟨j, -, hj⟩ := (h.roots i _ hO).surjOn (show z.2.2 ∈ _ by
    rw [mem_ofPred_eq, projection_composes_to_base, hi]
    exact hz.2.2)
  exact ⟨j, Prod.ext ((congrArg (σ i) (projection_composes_to_base z)).trans hi) (Prod.ext rfl hj)⟩

theorem chart_map_bijection_on_fiber (h : good_parametrization_structure u Δ O O₁ σ g) {ζ : lifting_data_valuation_ring_axioms 2} (hζ : ζ ∈ O) :
    BijOn (fun a => unit_graph_submodule σ g a ζ) univ ((discriminant_root_set U u Δ).fiber_of_p ζ) := by
  refine ⟨fun a _ => (h.chart_map_maps_into_domain a).2.2 ζ hζ, ?_, ?_⟩
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - e
    obtain rfl : i = i' := (h.bijOn _ (h.basis_element_in_submodule ζ hζ)).injOn (mem_univ i) (mem_univ i') (congrArg Prod.fst e)
    rw [(h.roots i ζ hζ).injOn (mem_univ j) (mem_univ j') (congrArg (fun z => z.2.2) e)]
  · rintro z ⟨hz, rfl⟩
    have hb := h.basis_element_in_submodule _ hζ
    rw [projection_composes_to_base] at hb
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hb).surjOn (show z.1 ∈ U.fiber_of_p (U.p z.1) from ⟨hz.1, rfl⟩)
    obtain ⟨j, hj⟩ := h.surjectivity_of_chart_covering hz hζ hi
    exact ⟨(i, j), mem_univ _, hj⟩

theorem chart_map_local_inverse_eventually (h : good_parametrization_structure u Δ O O₁ σ g) (l : entropy_admissibility) (hU : U.valid_branch_chart) (a : Fin U.degree_2 × Fin k)
    {ζ : lifting_data_valuation_ring_axioms 2} (hζ : ζ ∈ O) :
    ∀ᶠ z in 𝓝[(discriminant_root_set U u Δ).Ω] (unit_graph_submodule σ g a ζ), unit_graph_submodule σ g a ((discriminant_root_set U u Δ).p z) = z := by
  obtain ⟨i, j⟩ := a
  have h1 : Tendsto Prod.fst (𝓝[(discriminant_root_set U u Δ).Ω] (unit_graph_submodule σ g (i, j) ζ)) (𝓝[U.Ω] (σ i (lift_to_extended_index ζ))) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun z hz => hz.1
  have h2 : Tendsto (discriminant_root_set U u Δ).p (𝓝[(discriminant_root_set U u Δ).Ω] (unit_graph_submodule σ g (i, j) ζ)) (𝓝 ζ) := by
    have := continuous_on_projection l hU _ ((h.chart_map_maps_into_domain (i, j)).2.2 ζ hζ).1
    rwa [ContinuousWithinAt, h.chart_map_inverts_projection _ hζ] at this
  have h3 : ∀ᶠ z in 𝓝[(discriminant_root_set U u Δ).Ω] (unit_graph_submodule σ g (i, j) ζ), ∀ j', j' ≠ j →
      g i j' ((discriminant_root_set U u Δ).p z) ≠ z.2.2 := by
    refine eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hj => ?_
    refine ((((h.differentiableOn i j').continuousOn.continuousAt (h.isOpen.mem_nhds hζ)).tendsto.comp h2).prodMk_nhds
      (continuous_snd.comp continuous_snd).continuousWithinAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds fun e => hj ?_)
    exact (h.roots i ζ hζ).injOn (mem_univ j') (mem_univ j) e
  filter_upwards [self_mem_nhdsWithin, h1.eventually ((l.lintegral_tsum_ite_eq_change_of_vars 1 B U hU).2.2.2.1 O₁ _ (h.lintegral_tsum_ite_eq_change_of_vars i) _ (h.basis_element_in_submodule ζ hζ)),
    h2.eventually (h.isOpen.mem_nhds hζ), h3] with z hz hi hO kernel_nonzero
  obtain ⟨j', hj'⟩ := h.surjectivity_of_chart_covering hz hO hi
  obtain rfl : j' = j := by_contra fun hj => kernel_nonzero j' hj (congrArg (fun z => z.2.2) hj')
  exact hj'

end good_parametrization_structure

variable (l : entropy_admissibility) (hk : 0 < k) (hU : U.valid_branch_chart) (hu : ∀ p, U.monodromy_around_circle fun x => (u x).1 p) (hΔ : discriminant_separability_condition U u Δ)
  (h₀ : Δ ≠ 0)
include l hk hU hu hΔ h₀

theorem trivialization_satisfies_covering_condition : (discriminant_root_set U u Δ).valid_branch_chart := by
  refine chart_data_implies_manifold_structure h₀ (fun z hz => hz.2.1) (continuous_on_projection l hU) fun ξ hξ => ?_
  obtain ⟨O, O₁, σ, g, h_ball_exists, h⟩ := exists_interpolation_data l hk hU hu hΔ hξ
  exact ⟨_, inferInstance, O, unit_graph_submodule σ g, h.isOpen, h_ball_exists, h.chart_map_maps_into_domain, fun a ζ hζ => h.chart_map_local_inverse_eventually l hU a hζ,
    fun ζ hζ => h.chart_map_bijection_on_fiber hζ⟩

theorem differentiable_on_composition_implies_property {F : B × ℂ × ℂ → ℂ} (hF : ∀ O O₁ (σ : Fin U.degree_2 → lifting_data_valuation_ring_axioms 1 → B) g a, good_parametrization_structure u Δ O O₁ σ g →
    DifferentiableOn ℂ (F ∘ unit_graph_submodule σ g a) O) : (discriminant_root_set U u Δ).monodromy_around_circle F := by
  refine ((l.lintegral_tsum_ite_eq_change_of_vars 2 _ _ (trivialization_satisfies_covering_condition l hk hU hu hΔ h₀)).2.2.2.2.1 F).2 fun z hz => ?_
  obtain ⟨O, O₁, σ, g, hO, h⟩ := exists_interpolation_data l hk hU hu hΔ hz.2.1
  obtain ⟨a, -, ha⟩ := (h.chart_map_bijection_on_fiber hO).surjOn (show z ∈ _ from ⟨hz, rfl⟩)
  exact ⟨O, unit_graph_submodule σ g a, h.chart_map_maps_into_domain a, hO, ha, hF O O₁ σ g a h⟩

theorem second_projection_satisfies_property : (discriminant_root_set U u Δ).monodromy_around_circle fun z => z.2.2 :=
  differentiable_on_composition_implies_property l hk hU hu hΔ h₀ fun _ _ _ _ a h => h.differentiableOn a.1 a.2

theorem first_projection_lift_property {f : B → ℂ} (hf : U.monodromy_around_circle f) : (discriminant_root_set U u Δ).monodromy_around_circle fun z => f z.1 :=
  differentiable_on_composition_implies_property l hk hU hu hΔ h₀ fun _ _ _ _ a h => (hf _ _ (h.lintegral_tsum_ite_eq_change_of_vars a.1)).comp
    (fun ζ _ => (projection_analytic ζ).differentiableAt.differentiableWithinAt) h.basis_element_in_submodule

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.analytic_root_trivialization
