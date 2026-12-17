import Proofs.multiplicity_chart_invariance
import Proofs.holomorphic_lift_algebra
import Proofs.limsup_ratio_bound

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} {n : ℕ}

private lemma valuation_nonneg_on_module (U : structure_with_polynomial_data X n) (x : X) : 0 ≤ U.α x := by
  apply Real.log_nonneg
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private lemma sublevel_set_monotone_adding_constant [TopologicalSpace X] (U : structure_with_polynomial_data X n) (ψ : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    U.submatrix_adjugate_row ψ ⊆ U.submatrix_adjugate_row (ψ + t • U.α) := by
  rintro f ⟨V_smoothness_transfer, zero, top_val_eq⟩
  refine ⟨V_smoothness_transfer, zero, lt_of_le_of_lt ?_ top_val_eq⟩
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_nonneg ht (valuation_nonneg_on_module U x)]

theorem main_result_prop_b_valuation_dimension_and_covering_bounds : box_twist_len_implies_pullback_multiplicity_bound := by
  intro l cs _ _ n X X' _ _ U π e φ hU hπ hφ
  have homogeneous_submodule_as_span : U.valid_branch_chart := hU.1
  have h_generic : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := (l.weakly_differentiable_of_norm_bounded (n + 1) X U homogeneous_submodule_as_span).2.2.2.2.2.2.1
  have h_cong_lift : ∀ a b : ℝ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (a • (φ + b • U.α)) := fun a b =>
    Submodule.smul_mem _ a (Submodule.add_mem _ hφ (Submodule.smul_mem _ b (Submodule.subset_span h_generic)))
  have hfin := (l.chart_growth_finiteness (n + 1) X U homogeneous_submodule_as_span).2
  obtain ⟨c, hc⟩ := holomorphic_lift_algebra.pull_bound_by_fiber_degree l cs.separation U π e hU hπ
  have key := limsup_ratio_bounds.limsup_ratio_bound (n + 1) e
    (fun ε s => (((n + 1).factorial * dim ((U.pull π).submatrix_adjugate_row (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ))
    (fun ε s => (((n + 1).factorial * dim (U.submatrix_adjugate_row (s • (φ + ε • U.α)))) : ℝ)) (fun _ _ => by positivity)
    ?_ ?_
  · exact key
  · intro ε _
    have hε : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (φ + ε • U.α) := by simpa using h_cong_lift 1 ε
    obtain ⟨C, hC⟩ := (hfin _ hε).2.2.2.2
    refine ⟨(n + 1).factorial * C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with s hs
    have := hC s hs
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim (U.submatrix_adjugate_row (s • (φ + ε • U.α)))) : ℝ)
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hfac
      _ = (n + 1).factorial * C * s ^ (n + 1) := by ring
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max 1 ((c : ℝ) / ε))] with s hs
    have h_second_component_3 : (c : ℝ) ≤ s * ε := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) hs)
    set ψ := s • (φ + ε • U.α) with hψ
    have h1 : dim ((U.pull π).submatrix_adjugate_row (s • (φ ∘ π + ε • (U.pull π).α))) ≤ e * dim (U.submatrix_adjugate_row (ψ + (c : ℝ) • U.α)) :=
      hc ψ (h_cong_lift s ε)
    have h_sum_elim_eq_2 : ψ + (c : ℝ) • U.α + (s * ε - c) • U.α = s • (φ + (2 * ε) • U.α) := by
      funext x
      simp only [hψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h2 : U.submatrix_adjugate_row (ψ + (c : ℝ) • U.α) ⊆ U.submatrix_adjugate_row (s • (φ + (2 * ε) • U.α)) := by
      rw [← h_sum_elim_eq_2]
      exact sublevel_set_monotone_adding_constant U _ (by linarith)
    have := (hfin _ (h_cong_lift s (2 * ε))).1
    have h3 : dim (U.submatrix_adjugate_row (ψ + (c : ℝ) • U.α)) ≤ dim (U.submatrix_adjugate_row (s • (φ + (2 * ε) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono h2)
    have h4 : dim ((U.pull π).submatrix_adjugate_row (s • (φ ∘ π + ε • (U.pull π).α))) ≤
        e * dim (U.submatrix_adjugate_row (s • (φ + (2 * ε) • U.α))) := h1.trans (Nat.mul_le_mul_left e h3)
    have h5 : (dim ((U.pull π).submatrix_adjugate_row (s • (φ ∘ π + ε • (U.pull π).α))) : ℝ) ≤
        e * dim (U.submatrix_adjugate_row (s • (φ + (2 * ε) • U.α))) := by exact_mod_cast h4
    have hfac : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc (((n + 1).factorial * dim ((U.pull π).submatrix_adjugate_row (s • (φ ∘ π + ε • (U.pull π).α)))) : ℝ)
        ≤ (n + 1).factorial * (e * dim (U.submatrix_adjugate_row (s • (φ + (2 * ε) • U.α)))) :=
          mul_le_mul_of_nonneg_left h5 hfac
      _ = e * (((n + 1).factorial * dim (U.submatrix_adjugate_row (s • (φ + (2 * ε) • U.α)))) : ℝ) := by ring

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
