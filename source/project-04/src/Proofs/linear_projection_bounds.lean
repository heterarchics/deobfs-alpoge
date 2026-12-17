import Proofs.multivariate_poly_analytic

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace zarin_density_algebraic_independence
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {ι : Type} [Fintype ι] {W : ι → X → ℂ}

theorem linear_combination_preserves_property_zarin_density_algebraic_independence {k : ℕ} (hW : ∀ i, U.polynomial_growth_holomorphic (W i)) (A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ) (j : Fin k) :
    U.polynomial_growth_holomorphic fun x => A (fun i => W i x) j := by
  classical
  refine regular_function_eq_on (regular_finset_sum (s := Finset.univ) fun i _ =>
    bounded_product_v2 (hW i) (regular_constant_function (A (Pi.single i 1) j))) fun x _ => ?_
  have h : (fun i => W i x) = ∑ i, W i x • (Pi.single i 1 : ι → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem dual_basis_of_independent (sh : covering_basic_properties) (al : hypothesis_bundle_discriminant_height_main) (hU : U.connected_branch_chart) (hW : ∀ i, U.polynomial_growth_holomorphic (W i)) {a : ι}
    {b : Fin n → ι} (hi : U.Indep (W ∘ b) (W a)) : ∃ (A : (ι → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ) (C : ℝ),
      U.Indep (fun (j : Fin n) x => A (fun i => W i x) j.succ) (fun x => A (fun i => W i x) 0) ∧
        ∀ x ∈ U.Ω, ‖fun i => W i x‖ ≤ C * ‖A fun i => W i x‖ := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨k, A, C, hA, hC, hk⟩ := zarin_bound_from_irreducibility_condition (Z := span_set U W) ⟨_, x₀, hx₀, 0, rfl⟩
    (mv_poly_zero_product_on_analytic_set sh hU fun i => (hW i).1)
  have h₁ : n + 1 ≤ k := hk (n + 1) (Fin.cons a b)
    ((independence_via_linear_map W (LinearMap.funLeft ℂ ℂ (Fin.cons a b : Fin (n + 1) → ι))).2 hi)
  have h₂ : ¬ n + 2 ≤ k := fun hle => by
    have hA' : zarin_property (span_set U W) (LinearMap.funLeft ℂ ℂ (Fin.castLE hle) ∘ₗ A) :=
      hA.comp (Fin.castLE_injective hle)
    exact (al n X U _ hU (linear_combination_preserves_property_zarin_density_algebraic_independence hW _ 0)).1 _ (fun j => linear_combination_preserves_property_zarin_density_algebraic_independence hW _ j.succ)
      ((independence_via_linear_map W _).1 hA')
  obtain rfl : k = n + 1 := by omega
  exact ⟨A, C, (independence_via_linear_map W A).1 hA, fun x hx => norm_bound_via_linear_map hC hx⟩

private theorem norm_sq_shifted_ratio_identity {y : Fin (n + 1) → ℂ} {t : Fin n → ℂ} (h : y 0 ≠ 0)
    (ht : ∀ j, t j = y j.succ / y 0) : ‖y 0‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation t) = squared_norm_sum_main_multivariable_approximation y := by
  have h₀ : ‖y 0‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp only [squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum, ht, norm_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

private theorem norm_sq_bound_by_norm {κ : Type} [Fintype κ] {v : ι → ℂ} {w : κ → ℂ} {C : ℝ} (h : ‖v‖ ≤ C * ‖w‖) :
    squared_norm_sum_main_multivariable_approximation v ≤ Fintype.card ι * C ^ 2 * squared_norm_sum_main_multivariable_approximation w :=
  calc squared_norm_sum_main_multivariable_approximation v ≤ Fintype.card ι * ‖v‖ ^ 2 := quadratic_form_le_card_norm_sq v
    _ ≤ Fintype.card ι * (C * ‖w‖) ^ 2 := by gcongr
    _ = Fintype.card ι * C ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ Fintype.card ι * C ^ 2 * squared_norm_sum_main_multivariable_approximation w := by gcongr; exact norm_sq_le_quadratic_form_cone_bound_implication_chain w

end zarin_density_algebraic_independence

theorem four_hypotheses_implies_quadratic_recurrence : covering_implies_quadratic_recurrence_condition := by
  intro sh _ al re n X _ U ι _ W a b hU hW hi
  obtain ⟨A, C, hA, hC⟩ := zarin_density_algebraic_independence.dual_basis_of_independent sh al hU hW hi
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨V, J, hV, h⟩ := (re n X U (fun _ => 1) hU (regular_constant_function 1) ⟨x₀, hx₀, one_ne_zero⟩).2 _ _
    (fun j => zarin_density_algebraic_independence.linear_combination_preserves_property_zarin_density_algebraic_independence hW A j.succ) (zarin_density_algebraic_independence.linear_combination_preserves_property_zarin_density_algebraic_independence hW A 0) hA
  refine ⟨V, J, _, Fintype.card ι * C ^ 2 + Fintype.card (Fin (n + 1)) * ‖A.toContinuousLinearMap‖ ^ 2, hV,
    zarin_density_algebraic_independence.linear_combination_preserves_property_zarin_density_algebraic_independence hW A 0, fun x hx => ?_⟩
  obtain ⟨-, h₀, hp⟩ := h x hx
  rw [zarin_density_algebraic_independence.norm_sq_shifted_ratio_identity h₀ hp]
  have h₁ := zarin_density_algebraic_independence.norm_sq_bound_by_norm (hC x (refinement_domain_subset hV hx))
  have h₂ := zarin_density_algebraic_independence.norm_sq_bound_by_norm (A.toContinuousLinearMap.le_opNorm fun i => W i x)
  refine ⟨h₀, h₁.trans ?_, h₂.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (cone_squared_norm_nonnegativity _)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (cone_squared_norm_nonnegativity _)

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
