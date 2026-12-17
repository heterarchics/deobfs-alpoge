module
public import Proofs.cone_defect_estimates

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller

variable {p : ℕ} [Fact p.Prime]

theorem cone_dist_symm (γ γ' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ γ' = inner_product_module_map_teichmuller p γ' γ := by
  unfold inner_product_module_map_teichmuller
  congr 1
  funext μ
  ring

theorem cone_integral_scalar_right (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : inner_product_module_map_teichmuller p δ (t • γ) = t * inner_product_module_map_teichmuller p δ γ := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem cone_dist_zero_right (δ : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p δ 0 = 0 := by
  unfold inner_product_module_map_teichmuller
  simp

theorem summable_preserves_property_p {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, measurable_bdd_above_on_Ico p (f q)) :
    measurable_bdd_above_on_Ico p (∑ q ∈ t, f q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact measurable_bdd_above_on_Ico.const (p := p) 0
  | insert q t hq ih =>
    rw [Finset.sum_insert hq]
    exact (hf q (Finset.mem_insert_self q t)).add (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

theorem cone_integral_finite_linear_combination {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, measurable_bdd_above_on_Ico p (f q))
    {δ : ℝ → ℝ≥0} (hδ : measurable_bdd_above_on_Ico p δ) :
    inner_product_module_map_teichmuller p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * inner_product_module_map_teichmuller p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using cone_dist_zero_right (p := p) δ
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq' := hf q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, measurable_bdd_above_on_Ico p (f r) := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [p_functional_additive_in_second_arg (hq'.smul (w q)) (summable_preserves_property_p t _ fun r hr => (ht r hr).smul (w r)) hδ, cone_integral_scalar_right,
      ih ht]

end additive_combinatorics_sieve.Cone.cone_integral_bounds
