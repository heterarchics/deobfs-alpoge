module
public import Proofs.constant_approximation
public import Proofs.residue_valuation_derivative

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable (k) in
def eval_finite_support_sum (x : F) (α : place_type_measure_minkowski_constructions k F → F) : k := ∑ᶠ P : place_type_measure_minkowski_constructions k F, reduce_element k x P (α P)

theorem bounded_set_closed_mul {α β : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ valuation_module k F) (hβ : β ∈ valuation_module k F) : α * β ∈ valuation_module k F := by
  obtain ⟨D, hD⟩ := hα
  obtain ⟨E, hE⟩ := hβ
  exact ⟨D + E, fun P => by
    simpa [map_mul, WithZero.exp_add] using mul_le_mul' (hD P) (hE P)⟩

theorem bounded_set_closed_pow {α : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ valuation_module k F) (n : ℕ) : α ^ n ∈ valuation_module k F := by
  induction n with
  | zero => rw [pow_zero]; exact constant_function_bounded 1
  | succ n ih => simpa [pow_succ] using bounded_set_closed_mul ih hα

theorem bounded_set_closed_smul {α : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ valuation_module k F) (c : k) : c • α ∈ valuation_module k F := by
  obtain ⟨D, hD⟩ := hα
  exact ⟨D, (bounded_functional_submodule D).smul_mem c hD⟩

theorem bounded_set_finite_exceedance {α : place_type_measure_minkowski_constructions k F → F} (h : {P : place_type_measure_minkowski_constructions k F | ¬ P.1 (α P) ≤ 1}.Finite) :
    α ∈ valuation_module k F := by
  classical
  refine ⟨Finsupp.onFinset h.toFinset
    (fun P => if P ∈ h.toFinset then WithZero.log (P.1 (α P)) else 0)
    (fun P hP => by by_contra hc; exact hP (ite_eq_right hc)), fun P => ?_⟩
  rw [Finsupp.onFinset_apply]
  split_ifs with hP
  · have hS : ¬ P.1 (α P) ≤ 1 := by simpa using hP
    have h0 : P.1 (α P) ≠ 0 := fun e => hS (e ▸ zero_le)
    rw [WithZero.exp_log h0]
  · have hS : P.1 (α P) ≤ 1 := by simpa using hP
    simpa using hS

variable {x : F} (hx : dual_separation_condition k x)
include hx

private theorem exists_linear_map_extending_eval : ∃ ω : (place_type_measure_minkowski_constructions k F → F) →ₗ[k] k, differential_form_structure ω (finsupp_valuation k x) ∧
    ∀ α ∈ valuation_module k F, eval_finite_support_sum k x α = ω α := by
  obtain ⟨ω, hW, hω⟩ := exists_linear_map_with_valuation_property hx
  exact ⟨ω, hW, fun α hα => (hω α hα).symm⟩

theorem eval_additive_on_bounded {α β : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ valuation_module k F) (hβ : β ∈ valuation_module k F) :
    eval_finite_support_sum k x (α + β) = eval_finite_support_sum k x α + eval_finite_support_sum k x β := by
  obtain ⟨ω, -, hω⟩ := exists_linear_map_extending_eval hx
  rw [hω _ (add_mem hα hβ), hω _ hα, hω _ hβ, map_add]

theorem eval_smul_on_bounded {α : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ valuation_module k F) (c : k) :
    eval_finite_support_sum k x (c • α) = c * eval_finite_support_sum k x α := by
  obtain ⟨ω, -, hω⟩ := exists_linear_map_extending_eval hx
  rw [hω _ (bounded_set_closed_smul hα c), hω _ hα, map_smul, smul_eq_mul]

theorem derivation_sub_linear_recurrence_and_polynomial_bounds {α β : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ valuation_module k F) (hβ : β ∈ valuation_module k F) :
    eval_finite_support_sum k x (α - β) = eval_finite_support_sum k x α - eval_finite_support_sum k x β := by
  obtain ⟨ω, -, hω⟩ := exists_linear_map_extending_eval hx
  rw [hω _ (sub_mem hα hβ), hω _ hα, hω _ hβ, map_sub]

theorem derivation_finset_sum {ι : Type} (s : Finset ι) {α : ι → place_type_measure_minkowski_constructions k F → F} (hα : ∀ i ∈ s, α i ∈ valuation_module k F) :
    eval_finite_support_sum k x (∑ i ∈ s, α i) = ∑ i ∈ s, eval_finite_support_sum k x (α i) := by
  obtain ⟨ω, -, hω⟩ := exists_linear_map_extending_eval hx
  rw [hω _ (Submodule.sum_mem _ hα), map_sum]
  exact Finset.sum_congr rfl fun i hi => (hω _ (hα i hi)).symm

theorem derivation_const_zero_linear_recurrence_and_polynomial_bounds (f : F) : eval_finite_support_sum k x (fun _ => f) = 0 := by
  obtain ⟨ω, hW, hω⟩ := exists_linear_map_extending_eval hx
  rw [hω _ (constant_function_bounded f), hW.const]

theorem derivation_vanishes_on_kernel_linear_recurrence_and_polynomial_bounds {α : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ bounded_functional_submodule (finsupp_valuation k x)) :
    eval_finite_support_sum k x α = 0 := by
  obtain ⟨ω, hW, hω⟩ := exists_linear_map_extending_eval hx
  rw [hω _ ⟨_, hα⟩]
  exact (hW.kill _).2 le_rfl α hα

theorem derivation_change_base_point {t : F} (ht : dual_separation_condition k t) (α : place_type_measure_minkowski_constructions k F → F) :
    eval_finite_support_sum k t α = eval_finite_support_sum k x (dual_derivation k x t • α) := by
  unfold eval_finite_support_sum
  refine finsum_congr fun P => ?_
  rw [residue_change_of_variable hx ht P, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem derivation_induces_linear_map {α : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ valuation_module k F) :
    ∃ φ : F →ₗ[k] k, ∀ h : F, φ h = eval_finite_support_sum k x (h • α) := by
  obtain ⟨ω, -, hω⟩ := exists_linear_map_extending_eval hx
  refine ⟨ω ∘ₗ LinearMap.smulRight (LinearMap.id : F →ₗ[k] F) α, fun h => ?_⟩
  rw [hω _ ((valuation_module k F).smul_mem h hα)]
  rfl

theorem derivation_approximation_mod_basis (B : derivation_structure_standard_etale_charts k F) {α : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ valuation_module k F)
    (h0 : ∀ h ∈ bounded_element_submodule (finsupp_valuation k x - B), eval_finite_support_sum k x (h • α) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ bounded_functional_submodule B := by
  refine approximation_by_constant_function hx B hα fun h hh => ?_
  simpa [eval_finite_support_sum, mul_comm] using h0 h hh

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
