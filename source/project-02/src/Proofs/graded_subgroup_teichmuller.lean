module
public import Proofs.witt_weighted_homogeneous_ideal
public import Proofs.witt_frobenius_truncation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace graded_subgroup_construction

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def graded_subgroup_from_omega (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) where
  F γ := (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0) (zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) ha hb
    show a * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def vars_avoiding_subgroup (u : tree_node_tree_pullback_submodule dep) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end graded_subgroup_construction

theorem inverse_existence_with_bounds_proved : graded_subgroup_construction := by
  intro p _ K _ _ ι dep m y
  refine ⟨bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.witt_partial_sum (m + 1) y, ?_, ?_, ?_⟩
  · rw [bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.truncate_frobenius_times_teichmuller]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : valuation_weight_filtration.coeff_in_filter_scaled (graded_subgroup_construction.graded_subgroup_from_omega p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.frobenius_preserves_weighted_homogeneous (m + 1) hI j hj
    change _ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.frobenius_preserves_weighted_homogeneous (Φ := graded_subgroup_construction.vars_avoiding_subgroup K dep u) (m + 1) (D := y) (fun i hi => hu i hi) j hj

end bounded_height_framework.height_bound_framework.polynomial_data_structure
