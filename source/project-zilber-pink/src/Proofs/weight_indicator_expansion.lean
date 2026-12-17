import Proofs.witt_frobenius_approximation_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.algebraic_number_theory_minkowski normed_smul_metric_space

variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private def indicator_function_witt_frobenius_approximation_main (n : ℕ) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : G.seminorm_structure dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0

private theorem weight_zero_on_empty (n : ℕ) :
    G.wt dep (n := n) (Z_F_family (∅ : Finset (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))) 0 = 0 := by
  funext q
  simp [G.wt, Z_F_family]

private theorem weight_insert_beta_additive (n : ℕ) {β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep} {T : Finset (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (Z_F_family (insert β T)) 0 = indicator_function_witt_frobenius_approximation_main n β + G.wt dep (Z_F_family T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, Z_F_family, indicator_function_witt_frobenius_approximation_main, hβ, G.partition_block.snd_2]
  · cases b <;> simp [G.wt, Z_F_family, indicator_function_witt_frobenius_approximation_main, hγ, G.partition_block.snd_2]

private theorem matrix_submatrix_single_entry {p : ℕ} [Fact p.Prime] (y : ι → witt_vector_over_Zp p) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :
    (Matrix.of (G.apply_group_element_at_index dep y fun α : G.seminorm_structure dep => Pi.single α (1 : witt_vector_over_Zp p))).submatrix
      (fun _ : Unit => (β, false)) id = single_entry_matrix_algebraic_number_theory_minkowski β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.apply_group_element_at_index, single_entry_matrix_algebraic_number_theory_minkowski, G.partition_block.b_matrix_equality_from_gamma]
  · cases b <;> simp [G.apply_group_element_at_index, single_entry_matrix_algebraic_number_theory_minkowski, G.partition_block.b_matrix_equality_from_gamma, hγ]

private theorem fun_eq_pi_single_at_index (n : ℕ) (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => indicator_function_witt_frobenius_approximation_main n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [indicator_function_witt_frobenius_approximation_main, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem recursive_expansion_formula_placeholder : recursive_expansion_formula := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj derivation_orbit_set hE hw
  have cone : ∀ T, matrix_field_construction ξ E y T =
      ξ E (Matrix.of (G.apply_group_element_at_index dep y fun α : G.seminorm_structure dep => Pi.single α (1 : witt_vector_over_Zp p))) (G.wt dep (Z_F_family T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, weight_zero_on_empty]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.seminorm_structure dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [derivation_orbit_set.smul E _ 0 0 hE hw, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
  · rw [cone, cone, weight_insert_beta_additive n hβ, derivation_orbit_set.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.seminorm_structure dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [derivation_orbit_set.sub E _ i _ hE hw]
    · rw [← matrix_submatrix_single_entry y β, ← fun_eq_pi_single_at_index n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [indicator_function_witt_frobenius_approximation_main]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
