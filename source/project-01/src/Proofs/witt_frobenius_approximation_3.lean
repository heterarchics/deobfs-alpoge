import Proofs.witt_frobenius_approximation_2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework_2.algebraic_number_theory_minkowski normed_smul_metric_space

theorem main_implication_chain_holds_witt_frobenius_approximation_main : main_implication_chain_witt_frobenius_approximation_main := by
  intro h_param_23 galois_embedding h_main_11 h_intro_var_2 h_intro_81 p _ _ W n ζ ξ κ l ι _ _ dep E s hp not_indep_x hC hE
  have hj : ∀ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, alg_hom_rename dep β < n := fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1)
  obtain ⟨b, hb⟩ := hC.action (alg_hom_rename dep) hj E hE
  let d : enriched_data ζ κ (alg_hom_rename dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => h_param_23 p (b.X β) (b.r_log_bound β) hp
  let iterated_power_tower_bounded_height_finiteness : (ι → witt_vector_over_Zp p) → ι → witt_vector_over_Zp p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep × s => hb q.1 (iterated_power_tower_bounded_height_finiteness q.2.1 q.1.1.1)
  obtain ⟨C, range_bdd_above⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (range_bdd_above ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (range_bdd_above ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D obtain_extra d_bound
  choose u hu using obtain_extra
  let u' : ∀ β, unitary_approximation_data (d.mapped_generator β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := galois_embedding p W n ζ κ (alg_hom_rename dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := h_intro_var_2 p W n ζ ξ κ dep E (iterated_power_tower_bounded_height_finiteness y) hj hC.construct_jacket_instance hE (h_main_11 p dep (iterated_power_tower_bounded_height_finiteness y))
  have h_dvd_discr : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, good_shift_structure ((u' β).U (x β)).1 (d.mapped_generator β 0).up
      (ξ E (single_entry_matrix_algebraic_number_theory_minkowski β (iterated_power_tower_bounded_height_finiteness y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (unit_action_iff_pair.1 (d_bound ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) h_dvd_discr.le)
  have alg_hom_result := h_intro_81 p W n ζ κ (alg_hom_rename dep) E d D _ u' x _ (matrix_field_construction ξ E (iterated_power_tower_bounded_height_finiteness y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := alg_hom_result.mono hcard a
  rw [hw x]
  simp only [step_map_x, mul_one]
  exact key

end bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
