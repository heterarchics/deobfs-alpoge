import Proofs.witt_frobenius_approximation_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.algebraic_number_theory_minkowski normed_smul_metric_space

namespace height_bound_transfer
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}

omit [Fintype σ] in
theorem basis_insert_decomposition {β : σ} {T : Finset σ} (h : β ∉ T) : finset_sum_zf (insert β T) = Pi.single β 1 + finset_sum_zf T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [finset_sum_zf, e, h]
  · simp [finset_sum_zf, e]

omit [Fintype σ] in
theorem empty_zero_height_bound_transfer : finset_sum_zf (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [finset_sum_zf]

theorem height_function_zero_at_zero (d : filtered_measure_data ζ κ j E) : filtered_measure ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (shifted_basis 0 E) 0 (sparse_weight_function n j 0 0) (d.eval_is_measurable_witt_vector_measure 0)
  have w : sparse_weight_function n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [sparse_weight_function]
  simp only [zero_smul, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2] at h
  change ζ (shifted_basis 0 E) (sparse_weight_function n j 0 0) = 0
  rw [w]
  exact h

theorem coeff_insert_recursion (d : filtered_measure_data ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    filtered_measure ζ j E 0 (finset_sum_zf (insert β T)) 0 = (d.mapped_generator β 0).up ⊞₂ filtered_measure ζ j E 0 (finset_sum_zf T) 0 := by
  have single := d.transform_single_left 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.transform_additive_witt_vector_measure, basis_insert_decomposition h, add_zero]

theorem phi_zero_at_zero {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (φ : weighted_family M) : good_shift_structure φ 0 0 0 := fun a => by
  rw [sub_zero, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs
  · exact le_top
  · exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_2 φ).le

theorem product_height_bound_transfer (d : filtered_measure_data ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, unitary_approximation_data (d.mapped_generator β) D c)
    (ξ : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : good_shift_structure ((u β).U (ξ β)).1 (d.mapped_generator β 0).up y ε) :
    good_shift_structure (finprod_unitary_approximation_setup fun β => ((u β).U (ξ β)).1) (d.mapped_generator β 0).up y ε := by
  set f : σ → weighted_family W.M := fun β => ((u β).U (ξ β)).1
  have cond_exp_invariant_under_equivalence : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).over_commute (d.distinct_coordinates_orthogonal ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : finprod_unitary_approximation_setup f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [finprod_unitary_approximation_setup, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => cond_exp_invariant_under_equivalence a b))
  have stab_u : ∀ a, probabilistic_independence_bounds.Stab ((Finset.univ.toList.erase β).map f).prod ((d.mapped_generator β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => probabilistic_independence_bounds.Stab φ _) (fun _ _ h h' => h.mul h') (probabilistic_independence_bounds.Stab.multiset_nil _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').stab_of_U (ξ β') fun z => (d.distinct_coordinates_orthogonal ne z 0).1 a
  rw [split]
  simpa using h.mul (good_shift_structure.zero_of_stab stab_u)

end height_bound_transfer

open height_bound_transfer in
theorem main_module_theorem_witt_frobenius_approximation_main : height_bound_transfer := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε h_cone_param h_shift_bound_3 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [empty_zero_height_bound_transfer, height_function_zero_at_zero d, h_cone_param, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact phi_zero_at_zero _
  | insert β T hβ ih =>
    rw [coeff_insert_recursion d hβ, h_shift_bound_3 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((product_height_bound_transfer d u ξ β (shift β)).box ih).mono (add_comm _ _).le

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_frobenius_approximation_main
