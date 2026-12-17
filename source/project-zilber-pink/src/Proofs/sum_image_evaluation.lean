module
public import Proofs.lattice_embedding_injective
public import Proofs.zmod_encoding_bounds
public import Proofs.perm_homomorphism_commutes
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

section indexing_map_density_and_fiber_bounds
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem sum_over_image_eq_sum_over_index {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    limit_of_frobenius_twists p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = one_point_weighted_sum_probabilistic_independence_bounds p c z 0 := by
  obtain rfl : nd = fun j => ((c j : K) : OnePoint K) := funext hnd
  unfold one_point_weighted_sum_probabilistic_independence_bounds
  rw [Int.cast_zero]

end indexing_map_density_and_fiber_bounds

variable {Y N' H' k : ℕ} {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G]

theorem core_evaluation_identity (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (Ê : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n)) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_apply_11 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (x : Fin k → (Bool × Fin H') × G)
    (cone_satisfaction : (construct_lattice_instance_additive_combinatorics_sieve (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_apply_11 hk ht hθ hθ₁ x).good_function_structure_probabilistic_independence_bounds P) :
    (construct_lattice_instance_additive_combinatorics_sieve (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_apply_11 hk ht hθ hθ₁ x).sieve_vector_construction P (w.A.res P)
        (w.cone_module_from_family P n ![om, om] Ê) =
      (w.core P).core_morphism_map (((k : ℝ) * t).toNNReal⁻¹ •
        (weighted_sum_from_classification (P : ℕ) (character_evaluation_onepoint (P : ℕ) Y H' G)
          (combined_measure_element (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (three_element_test_set Y N') G) (ensure_injective_map Y H' hk x)).box_sum_over_finite_set
          ((0 : positive_valuation_set (P : ℕ)) : OnePoint (positive_valuation_set (P : ℕ)))) := by
  set D := construct_lattice_instance_additive_combinatorics_sieve (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_apply_11 hk ht hθ hθ₁ x with hD
  set x' := ensure_injective_map Y H' hk x with hx'
  set c : Fin k → ℤ := fun j => indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' (x' j).1 with hc
  have h_cond : ∀ j, D.parameterized_level_map j = !![1, -(c j); 0, 1] := fun j => rfl
  have extended_node_to_base : ∀ j, D.negated_fin_embedding P j = (((c j : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
    intro j
    simp [matrix_data_structure_field_galois_approximation.negated_fin_embedding, h_cond]
  have aeval_gen_zero : ∀ j, character_evaluation_onepoint (P : ℕ) Y H' G (x' j) = (((c j : ℤ) : positive_valuation_set (P : ℕ)) : OnePoint (positive_valuation_set (P : ℕ))) := by
    intro j
    simp [character_evaluation_onepoint, proportional_entries_from, hc]
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply cone_satisfaction.1
    exact (extended_node_to_base a).trans ((congrArg _ hab).trans (extended_node_to_base b).symm)
  have hu : w.cone_module_from_family P n ![om, om] Ê = (w.core P).core_morphism_map (mollifier_function_construction (w.sys P h7) n om (Ê 0)) ⊞₂
      (w.core P).core_morphism_map (mollifier_function_construction (w.sys P h7) n om (Ê 1)) := by
    simp only [main_construction_data_additive_combinatorics_sieve.cone_module_from_family, modular_pair_constructions.fin2_sum_eq_binary_op, main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos h7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have h_theta_eq : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have res_f_eq : ∀ j, (w.A.res P).F (D.path_index j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction (w.A.res P) (three_element_test_set Y N')) := by
    intro j
    show (w.A.res P).F (((path_x.transcendence_degree ⊤ (three_element_test_set Y N')).scaling ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : equiv_relabeling_as_monodromy_matrix).1) = _
    obtain ⟨I, hI⟩ := top_level_finset_satisfies_property (three_element_test_set Y N')
    have hps : ((path_x.transcendence_degree ⊤ (three_element_test_set Y N')).scaling ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).exact_normal_structure := ⟨I, hI.scaling h_theta_eq⟩
    rw [← admissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action _ _ hps, admissible_structure_entropy_decomposition_determinant.scale _ _ _ hθ.ne' ⟨I, hI⟩, admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul,
      admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    rfl
  have almost_every : (fun j => t.toNNReal • ((w.cone_module_from_family P n ![om, om] Ê ⊞₂ (w.A.res P).F (D.ring_component_def j)) ⊞₂
      (w.A.res P).F (D.path_index j))) = fun j => (w.core P).core_morphism_map
        (combined_measure_element (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (three_element_test_set Y N') G (x' j)) := by
    funext j
    rw [res_f_eq j, hu]
    simp only [combined_measure_element, convolution_of_two_measures, Core.nnonneg_smul, Core.additive_probabilistic_independence_bounds, Core.map_preserves_group_smul, finset_construction,
      Core.localized_construction (w.core P) (is_loc_additive_combinatorics_sieve _ _ _)]
    rfl
  unfold matrix_data_structure_field_galois_approximation.sieve_vector_construction weighted_sum_from_classification
  rw [limit_component_identity, Core.nnonneg_smul]
  congr 1
  refine (sum_over_image_eq_sum_over_index (P : ℕ) (D.negated_fin_embedding P) c extended_node_to_base (fun j => t.toNNReal • ((w.cone_module_from_family P n ![om, om] Ê ⊞₂
    (w.A.res P).F (D.ring_component_def j)) ⊞₂ (w.A.res P).F (D.path_index j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).core_morphism_map (sum_over_image_eq_sum_over_index (P : ℕ) (fun j => character_evaluation_onepoint (P : ℕ) Y H' G (x' j)) c aeval_gen_zero
    fun j => combined_measure_element (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (three_element_test_set Y N') G (x' j))).symm
  rw [map_commutes_with_construction_probabilistic_independence_bounds (w.core P) c hinj]
  exact congrArg (fun z => one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c z 0) almost_every

end additive_combinatorics_sieve
