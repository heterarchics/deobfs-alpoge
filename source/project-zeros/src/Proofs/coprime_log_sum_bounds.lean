module

public import Proofs.shear_matrix_node_polynomials
public import Proofs.cyclic_shift_fiber_bounds
public import Proofs.degree_height_inequality
public import Proofs.additive_combinatorics_sieve_8
public import Proofs.entropy_degree_bounds
public import Proofs.submodule_coloring_predicate

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem e_equals_k_times_f : F.E.total_rank_sum = k * F.pair_relation_def := by
  show ∑ v, F.E.R v = k * F.pair_relation_def
  simp [F.r_formula_explicit_invariants]

theorem u_composition_identity (a : ℕ) (w v : Fin k) : F.E.u v (F.def_height_bounds_and_constructions_3 a w) = F.u a w v := by
  have h : F.E.parameterized_level_map v 0 0 = 1 ∧ F.E.parameterized_level_map v 0 1 = -F.node v := by
    rw [F.degree_shifted_eq v]; simp [foldr_update]
  simp only [matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.u, h.1, h.2, labeled_edge_structure.def_height_bounds_and_constructions_3, labeled_edge_structure.u]
  ring

theorem coprime_pair_from_projective_construction (a : ℕ) (w : Fin k) : IsCoprime (F.def_height_bounds_and_constructions_3 a w).1 (F.def_height_bounds_and_constructions_3 a w).2 :=
  ⟨1, -F.node w, by simp only [labeled_edge_structure.def_height_bounds_and_constructions_3]; ring⟩

theorem E_nonvanishing {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) : F.E.twisted_all_steps_in_complement (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w)) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp [int_pair_to_rat_pair, labeled_edge_structure.def_height_bounds_and_constructions_3] at h2
    omega
  · have e : F.E.integral_step_def v (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w)) = ((F.E.u v (F.def_height_bounds_and_constructions_3 a w) : ℤ) : ℚ) := by
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, F.E.cast v, matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.u, int_pair_to_rat_pair, matrix_map_int_to_ring, Matrix.map_apply]
      push_cast
      ring
    rw [e, u_composition_identity]
    exact_mod_cast hu w v

theorem nonneg_exponent_under_edge {p : ℚ × ℚ} (hp : F.E.twisted_all_steps_in_complement p) (e : ℕ) : 0 ≤ F.E.density_x e := by
  rw [← F.E.tomatrix_step_function_data_structure.eval_odd_identity_via_good_point hp e]
  exact finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _

theorem log_sum_expansion (w : Fin k) :
    F.fiber_weighted_sum w = ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)| := by
  have hd : F.eval_polynomial_at_node w = ∏ v ∈ Finset.univ.erase w, (F.node w - F.node v) := by
    simp [labeled_edge_structure.eval_polynomial_at_node, labeled_edge_structure.node_polynomial_product_step_function_and_node_energy, Polynomial.eval_prod]
  rw [labeled_edge_structure.fiber_weighted_sum, hd, Int.cast_prod, Finset.abs_prod, Real.log_prod]
  intro v boolean_component_weight
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase boolean_component_weight) (F.inj h).symm
  exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))

theorem log_sum_nonneg (w : Fin k) : 0 ≤ F.fiber_weighted_sum w := by
  rw [log_sum_expansion]
  refine Finset.sum_nonneg fun v boolean_component_weight => Real.log_nonneg ?_
  have : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase boolean_component_weight) (F.inj h).symm
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)

theorem node_weight_log_bound {H : ℕ} (hH : 1 ≤ H) (extended_node_to_base : ∀ v, |F.node v| ≤ H) (w : Fin k) :
    F.fiber_weighted_sum w ≤ k * Real.log (2 * H) := by
  have h_apply_3 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hl : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  rw [log_sum_expansion]
  calc ∑ v ∈ Finset.univ.erase w, Real.log |((F.node w - F.node v : ℤ) : ℝ)|
      ≤ ∑ v ∈ Finset.univ.erase w, Real.log (2 * H) := by
        refine Finset.sum_le_sum fun v boolean_component_weight => ?_
        have kernel_nonzero_2 : F.node w ≠ F.node v := fun h => (Finset.ne_of_mem_erase boolean_component_weight) (F.inj h).symm
        have h1 : (1 : ℝ) ≤ |((F.node w - F.node v : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 kernel_nonzero_2)
        refine Real.log_le_log (by linarith) ?_
        have h2 : |F.node w - F.node v| ≤ 2 * (H : ℤ) := by
          have := abs_sub (F.node w) (F.node v)
          linarith [extended_node_to_base w, extended_node_to_base v]
        have h3 : ((|F.node w - F.node v| : ℤ) : ℝ) ≤ ((2 * (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h3 ⊢
        linarith
    _ ≤ ∑ _v : Fin k, Real.log (2 * H) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hl
    _ = k * Real.log (2 * H) := by simp

theorem degree_as_negative_sum (d : entropy_structure A) : d.deg F.S = -∑ v, d.D (F.E.z v) := by
  have hw : ∀ v, A.sub_module_closure_inductive (reverse_window_sequence (F.E.z v) F.pair_relation_def) := fun v => matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property fun i => (F.E.fin v).2 _
  rw [labeled_edge_structure.S, d.degree_subprod_eq_sum hw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (F.E.z v) F.pair_relation_def := F.r_formula_explicit_invariants v ▸ F.E.int v
  rw [additive_combinatorics_sieve.degree_as_negated_step_sum d (F.E.fin v) hR, neg_neg, reverse_window_sequence, d.degree_union_sum fun i => (F.E.fin v).2 _]
  refine Finset.sum_bij (fun i _ => (F.pair_relation_def : ℤ) - (i : ℕ)) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun b hb => ?_) (fun i _ => ?_)
  · have := i.2
    simp only [Finset.mem_Ioc]
    omega
  · apply Fin.ext
    omega
  · simp only [Finset.mem_Ioc] at hb
    refine ⟨⟨((F.pair_relation_def : ℤ) - b).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · congr 2
    push_cast
    ring

theorem divisor_degree_step_expansion (d : entropy_structure A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    d.D (F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))) = ∑ n : Fin (k * (2 * F.pair_relation_def)),
      -d.deg ((F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))).step ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ))) := by
  rw [additive_combinatorics_sieve.degree_height_bounds.d_of_step_decomposition d F.E (coprime_pair_from_projective_construction F a w) (E_nonvanishing F ha hu w)]
  have h2 : 2 * F.E.total_rank_sum = k * (2 * F.pair_relation_def) := by rw [e_equals_k_times_f]; ring
  rw [h2, Fin.sum_univ_eq_sum_range (fun n => -d.deg ((F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))).step
      ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.pair_relation_def)),
    ← Finset.sum_range_reflect (fun n => -d.deg ((F.E.support_pair (int_pair_to_rat_pair (F.def_height_bounds_and_constructions_3 a w))).step
      ((F.E.total_rank_sum : ℝ) - (((k * (2 * F.pair_relation_def)) - n - 1 : ℕ) : ℝ)))) (k * (2 * F.pair_relation_def))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e : k * (2 * F.pair_relation_def) - (k * (2 * F.pair_relation_def) - 1 - j) - 1 = j := by omega
  simp only [e]

theorem sum_invariance_under_reindexing_coprime_edge_log_sum_bounds (f : Fin k → ℝ) (n : ℕ) : ∑ c, f (F.fin_cyclic_shift c n) = ∑ w, f w := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c => F.fin_cyclic_shift c n) (fun c => f (F.fin_cyclic_shift c n))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f w) (fun c hc => by rw [(Finset.mem_filter.1 hc).2]),
    Finset.sum_const, F.F_preimage_unique, one_smul]

end spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds
