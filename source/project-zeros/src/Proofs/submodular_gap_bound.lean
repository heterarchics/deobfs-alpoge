module

public import Proofs.house_bound_entropy
public import Proofs.good_point_evaluation

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

namespace submodular_gap

theorem field_ext_rat_closed_under_add_nnreal {y : h.W.M.F} (hy : h.finite_step_range_condition y) (A : ℝ≥0) : h.finite_step_range_condition (y.is_rat_trunc A) := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _
    · exact hy.2 a
    · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _

theorem zero_is_valid_vertex : h.finite_step_range_condition (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs
    · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _
    · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _

theorem valid_assignment_preservation {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.finite_step_range_condition (z v)) (b : ℕ) : h.W.sub_module_closure_inductive (evaluation_subspace h z b) :=
  supremum_rank_additivity.of_pi_x h.toExt _ fun p => (hf p.1).2 _

theorem nonneg_submodular_gap : 0 ≤ h.W.M.top_val := by
  have h1 : finite_strict_complete_distance.is_pow_of_succ (⊥ : h.W.M.Sub Unit) ≤ finite_strict_complete_distance.is_pow_of_succ (⊤ : h.W.M.Sub Unit) := finite_strict_complete_distance.val_strictMono_x.monotone bot_le
  rw [finite_strict_complete_distance.rank_bot_zero] at h1
  exact h1

theorem submodular_gap_bound {ι : Type} [Fintype ι] (S T : h.W.M.Sub ι) :
    finite_strict_complete_distance.is_pow_of_succ S - finite_strict_complete_distance.is_pow_of_succ (S ⊓ T) ≤ Fintype.card ι * h.W.M.top_val := by
  have h0 : finite_strict_complete_distance.is_pow_of_succ (⊥ : h.W.M.Sub ι) ≤ finite_strict_complete_distance.is_pow_of_succ (S ⊓ T) := finite_strict_complete_distance.val_strictMono_x.monotone bot_le
  have h1 : finite_strict_complete_distance.is_pow_of_succ S ≤ finite_strict_complete_distance.is_pow_of_succ (⊤ : h.W.M.Sub ι) := finite_strict_complete_distance.val_strictMono_x.monotone le_top
  rw [finite_strict_complete_distance.rank_bot_zero] at h0
  rw [finite_strict_complete_distance.rank_top_formula] at h1
  linarith

end submodular_gap

open submodular_gap in
theorem uniform_lower_bound_exists (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.matrix_family_structure k), E.H ≤ H → E.twisted_all_steps_in_complement (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.finite_step_range_condition (z v)) → -C ≤ subspace_measure_difference h E (apply_scalar_to_family h z 1) 1 := by
  obtain ⟨C₁, hC₁, reduce_polynomial_identity_to_S⟩ := lower_bound_with_correction h k H
  set K : ℝ := (Fintype.card (Fin k × Fin (2 * 1)) : ℝ) * h.W.M.top_val with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (nonneg_submodular_gap h)
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C₁ * (2 * K) + C₁ * Real.log 2, add_nonneg (mul_nonneg hC₁ (by linarith)) (mul_nonneg hC₁ linear_le_tower), ?_⟩
  intro E hE h₀ z hz
  have coeff_complex_height_bound : ∀ v, h.finite_step_range_condition (apply_scalar_to_family h z 1 v) := fun v => field_ext_rat_closed_under_add_nnreal h (hz v) _
  have h3 := reduce_polynomial_identity_to_S E hE h₀ 1 le_rfl (apply_scalar_to_family h z 1) (fun _ => (0 : h.W.M.F)) (valid_assignment_preservation h _ coeff_complex_height_bound 1)
    (valid_assignment_preservation h _ (fun _ => zero_is_valid_vertex h) 1)
  rw [zero_eval_trivial.zero_function_evaluation_at_one_is_zero h E h₀] at h3
  have hA := submodular_gap_bound h (evaluation_subspace h (apply_scalar_to_family h z 1) 1) (evaluation_subspace h (fun _ => (0 : h.W.M.F)) 1)
  have hB := submodular_gap_bound h (evaluation_subspace h (fun _ => (0 : h.W.M.F)) 1) (evaluation_subspace h (apply_scalar_to_family h z 1) 1)
  rw [inf_comm] at hB
  simp only [Nat.cast_one, mul_one] at h3
  have hsum : C₁ * ((finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h (apply_scalar_to_family h z 1) 1) - finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h (apply_scalar_to_family h z 1) 1 ⊓ evaluation_subspace h (fun _ => (0 : h.W.M.F)) 1)) +
      (finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h (fun _ => (0 : h.W.M.F)) 1) -
        finite_strict_complete_distance.is_pow_of_succ (evaluation_subspace h (apply_scalar_to_family h z 1) 1 ⊓ evaluation_subspace h (fun _ => (0 : h.W.M.F)) 1))) ≤ C₁ * (2 * K) :=
    mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hC₁
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
