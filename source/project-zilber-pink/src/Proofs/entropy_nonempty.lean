module

public import Proofs.matrix_prime_defect
import Proofs.entropy_divisor_height_action

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_3 matrix_word_quotient_entropy

theorem nonempty_entropy_decomposition_determinant_5 (A : matroid_structure_entropy_decomposition_determinant_3) : Nonempty (entropy_structure A) := by
  classical
  obtain ⟨f, hf, φ, hφ, hr⟩ := exists_solution_of_nonzero A
  refine ⟨{
    deg := fun S => if h : A.sub_module_closure_inductive S then f (zmod_char_group_homomorphism S h) else 0
    summable := fun t _ => lattice_det_finite_for_expanded t
    nonpos := fun S h => by
      have := hr _ _ (.neg (zmod_char_group_homomorphism S h)); rw [map_neg, hφ] at this; simp only [dif_pos h]; linarith
    sum_submodule := fun S S' h h' => by
      have := hr _ _ (.add (zmod_char_group_homomorphism S h) (zmod_char_group_homomorphism S' h'))
      have := hr _ _ (.sub (zmod_char_group_homomorphism S h) (zmod_char_group_homomorphism S' h'))
      simp only [map_sub, map_add, hφ] at *
      simp only [dif_pos h, dif_pos h', dif_pos (good_closed_under_sum_type h h'), mk_word_add_mk_word h h']; linarith
    reindex := fun e S h => by simp only [dif_pos h, dif_pos (good_closed_under_matrix_map _ h), mk_word_map_eq e h]
    act := @fun g _ _ S h => by simp only [dif_pos h, dif_pos (is_unit_submodule_map g h), ← smul_quotient_mk_commutes g h, hf]
    step := fun U hU => by simpa only [dif_pos (base_case_is_good hU), hφ] using hr _ _ (.step hU)
    g_S_bound := fun g S h hg => by
      have := hr _ _ (.g_S_bound hg h); rw [map_sub, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (good_closed_under_matrix_map _ h)]; linarith
    cut := fun S h => by
      have := hr _ _ (.cut h); rw [map_sub, map_add, hφ, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (good_closed_under_matrix_preimage _ h), dif_pos (good_closed_under_matrix_map _ h)]; linarith }⟩

end entropy_decomposition_determinant
