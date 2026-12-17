module

public import Proofs.matrix_prime_defect
import Proofs.entropy_divisor_height

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space adelic_structure matrix_word_quotient_entropy

theorem nonempty_of_type_A (A : adelic_structure) : Nonempty (entropy_structure A) := by
  classical
  obtain ⟨f, hG, φ, hφ, height_bound_bilinear⟩ := exists_weight_homomorphism_bound A
  refine ⟨{
    deg := fun S => if h : A.sub_module_closure_inductive S then f (mk_word S h) else 0
    summable := fun t S h => matrix_weight_finite_submodule_elimination_and_entropy_2 t h
    nonpos := fun S h => ?_
    Sub_sum := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    mapped_sub := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := height_bound_bilinear _ _ (.neg (mk_word S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := height_bound_bilinear _ _ (.add (mk_word S h) (mk_word S' h'))
    have h₂ := height_bound_bilinear _ _ (.sub (mk_word S h) (mk_word S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (vanishing_product h h'), mk_word_add_mk_word h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (vanishing_map_forward _ h), mk_word_map_eq e h]
  · rw [dite_eq_left h, dite_eq_left (act_preserves g h), ← smul_quotient_mk_commutes g h, hG]
  · rw [dite_eq_left (filter_implies_vanishing hU), ← hφ]
    exact height_bound_bilinear _ _ (.step hU)
  · have := height_bound_bilinear _ _ (.mapped_sub hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (vanishing_map_forward _ h)]
    linarith
  · have := height_bound_bilinear _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (vanishing_map_forward _ h), dite_eq_left (vanishing_map_backward _ h)]
    linarith

end entropy_decomposition_determinant
