import Proofs.lie_representation_classification
import Proofs.cartan_matrix_d_action
import Proofs.coordinate_reduction_lattice
import Proofs.root_step_index_equivariance

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive.T
open Matrix Finset almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.LT
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {x y z : integer_vector r}

theorem coordinate_removal_property (x : integer_vector r) (i : Fin r) : W_x_T_l A x (x - A *ᵥ Pi.single i (x i)) :=
  ⟨_, weight_lattice_closure.z.s 0 i, by rw [zero_vecMul, sub_zero, zero_add]⟩
theorem relation_transitivity_cartan_type_decomposition (a : W_x_T_l A x y) (b : W_x_T_l A y z) : W_x_T_l A x z := by
  obtain ⟨m, o, rfl⟩ := a
  obtain ⟨m', o', rfl⟩ := b
  refine ⟨m + m', ?_, by rw [mulVec_add, sub_sub]⟩
  induction o' with
  | z => rwa [add_zero]
  | s k i _ h => rw [← add_assoc, sub_sub, ← vecMul_transpose, ← add_vecMul]; exact h.s _ i
theorem sign_type_from_embedding : lie_algebra_diagonalization_property := fun r A 𝓜 eval_shift_hom sym l m z => by
  obtain ⟨N, fin_sum_inclusion⟩ := exists_positive_definite_form eval_shift_hom sym
  have h : cartan_matrix_condition A := ⟨sym, eval_shift_hom.two, eval_shift_hom.neg, fin_sum_inclusion.pos, by simpa using l, fun S _ n c =>
    coe_eq_univ.1 (eval_shift_hom.con S n fun i a j => c i a j (mem_univ j))⟩
  have inverse_right_mul_eq_one : ∀ μ ∈ 𝓜, matrix_entries_in_subring_factorization_bound_matrix_iterates A μ := fun μ a v q => m μ a v (fin_sum_inclusion.unit_dot_product_implies_local_solution_data q.1)
  suffices matrix_decomposition_property A 𝓜 by
    obtain ⟨e, f, a, t⟩ := this
    refine ⟨e, f, fun μ k => (h.replace_form e).weyl_chamber_invariance (fun x => ⟨0, .z, by rw [mulVec_zero, sub_zero]⟩) (fun x _ i => relation_transitivity_cartan_type_decomposition (coordinate_removal_property x i))
      (fun x y i p => ?_) ((inverse_right_mul_eq_one μ k).replace_form e) ?_ (a μ k), t⟩
    · convert relation_transitivity_cartan_type_decomposition p (coordinate_removal_property _ i) using 1
      rw [sub_sub, ← mulVec_add, ← Pi.single_add, Pi.sub_apply, show (A.submatrix e e *ᵥ Pi.single i (y i)) i = 2 * y i from
        (dotProduct_single _ _ _).trans (congrArg (· * _) (eval_shift_hom.two _)), show y i + (y i - 2 * y i) = 0 by ring, Pi.single_zero,
        mulVec_zero, sub_zero]
    obtain ⟨_, _, _, _, _, _, t⟩ := t
    exact (t.mu _ ⟨μ, k, rfl⟩).1
  have k : ∀ {n} {X : Matrix (Fin n) (Fin n) ℤ}, Is A X →
      (∀ {𝓝}, cartan_matrix_condition X → (∀ μ ∈ 𝓝, matrix_entries_in_subring_factorization_bound_matrix_iterates X μ) → (∃ x ∈ 𝓝, x ≠ 0) → matrix_decomposition_property X 𝓝) → matrix_decomposition_property A 𝓜 := fun ⟨e, q⟩ t => by
    obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
    subst q
    obtain ⟨x, a, d⟩ := z
    exact decomposition_permutation_invariance e.symm (t (h.replace_form _) (Set.forall_mem_image.2 fun x a => (inverse_right_mul_eq_one x a).replace_form _)
      ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e i))⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 1 := ⟨r - 2, by omega⟩
  rcases root_system_classification_holds _ A eval_shift_hom with q | q | q | ⟨l, q⟩ | q | q | q | q | q
  · exact k q type_A_property_P_implies
  · exact k q fun h => (bn_cartan_not_injective h).elim
  · exact k q fun h => (type_T_has_no_property_P h).elim
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact k q cartan_d_nonzero_set_property
  exacts [k q e6_property_from_weights, k q e7_property_from_weights, k q e8_spanning_property, k q fun h => absurd h.sym (by decide), k q fun h => absurd h.sym (by decide)]

end almost_complex_lattice_automorphic.matrix_factorization_inductive.T
