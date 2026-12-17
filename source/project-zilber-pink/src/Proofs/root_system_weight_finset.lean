import Proofs.cartan_matrix_decomposition

set_option autoImplicit false
set_option synthInstance.maxSize 4000
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive.T
open Matrix Finset almost_complex_lattice_automorphic.LT.R CartanMatrix

def F_S_inverse (n : ℕ) (L : List (List ℤ)) (h : (L.map (list_to_fin_function n)).Nodup := by decide +kernel) : Finset (integer_vector n) := ⟨L.map (list_to_fin_function n), h⟩
def e6_weight_finset := F_S_inverse 6
  [[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,1,1],[0,0,0,1,1,1],[0,1,0,1,1,1],[0,0,1,1,1,1],[0,1,1,1,1,1],[1,0,1,1,1,1],
   [1,1,1,1,1,1],[0,1,1,2,1,1],[1,1,1,2,1,1],[0,1,1,2,2,1],[1,1,2,2,1,1],[1,1,1,2,2,1],[0,1,1,2,2,2],[1,1,2,2,2,1],
   [1,1,1,2,2,2],[1,1,2,3,2,1],[1,1,2,2,2,2],[1,2,2,3,2,1],[1,1,2,3,2,2],[1,2,2,3,2,2],[1,1,2,3,3,2],[1,2,2,3,3,2],
   [1,2,2,4,3,2],[1,2,3,4,3,2],[2,2,3,4,3,2]]
def e7_weight_finset := F_S_inverse 7
  [[0,0,0,0,0,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,1],[0,0,0,0,1,1,1],[0,0,0,1,1,1,1],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],
   [0,1,1,1,1,1,1],[1,0,1,1,1,1,1],[1,1,1,1,1,1,1],[0,1,1,2,1,1,1],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,1,1,1],
   [1,1,1,2,2,1,1],[0,1,1,2,2,2,1],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[0,1,1,2,2,2,2],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],
   [1,1,1,2,2,2,2],[1,2,2,3,2,1,1],[1,1,2,3,2,2,1],[1,1,2,2,2,2,2],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,1,2,3,2,2,2],
   [1,2,2,3,3,2,1],[1,2,2,3,2,2,2],[1,1,2,3,3,2,2],[1,2,2,4,3,2,1],[1,2,2,3,3,2,2],[1,1,2,3,3,3,2],[1,2,3,4,3,2,1],
   [1,2,2,4,3,2,2],[1,2,2,3,3,3,2],[2,2,3,4,3,2,1],[1,2,3,4,3,2,2],[1,2,2,4,3,3,2],[2,2,3,4,3,2,2],[1,2,3,4,3,3,2],
   [1,2,2,4,4,3,2],[2,2,3,4,3,3,2],[1,2,3,4,4,3,2],[2,2,3,4,4,3,2],[1,2,3,5,4,3,2],[2,2,3,5,4,3,2],[1,3,3,5,4,3,2],
   [2,3,3,5,4,3,2],[2,2,4,5,4,3,2],[2,3,4,5,4,3,2],[2,3,4,6,4,3,2],[2,3,4,6,5,3,2],[2,3,4,6,5,4,2],[2,3,4,6,5,4,3]]
theorem e6_property_from_weights {𝓜 : Set (integer_vector 6)} (h : cartan_matrix_condition E₆) (m : ∀ μ ∈ 𝓜, matrix_entries_in_subring_factorization_bound_matrix_iterates E₆ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : matrix_decomposition_property E₆ 𝓜 := by
  have a : E₆ *ᵥ ![2, 0, 4, 3, 2, 1] = (3 : ℤ) • ![0, -1, 1, 0, 0, 0] := by decide +kernel
  refine decomposition_via_covering _ (fun x _ => zmod_char_group_homomorphism (.inr rfl) a (b := ![-1, 0, 1, 0, -1, 1])
    (V := !![2, 1, 1, 2, 2, 0; 1, 2, 2, 3, 2, 1; 3, 2, 2, 4, 4, 0; 3, 3, 3, 6, 5, 1; 2, 2, 2, 4, 4, 1; 1, 1, 1, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![5, 4, 3, 2, 0] = univ.erase (1 : Fin 6) := by decide +kernel
  exact h.extended_config_implies_main (j := 1) (ϖ := Pi.single 5 1) (θ := ![1, 2, 2, 3, 2, 1]) (s := e6_weight_finset) (col := {0, 3, 5}) (g := ![5, 4, 3, 2, 0]) (k := 0)
    (β := F_S_inverse 6 [[1,1,1,1,0,0],[0,1,1,1,1,0],[0,1,1,2,1,1],[1,1,1,2,2,1]]) (by unfold finite_step_range_condition Std; decide +kernel)
    (by unfold theta_operator_algebra triangular_group_structure; decide +kernel) (h.inverse_right_mul_eq_one three_pos a (by decide +kernel)) l (h.spectrum_ncard m z c)
    (by rw [← e]; exact h.triv (error_bound_for_injective_evaluation (by decide +kernel) (by decide)) (nonzero_indexed_element_exists (j := 2) l (h.spectrum_ncard m z c) (by decide +kernel)))
theorem e7_property_from_weights {𝓜 : Set (integer_vector 7)} (h : cartan_matrix_condition E₇) (m : ∀ μ ∈ 𝓜, matrix_entries_in_subring_factorization_bound_matrix_iterates E₇ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) : matrix_decomposition_property E₇ 𝓜 := by
  have a : E₇ *ᵥ ![0, 1, 0, 2, 3, 2, 1] = (2 : ℤ) • ![0, 0, -1, 0, 1, 0, 0] := by decide +kernel
  refine decomposition_via_covering _ (fun x _ => zmod_char_group_homomorphism (.inl rfl) a (b := ![0, 1, 0, 0, 1, 0, 1])
    (V := !![2, 2, 3, 4, 3, 2, 1; 2, 3, 4, 6, 4, 3, 1; 3, 4, 6, 8, 6, 4, 2; 4, 5, 8, 12, 8, 6, 2;
      3, 3, 6, 9, 6, 5, 1; 2, 2, 4, 6, 4, 4, 1; 1, 1, 2, 3, 2, 2, 1]) (by decide +kernel) x) fun 𝓝 l c => ?_
  have e : univ.image ![6, 5, 4, 3, 1] = (univ.erase (0 : Fin 7)).erase 2 := by decide +kernel
  exact h.extended_config_implies_main (j := 0) (ϖ := Pi.single 6 1) (θ := ![2, 2, 3, 4, 3, 2, 1]) (s := e7_weight_finset) (col := {0, 3, 5}) (g := ![6, 5, 4, 3, 1]) (k := 0)
    (β := F_S_inverse 7 [[1,0,0,0,0,0,0],[1,1,2,2,2,1,0],[1,1,2,3,2,1,1],[1,2,2,3,2,2,1]]) (by unfold finite_step_range_condition Std; decide +kernel)
    (by unfold theta_operator_algebra triangular_group_structure; decide +kernel) (h.inverse_right_mul_eq_one two_pos a (by decide +kernel)) l (h.spectrum_ncard m z c)
    (by rw [e]; exact h.nondegenerate_implies_pure (θ := 0) (β := F_S_inverse 7 [[0,0,1,1,1,0,0],[0,1,1,1,1,1,0],[0,1,1,2,1,1,1]]) (by unfold theta_operator_algebra triangular_group_structure; decide +kernel) l (h.spectrum_ncard m z c))
theorem d4_equivalence_mod2 {x y : integer_vector 4} : compatible_subring_structure (D 4) x y ↔ (x 0 + x 2) % 2 = (y 0 + y 2) % 2 ∧ (x 0 + x 3) % 2 = (y 0 + y 3) % 2 := by
  have : D 4 = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by decide
  simp only [compatible_subring_structure, this, funext_iff, Fin.forall_fin_succ, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨fun ⟨v, e⟩ => ?_, fun e => let d := x - y; ⟨![d 0 + d 1 + (d 2 + d 3) / 2, d 0 + 2 * d 1 + d 2 + d 3,
    d 1 + d 2 + (d 0 + d 3) / 2, d 1 + d 3 + (d 0 + d 2) / 2], ?_⟩⟩
  · simp at e; omega
  simp [d]; omega
theorem d4_property_from_weights {𝓜 : Set (integer_vector 4)} (h : cartan_matrix_condition (D 4)) (m : ∀ μ ∈ 𝓜, matrix_entries_in_subring_factorization_bound_matrix_iterates (D 4) μ) (z : ∃ x ∈ 𝓜, x ≠ 0) (o : ∀ x ∈ 𝓜, (x 0 + x 2) % 2 = 0) :
    matrix_decomposition_property (D 4) 𝓜 := by
  refine decomposition_via_covering {0, ![1, -1, 1, 0], -![1, -1, 1, 0]} (fun x a => ?_) fun 𝓝 l c => ?_
  · have := o x a
    simp [d4_equivalence_mod2]; omega
  have e : univ.image ![0, 1, 2] = univ.erase (3 : Fin 4) := by decide +kernel
  exact h.extended_config_implies_main (j := 3) (ϖ := Pi.single 0 1) (θ := 0) (s := F_S_inverse 4 [[0,0,0,0],[1,0,0,0],[1,1,0,0],[1,1,1,0],[1,1,0,1],[1,1,1,1],[1,2,1,1],[2,2,1,1]])
    (col := {1}) (g := ![0, 1, 2]) (k := 0) (β := F_S_inverse 4 [[0,0,0,1],[1,2,1,1]]) (by unfold finite_step_range_condition Std; decide +kernel)
    (by unfold theta_operator_algebra triangular_group_structure; decide +kernel) (h.inverse_right_mul_eq_one (v := ![1, 0, 1, 0]) two_pos (by decide +kernel) (by decide +kernel)) l (h.spectrum_ncard m z c)
    (by rw [← e]; exact h.triv (error_bound_for_injective_evaluation (by decide +kernel) (by decide)) (nonzero_indexed_element_exists (j := 0) l (h.spectrum_ncard m z c) (by decide +kernel)))

end almost_complex_lattice_automorphic.matrix_factorization_inductive.T
