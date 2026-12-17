import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace embedded_vector_evaluation

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_embedded_index (c : γ → F) (z : subadditive_bound_class s r φ F) (l : Fin s ⊕ Fin r) :
    ring_hom_from_pq c (evaluate_at_element z) (coeff_in_W_of_sum_mem (γ := γ) (φ := φ) l) = z.x l := by
  simp [ring_hom_from_pq, coeff_in_W_of_sum_mem, evaluate_at_element]

theorem eval_embedded_second_index (c : γ → F) (z : subadditive_bound_class s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    ring_hom_from_pq c (evaluate_at_element z) (var_generator (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [ring_hom_from_pq, var_generator, evaluate_at_element]

theorem eval_embedded_bool_index (c : γ → F) (z : subadditive_bound_class s r φ F) (a : Bool) :
    ring_hom_from_pq c (evaluate_at_element z) (bool_generator (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [ring_hom_from_pq, bool_generator, evaluate_at_element]

theorem eval_embedded_size (c : γ → F) (z : subadditive_bound_class s r φ F) :
    ring_hom_from_pq c (evaluate_at_element z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [ring_hom_from_pq, size, evaluate_at_element]

theorem eval_embedded_triple_index (c : γ → F) (z : subadditive_bound_class s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    ring_hom_from_pq c (evaluate_at_element z) (pair_generator (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [ring_hom_from_pq, pair_generator, evaluate_at_element]

end embedded_vector_evaluation

open embedded_vector_evaluation in
theorem polynomial_nonvanishing_under_field_conditions : embedded_vector_evaluation := by
  intro hF left_kernel_of_one_minus_eps s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU det_ratio_eq
  rw [mk_n_pair, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show indexed_polynomial_family P 𝓛 (.inl l) = coeff_in_W_of_sum_mem l from rfl, eval_embedded_index]
    exact hU.1 l
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inl a)) = bool_generator a from rfl, eval_embedded_bool_index]
    exact (hU.2.1 a).1
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, eval_embedded_size]
    exact (hU.2.1 true).2
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inr (.inr (.inl j)))) = determinant_polynomial_polynomial_variable_generators P j from rfl,
      (hF s r φ 𝓛.γ F P c (evaluate_at_element z) z fun l k => (eval_embedded_second_index c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      pair_generator j f (i, i) from rfl, eval_embedded_triple_index]
    exact (hU.2.2 j).2 f i
  · rw [show indexed_polynomial_family P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = labeled_matrix_polynomial 𝓛 from rfl,
      ← left_kernel_of_one_minus_eps s r φ F 𝓛 c (evaluate_at_element z)]
    simpa only [eval_embedded_index] using det_ratio_eq

end bounded_height_framework_2.witt_vector_valuation_filtration
