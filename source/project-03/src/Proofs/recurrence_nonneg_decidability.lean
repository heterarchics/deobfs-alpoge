import Proofs.seven_result_conjunction
import Proofs.lagrange_basis_uniqueness
import Proofs.weighted_sum_nonvanishing
import Proofs.int_primitive_recursive_2
import Proofs.height_lattice_bounds_2

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem conjugate_polynomial_nat_degree_zero {s : ℕ} (β c : Fin s → ℂ) (b : ℂ) :
    (lagrange_basis_polynomial_exponential_and_computability_lemmas β (fun j => C (c j)) b).natDegree = 0 := by
  classical
  have h : lagrange_basis_polynomial_exponential_and_computability_lemmas β (fun j => C (c j)) b = C (∑ j, if β j = b then c j else 0) := by
    unfold lagrange_basis_polynomial_exponential_and_computability_lemmas
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : β j = b <;> simp [hj]
  rw [h, Polynomial.natDegree_C]

theorem evaluate_conjugate_system_gives_original {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : linear_recurrence_representation u L r β Q) (h' : ∀ m, (u (L * m + r) : ℂ) = weighted_polynomial_eval_sum β' Q' m)
    (k_nonneg : ∀ j, β' j ≠ 0) (i : Fin s) : lagrange_basis_polynomial_exponential_and_computability_lemmas β' Q' (β i) = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have tau_maps_into_o : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, k_nonneg⟩
  have hz := kernel_coefficients_vanish nonvanishing_determinant_from_weighted_sum S h0
    (fun b => lagrange_basis_polynomial_exponential_and_computability_lemmas β Q b - lagrange_basis_polynomial_exponential_and_computability_lemmas β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, sum_over_finite_set_equals_moment β Q S hmem,
        sum_over_finite_set_equals_moment β' Q' S tau_maps_into_o, ← h.2.2.2 m, ← h' m, sub_self])
    (β i) (hmem i)
  rw [← lagrange_basis_at_matching_point Q h.1 i]
  exact (sub_eq_zero.mp hz).symm

theorem recurrence_solution_polynomials_constant {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : bounded_recurrence_conditions k H a u) {L r s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (h : linear_recurrence_representation u L r β Q) (i : Fin s) : (Q i).natDegree = 0 := by
  obtain ⟨K, _, _, σ, _, z, γ, _, _, _, hz, _, _, _, _, group_convolution_form⟩ := skolem_mahler_lempel_solution_main k H a u hu
  have complex_sign_to_zmod2 : ∀ m, (u (L * m + r) : ℂ) =
      weighted_polynomial_eval_sum (fun j => σ (z j) ^ L) (fun j => C (σ (γ j) * σ (z j) ^ r)) m := by
    intro m
    have e : σ (u (L * m + r) : K) = σ (∑ j, γ j * z j ^ (L * m + r)) :=
      congrArg σ (group_convolution_form (L * m + r))
    rw [_root_.map_intCast, _root_.map_sum] at e
    unfold weighted_polynomial_eval_sum
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    show σ (γ j * z j ^ (L * m + r)) =
      (C (σ (γ j) * σ (z j) ^ r)).eval (m : ℂ) * (σ (z j) ^ L) ^ m
    rw [Polynomial.eval_C, _root_.map_mul, _root_.map_pow]
    ring
  have kernel_nonzero : ∀ j, σ (z j) ^ L ≠ 0 := fun j => pow_ne_zero L ((_root_.map_ne_zero σ).mpr (hz j))
  rw [← evaluate_conjugate_system_gives_original h complex_sign_to_zmod2 kernel_nonzero i]
  exact conjugate_polynomial_nat_degree_zero _ (fun j => σ (γ j) * σ (z j) ^ r) _

theorem recurrence_sequence_properties :
    ∀ a init : List ℤ, valid_polynomial_input a init → valid_initial_segment a init ∧
      property_holds_for_all_representations (fun _ β Q => max_polynomial_degree β Q = 0) a.length (iterate_head_value a init) := by
  intro a init h
  have hrec : valid_initial_segment a init := ⟨h.1, h.2.2⟩
  obtain ⟨h_linear_map_3, h0, ha, hi⟩ := list_to_sequence_property_main a init hrec
  have hs : bounded_recurrence_conditions a.length (max_nat_abs_bound a init) (fun i => a.get i)
      (iterate_head_value a init) := ⟨h_linear_map_3, h.2.1, h0, ha, hi⟩
  refine ⟨hrec, ?_⟩
  intro r _ s β Q group_convolution_form _
  show ((dominant_roots_indices β).sup fun i => (Q i).natDegree) = 0
  exact Nat.le_zero.mp (Finset.sup_le fun i _ =>
    (recurrence_solution_polynomials_constant hs group_convolution_form i).le)

theorem decidable_nonneg_recurrence_sequence :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, valid_polynomial_input a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ iterate_head_value a init m) := by
  obtain ⟨f, hf, h_frobenius_defect_eq⟩ := result_five.1
  exact ⟨f, hf, fun a init h =>
    h_frobenius_defect_eq a init (recurrence_sequence_properties a init h).1 (recurrence_sequence_properties a init h).2⟩

theorem decidable_eventually_nonneg_recurrence_sequence :
    ∃ g : List ℤ × List ℤ → Bool, Computable g ∧ ∀ a init : List ℤ, valid_polynomial_input a init →
      (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ iterate_head_value a init m) := by
  obtain ⟨g, hg, h_frobenius_defect_eq⟩ := result_five.2
  exact ⟨g, hg, fun a init h =>
    h_frobenius_defect_eq a init (recurrence_sequence_properties a init h).1 (recurrence_sequence_properties a init h).2⟩

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
