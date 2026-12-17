import Proofs.conjugate_approximation

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

open scoped Classical in
def lagrange_basis_polynomial_exponential_and_computability_lemmas {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : ℂ) : ℂ[X] :=
  ∑ i, if β i = b then Q i else 0

theorem lagrange_basis_at_matching_point {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) (hβ : Function.Injective β)
    (j : Fin s) : lagrange_basis_polynomial_exponential_and_computability_lemmas β Q (β j) = Q j := by
  unfold lagrange_basis_polynomial_exponential_and_computability_lemmas
  rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right fun h => hij (hβ h))
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]

theorem lagrange_basis_at_nonmatching_point {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) {b : ℂ}
    (hb : ¬ ∃ i, β i = b) : lagrange_basis_polynomial_exponential_and_computability_lemmas β Q b = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hb ⟨i, h⟩

theorem sum_over_finite_set_equals_moment {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (S : Finset ℂ)
    (hS : ∀ i, β i ∈ S) (m : ℕ) :
    ∑ b ∈ S, (lagrange_basis_polynomial_exponential_and_computability_lemmas β Q b).eval (m : ℂ) * b ^ m = weighted_polynomial_eval_sum β Q m := by
  classical
  unfold lagrange_basis_polynomial_exponential_and_computability_lemmas weighted_polynomial_eval_sum
  simp_rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [apply_ite (Polynomial.eval (m : ℂ)), Polynomial.eval_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (hS i)]

theorem kernel_coefficients_vanish (h_ae_linear : nonvanishing_determinant_condition) (S : Finset ℂ) (hS : (0 : ℂ) ∉ S)
    (R : ℂ → ℂ[X]) (h : ∀ m : ℕ, ∑ b ∈ S, (R b).eval (m : ℂ) * b ^ m = 0) :
    ∀ b ∈ S, R b = 0 := by
  intro b hb
  let e : S ≃ Fin S.card := S.equivFin
  have key := h_ae_linear S.card (fun i => (e.symm i : ℂ)) (fun i => R (e.symm i))
    (Subtype.val_injective.comp e.symm.injective)
    (fun i hi => hS (by rw [← hi]; exact (e.symm i).2))
    (fun m => by
      show ∑ i, (R (e.symm i : ℂ)).eval (m : ℂ) * ((e.symm i : ℂ)) ^ m = 0
      rw [Equiv.sum_comp e.symm (fun x : S => (R x).eval (m : ℂ) * (x : ℂ) ^ m),
        Finset.sum_coe_sort S (fun b => (R b).eval (m : ℂ) * b ^ m)]
      exact h m)
  simpa using key (e ⟨b, hb⟩)

theorem uniqueness_of_representation (h_ae_linear : nonvanishing_determinant_condition) {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : linear_recurrence_representation u L r β Q) (h' : linear_recurrence_representation u L r β' Q') (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have tau_maps_into_o : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, h'.2.1⟩
  have hz := kernel_coefficients_vanish h_ae_linear S h0 (fun b => lagrange_basis_polynomial_exponential_and_computability_lemmas β Q b - lagrange_basis_polynomial_exponential_and_computability_lemmas β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, sum_over_finite_set_equals_moment β Q S hmem,
        sum_over_finite_set_equals_moment β' Q' S tau_maps_into_o, ← h.2.2.2 m, ← h'.2.2.2 m, sub_self])
    (β i) (hmem i)
  have heq : lagrange_basis_polynomial_exponential_and_computability_lemmas β' Q' (β i) = Q i := by
    rw [← lagrange_basis_at_matching_point Q h.1 i]
    exact (sub_eq_zero.mp hz).symm
  by_cases hb : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hb
    exact ⟨j, hj, by rw [← lagrange_basis_at_matching_point Q' h'.1 j, hj, heq]⟩
  · exact absurd (heq.symm.trans (lagrange_basis_at_nonmatching_point Q' hb)) (h.2.2.1 i)

theorem main_implication_chain_instance_exponential_and_computability_lemmas : main_implication_chain_proposition_exponential_and_computability_lemmas := by
  intro h_ae_linear h_l1_norm_height k H a u hu r hr s β Q group_convolution_form
  obtain ⟨s', β', Q', h_submodule_eq_pull, total_coeff_degree, bounded_integral_power_and_root, hconj⟩ := h_l1_norm_height k H a u hu r hr
  have back : ∀ j, ∃ i, β i = β' j ∧ Q i = Q' j := uniqueness_of_representation h_ae_linear h_submodule_eq_pull group_convolution_form
  choose f hf1 hf2 using uniqueness_of_representation h_ae_linear group_convolution_form h_submodule_eq_pull
  have finj : Function.Injective f := fun i i' hii => group_convolution_form.1 (by rw [← hf1 i, ← hf1 i', hii])
  refine ⟨?_, ⟨group_convolution_form.2.1, fun i j hij m hm => ?_⟩, fun i => ?_⟩
  · calc ∑ i, ((Q i).natDegree + 1)
          = ∑ j ∈ Finset.univ.image f, ((Q' j).natDegree + 1) := by
            rw [Finset.sum_image fun x _ y _ hxy => finj hxy]
            simp_rw [hf2]
      _ ≤ ∑ j, ((Q' j).natDegree + 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ k := total_coeff_degree
  · rw [← hf1 i, ← hf1 j]
    exact bounded_integral_power_and_root.2 (f i) (f j) (fun h => hij (finj h)) m hm
  · obtain ⟨j', h_root_exists, h_18⟩ := hconj (f i)
    obtain ⟨j, hj1, hj2⟩ := back j'
    exact ⟨j, by rw [hj1, h_root_exists, hf1], by rw [hj2, h_18, hf2]⟩

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
