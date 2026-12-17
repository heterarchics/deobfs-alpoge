module
public import Proofs.derivation_localization_eval

@[expose] public section

namespace bounded_height_framework.V.homogeneous_aeval_and_localization

open MvPolynomial diophantine_approximation_height_bounds

variable {k : ℕ}

noncomputable def normalized_ratio_homogeneous_aeval_and_localization (i : Fin (k + 2)) : mv_poly_fraction_ring_homogeneous_aeval_and_localization k :=
  image_in_ring_of_int k i / ∏ j, image_in_ring_of_int k j

theorem ratio_in_localization (b i : Fin (k + 2)) :
    image_in_ring_of_int k i / image_in_ring_of_int k b ∈ (pair_construction_homogeneous_aeval_and_localization k).adjoin_subalgebra b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem localization_membership_transfer {b : Fin (k + 2)} {q : PrimeSpectrum ((pair_construction_homogeneous_aeval_and_localization k).adjoin_subalgebra b)}
    {y : mv_poly_fraction_ring_homogeneous_aeval_and_localization k} (h : y ∈ (pair_construction_homogeneous_aeval_and_localization k).adjoin_subalgebra b) : (pair_construction_homogeneous_aeval_and_localization k).not_in_prime_condition b q y :=
  ⟨1, fun h1 => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by
    change (1 : mv_poly_fraction_ring_homogeneous_aeval_and_localization k) * y ∈ _
    rw [one_mul]; exact h⟩

theorem product_ratio_in_localization (b a l : Fin (k + 2)) :
    (∏ i, image_in_ring_of_int k i / image_in_ring_of_int k b) * (image_in_ring_of_int k a / image_in_ring_of_int k l) ∈
      (pair_construction_homogeneous_aeval_and_localization k).adjoin_subalgebra b := by
  have hl := image_extended_var_nonzero k l
  have hb := image_extended_var_nonzero k b
  have h : (∏ i, image_in_ring_of_int k i / image_in_ring_of_int k b) * (image_in_ring_of_int k a / image_in_ring_of_int k l) =
      (image_in_ring_of_int k a / image_in_ring_of_int k b) *
        ∏ i ∈ Finset.univ.erase l, image_in_ring_of_int k i / image_in_ring_of_int k b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => image_in_ring_of_int k i / image_in_ring_of_int k b)
      (Finset.mem_univ l)]
    field_simp
  rw [h]
  exact mul_mem (ratio_in_localization b a) (Subalgebra.prod_mem _ fun i _ => ratio_in_localization b i)

theorem mul_one_power_in_localization {b : Fin (k + 2)} {y z : mv_poly_fraction_ring_homogeneous_aeval_and_localization k} (h : y * z ∈ (pair_construction_homogeneous_aeval_and_localization k).adjoin_subalgebra b) :
    y ^ 1 * z ∈ (pair_construction_homogeneous_aeval_and_localization k).adjoin_subalgebra b := by
  rwa [pow_one]

theorem quotient_inverse_in_localization {b : Fin (k + 2)} {y z w : mv_poly_fraction_ring_homogeneous_aeval_and_localization k}
    (h : y * (w / z) ∈ (pair_construction_homogeneous_aeval_and_localization k).adjoin_subalgebra b) : y ^ 1 * (z / w)⁻¹ ∈ (pair_construction_homogeneous_aeval_and_localization k).adjoin_subalgebra b := by
  rwa [pow_one, inv_div]

theorem ratio_in_prime_spectrum (b : Fin (k + 2)) (q : PrimeSpectrum ((pair_construction_homogeneous_aeval_and_localization k).adjoin_subalgebra b)) (a l : Fin (k + 2)) :
    (pair_construction_homogeneous_aeval_and_localization k).unit_condition b q (image_in_ring_of_int k a / image_in_ring_of_int k l) := by
  have hg : ∀ j : Fin (pair_construction_homogeneous_aeval_and_localization k).r,
      @Eq (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) (aeval (fun i => (pair_construction_homogeneous_aeval_and_localization k).x i / (pair_construction_homogeneous_aeval_and_localization k).x b) ((pair_construction_homogeneous_aeval_and_localization k).g j))
        (∏ i, image_in_ring_of_int k i / image_in_ring_of_int k b) := by
    intro j
    change aeval (fun i => image_in_ring_of_int k i / image_in_ring_of_int k b) (prod_variables_mv_poly k) = _
    simp [prod_variables_mv_poly]
  refine ⟨div_ne_zero (image_extended_var_nonzero k a) (image_extended_var_nonzero k l), fun j => ⟨1, ?_, ?_⟩⟩
  · apply localization_membership_transfer
    rw [hg]
    exact mul_one_power_in_localization (product_ratio_in_localization b a l)
  · apply localization_membership_transfer
    rw [hg]
    exact quotient_inverse_in_localization (product_ratio_in_localization b l a)

noncomputable def dual_basis_element_homogeneous_aeval_and_localization (o : Fin (k + 2)) : mv_poly_fraction_ring_homogeneous_aeval_and_localization k := (pair_construction_homogeneous_aeval_and_localization k).determinant_ratio (ratio_of_selected_entries k o)

theorem dual_basis_explicit_formula (o : Fin (k + 2)) :
    dual_basis_element_homogeneous_aeval_and_localization o = sign_function_on_fin k o * image_in_ring_of_int k o / ∏ i, image_in_ring_of_int k i :=
  map_evaluation_formula o

noncomputable def coefficient_matrix_entry (i b o : Fin (k + 2)) : mv_poly_fraction_ring_homogeneous_aeval_and_localization k :=
  if o = b then 0 else if o = Fin.last (k + 1) then -(image_in_ring_of_int k i / image_in_ring_of_int k b)
    else image_in_ring_of_int k i / image_in_ring_of_int k b

theorem normalized_ratio_as_linear_combination (i b : Fin (k + 2)) :
    normalized_ratio_homogeneous_aeval_and_localization i = ∑ o : Fin (k + 2), coefficient_matrix_entry i b o * dual_basis_element_homogeneous_aeval_and_localization o := by
  have hP : ∏ j, image_in_ring_of_int k j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => image_extended_var_nonzero k j
  have hb := image_extended_var_nonzero k b
  simp only [dual_basis_explicit_formula, normalized_ratio_homogeneous_aeval_and_localization, coefficient_matrix_entry]
  have log_height_bound_2 : ∀ o : Fin (k + 2), (if o = b then (0 : mv_poly_fraction_ring_homogeneous_aeval_and_localization k) else
      if o = Fin.last (k + 1) then -(image_in_ring_of_int k i / image_in_ring_of_int k b)
        else image_in_ring_of_int k i / image_in_ring_of_int k b) *
        (sign_function_on_fin k o * image_in_ring_of_int k o / ∏ j, image_in_ring_of_int k j) =
      -(image_in_ring_of_int k i / image_in_ring_of_int k b) * image_in_ring_of_int k o / ∏ j, image_in_ring_of_int k j -
        if o = b then -(image_in_ring_of_int k i / image_in_ring_of_int k b) * image_in_ring_of_int k o /
          ∏ j, image_in_ring_of_int k j else 0 := by
    intro o
    unfold sign_function_on_fin
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun o _ => log_height_bound_2 o, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    if_pos (Finset.mem_univ b), ← Finset.sum_div, ← Finset.mul_sum, image_extended_var_sum_zero]
  field_simp
  ring

theorem ratio_as_product_expansion (i b : Fin (k + 2)) :
    normalized_ratio_homogeneous_aeval_and_localization i / image_in_ring_of_int k b ^ 0 =
      ∑ o : Fin (k + 2), coefficient_matrix_entry i b o * ∏ _e : Fin 1, dual_basis_element_homogeneous_aeval_and_localization o := by
  rw [pow_zero, div_one, normalized_ratio_as_linear_combination i b]
  simp

theorem normalized_ratio_in (i : Fin (k + 2)) :
    (pair_construction_homogeneous_aeval_and_localization k).decomposition_property 1 0 (normalized_ratio_homogeneous_aeval_and_localization i) := by
  intro b q
  refine ⟨k + 2, coefficient_matrix_entry i b, fun o _ => ratio_of_selected_entries k o, ?_, ?_, ?_⟩
  · intro o
    apply localization_membership_transfer
    unfold coefficient_matrix_entry
    split_ifs
    · exact zero_mem _
    · exact neg_mem (ratio_in_localization b i)
    · exact ratio_in_localization b i
  · intro o _ j
    exact ratio_in_prime_spectrum b q _ _
  · exact ratio_as_product_expansion i b

end bounded_height_framework.V.homogeneous_aeval_and_localization
