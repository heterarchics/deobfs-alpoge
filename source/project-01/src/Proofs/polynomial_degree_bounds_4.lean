import Proofs.witt_vector_valuation_bounds
import Proofs.mv_polynomial_l1_norm

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace polynomial_degree_bound_evaluation

variable {s r : ℕ} {φ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : a ≤ b)
    (hp : bounded_height_number_field_conditions a p) : bounded_height_number_field_conditions b p :=
  (bounded_poly_closure_properties_holds σ σ a b p 0).1 h hp

private theorem coeff_bound_variable_coefficient_bound_shift {σ : Type} (v : σ) : bounded_height_number_field_conditions 1 (X v : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 v

private theorem one_has_property {σ : Type} : bounded_height_number_field_conditions 1 (1 : MvPolynomial σ ℤ) := by
  have h := (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)
  simpa using h

private theorem coeff_bound_zero_coefficient_bound_shift {σ : Type} : bounded_height_number_field_conditions 1 (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.1

private theorem valuation_bound_on_pair (j : ℕ) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    bounded_height_number_field_conditions 1 (P.extend_derivations_to_adjoin (variable_bundle (γ := 𝓛.γ)) j l k) := by
  unfold elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin
  split_ifs
  · exact coeff_bound_variable_coefficient_bound_shift _
  · exact one_has_property
  · exact coeff_bound_zero_coefficient_bound_shift

private theorem iterated_poly_degree_bound (j : ℕ) :
    bounded_height_number_field_conditions ((s + r) * (1 + (s + r))) (determinant_polynomial_polynomial_variable_generators (γ := 𝓛.γ) P j) := by
  have h := (bounded_poly_closure_properties_holds (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) (Fin (s + r)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((P.extend_derivations_to_adjoin (variable_bundle (γ := 𝓛.γ)) j).submatrix finSumFinEquiv.symm id)
    (fun i k => valuation_bound_on_pair P 𝓛 j _ _)
  simpa [determinant_polynomial_polynomial_variable_generators, Fintype.card_fin] using h

private theorem resultant_degree_bound_polynomial_degree_bound_evaluation {g : ℕ} (size_param : 𝓛.size_bound_class g) :
    bounded_height_number_field_conditions (r * (2 * g + r)) (labeled_matrix_polynomial (φ := φ) 𝓛) := by
  have hρ : ∀ i, bounded_height_number_field_conditions g (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)) := fun i =>
    (bounded_poly_closure_properties_holds (𝓛.γ ⊕ (Fin s ⊕ Fin r)) ((𝓛.γ ⊕ Fin s) ⊕ Fin r) g g (𝓛.ρ i) 0).2.2.2.2.2.2.2.2.2.1 (size_param.2.2 i) _
  have hd : ∀ i (k : Fin r), bounded_height_number_field_conditions (2 * g)
      (pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i))) := fun i k =>
    (bounded_poly_closure_properties_holds ((𝓛.γ ⊕ Fin s) ⊕ Fin r) Unit g g _ 0).2.2.2.2.2.2.2.2.1 (hρ i) _
  have det_bound_divisibility := (bounded_poly_closure_properties_holds ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (Fin r) (2 * g) 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i k => pderiv (.inr k) (rename (Equiv.sumAssoc 𝓛.γ (Fin s) (Fin r)).symm (𝓛.ρ i)))
    (fun i k => hd i k)
  rw [Fintype.card_fin] at det_bound_divisibility
  exact (bounded_poly_closure_properties_holds ((𝓛.γ ⊕ Fin s) ⊕ Fin r) (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) _ 1 _ 0).2.2.2.2.2.2.2.2.2.1 det_bound_divisibility _

private theorem component_degree_bound [Fintype φ] {D W T θ e t g : ℕ} (h_set_eq_singleton : bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛)
    (i : simplified_variable_index_type s r φ) : bounded_height_number_field_conditions ((g + 2) ^ 4) (indexed_polynomial_family P 𝓛 i) := by
  have hsr : s + r ≤ g := by have := h_set_eq_singleton.2.2; omega
  have h4 : (g + 2) * (g + 2) ≤ (g + 2) ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  rcases i with l | a | u | j | ⟨j, f, k⟩ | u
  · exact poly_degree_monotone_algebraic_independence_bounding h1 (coeff_bound_variable_coefficient_bound_shift _)
  · exact poly_degree_monotone_algebraic_independence_bounding h1 (coeff_bound_variable_coefficient_bound_shift _)
  · exact poly_degree_monotone_algebraic_independence_bounding h1 (coeff_bound_variable_coefficient_bound_shift _)
  · refine poly_degree_monotone_algebraic_independence_bounding ?_ (iterated_poly_degree_bound P 𝓛 j)
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) h4
  · show bounded_height_number_field_conditions _ (pair_generator j f (k, k))
    simp only [pair_generator, le_refl, ↓reduceIte]
    exact poly_degree_monotone_algebraic_independence_bounding h1 (coeff_bound_variable_coefficient_bound_shift _)
  · refine poly_degree_monotone_algebraic_independence_bounding ?_ (resultant_degree_bound_polynomial_degree_bound_evaluation 𝓛 h_set_eq_singleton.2.1)
    have hr : r ≤ g := by omega
    have : r * (2 * g + r) ≤ (g + 2) * (3 * g + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (g + 2) * (3 * g + 2) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul le_rfl (by nlinarith)
    have : (g + 2) * ((g + 2) * (g + 2)) ≤ (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (g + 2) * ((g + 2) * (g + 2)) = (g + 2) ^ 3 := by ring
        _ ≤ _ := this
    omega

variable [Fintype φ] {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R)

private theorem evaluation_product_formula_polynomial_degree_bound_evaluation (g : ℕ) :
    ring_hom_from_pq c x (mk_n_pair P 𝓛 g) = ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ fin_to_finsupp_degree_vector g := by
  simp [mk_n_pair, map_prod, map_pow]

private theorem evaluation_scaled_product (g : ℕ) (k : simplified_variable_index_type s r φ → ℕ) (a : Poly 𝓛.γ s r φ) :
    ring_hom_from_pq c x (choose_rep P 𝓛 g k a) =
      ring_hom_from_pq c x a * ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ (fin_to_finsupp_degree_vector g - k i) := by
  simp [choose_rep, map_mul, map_prod, map_pow]

private theorem existence_bounded_integer_poly (hFE : product_power_cancellation_witt_vector_valuation_filtration_3_2) {g : ℕ}
    (fraction_surj : ∀ k a, bounded_height_number_field_conditions ((g + 2) ^ 4) a → bounded_height_number_field_conditions ((g + 2) ^ 20) (choose_rep P 𝓛 g k a))
    (E : R) (hE : ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ)
    (ha : bounded_height_number_field_conditions ((g + 2) ^ 4) a) :
    ∃ A : MvPolynomial (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
      ring_hom_from_pq c x a = E * ring_hom_from_pq c x A := by
  have h_k_exists_2 : E * ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ fin_to_finsupp_degree_vector g = 1 := by
    rw [← evaluation_product_formula_polynomial_degree_bound_evaluation, mul_comm]; exact hE
  have h := hFE R (simplified_variable_index_type s r φ) (fun i => ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i)) (fin_to_finsupp_degree_vector g) 0 E
    (ring_hom_from_pq c x a) (fun _ => Nat.zero_le _) h_k_exists_2
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  refine ⟨choose_rep P 𝓛 g 0 a, (fraction_surj 0 a ha).1, ?_⟩
  rw [evaluation_scaled_product]
  simp only [Pi.zero_apply, Nat.sub_zero]
  exact h.symm

private theorem existence_invertibility_bounded_poly [DecidableEq φ] (hFE : product_power_cancellation_witt_vector_valuation_filtration_3_2) {g : ℕ}
    (fraction_surj : ∀ k a, bounded_height_number_field_conditions ((g + 2) ^ 4) a → bounded_height_number_field_conditions ((g + 2) ^ 20) (choose_rep P 𝓛 g k a))
    (E : R) (hE : ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1) (i : simplified_variable_index_type s r φ) :
    ∃ a', ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) * a' = 1 ∧
      ∃ A : MvPolynomial (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧
        a' = E * ring_hom_from_pq c x A := by
  have h_k_exists_2 : E * ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ fin_to_finsupp_degree_vector g = 1 := by
    rw [← evaluation_product_formula_polynomial_degree_bound_evaluation, mul_comm]; exact hE
  have hk : ∀ i', mk_val_x i 1 i' ≤ fin_to_finsupp_degree_vector g := by
    intro i'
    have : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold mk_val_x fin_to_finsupp_degree_vector
    split_ifs <;> omega
  have h := hFE R (simplified_variable_index_type s r φ) (fun i => ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i)) (fin_to_finsupp_degree_vector g)
    (mk_val_x i 1) E 1 hk h_k_exists_2
  have H_product_rule : ∏ i', ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i') ^ mk_val_x i 1 i' = ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) := by
    rw [Finset.prod_eq_single i]
    · simp [mk_val_x]
    · intro b _ hb; simp [mk_val_x, hb]
    · simp
  rw [H_product_rule] at h
  refine ⟨E * ring_hom_from_pq c x (choose_rep P 𝓛 g (mk_val_x i 1) 1), ?_,
    choose_rep P 𝓛 g (mk_val_x i 1) 1, (fraction_surj _ 1 (poly_degree_monotone_algebraic_independence_bounding (Nat.one_le_pow _ _ (by omega)) one_has_property)).1, rfl⟩
  rw [evaluation_scaled_product, map_one]
  linear_combination h

end polynomial_degree_bound_evaluation

open polynomial_degree_bound_evaluation in
theorem bounded_degree_membership_construction : polynomial_degree_bound_evaluation := by
  intro hFE h_extra_hypothesis_5 left_kernel_of_one_minus_eps s r D W T θ e t g φ _ _ P 𝓛 h_set_eq_singleton fraction_surj R _ c x E hE q q' z
  have key : ∀ i, q' (ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i)) := fun i =>
    ⟨existence_bounded_integer_poly P 𝓛 c x hFE fraction_surj E hE _ (component_degree_bound P 𝓛 h_set_eq_singleton i),
      existence_invertibility_bounded_poly P 𝓛 c x hFE fraction_surj E hE i⟩
  have house_one_le_one_house_function_and_theta_polynomials : q' 1 := by
    have h1 : bounded_height_number_field_conditions ((g + 2) ^ 4) (1 : Poly 𝓛.γ s r φ) :=
      poly_degree_monotone_algebraic_independence_bounding (Nat.one_le_pow _ _ (by omega)) one_has_property
    obtain ⟨A, hA, hA'⟩ := existence_bounded_integer_poly P 𝓛 c x hFE fraction_surj E hE 1 h1
    rw [map_one] at hA'
    exact ⟨⟨A, hA, hA'⟩, 1, mul_one 1, A, hA, hA'⟩
  refine ⟨⟨fun l => key (.inl l), fun a => ⟨key (.inr (.inl a)), ?_⟩, fun j =>
    ⟨?_, fun f i => key (.inr (.inr (.inr (.inr (.inl (j, f, i))))))⟩⟩, ?_⟩
  · cases a
    · show q' (ring_hom_from_pq c x (size false))
      simp only [size, Bool.false_eq_true, ↓reduceIte, map_one]
      exact house_one_le_one_house_function_and_theta_polynomials
    · exact key (.inr (.inr (.inl ())))
  · rw [← (h_extra_hypothesis_5 s r φ 𝓛.γ R P c x z (fun _ _ => rfl)).2 j]
    exact key (.inr (.inr (.inr (.inl j))))
  · show q' (eval (fun l => ring_hom_from_pq c x (coeff_in_W_of_sum_mem l)) _)
    rw [left_kernel_of_one_minus_eps s r φ R 𝓛 c x]
    exact key (.inr (.inr (.inr (.inr (.inr ())))))

end bounded_height_framework_2.witt_vector_valuation_filtration
