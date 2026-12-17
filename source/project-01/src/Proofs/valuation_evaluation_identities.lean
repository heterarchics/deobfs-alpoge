import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices polynomial_variable_generators

namespace valuation_evaluation_identities

variable {s r : ℕ} {φ R : Type} [Fintype φ] [DecidableEq φ] [CommRing R]

omit [Fintype φ] in
theorem exponent_le_n (i i' : simplified_variable_index_type s r φ) (n : ℕ) : mk_val_x i n i' ≤ n := by
  unfold mk_val_x; split_ifs <;> omega

theorem prod_exponent_eq_pow (F : simplified_variable_index_type s r φ → R) (i : simplified_variable_index_type s r φ) (n : ℕ) :
    ∏ i', F i' ^ mk_val_x i n i' = F i ^ n := by
  simp only [mk_val_x, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq']
  simp

omit [DecidableEq φ] in
theorem evaluation_scaled_product (hfe : product_power_cancellation_witt_vector_valuation_filtration_3_2) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R) (hE : ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1)
    (k : simplified_variable_index_type s r φ → ℕ) (hk : ∀ i, k i ≤ fin_to_finsupp_degree_vector g) (a : Poly 𝓛.γ s r φ) :
    E * ring_hom_from_pq c x (choose_rep P 𝓛 g k a) * ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ k i =
      ring_hom_from_pq c x a := by
  have hD : E * ∏ i, ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i) ^ fin_to_finsupp_degree_vector g = 1 := by
    rw [mul_comm, ← hE, mk_n_pair, map_prod]
    simp only [map_pow]
  have h := hfe R (simplified_variable_index_type s r φ) (fun i => ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i)) (fin_to_finsupp_degree_vector g) k E
    (ring_hom_from_pq c x a) hk hD
  rw [choose_rep, map_mul, map_prod]
  simp only [map_pow]
  exact h

omit [DecidableEq φ] in
theorem evaluation_is_unit (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R) (hE : ring_hom_from_pq c x (mk_n_pair P 𝓛 g) * E = 1)
    (i : simplified_variable_index_type s r φ) : IsUnit (ring_hom_from_pq c x (indexed_polynomial_family P 𝓛 i)) := by
  have hu : IsUnit (ring_hom_from_pq c x (mk_n_pair P 𝓛 g)) := ⟨⟨_, E, hE, by rw [mul_comm]; exact hE⟩, rfl⟩
  simp only [mk_n_pair, map_prod, map_pow] at hu
  exact (isUnit_pow_iff (by unfold fin_to_finsupp_degree_vector; positivity)).1 (IsUnit.prod_iff.1 hu i (Finset.mem_univ i))

omit [Fintype φ] [DecidableEq φ] in
theorem bool_case_eval_eq (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (a : Bool) :
    indexed_polynomial_family P 𝓛 (bool_to_index a) = bool_generator a := rfl

omit [Fintype φ] [DecidableEq φ] in
theorem sum_case_eval_eq (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (l : Fin s ⊕ Fin r) :
    indexed_polynomial_family P 𝓛 (fst_component l) = coeff_in_W_of_sum_mem l := rfl

end valuation_evaluation_identities

open valuation_evaluation_identities in
theorem main_result_147 : valuation_evaluation_identities := by
  intro hfe s r D W T θ e t g φ _ _ P 𝓛 hP R _ c x E hE
  have hW : W ≤ g := by have := hP.2.2; omega
  have hN : g + 1 ≤ fin_to_finsupp_degree_vector g := by
    have : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    unfold fin_to_finsupp_degree_vector; omega
  have key := evaluation_scaled_product hfe P 𝓛 g c x E hE
  refine ⟨by simp [build_evaluation_structure, size], fun f => ⟨fun l => ?_, ?_⟩⟩
  · have hl := (hP.1.2.2.2.1 f).1 l
    have nat_index_eq := key (mk_val_x (bool_to_index (P.shape f).real) ((P.shape f).e l).toNat)
      (fun i => (exponent_le_n _ i _).trans (by omega)) (poly_scaled_by_shape_exponent_neg P 𝓛 f l)
    have pair_two_eq_add := key (mk_val_x (fst_component l) 1 + mk_val_x (bool_to_index (P.shape f).real) (-(P.shape f).e l).toNat)
      (fun i => (Nat.add_le_add (exponent_le_n _ i _) (exponent_le_n _ i _)).trans (by omega))
      (poly_scaled_by_shape_exponent_pos P 𝓛 f l)
    have e1 : ring_hom_from_pq c x (poly_scaled_by_shape_exponent_neg P 𝓛 f l) = ring_hom_from_pq c x (coeff_in_W_of_sum_mem l) *
        ring_hom_from_pq c x (bool_generator (P.shape f).real) ^ (-(P.shape f).e l).toNat := by
      simp only [poly_scaled_by_shape_exponent_neg, map_mul, map_pow]
    have e2 : ring_hom_from_pq c x (poly_scaled_by_shape_exponent_pos P 𝓛 f l) =
        ring_hom_from_pq c x (bool_generator (P.shape f).real) ^ (if (P.shape f).kind = 2 then 1 else 0) *
          ring_hom_from_pq c x (bool_generator (P.shape f).real) ^ ((P.shape f).e l).toNat := by
      rw [poly_scaled_by_shape_exponent_pos, pow_add, map_mul, map_pow, map_pow]
    rw [e1] at nat_index_eq
    rw [e2] at pair_two_eq_add
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_exponent_eq_pow, bool_case_eval_eq,
      sum_case_eval_eq, pow_one] at nat_index_eq pair_two_eq_add
    have hu := (evaluation_is_unit P 𝓛 g c x E hE (bool_to_index (P.shape f).real)).pow
      ((P.shape f).e l).toNat
    rw [bool_case_eval_eq] at hu
    have exists_derivative_operator : ring_hom_from_pq c x (matrix_entry_poly P 𝓛 g 0 f (.inl (.inl (.inl (some l))))) =
      ring_hom_from_pq c x (choose_rep P 𝓛 g (mk_val_x (bool_to_index (P.shape f).real) ((P.shape f).e l).toNat)
        (poly_scaled_by_shape_exponent_neg P 𝓛 f l)) := rfl
    have cylinder_indicator : ring_hom_from_pq c x (matrix_entry_poly P 𝓛 g 0 f (.inl (.inl (.inr l)))) =
      ring_hom_from_pq c x (choose_rep P 𝓛 g (mk_val_x (fst_component l) 1 +
        mk_val_x (bool_to_index (P.shape f).real) (-(P.shape f).e l).toNat) (poly_scaled_by_shape_exponent_pos P 𝓛 f l)) := rfl
    dsimp only [build_evaluation_structure]
    rw [exists_derivative_operator, cylinder_indicator]
    refine ⟨by rw [← nat_index_eq]; ring, hu.mul_right_cancel ?_⟩
    rw [mul_assoc, nat_index_eq, pair_two_eq_add]
  · have pair_three_eq_mul := key 0 (fun i => Nat.zero_le _) (base_element_power_by_sign P 𝓛 e t f)
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at pair_three_eq_mul
    have b_prime_decomposition : ring_hom_from_pq c x (option_elim_polynomial P 𝓛 D W T e t g none f) =
      ring_hom_from_pq c x (choose_rep P 𝓛 g 0 (base_element_power_by_sign P 𝓛 e t f)) := rfl
    dsimp only [build_evaluation_structure]
    rw [b_prime_decomposition, pair_three_eq_mul, base_element_power_by_sign, map_pow]
