import Proofs.poly_variable_generators

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices polynomial_variable_generators

namespace valuation_evaluation_identities

variable {s r : ℕ} {φ R : Type} [Fintype φ] [DecidableEq φ] [CommRing R]

omit [Fintype φ] in
theorem exponent_le_n (i i' : simplified_variable_index_type s r φ) (n : ℕ) : mk_val_x i n i' ≤ n := by
  unfold mk_val_x; split_ifs <;> omega

theorem product_power_identity (F : simplified_variable_index_type s r φ → R) (i : simplified_variable_index_type s r φ) (n : ℕ) :
    ∏ i', F i' ^ mk_val_x i n i' = F i ^ n := by
  simp only [mk_val_x, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq']
  simp

omit [DecidableEq φ] in
theorem evaluation_scaled_product (hfe : product_power_cancellation_witt_vector_valuation_filtration_3_2) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R) (hE : eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1)
    (k : simplified_variable_index_type s r φ → ℕ) (hk : ∀ i, k i ≤ place_valuation_count g) (a : Poly 𝓛.γ s r φ) :
    E * eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g k a) * ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ k i =
      eval_split_vars_hom c x a := by
  have hD : E * ∏ i, eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i) ^ place_valuation_count g = 1 := by
    rw [mul_comm, ← hE, pair_with_bool, map_prod]
    simp only [map_pow]
  have h := hfe R (simplified_variable_index_type s r φ) (fun i => eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i)) (place_valuation_count g) k E
    (eval_split_vars_hom c x a) hk hD
  rw [adjusted_powered_product, map_mul, map_prod]
  simp only [map_pow]
  exact h

omit [DecidableEq φ] in
theorem unit_from_invertible_product (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (E : R) (hE : eval_split_vars_hom c x (pair_with_bool P 𝓛 g) * E = 1)
    (i : simplified_variable_index_type s r φ) : IsUnit (eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i)) := by
  have hu : IsUnit (eval_split_vars_hom c x (pair_with_bool P 𝓛 g)) := ⟨⟨_, E, hE, by rw [mul_comm]; exact hE⟩, rfl⟩
  simp only [pair_with_bool, map_prod, map_pow] at hu
  exact (isUnit_pow_iff (by unfold place_valuation_count; positivity)).1
      (IsUnit.prod_iff.1 hu i (Finset.mem_univ i))

omit [Fintype φ] [DecidableEq φ] in
theorem bool_case_eval_eq (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (a : Bool) :
    indexed_polynomial_family P 𝓛 (bool_to_index a) = bool_generator a := rfl

omit [Fintype φ] [DecidableEq φ] in
theorem sum_case_eval_eq (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r) (l : Fin s ⊕ Fin r) :
    indexed_polynomial_family P 𝓛 (tag_inl_embedding l) = single_entry_row l := rfl

end valuation_evaluation_identities

open valuation_evaluation_identities in
theorem construction_initial_properties_holds : valuation_evaluation_identities := by
  intro hfe s r D W T θ e t g φ _ _ P 𝓛 hP R _ c x E hE
  have hW : W ≤ g := by have := hP.2.2; omega
  have hN : g + 1 ≤ place_valuation_count g := by
    have : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    unfold place_valuation_count; omega
  have key := evaluation_scaled_product hfe P 𝓛 g c x E hE
  refine ⟨by simp [evaluation_structure_polynomial_variable_generators, size], fun f => ⟨fun l => ?_, ?_⟩⟩
  · have hl := (hP.1.2.2.2.1 f).1 l
    have ceiling_quotient_formula := key (mk_val_x (bool_to_index (P.shape f).real) ((P.shape f).e l).toNat)
      (fun i => (exponent_le_n _ i _).trans (by omega)) (poly_scaled_by_shape_exponent_neg P 𝓛 f l)
    have degree_formula_local_embedding_approximation := key (mk_val_x (tag_inl_embedding l) 1 + mk_val_x (bool_to_index (P.shape f).real)
        (-(P.shape f).e l).toNat)
      (fun i => (Nat.add_le_add (exponent_le_n _ i _) (exponent_le_n _ i _)).trans (by omega))
      (poly_scaled_by_shape_exponent_pos P 𝓛 f l)
    have e1 : eval_split_vars_hom c x (poly_scaled_by_shape_exponent_neg P 𝓛 f l) = eval_split_vars_hom c x (single_entry_row l) *
        eval_split_vars_hom c x (bool_generator (P.shape f).real) ^ (-(P.shape f).e l).toNat := by
      simp only [poly_scaled_by_shape_exponent_neg, map_mul, map_pow]
    have e2 : eval_split_vars_hom c x (poly_scaled_by_shape_exponent_pos P 𝓛 f l) =
        eval_split_vars_hom c x (bool_generator (P.shape f).real) ^ (if (P.shape f).kind = 2 then 1 else 0) *
          eval_split_vars_hom c x (bool_generator (P.shape f).real) ^ ((P.shape f).e l).toNat := by
      rw [poly_scaled_by_shape_exponent_pos, pow_add, map_mul, map_pow, map_pow]
    rw [e1] at ceiling_quotient_formula
    rw [e2] at degree_formula_local_embedding_approximation
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, product_power_identity, bool_case_eval_eq,
      sum_case_eval_eq, pow_one] at ceiling_quotient_formula degree_formula_local_embedding_approximation
    have hu := (unit_from_invertible_product P 𝓛 g c x E hE (bool_to_index (P.shape f).real)).pow
      ((P.shape f).e l).toNat
    rw [bool_case_eval_eq] at hu
    have exists_derivative_operator : eval_split_vars_hom c x (case_split_polynomial_polynomial_variable_generators P 𝓛 g 0 f (.inl (.inl (.inl (some l))))) =
      eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g (mk_val_x (bool_to_index (P.shape f).real) ((P.shape f).e l).toNat)
        (poly_scaled_by_shape_exponent_neg P 𝓛 f l)) := rfl
    have cylinder_indicator : eval_split_vars_hom c x (case_split_polynomial_polynomial_variable_generators P 𝓛 g 0 f (.inl (.inl (.inr l)))) =
      eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g (mk_val_x (tag_inl_embedding l) 1 +
        mk_val_x (bool_to_index (P.shape f).real) (-(P.shape f).e l).toNat) (poly_scaled_by_shape_exponent_pos P 𝓛 f l)) := rfl
    dsimp only [evaluation_structure_polynomial_variable_generators]
    rw [exists_derivative_operator, cylinder_indicator]
    refine ⟨by rw [← ceiling_quotient_formula]; ring, hu.mul_right_cancel ?_⟩
    rw [mul_assoc, ceiling_quotient_formula, degree_formula_local_embedding_approximation]
  · have unit_shift_lemma := key 0 (fun i => Nat.zero_le _) (base_element_power_by_sign P 𝓛 e t f)
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at unit_shift_lemma
    have matrix_dim : eval_split_vars_hom c x (option_elim_polynomial P 𝓛 D W T e t g none f) =
      eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g 0 (base_element_power_by_sign P 𝓛 e t f)) := rfl
    dsimp only [evaluation_structure_polynomial_variable_generators]
    rw [matrix_dim, unit_shift_lemma, base_element_power_by_sign, map_pow]
