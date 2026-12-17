module
public import Proofs.evaluation_subspace_matrix
public import Proofs.coeff_vector_degree_bound

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.block_matrix_valuation

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
open entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation (val val_expansion_charpoly_coeff_vector_truncation val_mul_product val_row_power row_mul_decomposition row_map_commute matrix_entry_polynomial_power_degree_bound)

section Subst

variable {A : Type} [CommRing A]

theorem valuation_multiplicative_over_product {ι : Type} (s : Finset ι) (p : A × A) (f : ι → A[X]) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    val p (∑ i ∈ s, n i) (∏ i ∈ s, f i) = ∏ i ∈ s, val p (n i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_expansion_charpoly_coeff_vector_truncation]
  | @insert a s ha ih =>
    have h_prod_bound : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
      (Polynomial.natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      val_mul_product p (hf a (Finset.mem_insert_self a s)) h_prod_bound,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem valuation_expansion_formula {e : ℕ} (he : 0 < e) (F : A[X]) (a c : A[X]) :
    ∑ j : Fin e, C (F.coeff j) * (a ^ (j : ℕ) * c ^ (e - 1 - j)) = val (a, c) (e - 1) (F.map C) := by
  rw [val_expansion_charpoly_coeff_vector_truncation]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem valuation_matrix_power_identity (γ g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val (matrix_step_filtration_foundations.matrix_row_to_poly γ 0, matrix_step_filtration_foundations.matrix_row_to_poly γ 1) n ((matrix_step_filtration_foundations.matrix_row_to_poly g i ^ n).map C) = matrix_step_filtration_foundations.matrix_row_to_poly (g * γ) i ^ n := by
  rw [Polynomial.map_pow, row_map_commute, val_row_power, row_mul_decomposition]
  simp [Matrix.map_apply]

end Subst

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

def option_elim_nat (E : h.matrix_family_structure k) (b : ℕ) (v : Fin k) : (𝓞 L)[X] :=
  ∏ w ∈ Finset.univ.erase v, matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map w * (E.parameterized_level_map v)⁻¹) 0 ^ (2 * b)

def block_matrix_def_block_matrix_valuation (E : h.matrix_family_structure k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  Matrix.of fun p p' => if p.1 = p'.1 then matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (option_elim_nat E b p.1) (2 * b) (2 * b) p.2 p'.2 else 0

theorem inverse_cancellation_block_matrix_valuation (E : h.matrix_family_structure k) (v : Fin k) : E.parameterized_level_map v * (E.parameterized_level_map v)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [E.one v]; exact isUnit_one)

theorem product_of_constructions_equals_block_matrix (E : h.matrix_family_structure k) (b : ℕ) : swap_limit E b * dual_matrix E b = block_matrix_def_block_matrix_valuation E b := by
  refine Matrix.ext fun p p' => ?_
  obtain ⟨v, i⟩ := p
  obtain ⟨v', i'⟩ := p'
  have hb : 0 < b := by have := i.2; omega
  have hk : 0 < k := Fin.pos v
  have he : 0 < matrix_dim k b := by unfold matrix_dim; positivity
  have hsum : (swap_limit E b * dual_matrix E b) (v, i) (v', i') =
      (∑ j : Fin (matrix_dim k b), C ((cross_rel E v' ^ (i' : ℕ) * linear_polynomial_from_element E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', cross_rel E w ^ (2 * b)).coeff j) *
        (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v)⁻¹ 0 ^ (j : ℕ) * matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v)⁻¹ 1 ^ (matrix_dim k b - 1 - j))).coeff i := by
    simp only [Matrix.mul_apply, swap_limit, dual_matrix, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have total_coeff_degree : matrix_dim k b - 1 = ((i' : ℕ) + (2 * b - 1 - i')) + ∑ w ∈ Finset.univ.erase v', 2 * b := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    unfold matrix_dim
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hi := i'.2
    have h2 : 2 * (k' + 1) * b = (k' + 1 - 1) * (2 * b) + 2 * b := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h2]
    generalize (k' + 1 - 1) * (2 * b) = M
    omega
  have is_unit_preserved_under_ring_map : (cross_rel E v' ^ (i' : ℕ) * linear_polynomial_from_element E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', cross_rel E w ^ (2 * b)).map C =
      ((matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v') 0 ^ (i' : ℕ)).map C * (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v') 1 ^ (2 * b - 1 - i')).map C) *
        ∏ w ∈ Finset.univ.erase v', (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map w) 0 ^ (2 * b)).map C := by
    simp only [cross_rel, linear_polynomial_from_element, Polynomial.map_mul, Polynomial.map_prod]
  have moller_column_decomposition : ((matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v') 0 ^ (i' : ℕ)).map C).natDegree ≤ i' :=
    Polynomial.natDegree_map_le.trans (matrix_entry_polynomial_power_degree_bound _ _ _)
  have modular_difference_expression_derivative : ((matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ 2 * b - 1 - i' :=
    Polynomial.natDegree_map_le.trans (matrix_entry_polynomial_power_degree_bound _ _ _)
  have h_poly_expr : ∀ w ∈ Finset.univ.erase v', ((matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map w) 0 ^ (2 * b)).map C).natDegree ≤ 2 * b :=
    fun w _ => Polynomial.natDegree_map_le.trans (matrix_entry_polynomial_power_degree_bound _ _ _)
  have h_f1_ne_f2 : ((matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v') 0 ^ (i' : ℕ)).map C *
      (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ (i' : ℕ) + (2 * b - 1 - i') :=
    Polynomial.natDegree_mul_le.trans (add_le_add moller_column_decomposition modular_difference_expression_derivative)
  have term_zasiob : (∏ w ∈ Finset.univ.erase v', (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map w) 0 ^ (2 * b)).map C).natDegree ≤
      ∑ w ∈ Finset.univ.erase v', 2 * b :=
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum h_poly_expr)
  have complex_sign_to_zmod2 := valuation_expansion_formula he (cross_rel E v' ^ (i' : ℕ) * linear_polynomial_from_element E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', cross_rel E w ^ (2 * b)) (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v)⁻¹ 0) (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v)⁻¹ 1)
  have h_filtration_preserved : val (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v)⁻¹ 0, matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v)⁻¹ 1) (matrix_dim k b - 1)
      ((cross_rel E v' ^ (i' : ℕ) * linear_polynomial_from_element E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', cross_rel E w ^ (2 * b)).map C) =
      matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v' * (E.parameterized_level_map v)⁻¹) 0 ^ (i' : ℕ) * matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v' * (E.parameterized_level_map v)⁻¹) 1 ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map w * (E.parameterized_level_map v)⁻¹) 0 ^ (2 * b) := by
    rw [is_unit_preserved_under_ring_map, total_coeff_degree, val_mul_product _ h_f1_ne_f2 term_zasiob, val_mul_product _ moller_column_decomposition modular_difference_expression_derivative, valuation_multiplicative_over_product _ _ _ _ h_poly_expr]
    simp only [valuation_matrix_power_identity]
  rw [hsum, complex_sign_to_zmod2, h_filtration_preserved]
  have hX : matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v * (E.parameterized_level_map v)⁻¹) 0 = X := by
    rw [inverse_cancellation_block_matrix_valuation]; simp [matrix_step_filtration_foundations.matrix_row_to_poly]
  by_cases boolean_component_weight : v = v'
  · subst boolean_component_weight
    have h1 : matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v * (E.parameterized_level_map v)⁻¹) 1 = 1 := by
      rw [inverse_cancellation_block_matrix_valuation]; simp [matrix_step_filtration_foundations.matrix_row_to_poly]
    rw [hX, h1, one_pow, mul_one]
    simp only [block_matrix_def_block_matrix_valuation, Matrix.of_apply, if_true, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, option_elim_nat]
    rw [mul_comm]
  · have hmem : v ∈ Finset.univ.erase v' := Finset.mem_erase.mpr ⟨boolean_component_weight, Finset.mem_univ _⟩
    have hdvd : (X : (𝓞 L)[X]) ^ (2 * b) ∣ ∏ w ∈ Finset.univ.erase v',
        matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map w * (E.parameterized_level_map v)⁻¹) 0 ^ (2 * b) := by
      have := Finset.dvd_prod_of_mem (fun w => matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map w * (E.parameterized_level_map v)⁻¹) 0 ^ (2 * b)) hmem
      simpa only [hX] using this
    have h0 := Polynomial.X_pow_dvd_iff.mp (Dvd.dvd.mul_left hdvd
      (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v' * (E.parameterized_level_map v)⁻¹) 0 ^ (i' : ℕ) * matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v' * (E.parameterized_level_map v)⁻¹) 1 ^ (2 * b - 1 - i')))
      i i.2
    rw [h0]
    simp [block_matrix_def_block_matrix_valuation, boolean_component_weight]

theorem inverse_entry_formula_block_matrix_valuation (E : h.matrix_family_structure k) (v w : Fin k) :
    (E.parameterized_level_map w * (E.parameterized_level_map v)⁻¹) 0 1 = E.parameterized_level_map w 0 1 * E.parameterized_level_map v 0 0 - E.parameterized_level_map w 0 0 * E.parameterized_level_map v 0 1 := by
  rw [Matrix.inv_def, E.one v, Ring.inverse_one, one_smul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two]
  simp
  ring

theorem block_polynomial_constant_nonzero (E : h.matrix_family_structure k) (b : ℕ) (v : Fin k) : (option_elim_nat E b v).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, option_elim_nat, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
  rw [Polynomial.eval_pow]
  refine pow_ne_zero _ ?_
  have hw' : w ≠ v := Finset.ne_of_mem_erase hw
  have hc : ∀ u i j, E.g u i j = ((E.parameterized_level_map u i j : 𝓞 L) : L) := fun u i j => by rw [E.cast u]; rfl
  simp only [matrix_step_filtration_foundations.matrix_row_to_poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_add]
  rw [inverse_entry_formula_block_matrix_valuation]
  intro h0
  apply E.reduced_matrix_construction hw'
  rw [hc, hc, hc, hc]
  exact_mod_cast (show E.parameterized_level_map w 0 0 * E.parameterized_level_map v 0 1 = E.parameterized_level_map w 0 1 * E.parameterized_level_map v 0 0 by linear_combination -h0)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.block_matrix_valuation
