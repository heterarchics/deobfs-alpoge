import Proofs.polynomial_coeff_norm
import Proofs.height_quotient_bound
import Proofs.ambient_scheme_polynomial_bounds
import Proofs.schmidt_subspace_height_bound

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.height_bound_implications.ratio_in_submodule number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize cone_lift_structure independent_pair_structure coordinate_dependence)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions height_bound_from_witness)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)


private theorem degree_bound_closure_properties_witt_vector_valuation_filtration_3 (f_is_additive : primcodable_structure.polynomial_l1_norm_height) {σ τ : Type} :
    (∀ {g g' : ℕ} {P : MvPolynomial σ ℤ}, g ≤ g' → bounded_height_number_field_conditions g P → bounded_height_number_field_conditions g' P) ∧
      (∀ g, bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ)) ∧ (∀ g, bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ)) ∧
      (∀ {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ), bounded_height_number_field_conditions g P → bounded_height_number_field_conditions g (rename f P)) ∧
      (∀ {g g' : ℕ} {P Q : MvPolynomial σ ℤ}, bounded_height_number_field_conditions g P → bounded_height_number_field_conditions g' Q → bounded_height_number_field_conditions (g + g') (P * Q)) ∧
      ∀ {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, bounded_height_number_field_conditions g (f i)) →
        bounded_height_number_field_conditions (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨fun {g g' P} h hP => (f_is_additive σ τ g g' P P).1 h hP, fun g => (f_is_additive σ τ g g 0 0).2.1, fun g => ?_,
    fun {g P} f hP => (f_is_additive σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f,
    fun {g g' P Q} hP hQ => (f_is_additive σ τ g g' P Q).2.2.2.2.2.2.1 hP hQ,
    fun {g} s f hf => ((f_is_additive σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2⟩
  have h := (f_is_additive σ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem height_bound_constant_mv_poly (f_is_additive : primcodable_structure.polynomial_l1_norm_height) {σ : Type} {g : ℕ} {q : MvPolynomial σ ℤ}
    (hq : bounded_height_number_field_conditions g q) : primcodable_structure.bounded_univariate_poly_of_mv g (Polynomial.C q) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · exact (degree_bound_closure_properties_witt_vector_valuation_filtration_3 (τ := σ) f_is_additive).2.1 g

private theorem height_bound_polynomial_X (f_is_additive : primcodable_structure.polynomial_l1_norm_height) {σ : Type} {g : ℕ} (hg : 1 ≤ g) :
    primcodable_structure.bounded_univariate_poly_of_mv g (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simpa using hg, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  · exact (degree_bound_closure_properties_witt_vector_valuation_filtration_3 (τ := σ) f_is_additive).2.2.1 g
  · exact (degree_bound_closure_properties_witt_vector_valuation_filtration_3 (τ := σ) f_is_additive).2.1 g

private theorem nat_arithmetic_inequality_witt_vector_valuation_filtration_3 {n len i k m f z y : ℕ} (h : n + len + i + k + m * (f + 1) * (z + 1) ≤ y) :
    n + len + (i + 1 + m * (f * 4 + 2)) + m * (f * (2 * z) + 1) + k ≤ 5 * y + 1 := by
  nlinarith [Nat.zero_le (m * z), Nat.zero_le (m * f), Nat.zero_le (m * f * z)]

theorem final_height_bound_result : implication_height_bound_final := by
  intro lift_scale_factor tower_growth_function_number_field_approximation_and_witt_vectors denominator f_is_additive merge sys quot input formula γ ι ζ φ μ κ _ _ _ _ _ _ _ 𝒜 n len y g fg_implies_finite_span hn hy
    hyg hγ hsize hchain F _ _ J c t a b left_kernel_of_one_minus_eps hct hD hβ hρ hza hzb
  classical
  have hμ1 : 0 < card μ := Fintype.card_pos
  have exp_nilpotent_intertiner : card μ * (card φ + 1) * (card ζ + 1) =
      card μ * card φ * card ζ + card μ * card φ + card μ * card ζ + card μ := by ring
  have h_phi_mu_eq : card φ ≤ card μ * card φ := Nat.le_mul_of_pos_left _ hμ1
  have h_card_le_mul : card ζ ≤ card μ * card ζ := Nat.le_mul_of_pos_left _ hμ1
  have hny : n ≤ y := by omega
  have hg1 : 1 ≤ g := by omega
  have hι : card ι ≤ g := by omega
  have hμg : card μ ≤ g := by omega
  have hφg : card φ ≤ g := by omega
  have card_zeta_le_g : card ζ ≤ g := by omega
  obtain ⟨mono, -, -, -, mul, prod⟩ := degree_bound_closure_properties_witt_vector_valuation_filtration_3 (σ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2))
    (τ := μ) f_is_additive
  obtain ⟨h_basic_prop, -, -, -, -, -⟩ := degree_bound_closure_properties_witt_vector_valuation_filtration_3 (σ := γ ⊕ ι) (τ := μ) f_is_additive
  obtain ⟨mono₁, -, -, h_mono_prop, -, -⟩ := degree_bound_closure_properties_witt_vector_valuation_filtration_3 (σ := Option γ ⊕ independent_pair_structure ι φ)
    (τ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) f_is_additive
  have h_aeval_eq_zero : genus_bound_n_plus_3_g n g = (n + 3) * g := rfl
  have hng : n * g + card ζ + card φ ≤ genus_bound_n_plus_3_g n g := by rw [h_aeval_eq_zero]; nlinarith
  have h_bound_instance : g ≤ genus_bound_n_plus_3_g n g := by rw [h_aeval_eq_zero]; nlinarith
  have h_sum_bound_10 : step_three 0 1 (genus_bound_n_plus_3_g n g) + 4 * g = secondary_bound n g := rfl
  have hcover : ∀ j, primcodable_structure.matrix_word_data.is_good_parameter (genus_bound_n_plus_3_g n g) (𝒜.exp_linear_map j) := fun j =>
    ⟨h_basic_prop h_bound_instance hsize.1, height_bound_polynomial_X f_is_additive (by omega), fun f i => height_bound_constant_mv_poly f_is_additive (h_basic_prop h_bound_instance (hsize.2.1 j f i)),
      fun f => height_bound_constant_mv_poly f_is_additive (h_basic_prop h_bound_instance (hsize.2.2.1 j f))⟩
  choose den cof num hden h_product_bound_2 hnum hpres using fun j =>
    sys γ ι ζ φ (𝒜.exp_linear_map j) (n * g) 0 (genus_bound_n_plus_3_g n g) Polynomial.natDegree_X (by omega) (hcover j)
  obtain ⟨ρ', rho'_witness, h_one_le_rho⟩ := lift_polynomials_with_evaluation_formula (ω := μ × (φ × Fin 4 ⊕ Fin 2)) 𝒜.ρ (secondary_bound n g)
    fun i => h_basic_prop (by omega) (hsize.2.2.2 i)
  have hL := main_theorem_witt_vector_valuation_filtration_3_3 tower_growth_function_number_field_approximation_and_witt_vectors hn hny hyg
  have hsL : main_bound_expression n y g = (secondary_bound n g + 2) ^ 20 + 4 * step_three 0 1 (auxiliary_bound_sum n g) + 4 + five_y_plus_one y +
      g * step_three 0 1 (genus_bound_n_plus_3_g n g) + 2 * secondary_bound n g + g * g + 2 * g + 2 := rfl
  have h_sec_bound : secondary_bound n g ≤ (secondary_bound n g + 2) ^ 20 :=
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _)
  have h_not_in_set : card μ * step_three 0 1 (genus_bound_n_plus_3_g n g) ≤ g * step_three 0 1 (genus_bound_n_plus_3_g n g) := Nat.mul_le_mul_right _ hμg
  have h_witness_48 : card ι * g ≤ g * g := Nat.mul_le_mul_right _ hι
  refine schmidt_subspace_main_theorem lift_scale_factor denominator f_is_additive (index_type_b_index_type_construction := fun g => (g + 2) ^ 20) (quasi_regular_sequence := fun y => (y + 2) ^ (2 * 10 ^ 19))
    input formula merge 𝒜 n g len (secondary_bound n g) (auxiliary_bound_sum n g) (main_bound_expression n y g) (five_y_plus_one y)
    ((five_y_plus_one y + 2) ^ (2 * 10 ^ 19)) ((y + 2) ^ 10 ^ 20) (cubic_genus_bound g) (((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20))
    fg_implies_finite_span den cof num ρ' hn hchain hpres h_one_le_rho (by omega)
    ?_ (fun j => ⟨mono₁ (by omega) (hden j), mono₁ (by omega) (h_product_bound_2 j), fun l => mono₁ (by omega) (hnum j l)⟩)
    (by rw [hsL]; omega) ?_ (by rw [hsL, five_y_plus_one]; omega) ?_ ?_ (fun i => mono (by rw [hsL]; omega) (rho'_witness i)) rfl
    (Nat.one_le_pow _ _ (by omega)) ?_ (by rw [auxiliary_bound_sum]; omega) (by rw [hsL]; omega) (by rw [hsL]; omega)
    (by rw [hsL]; omega) (by rw [hsL]; omega) hL.1 hL.2
    (fun F _ _ J c t hJ1 hc hct hD => height_bound_for_system_witt_vector_valuation_filtration_3_2 𝒜 quot hsize hγ hι F J c t hJ1 hc hct hD)
    F J c t a b left_kernel_of_one_minus_eps hct hD hβ hρ hza hzb
  · have h : g ≤ secondary_bound n g := by omega
    exact ⟨h_basic_prop h hsize.1, fun j f i => h_basic_prop h (hsize.2.1 j f i), fun j f => h_basic_prop h (hsize.2.2.1 j f),
      fun i => h_basic_prop h (hsize.2.2.2 i)⟩
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      five_y_plus_one]
    exact nat_arithmetic_inequality_witt_vector_valuation_filtration_3 hy
  · refine mono ?_ (prod Finset.univ _ fun j _ => h_mono_prop (sum_map_id_inl j) (hden j))
    rw [Finset.card_univ, hsL]
    omega
  · intro l
    have h_card_bound_22 : (Finset.univ.erase l.1).card * step_three 0 1 (genus_bound_n_plus_3_g n g) ≤ g * step_three 0 1 (genus_bound_n_plus_3_g n g) :=
      Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simpa using hμg))
    refine mono ?_ (mul (h_mono_prop _ (hnum l.1 l.2)) (prod _ _ fun j _ => h_mono_prop (sum_map_id_inl j) (hden j)))
    rw [hsL]
    omega
  · rw [auxiliary_bound_sum]
    omega

end bounded_height_framework_2.witt_vector_valuation_filtration
