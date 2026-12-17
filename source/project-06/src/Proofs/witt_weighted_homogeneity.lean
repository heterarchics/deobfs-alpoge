import Proofs.witt_vector_polynomial_expansion

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.permutation_agreement_data
open MvPolynomial
open bounded_height_framework.D (witt_vector_constant_coeff witt_vector_generator_root_height_bounds_3_2 rename_to_fin3_fin2_root_height_bounds_3)

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {ω : Fin 3 → ℕ}

def witt_poly_good_condition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ω : Fin 3 → ℕ) (e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map witt_vector_constant_coeff f).IsWeightedHomogeneous ω e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous ω (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) f).coeff 0 = rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.map witt_vector_constant_coeff f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) f).coeff 1 =
      ∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff f) ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map witt_vector_constant_coeff f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff f)

omit [CharP K p] in
theorem witt_cond_holds_for_zero (e : ℕ) : witt_poly_good_condition p K ω e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem witt_cond_holds_for_constant (c : WittVector p K) : witt_poly_good_condition p K ω 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, rename_to_fin3_fin2_root_height_bounds_3, rename_C]
    rfl
  · simp [rename_to_fin3_fin2_root_height_bounds_3, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem witt_cond_holds_for_variable (i : Fin 3) : witt_poly_good_condition p K ω (ω i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [witt_vector_generator_root_height_bounds_3_2, rename_to_fin3_fin2_root_height_bounds_3]
  · fin_cases i <;> simp [witt_vector_generator_root_height_bounds_3_2, rename_to_fin3_fin2_root_height_bounds_3, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

theorem witt_poly_good_condition.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : witt_poly_good_condition p K ω e g)
    (hh : witt_poly_good_condition p K ω e h) : witt_poly_good_condition p K ω e (g + h) := by
  obtain ⟨hg0, C1, spectrum_map_comp, hg1, hg2, hg3⟩ := hg
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, galois_ring_of_integers, implication_chain, norm_le_one_2, h_infimum, obtain_last_component_2⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add height_bound_with_discriminant_height_and_lattice_definitions,
    C1 + galois_ring_of_integers + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map witt_vector_constant_coeff g, MvPolynomial.map witt_vector_constant_coeff h]
      (D.witt_add_correction_poly p), ?_, ?_, ?_, ?_⟩
  · exact (spectrum_map_comp.add implication_chain).add (D.eval2_preserves_weighted_homogeneity_root_height_bounds_3 (D.witt_frobenius_poly_is_homogeneous p) hg0 height_bound_with_discriminant_height_and_lattice_definitions)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, norm_le_one_2, map_add, map_add]
  · rw [eval₂_add, D.witt_add_coeff_one_root_height_bounds_3, hg1, norm_le_one_2, hg2, h_infimum, map_add (MvPolynomial.map witt_vector_constant_coeff), ← D.teichmuller_commutes_with_eval2]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map witt_vector_constant_coeff), map_add, map_add, hg3, obtain_last_component_2, D.chain_rule_eval2hom_pderiv,
      D.witt_frobenius_poly_pderiv_zero, D.witt_frobenius_poly_pderiv_one]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_pow_char]
    ring

theorem witt_poly_good_condition.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : witt_poly_good_condition p K ω e₁ g)
    (hh : witt_poly_good_condition p K ω e₂ h) : witt_poly_good_condition p K ω (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, spectrum_map_comp, hg1, hg2, hg3⟩ := hg
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, galois_ring_of_integers, implication_chain, norm_le_one_2, h_infimum, obtain_last_component_2⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul height_bound_with_discriminant_height_and_lattice_definitions,
    MvPolynomial.map witt_vector_constant_coeff g ^ p * galois_ring_of_integers + MvPolynomial.map witt_vector_constant_coeff h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have ceiling_quotient_formula := (hg0.pow p).mul implication_chain
    have degree_formula_local_embedding_approximation := (height_bound_with_discriminant_height_and_lattice_definitions.pow p).mul spectrum_map_comp
    have period_matrix_col0 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have between_points_inequality : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [period_matrix_col0] at ceiling_quotient_formula
    rw [between_points_inequality] at degree_formula_local_embedding_approximation
    exact ceiling_quotient_formula.add degree_formula_local_embedding_approximation
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, norm_le_one_2, map_mul, map_mul]
  · rw [eval₂_mul, D.witt_mul_coeff_one_char_p, hg1, norm_le_one_2, hg2, h_infimum]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map witt_vector_constant_coeff)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, obtain_last_component_2, mul_zero, add_zero]
    rw [add_pow_char]
    have house_pow_le_pow_house : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [house_pow_le_pow_house]
    ring

theorem witt_poly_good_condition.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : witt_poly_good_condition p K ω e g) (n : ℕ) :
    witt_poly_good_condition p K ω (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using witt_cond_holds_for_constant (p := p) (K := K) (ω := ω) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem witt_cond_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    witt_poly_good_condition p K ω (Finsupp.weight ω m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight ω m = 0 + (m 0 * ω 0 + m 1 * ω 1 + m 2 * ω 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (witt_cond_holds_for_constant c).mul ((((witt_cond_holds_for_variable 0).pow _).mul ((witt_cond_holds_for_variable 1).pow _)).mul ((witt_cond_holds_for_variable 2).pow _))

theorem witt_cond_of_weighted_homogeneous {e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous ω e) : witt_poly_good_condition p K ω e f := by
  rw [f.as_sum]
  refine Finset.sum_induction _ (witt_poly_good_condition p K ω e) (fun _ _ h1 h2 => h1.add h2) (witt_cond_holds_for_zero e) ?_
  intro m hm
  have hm' := witt_cond_monomial (ω := ω) m (f.coeff m)
  rwa [hf (mem_support_iff.mp hm)] at hm'

end bounded_height_framework.irreducibility_height_bounds.permutation_agreement_data
