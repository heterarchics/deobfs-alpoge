import Proofs.witt_vector_polynomial_identities
import Proofs.root_height_homogenization_2

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {a : ℕ}

private theorem commutes_with_eval (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    lift_to_power_ring K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
      eval₂Hom (Int.castRingHom _) ![lift_to_power_ring K g, lift_to_power_ring K h] c :=
  eval2hom_commutes_with_ring_hom (lift_to_power_ring K).toRingHom c g h

private def weighted_homogeneous_witt_condition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (map witt_constant_coeff_ring_hom f).IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) (p * e) ∧
    (eval₂ (WittVector.map C) (witt_vector_generator_root_height_bound_homogenization p K) f).coeff 0 =
      lift_to_power_ring K (map witt_constant_coeff_ring_hom f) ∧
    (eval₂ (WittVector.map C) (witt_vector_generator_root_height_bound_homogenization p K) f).coeff 1 =
      ∑ j, lift_to_power_ring K (pderiv j (map witt_constant_coeff_ring_hom f) ^ p) * X (j, 1) + lift_to_power_ring K C0 ∧
    ∀ j, pderiv j C0 = pderiv j (map witt_constant_coeff_ring_hom f) ^ p * X j ^ (p - 1) -
      map witt_constant_coeff_ring_hom f ^ (p - 1) * pderiv j (map witt_constant_coeff_ring_hom f)

private theorem witt_weighted_homog_zero (e : ℕ) : weighted_homogeneous_witt_condition p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp, by simp [hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩

private theorem witt_weighted_homog_constant (c : WittVector p K) : weighted_homogeneous_witt_condition p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, by simp [lift_to_power_ring, hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩
  simp only [eval₂_C, WittVector.map_coeff, map_C, lift_to_power_ring, rename_C]
  rfl

private theorem witt_weighted_homog_variable (i : Fin 3) : weighted_homogeneous_witt_condition p K a (weight_vector_a_root_height_bound_homogenization a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    by simp [witt_vector_generator_root_height_bound_homogenization, lift_to_power_ring], ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp [witt_vector_generator_root_height_bound_homogenization, lift_to_power_ring, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

variable [CharP K p]

private theorem weighted_homogeneous_witt_condition.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : weighted_homogeneous_witt_condition p K a e g) (hh : weighted_homogeneous_witt_condition p K a e h) :
    weighted_homogeneous_witt_condition p K a e (g + h) := by
  obtain ⟨hg0, C1, spectrum_map_comp, hg1, hg2, hg3⟩ := hg
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, galois_ring_of_integers, implication_chain, norm_le_one_2, h_infimum, obtain_last_component⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add height_bound_with_discriminant_height_and_lattice_definitions,
    C1 + galois_ring_of_integers + eval₂Hom (Int.castRingHom _) ![map witt_constant_coeff_ring_hom g, map witt_constant_coeff_ring_hom h]
      (witt_add_poly p), ?_, ?_, ?_, fun j => ?_⟩
  · exact (spectrum_map_comp.add implication_chain).add
      (eval2hom_preserves_weighted_homogeneity (witt_add_poly_is_homogeneous p) hg0 height_bound_with_discriminant_height_and_lattice_definitions)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, norm_le_one_2, map_add, map_add]
  · rw [eval₂_add, witt_add_coeff_one_multivariate_polynomial_homogeneous, hg1, norm_le_one_2, hg2, h_infimum, map_add (map witt_constant_coeff_ring_hom),
      ← commutes_with_eval]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · rw [map_add (map witt_constant_coeff_ring_hom), map_add, map_add, hg3, obtain_last_component, pderiv_eval2hom_chain_rule,
      pderiv0_witt_add_poly, pderiv_of_p_poly_identity]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_pow_char]
    ring

private theorem weighted_homogeneous_witt_condition.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : weighted_homogeneous_witt_condition p K a e₁ g) (hh : weighted_homogeneous_witt_condition p K a e₂ h) :
    weighted_homogeneous_witt_condition p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, spectrum_map_comp, hg1, hg2, hg3⟩ := hg
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, galois_ring_of_integers, implication_chain, norm_le_one_2, h_infimum, obtain_last_component⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul height_bound_with_discriminant_height_and_lattice_definitions,
    map witt_constant_coeff_ring_hom g ^ p * galois_ring_of_integers + map witt_constant_coeff_ring_hom h ^ p * C1, ?_, ?_, ?_, fun j => ?_⟩
  · have ceiling_quotient_formula := (hg0.pow p).mul implication_chain
    have degree_formula_local_embedding_approximation := (height_bound_with_discriminant_height_and_lattice_definitions.pow p).mul spectrum_map_comp
    rw [smul_eq_mul, ← mul_add] at ceiling_quotient_formula
    rw [smul_eq_mul, ← mul_add, add_comm e₂] at degree_formula_local_embedding_approximation
    exact ceiling_quotient_formula.add degree_formula_local_embedding_approximation
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, norm_le_one_2, map_mul, map_mul]
  · rw [eval₂_mul, witt_mul_coeff_one_char_p, hg1, norm_le_one_2, hg2, h_infimum]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · have hz (q : MvPolynomial (Fin 3) K) : pderiv j (q ^ p) = 0 := by
      simp [Derivation.leibniz_pow]
    have house_pow_le_pow_house (x : MvPolynomial (Fin 3) K) : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [map_mul (map witt_constant_coeff_ring_hom)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, obtain_last_component, mul_zero, add_zero,
      add_pow_char]
    simp only [house_pow_le_pow_house]
    ring

private theorem weighted_homogeneous_witt_condition.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : weighted_homogeneous_witt_condition p K a e g) (n : ℕ) : weighted_homogeneous_witt_condition p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using witt_weighted_homog_constant (p := p) (K := K) (a := a) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

private theorem witt_weighted_homog_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    weighted_homogeneous_witt_condition p K a (Finsupp.weight (weight_vector_a_root_height_bound_homogenization a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (weight_vector_a_root_height_bound_homogenization a) m =
      0 + (m 0 * weight_vector_a_root_height_bound_homogenization a 0 + m 1 * weight_vector_a_root_height_bound_homogenization a 1 + m 2 * weight_vector_a_root_height_bound_homogenization a 2) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [h, hw]
  exact (witt_weighted_homog_constant c).mul ((((witt_weighted_homog_variable 0).pow _).mul ((witt_weighted_homog_variable 1).pow _)).mul
    ((witt_weighted_homog_variable 2).pow _))

theorem witt_frobenius_coefficient_decomposition {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) e) :
    ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (weight_vector_a_root_height_bound_homogenization a) (p * e) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bound_homogenization p K) f).coeff 0 =
        lift_to_power_ring K (MvPolynomial.map witt_constant_coeff_ring_hom f) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bound_homogenization p K) f).coeff 1 =
        ∑ j, lift_to_power_ring K (MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_ring_hom f) ^ p) *
          MvPolynomial.X (j, 1) + lift_to_power_ring K C0 ∧
      ∀ j, MvPolynomial.pderiv j C0 =
        MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_ring_hom f) ^ p * MvPolynomial.X j ^ (p - 1) -
          MvPolynomial.map witt_constant_coeff_ring_hom f ^ (p - 1) *
            MvPolynomial.pderiv j (MvPolynomial.map witt_constant_coeff_ring_hom f) := by
  have key : weighted_homogeneous_witt_condition p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => weighted_homogeneous_witt_condition.add) (witt_weighted_homog_zero e) ?_
    intro m hm
    simpa [hf (mem_support_iff.mp hm)] using witt_weighted_homog_monomial (a := a) m (f.coeff m)
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end multivariate_polynomial_homogeneous.heights_valuations_kahler
