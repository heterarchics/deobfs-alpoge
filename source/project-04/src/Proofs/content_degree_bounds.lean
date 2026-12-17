import Mathlib
import Proofs.cubic_poly_log_height
import Proofs.coeff_nat_abs_sum_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.log_height_main_inequality

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A elliptic_torsion_conjecture.G MvPolynomial

noncomputable section

lemma X_eq_one {σ : Type} (s : σ) : mv_polynomial_l1_norm_height_bounds_and_derivations (X s : MvPolynomial σ ℤ) = 1 := by
  rw [X, elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]; rfl

lemma content_submultiplicative_triple {σ : Type} (a b c : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_height_bounds_and_derivations (a * b * c) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations a * mv_polynomial_l1_norm_height_bounds_and_derivations b * mv_polynomial_l1_norm_height_bounds_and_derivations c :=
  (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _).trans (Nat.mul_le_mul_right _ (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _))

lemma content_of_specific_polynomials_bounded (i : Fin 4) : mv_polynomial_l1_norm_height_bounds_and_derivations (tsum_of_false_is_zero i) ≤ 6 := by
  have h1 : mv_polynomial_l1_norm_height_bounds_and_derivations (C 3 * x_left_var i ^ 2) ≤ 3 := by
    refine (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _).trans ?_
    rw [elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum]
    have := elliptic_curve_lattice_period.nat_abs_sum_pow_le_polynomial_coefficient_nat_abs_sum (x_left_var i) 2
    rw [x_left_var, X_eq_one, one_pow] at this
    rw [x_left_var]; simpa using Nat.mul_le_mul_left 3 this
  have h2 : mv_polynomial_l1_norm_height_bounds_and_derivations (C 2 * x_param_var (param_index_for_degree i) * x_left_var i) ≤ 2 := by
    refine (content_submultiplicative_triple _ _ _).trans ?_
    rw [elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum, x_param_var, x_left_var, X_eq_one, X_eq_one]; simp
  have h3 : mv_polynomial_l1_norm_height_bounds_and_derivations (x_param_var (param_index_for_constant i)) ≤ 1 := by rw [x_param_var, X_eq_one]
  unfold tsum_of_false_is_zero
  refine (elliptic_curve_lattice_period.valuation_add_le_polynomial_height_bounds_7 _ _).trans ?_
  refine (Nat.add_le_add_right (elliptic_curve_lattice_period.valuation_add_le_polynomial_height_bounds_7 _ _) _).trans ?_
  omega

lemma total_degree_of_specific_polynomials (i : Fin 4) : (tsum_of_false_is_zero i).totalDegree ≤ 2 := by
  unfold tsum_of_false_is_zero x_left_var x_param_var
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    refine (Nat.zero_add _).le.trans ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    rw [totalDegree_C, totalDegree_X, totalDegree_X]
  · rw [totalDegree_X]; omega

lemma operator_expansion_formula (v : Fin 4 → ℤ) (P : monic_poly_invertibility_envelope) :
    sum_derivation v P = ∑ i, C (v i) * (C 2 * x_right_var i * pderiv (Sum.inl (Fin.castAdd 4 i)) P +
      tsum_of_false_is_zero i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) := by
  simp only [sum_derivation, sum_derivations_apply_log_height_main_inequality, Derivation.smul_apply, single_derivation, Derivation.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, ← eq_intCast C]

lemma operator_norm_and_degree_bound (v : Fin 4 → ℤ) (P : monic_poly_invertibility_envelope) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (sum_derivation v P) ≤ 8 * (∑ i, (v i).natAbs) * P.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations P ∧
      (sum_derivation v P).totalDegree ≤ P.totalDegree + 2 := by
  have hp := elliptic_torsion_conjecture.G.partial_derivative_bound_coeff_and_degree_height_bounds_and_derivations_3
  rw [operator_expansion_formula]
  constructor
  · refine (elliptic_curve_lattice_period.nat_abs_sum_finset_sum_le_polynomial_coefficient_nat_abs_sum _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _).trans ?_
    rw [elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum]
    have ha : mv_polynomial_l1_norm_height_bounds_and_derivations (C 2 * x_right_var i * pderiv (Sum.inl (Fin.castAdd 4 i)) P) ≤
        2 * (P.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations P) := by
      refine (content_submultiplicative_triple _ _ _).trans ?_
      rw [elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum, x_right_var, X_eq_one]
      simpa using Nat.mul_le_mul_left 2 (hp _ (Sum.inl (Fin.castAdd 4 i)) P).1
    have hb : mv_polynomial_l1_norm_height_bounds_and_derivations (tsum_of_false_is_zero i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) ≤
        6 * (P.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations P) :=
      (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _).trans
        (Nat.mul_le_mul (content_of_specific_polynomials_bounded i) (hp _ (Sum.inl (Fin.natAdd 4 i)) P).1)
    have := Nat.mul_le_mul_left (v i).natAbs ((elliptic_curve_lattice_period.valuation_add_le_polynomial_height_bounds_7 _ _).trans (Nat.add_le_add ha hb))
    calc (v i).natAbs * mv_polynomial_l1_norm_height_bounds_and_derivations _ ≤ (v i).natAbs * (2 * (P.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations P) +
          6 * (P.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations P)) := this
      _ = 8 * (v i).natAbs * P.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations P := by ring
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_C, x_right_var, totalDegree_X]
      have := (hp _ (Sum.inl (Fin.castAdd 4 i)) P).2
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := (hp _ (Sum.inl (Fin.natAdd 4 i)) P).2
      have := total_degree_of_specific_polynomials i
      omega

lemma operator_iterate_bound (v : Fin 4 → ℤ) (P : monic_poly_invertibility_envelope) (j : ℕ) :
    ((⇑(sum_derivation v))^[j] P).totalDegree ≤ P.totalDegree + 2 * j ∧
      mv_polynomial_l1_norm_height_bounds_and_derivations ((⇑(sum_derivation v))^[j] P) ≤
        mv_polynomial_l1_norm_height_bounds_and_derivations P * (8 * (∑ i, (v i).natAbs) * (P.totalDegree + 2 * j)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := operator_norm_and_degree_bound v ((⇑(sum_derivation v))^[j] P)
    refine ⟨by omega, h1.trans ?_⟩
    set S := 8 * ∑ i, (v i).natAbs
    set Q := (⇑(sum_derivation v))^[j] P
    have hc : S * (P.totalDegree + 2 * j) ≤ S * (P.totalDegree + 2 * (j + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc S * Q.totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations Q
        ≤ S * (P.totalDegree + 2 * j) * (mv_polynomial_l1_norm_height_bounds_and_derivations P * (S * (P.totalDegree + 2 * j)) ^ j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = mv_polynomial_l1_norm_height_bounds_and_derivations P * (S * (P.totalDegree + 2 * j)) ^ (j + 1) := by ring
      _ ≤ mv_polynomial_l1_norm_height_bounds_and_derivations P * (S * (P.totalDegree + 2 * (j + 1))) ^ (j + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)

lemma linear_polynomial_norm_degree_bound {s : MvPolynomial (Fin 9) ℤ} (h : is_zero_or_monomial s) : mv_polynomial_l1_norm_height_bounds_and_derivations s ≤ 1 ∧ s.totalDegree ≤ 1 := by
  rcases h with rfl | ⟨j, rfl⟩
  · simp [mv_polynomial_l1_norm_height_bounds_and_derivations]
  · rw [X_eq_one, totalDegree_X]; simp

lemma bind_preserves_norm_and_degree {σ τ : Type} (lam : σ → MvPolynomial τ ℤ)
    (hl : ∀ s, mv_polynomial_l1_norm_height_bounds_and_derivations (lam s) ≤ 1 ∧ (lam s).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ lam P) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations P ∧ (bind₁ lam P).totalDegree ≤ P.totalDegree := by
  obtain ⟨h1, h2⟩ := elliptic_torsion_conjecture.G.bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 σ τ P lam
  refine ⟨?_, h2 fun i => (hl i).2⟩
  simpa using h1 1 le_rfl fun i => (hl i).1

lemma rename_degree_norm_bound (D T : ℕ) (F : MvPolynomial (Fin 4) ℤ) (total_coeff_degree : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) :
    (rename variable_inclusion_map_log_height_main_inequality F).totalDegree ≤ 4 * D ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (rename variable_inclusion_map_log_height_main_inequality F) ≤ D ^ 4 * 2 ^ T := by
  have hr : rename variable_inclusion_map_log_height_main_inequality F = bind₁ (fun i => X (variable_inclusion_map_log_height_main_inequality i)) F := by
    have := bind₁_rename (X : Fin 8 ⊕ Fin 9 → monic_poly_invertibility_envelope) variable_inclusion_map_log_height_main_inequality F
    rw [bind₁_X_left, AlgHom.id_apply] at this
    exact this
  obtain ⟨hn, hd⟩ := bind_preserves_norm_and_degree (fun i => (X (variable_inclusion_map_log_height_main_inequality i) : monic_poly_invertibility_envelope))
    (fun s => by rw [X_eq_one, totalDegree_X]; simp) F
  rw [hr]
  have hm : ∀ m ∈ F.support, ∀ i, m i < D := fun m hm i =>
    lt_of_le_of_lt (monomial_le_degreeOf i hm) (total_coeff_degree i)
  constructor
  · refine hd.trans ?_
    unfold totalDegree
    refine Finset.sup_le fun m hmem => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    have := hm m hmem
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    omega
  · refine hn.trans ?_
    unfold mv_polynomial_l1_norm_height_bounds_and_derivations
    have hsub : F.support ⊆ (Fintype.piFinset fun _ : Fin 4 => Finset.range D).map
        Finsupp.equivFunOnFinite.symm.toEmbedding := by
      intro m hmem
      rw [Finset.mem_map]
      refine ⟨Finsupp.equivFunOnFinite m, ?_, by simp⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa using hm m hmem i
    have hcard : F.support.card ≤ D ^ 4 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_map, Fintype.card_piFinset]
      simp
    calc ∑ m ∈ F.support, (F.coeff m).natAbs ≤ ∑ _m ∈ F.support, 2 ^ T := by
          refine Finset.sum_le_sum fun m _ => ?_
          have := hc m
          have h' : ((F.coeff m).natAbs : ℤ) ≤ 2 ^ T := by rw [Int.natCast_natAbs]; exact this
          exact_mod_cast h'
      _ = F.support.card * 2 ^ T := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D ^ 4 * 2 ^ T := Nat.mul_le_mul_right _ hcard

theorem main_degree_norm_estimate (D T k : ℕ) (F : MvPolynomial (Fin 4) ℤ) (total_coeff_degree : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) (v : Fin 4 → ℤ) (lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ)
    (hl : ∀ s, is_zero_or_monomial (lam s)) :
    (bind₁ lam ((⇑(sum_derivation v))^[k] (rename variable_inclusion_map_log_height_main_inequality F))).totalDegree ≤ 4 * D + 2 * k ∧
      mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ lam ((⇑(sum_derivation v))^[k] (rename variable_inclusion_map_log_height_main_inequality F))) ≤
        D ^ 4 * 2 ^ T * (8 * (∑ i, (v i).natAbs) * (4 * D + 2 * k)) ^ k := by
  obtain ⟨moller_character_formula, quadratic_form_real_part_nonnegativity⟩ := rename_degree_norm_bound D T F total_coeff_degree hc
  obtain ⟨moller_column_decomposition, hn1⟩ := operator_iterate_bound v (rename variable_inclusion_map_log_height_main_inequality F) k
  obtain ⟨hn2, modular_difference_expression_derivative⟩ := bind_preserves_norm_and_degree lam (fun s => linear_polynomial_norm_degree_bound (hl s)) ((⇑(sum_derivation v))^[k] (rename variable_inclusion_map_log_height_main_inequality F))
  refine ⟨modular_difference_expression_derivative.trans (by omega), hn2.trans (hn1.trans (Nat.mul_le_mul quadratic_form_real_part_nonnegativity (Nat.pow_le_pow_left ?_ _)))⟩
  exact Nat.mul_le_mul_left _ (by omega)

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.log_height_main_inequality
