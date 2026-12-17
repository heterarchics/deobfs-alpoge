import Proofs.witt_vector_weight_bounds_3

noncomputable section
namespace bounded_height_framework.D
open MvPolynomial

section Carry
variable (p : ℕ) [hp : Fact p.Prime]

def witt_add_correction_poly : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0) (WittVector.wittAdd p 1)

theorem p_ne_zero_root_height_bounds_3 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

theorem witt_add_expanded :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) + (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p + (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem witt_add_two_var_formula :
    (p : MvPolynomial (Fin 2) ℤ) * witt_add_correction_poly p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (witt_add_expanded p)
  simpa [witt_add_correction_poly] using h

theorem witt_add_decomposition_root_height_bounds_3 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (witt_add_correction_poly p) := by
  apply mul_left_cancel₀ (p_ne_zero_root_height_bounds_3 p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (witt_add_two_var_formula p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [witt_add_expanded]
  linear_combination -h1

theorem witt_mul_expanded :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem witt_mul_formula :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (p_ne_zero_root_height_bounds_3 p _) (witt_mul_expanded p)

theorem witt_add_coeff_one_root_height_bounds_3 {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (witt_add_correction_poly p) := by
  rw [WittVector.add_coeff, witt_add_decomposition_root_height_bounds_3]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) = ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem witt_mul_coeff_one_char_p {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, witt_mul_formula]
  simp [WittVector.peval, Function.uncurry]

end Carry

section Chain

theorem chain_rule_eval2hom_pderiv {σ R : Type} [CommRing R] (c : MvPolynomial (Fin 2) ℤ)
    (v : Fin 2 → MvPolynomial σ R) (j : σ) :
    pderiv j (eval₂Hom (Int.castRingHom _) v c) =
      eval₂Hom (Int.castRingHom _) v (pderiv 0 c) * pderiv j (v 0) +
        eval₂Hom (Int.castRingHom _) v (pderiv 1 c) * pderiv j (v 1) := by
  induction c using MvPolynomial.induction_on
  next n =>
    have h : eval₂Hom (Int.castRingHom (MvPolynomial σ R)) v (C n) = C (n : R) := by
      rw [coe_eval₂Hom, eval₂_C, eq_intCast, map_intCast]
    rw [h, pderiv_C]
    simp
  next f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  next f i hf =>
    simp only [map_mul, coe_eval₂Hom, eval₂_X, Derivation.leibniz, smul_eq_mul] at hf ⊢
    rw [hf]
    fin_cases i <;> simp [pderiv_X, Pi.single_apply] <;> ring

theorem eval2_hom_commutes_with_ring_hom {A B : Type} [CommRing A] [CommRing B] (k : A →+* B)
    (c : MvPolynomial (Fin 2) ℤ) (g h : A) :
    k (eval₂Hom (Int.castRingHom A) ![g, h] c) = eval₂Hom (Int.castRingHom B) ![k g, k h] c := by
  induction c using MvPolynomial.induction_on
  next n => simp [coe_eval₂Hom, eval₂_C]
  next f g hf hg => simp only [map_add, hf, hg]
  next f i hf =>
    simp only [map_mul, hf]
    congr 1
    fin_cases i <;> simp [coe_eval₂Hom, eval₂_X]

theorem eval2_preserves_weighted_homogeneity_root_height_bounds_3 {σ R : Type} [CommRing R] {w : σ → ℕ} {c : MvPolynomial (Fin 2) ℤ}
    {n : ℕ} (hc : c.IsHomogeneous n) {g h : MvPolynomial σ R} {e : ℕ}
    (hg : g.IsWeightedHomogeneous w e) (hh : h.IsWeightedHomogeneous w e) :
    (eval₂Hom (Int.castRingHom _) ![g, h] c).IsWeightedHomogeneous w (n * e) := by
  rw [c.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  have total_coeff_degree : d 0 + d 1 = n := by
    have := hc (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hC : (Int.castRingHom (MvPolynomial σ R) (c.coeff d)).IsWeightedHomogeneous w 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
    exact isWeightedHomogeneous_C w _
  have key := hC.mul ((hg.pow (d 0)).mul (hh.pow (d 1)))
  have hw : 0 + (d 0 • e + d 1 • e) = n * e := by
    rw [← total_coeff_degree]
    simp only [smul_eq_mul, zero_add]
    ring
  rw [hw] at key
  exact key

end Chain

section section_start_7
variable (p : ℕ) [hp : Fact p.Prime]

theorem witt_frobenius_poly_is_homogeneous : (witt_add_correction_poly p).IsHomogeneous p := by
  have hR : ((X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
      ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
    have h1 := (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) p).add (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) p)
    have h2 : (((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
      simpa using ((isHomogeneous_X (R := ℤ) (0 : Fin 2)).add (isHomogeneous_X (R := ℤ) (1 : Fin 2))).pow p
    rw [← mem_homogeneousSubmodule] at h1 h2 ⊢
    exact Submodule.sub_mem _ h1 h2
  intro d hd
  apply hR
  rw [← witt_add_two_var_formula, ← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

theorem witt_frobenius_poly_pderiv_zero :
    pderiv 0 (witt_add_correction_poly p) = (X 0 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (p_ne_zero_root_height_bounds_3 p _)
  have h := congrArg (pderiv (0 : Fin 2)) (witt_add_two_var_formula p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h

theorem witt_frobenius_poly_pderiv_one :
    pderiv 1 (witt_add_correction_poly p) = (X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (p_ne_zero_root_height_bounds_3 p _)
  have h := congrArg (pderiv (1 : Fin 2)) (witt_add_two_var_formula p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h

end section_start_7

section Shape
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {a : ℕ}

theorem teichmuller_commutes_with_eval2 (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    rename_to_fin3_fin2_root_height_bounds_3 K (eval₂Hom (Int.castRingHom _) ![g, h] c) = eval₂Hom (Int.castRingHom _) ![rename_to_fin3_fin2_root_height_bounds_3 K g, rename_to_fin3_fin2_root_height_bounds_3 K h] c :=
  eval2_hom_commutes_with_ring_hom (rename_to_fin3_fin2_root_height_bounds_3 K).toRingHom c g h

def witt_poly_good_condition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map witt_vector_constant_coeff f).IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (weight_vector_root_height_bounds_3_3 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) f).coeff 0 = rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.map witt_vector_constant_coeff f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) f).coeff 1 =
      ∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff f) ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map witt_vector_constant_coeff f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map witt_vector_constant_coeff f)

theorem witt_poly_good_condition_zero (e : ℕ) : witt_poly_good_condition p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

theorem witt_poly_good_condition_constant (c : WittVector p K) : witt_poly_good_condition p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, rename_to_fin3_fin2_root_height_bounds_3, rename_C]
    rfl
  · simp [rename_to_fin3_fin2_root_height_bounds_3, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

theorem witt_poly_good_condition_variable (i : Fin 3) : witt_poly_good_condition p K a (weight_vector_root_height_bounds_3_3 a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [witt_vector_generator_root_height_bounds_3_2, rename_to_fin3_fin2_root_height_bounds_3]
  · fin_cases i <;> simp [witt_vector_generator_root_height_bounds_3_2, rename_to_fin3_fin2_root_height_bounds_3, pderiv_X, Pi.single_apply, Fin.sum_univ_three, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, Pi.single_apply, hp.out.ne_zero]

theorem witt_poly_good_condition.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : witt_poly_good_condition p K a e g)
    (hh : witt_poly_good_condition p K a e h) : witt_poly_good_condition p K a e (g + h) := by
  obtain ⟨hg0, C1, spectrum_map_comp, hg1, hg2, hg3⟩ := hg
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, galois_ring_of_integers, implication_chain_2, norm_le_one_2, h_infimum, obtain_last_component_2⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add height_bound_with_discriminant_height_and_lattice_definitions,
    C1 + galois_ring_of_integers + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map witt_vector_constant_coeff g, MvPolynomial.map witt_vector_constant_coeff h]
      (witt_add_correction_poly p), ?_, ?_, ?_, ?_⟩
  · exact (spectrum_map_comp.add implication_chain_2).add (eval2_preserves_weighted_homogeneity_root_height_bounds_3 (witt_frobenius_poly_is_homogeneous p) hg0 height_bound_with_discriminant_height_and_lattice_definitions)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, norm_le_one_2, map_add, map_add]
  · rw [eval₂_add, witt_add_coeff_one_root_height_bounds_3, hg1, norm_le_one_2, hg2, h_infimum, map_add (MvPolynomial.map witt_vector_constant_coeff), ← teichmuller_commutes_with_eval2]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map witt_vector_constant_coeff), map_add, map_add, hg3, obtain_last_component_2, chain_rule_eval2hom_pderiv,
      witt_frobenius_poly_pderiv_zero, witt_frobenius_poly_pderiv_one]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, add_pow_char]
    ring

theorem witt_poly_good_condition.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : witt_poly_good_condition p K a e₁ g)
    (hh : witt_poly_good_condition p K a e₂ h) : witt_poly_good_condition p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, spectrum_map_comp, hg1, hg2, hg3⟩ := hg
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, galois_ring_of_integers, implication_chain_2, norm_le_one_2, h_infimum, obtain_last_component_2⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul height_bound_with_discriminant_height_and_lattice_definitions,
    MvPolynomial.map witt_vector_constant_coeff g ^ p * galois_ring_of_integers + MvPolynomial.map witt_vector_constant_coeff h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have ceiling_quotient_formula := (hg0.pow p).mul implication_chain_2
    have degree_formula_local_embedding_approximation := (height_bound_with_discriminant_height_and_lattice_definitions.pow p).mul spectrum_map_comp
    have period_matrix_col0 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have between_points_inequality : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [period_matrix_col0] at ceiling_quotient_formula
    rw [between_points_inequality] at degree_formula_local_embedding_approximation
    exact ceiling_quotient_formula.add degree_formula_local_embedding_approximation
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, norm_le_one_2, map_mul, map_mul]
  · rw [eval₂_mul, witt_mul_coeff_one_char_p, hg1, norm_le_one_2, hg2, h_infimum]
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

theorem witt_poly_good_condition.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : witt_poly_good_condition p K a e g) (n : ℕ) :
    witt_poly_good_condition p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using witt_poly_good_condition_constant (p := p) (K := K) (a := a) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem witt_poly_good_condition_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    witt_poly_good_condition p K a (Finsupp.weight (weight_vector_root_height_bounds_3_3 a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (weight_vector_root_height_bounds_3_3 a) m = 0 + (m 0 * weight_vector_root_height_bounds_3_3 a 0 + m 1 * weight_vector_root_height_bounds_3_3 a 1 + m 2 * weight_vector_root_height_bounds_3_3 a 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (witt_poly_good_condition_constant c).mul ((((witt_poly_good_condition_variable 0).pow _).mul ((witt_poly_good_condition_variable 1).pow _)).mul ((witt_poly_good_condition_variable 2).pow _))

end Shape

theorem witt_main_result_holds : weighted_homogeneous_coefficient_extraction := by
  intro p _ K _ _ a e f hf
  have key : witt_poly_good_condition p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ (witt_poly_good_condition p K a e) (fun _ _ h1 h2 => h1.add h2) (witt_poly_good_condition_zero e) ?_
    intro m hm
    have hm' := witt_poly_good_condition_monomial (a := a) m (f.coeff m)
    rwa [hf (mem_support_iff.mp hm)] at hm'
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end bounded_height_framework.D
