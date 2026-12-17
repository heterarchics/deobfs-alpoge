module
public import Proofs.algebraic_independence_bounding_2
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility mv_polynomial_coefficient_sum_abs mv_polynomial_l1_norm_finset_sum_le max_coeff_prod_le_prod_polynomial_l1_norm_height mv_polynomial_l1_norm_monomial max_coeff_one_polynomial_l1_norm_height
  multivariate_polynomial_height_axioms_hold)

private theorem valuation_bound_monotone_in_degree {τ : Type} {a b : ℕ} {P : MvPolynomial τ ℤ} (hP : choice_admissibility 2 a P)
    (hab : a ≤ b) : choice_admissibility 2 b P :=
  (multivariate_polynomial_height_axioms_hold τ 2 a b P P le_rfl).1 hP hab

private theorem divisibility_neg_algebraic_independence_bounding {τ : Type} {b : ℕ} {P : MvPolynomial τ ℤ} (hP : choice_admissibility 2 b P) :
    choice_admissibility 2 b (-P) :=
  (multivariate_polynomial_height_axioms_hold τ 2 b b P P le_rfl).2.1 hP

private theorem divisibility_zero_one {τ : Type} (b : ℕ) :
    choice_admissibility 2 b (0 : MvPolynomial τ ℤ) ∧ choice_admissibility 2 b (1 : MvPolynomial τ ℤ) :=
  ⟨⟨by simp, by simp [mv_polynomial_coefficient_sum_abs]⟩, ⟨by simp, by rw [max_coeff_one_polynomial_l1_norm_height]; exact Nat.one_le_two_pow⟩⟩

private theorem det_divisibility_bound_algebraic_independence_bounding {τ n : Type} [Fintype n] [DecidableEq n] {b : ℕ}
    (M : Matrix n n (MvPolynomial τ ℤ)) (hM : ∀ i j, choice_admissibility 2 b (M i j)) :
    choice_admissibility 2 (Fintype.card n * b + Fintype.card n * Fintype.card n) M.det := by
  have log_height_bound (π : Equiv.Perm n) :
      choice_admissibility 2 (Fintype.card n * b) (Equiv.Perm.sign π • ∏ i, M (π i) i) := by
    have hp : choice_admissibility 2 (Fintype.card n * b) (∏ i, M (π i) i) := by
      refine ⟨(totalDegree_finsetProd _ _).trans ?_, (max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans ?_⟩
      · have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (hM (π i) i).1
        rwa [Finset.card_univ, smul_eq_mul] at h
      · rw [mul_comm, pow_mul]
        have h := Finset.prod_le_pow_card Finset.univ _ _ fun i _ => (hM (π i) i).2
        rwa [Finset.card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using hp
    · simpa using divisibility_neg_algebraic_independence_bounding hp
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun π _ => (log_height_bound π).1.trans (Nat.le_add_right _ _)),
    (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_⟩
  calc ∑ π, mv_polynomial_coefficient_sum_abs (Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ Fintype.card (Equiv.Perm n) * 2 ^ (Fintype.card n * b) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun π _ => (log_height_bound π).2
        rwa [Finset.card_univ, smul_eq_mul] at h
    _ ≤ 2 ^ (Fintype.card n * Fintype.card n) * 2 ^ (Fintype.card n * b) := by
        rw [Fintype.card_perm]
        gcongr
        calc (Fintype.card n).factorial ≤ Fintype.card n ^ Fintype.card n := Nat.factorial_le_pow _
          _ ≤ (2 ^ Fintype.card n) ^ Fintype.card n :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = _ := by rw [← pow_mul]
    _ = 2 ^ (Fintype.card n * b + Fintype.card n * Fintype.card n) := by rw [← pow_add, add_comm]

private theorem lift_growth_lower_bound_algebraic_independence_bounding {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g * (3 * g * g + 1) + g * g ≤ G' g := by
  have fiber_product_construction : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ (g + 2) := by
        rcases lt_or_ge g 2 with hg | hg
        · interval_cases g <;> norm_num
        · calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ 4 := by
                ring_nf
                linarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
            _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[99] g := by
        rw [Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le fiber_product_construction 98 (G g)
    _ ≤ G' g := hG.2 g

private theorem aeval_det_eq_det_map {τ n F : Type} [Fintype n] [DecidableEq n] [Field F] (x : τ → F)
    (M : Matrix n n (MvPolynomial τ ℤ)) : aeval x M.det = (M.map (aeval x)).det := by
  simpa using AlgHom.map_det (aeval x) M

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

private def jacobian_matrix_nonT (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

private def cramer_variant (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (jacobian_matrix_nonT ρ).det else 0
  | .inr j => ((jacobian_matrix_nonT ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).det

private theorem jacobian_det_cramer_identity {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (boolean_component_weight : trivial_square_zero_spec ρ x v) (s : σ) (l : σ ⊕ ν) :
    aeval x (jacobian_matrix_nonT ρ).det * v s l = aeval x (cramer_variant ρ s l) := by
  obtain ⟨-, -, h_generic, hsum⟩ := boolean_component_weight
  cases l with
  | inl t => simp only [cramer_variant, h_generic]; split_ifs <;> simp
  | inr j =>
    set J := (jacobian_matrix_nonT ρ).map (aeval x)
    have hw : J.mulVec (fun j => v s (.inr j)) = fun i => -aeval x (pderiv (.inl s) (ρ i)) := by
      funext i
      have h := hsum s i
      simp only [Fintype.sum_sum_type, h_generic, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      simp only [J, Matrix.mulVec, dotProduct, Matrix.map_apply, jacobian_matrix_nonT,
        Matrix.of_apply]
      simp_rw [mul_comm (aeval x _) (v s _)]
      linear_combination h
    have is_unit_preserved_under_ring_map : ((jacobian_matrix_nonT ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).map (aeval x) =
        J.updateCol j (J.mulVec fun j => v s (.inr j)) := by
      rw [hw]
      ext i k
      simp only [Matrix.map_apply, Matrix.updateCol_apply, J]
      split_ifs <;> simp
    rw [cramer_variant, aeval_det_eq_det_map, aeval_det_eq_det_map, is_unit_preserved_under_ring_map, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private theorem diagonal_jacobian_determinant_identity {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (boolean_component_weight : trivial_square_zero_spec ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (Matrix.diagonal fun t => (jacobian_matrix_nonT ρ).det * X (I t)).det * cauchy_determinant x v I =
      aeval x (Matrix.of fun s t => cramer_variant ρ s (I t)).det := by
  rw [aeval_det_eq_det_map, aeval_det_eq_det_map, cauchy_determinant, mul_comm, ← Matrix.det_mul,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  ext s t
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, map_mul, aeval_X,
    ← jacobian_det_cramer_identity boolean_component_weight]
  field_simp [hx t]

theorem lift_preserves_property_b_main : divisibility_cramer_rule := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ boolean_component_weight
  have hsize := lift_growth_lower_bound_algebraic_independence_bounding hG g
  rw [Fintype.card_sum] at hcard
  have homogeneous_poly_deriv_at_zero (l : σ ⊕ ν) (i : ν) : choice_admissibility 2 (2 * g) (pderiv l (ρ i)) :=
    (multivariate_polynomial_height_axioms_hold _ 2 g g (ρ i) (ρ i) le_rfl).2.2.2.2.1 l (hρ i)
  have det_bound_divisibility (M : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ)) (hM : ∀ i j, choice_admissibility 2 (2 * g) (M i j)) :
      choice_admissibility 2 (3 * g * g) M.det :=
    valuation_bound_monotone_in_degree (det_divisibility_bound_algebraic_independence_bounding M hM) (by nlinarith)
  have hD : choice_admissibility 2 (3 * g * g) (jacobian_matrix_nonT ρ).det := det_bound_divisibility _ fun i j => homogeneous_poly_deriv_at_zero _ _
  have hnum (s : σ) (l : σ ⊕ ν) : choice_admissibility 2 (3 * g * g) (cramer_variant ρ s l) := by
    cases l with
    | inl t => simp only [cramer_variant]; split_ifs; exacts [hD, (divisibility_zero_one _).1]
    | inr j =>
      refine det_bound_divisibility _ fun i k => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [divisibility_neg_algebraic_independence_bounding (homogeneous_poly_deriv_at_zero _ i), homogeneous_poly_deriv_at_zero _ _]
  have hD0 : aeval x (jacobian_matrix_nonT ρ).det ≠ 0 := by
    rw [aeval_det_eq_det_map]
    convert boolean_component_weight.2.1 using 2
    ext i j
    simp [jacobian_matrix_nonT]
  have h_det_norm_lower_bound (P : MvPolynomial (σ ⊕ ν) ℤ) (b : ℕ) (hP : choice_admissibility 2 b P)
      (hb : b ≤ g * (3 * g * g + 1) + g * g) : main_estimates_and_descent (G' g) P :=
    valuation_bound_monotone_in_degree hP (hb.trans hsize)
  have h_three_le_iterate : 3 * g * g ≤ g * (3 * g * g + 1) + g * g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hg).trans (Nat.le_add_right _ _))
  refine ⟨fun v' hv' => ?_, fun s l => ?_, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD0 ((jacobian_det_cramer_identity hv' s l).trans (jacobian_det_cramer_identity boolean_component_weight s l).symm)
  · exact ⟨_, _, h_det_norm_lower_bound _ _ (hnum s l) h_three_le_iterate, h_det_norm_lower_bound _ _ hD h_three_le_iterate, hD0, jacobian_det_cramer_identity boolean_component_weight s l⟩
  by_cases hx : ∀ t, x (I t) ≠ 0
  · refine ⟨_, _, h_det_norm_lower_bound _ _ (det_divisibility_bound_algebraic_independence_bounding _ fun s t => valuation_bound_monotone_in_degree (hnum s (I t)) (Nat.le_succ _)) ?_,
      h_det_norm_lower_bound _ _ (det_divisibility_bound_algebraic_independence_bounding (b := 3 * g * g + 1) _ fun s t => ?_) ?_, ?_,
      diagonal_jacobian_determinant_identity boolean_component_weight I hx⟩
    · nlinarith
    · rw [Matrix.diagonal_apply]
      split_ifs
      · exact (multivariate_polynomial_height_axioms_hold _ 2 _ _ _ _ le_rfl).2.2.2.1 hD
          ⟨by simp, by rw [X, mv_polynomial_l1_norm_monomial]; simp⟩
      · exact valuation_bound_monotone_in_degree (divisibility_zero_one _).1 (Nat.zero_le _)
    · nlinarith
    · rw [aeval_det_eq_det_map, Matrix.diagonal_map (by simp), Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => by simpa using mul_ne_zero hD0 (hx t)
  · simp only [not_forall, not_not] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨0, 1, (divisibility_zero_one _).1, (divisibility_zero_one _).2, by simp, ?_⟩
    rw [cauchy_determinant, Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]]
    simp

end bounded_height_framework.V.algebraic_independence_bounding
