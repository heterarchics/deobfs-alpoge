import Proofs.computable_lattice_degree_bound
import Proofs.theta_constant_finite_order

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def real_restriction_of_complex_mul (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) : V (Fin g) →ₗ[ℝ] V (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

theorem linear_map_component_decomposition (a : V (Fin g)) :
    Sum.elim (real_restriction_of_complex_mul Φ a).1 (real_restriction_of_complex_mul Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

theorem integer_lattice_preservation (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ l', real_restriction_of_complex_mul Φ (lattice_span l) = lattice_span l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)), ?_⟩
  ext i
  · exact (congrFun (linear_map_component_decomposition Φ _) (.inl i)).trans (by simp [lattice_span, mulVec, dotProduct])
  · exact (congrFun (linear_map_component_decomposition Φ _) (.inr i)).trans (by simp [lattice_span, mulVec, dotProduct])

theorem equivariance_under_matrix_action {A : Matrix (Fin h) (Fin g) ℂ} (e : A * extend_omega Ω = extend_omega W * Φ.map ((↑) : ℤ → ℂ))
    (a : V (Fin g)) : affine_transform W (real_restriction_of_complex_mul Φ a) = A *ᵥ affine_transform Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
      affine_transform X a = extend_omega X *ᵥ cast_to_complex (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, linear_map_component_decomposition, ← mulVec_mulVec]
  congr 1
  ext i
  simp [cast_to_complex, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem symplectic_form_formula (a b : V (Fin g)) :
    sym a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [sym, neg_mulVec, sub_eq_neg_add]

theorem symplectic_scaling_identity {r : ℕ} {Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : V (Fin g)) :
    ∑ i, sym (real_restriction_of_complex_mul (Φ i) a) (real_restriction_of_complex_mul (Φ i) b) = k ^ 2 * sym a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) := e'
  rw [symplectic_form_formula, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [symplectic_form_formula, linear_map_component_decomposition, linear_map_component_decomposition, m, m, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem integral_factorization_condition.linear_dependence_of_periods (s : integral_factorization_condition Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (2 * k) → ℂ) (s : _ → Fin r → extended_index_type_sieve_bilinear_intersection_axioms (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * evaluate_quadratic_form M Ω b = ∑ d, u d * ∏ i, evaluate_quadratic_form (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients hW even_two two_ne_zero 0)
  rw [theta_shift_identity_matrix_quadratic_forms_2 hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • real_restriction_of_complex_mul (Φ i)
  have form (a b) : ∑ i, 1 * sym (T i a) (T i b) = 1 * sym a b := by
    simp only [T, LinearMap.smul_apply, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, ← Finset.mul_sum, symplectic_scaling_identity hΦ]
    field_simp
  have c_prime_is_valid := structure_differentiable_at_zero.prod_2 sym_implies (fun _ => hW) (fun _ => hW.c_prime_is_valid.sqrt_eight_lambda_eta hW (scaled_y0 β)) T (fun i => ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by rw [LinearMap.smul_apply, omega_form_smul, equivariance_under_matrix_action _ (hA i), smul_mulVec]; rfl) form
  choose c hc using theta_projection_eigenvalue (m := 2 * k) sym_implies (even_two_mul k) c_prime_is_valid fun l => funext fun x => by
    obtain ⟨w, hw⟩ := m_smul_in_image β
    have shift (i) : sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic W) (T i (x + ((2 * k : ℕ) : ℝ) • lattice_span l)) =
        ex (-(1 * sym (T i (((2 * k : ℕ) : ℝ) • lattice_span l)) (T i x) : ℝ)) * sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic W) (T i x) := by
      obtain ⟨l', e⟩ := integer_lattice_preservation (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • lattice_span l) = lattice_span ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, embed_int_smul]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, theta_quasi_periodicity_complex_exponential_fundamentals hW, ← exp_int_one, ← ex_additive_law, ← ex_additive_law, ← sym_smul_left_theta_exponential_symmetry,
        show (2 : ℝ) • scaled_y0 β = lattice_span w from hw, sym_of_embed_pair_formula, one_mul]
      congr 1
      refine ex_periodic_mod_two (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [sqrt_eight_lambda_eta, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib, ← complex_exp_finset_sum, ← mul_assoc, ← ex_additive_law,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel, ex_zero, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (theta_projection_sum_identity (m := 2 * k) (F := fun a => ∏ i, sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero, smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (2 * k)) (i) : ∃ (u : ℂ) (s : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic W) (T i (scaled_y0 b - scaled_y0 e + lattice_span (up d))) = u * evaluate_quadratic_form (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ := integer_lattice_preservation (Φ i) ((2 * k : ℤ) • up b + (-M : ℤ) • up e + (2 * M * k : ℤ) • up d)
    convert theta_constant_factorization hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by ring⟩ l β
    rw [main_result_degree_four, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, isogeny_addition_formula, isogeny_addition_formula, embed_int_smul, embed_int_smul, embed_int_smul,
      eq_scaled_up, eq_scaled_up]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : IsRat (scaled_y0 b - scaled_y0 e) := by simpa [sub_eq_add_neg] using is_rat_add (is_rat_theta_exponential_symmetry_3 b) (is_rat_int_smul (is_rat_theta_exponential_symmetry_3 e) (-1))
  refine ⟨_, s, fun d => (ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_3 e) rat (-1)).mul
    ((ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_3 e) (is_rat_theta_exponential_symmetry_2 (up d)) (-2)).mul ((ex_rational_finite_order ((up d).1 ⬝ᵥ (up d).2 : ℤ)).mul
      ((ex_symplectic_rational_finite_order (is_rat_theta_exponential_symmetry_2 (up d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ => hu d i)))), ?_⟩
  have q := congrFun (hc e) (scaled_y0 b - scaled_y0 e)
  simp only [P, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sqrt_eight_lambda_eta.eq_1 1 (lattice_span _), sqrt_eight_lambda_eta.eq_1 1 (scaled_y0 e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (ex _), ← ex_additive_law, neg_mul, neg_add_cancel, ex_zero, one_mul, evaluate_quadratic_form]

end matrix_quadratic_forms_2
