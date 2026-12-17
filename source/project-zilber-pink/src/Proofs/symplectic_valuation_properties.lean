import Proofs.rational_matrix_cast_compat_2
import Proofs.galois_equivariance_bounds
import Proofs.posdef_matrix_diagonalization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series
open scoped Kronecker
variable {g : ℕ}
section
variable {R : Type} [CommRing R] {x y : matrix_over g R}
def digit_weighted_with_piecewise_gamma (x : matrix_over g R) : matrix_over g R := -J (Fin g) R * xᵀ * J (Fin g) R
theorem val_monomial_degree (x : matrix_over g R) : xᵀ * J (Fin g) R = J (Fin g) R * digit_weighted_with_piecewise_gamma x := by
  rw [digit_weighted_with_piecewise_gamma, ← mul_assoc, ← mul_assoc, mul_neg, J_squared, neg_neg, one_mul]
theorem as_sup (h : xᵀ * J (Fin g) R = J (Fin g) R * y) : digit_weighted_with_piecewise_gamma x = y := by
  rw [digit_weighted_with_piecewise_gamma, mul_assoc, h, ← mul_assoc, neg_mul, J_squared, neg_neg, one_mul]
theorem mul_reverses_order (x y : matrix_over g R) : digit_weighted_with_piecewise_gamma (x * y) = digit_weighted_with_piecewise_gamma y * digit_weighted_with_piecewise_gamma x :=
  as_sup (by rw [transpose_mul, mul_assoc, val_monomial_degree, ← mul_assoc, val_monomial_degree, mul_assoc])
theorem conj_one_eq_one : digit_weighted_with_piecewise_gamma (1 : matrix_over g R) = 1 := as_sup (by simp)
theorem neg_galois_analytic_approximation (x : matrix_over g R) : digit_weighted_with_piecewise_gamma (-x) = -digit_weighted_with_piecewise_gamma x := by simp [digit_weighted_with_piecewise_gamma]
theorem valuation_involutive (x : matrix_over g R) : digit_weighted_with_piecewise_gamma (digit_weighted_with_piecewise_gamma x) = x := as_sup (by
  simpa [J_transpose] using (congrArg transpose (val_monomial_degree x)).symm)
theorem symplectic_conjugate_fixed_iff : anti_commutes_with_J x ↔ digit_weighted_with_piecewise_gamma x = -x :=
  ⟨fun h => as_sup (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h), fun h => by rw [anti_commutes_with_J, val_monomial_degree, h, mul_neg, neg_add_cancel]⟩
theorem diagonal_subring_membership_iff {Γ : Subring R} (h : x ∈ Γ.matrix) : digit_weighted_with_piecewise_gamma x ∈ Γ.matrix := by
  have : J (Fin g) R ∈ Γ.matrix := by
    rw [← Matrix.map_J _ (Int.castRingHom R)]; exact fun i j => intCast_mem Γ _
  exact mul_mem (mul_mem (neg_mem this) fun i j => h j i) this
theorem symplectic_conjugate_intertwine {a a' b b' : matrix_over g R} (h : x * a = b * x) (p : digit_weighted_with_piecewise_gamma a = a') (q : digit_weighted_with_piecewise_gamma b = b') : digit_weighted_with_piecewise_gamma x * b' = a' * digit_weighted_with_piecewise_gamma x := by
  rw [← p, ← q, ← mul_reverses_order, ← h, mul_reverses_order]
end
theorem valuation_commutes_with_scalar_lift (K : Type) [Field K] [CharZero K] (x : matrix_over g ℚ) : semiconj_map K (digit_weighted_with_piecewise_gamma x) = digit_weighted_with_piecewise_gamma (semiconj_map K x) := by
  rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, map_mul, map_mul, map_neg, ← Matrix.map_J _ (Rat.castHom K)]; rfl
theorem transpose_intertwining_symmetry (l1 : inverse_sq_list) {τ₁ τ₂ : triplet_structure g} (h₁ : τ₁ ∈ symm_implies g) (h₂ : τ₂ ∈ symm_implies g) {ψ : matrix_over g ℝ} (h : ψ * cast_to_complex τ₁ = cast_to_complex τ₂ * ψ) :
    ψᵀ * neg_j_times_tau τ₂ = neg_j_times_tau τ₁ * digit_weighted_with_piecewise_gamma ψ := by
  have := symplectic_conjugate_intertwine h (symplectic_conjugate_fixed_iff.1 ((l1 g).1 _ h₁).2.1) (symplectic_conjugate_fixed_iff.1 ((l1 g).1 _ h₂).2.1)
  rw [neg_j_times_tau, neg_j_times_tau, ← mul_neg, ← mul_neg, ← mul_assoc, val_monomial_degree, mul_assoc, this, mul_assoc]
def delta_approximation_relation (δ : ℕ) (τ₁ τ₂ : triplet_structure g) : Prop := ∃ 𝔞 : Submodule ℚ (matrix_over g ℚ), (∃ φ ∈ 𝔞, IsUnit φ) ∧
  (∀ φ ∈ 𝔞, semiconj_map ℝ φ * cast_to_complex τ₁ = cast_to_complex τ₂ * semiconj_map ℝ φ) ∧ ∀ T, is_integer_matrix_integer_matrix_properties T → ∃ φ ∈ 𝔞, is_integer_matrix_integer_matrix_properties ((δ : ℚ) • φ) ∧ ∀ ψ ∈ 𝔞, (digit_weighted_with_piecewise_gamma ψ * φ).trace = (digit_weighted_with_piecewise_gamma ψ * T).trace
theorem delta_approximation_relation.multiplicative_action_instance (choice_q_H_pi_bound : symplectic_action_axiom) {δ : ℕ} {τ₁ τ₂ : triplet_structure g} (h₁ : τ₁ ∈ symm_implies g) (h₂ : τ₂ ∈ symm_implies g) (h : delta_approximation_relation δ τ₁ τ₂) (γ₁ γ₂ : multiplicative_submultiplicative g) :
    delta_approximation_relation δ (matrix_quadratic_form_bounds.multiplicative_action_instance γ₁.1 τ₁) (matrix_quadratic_form_bounds.multiplicative_action_instance γ₂.1 τ₂) := by
  obtain ⟨𝔞, ⟨φ, a, u⟩, b, c⟩ := h
  have k : ∀ γ : multiplicative_submultiplicative g, ∃ x : matrix_over g ℚ, is_integer_matrix_integer_matrix_properties x ∧ is_integer_matrix_integer_matrix_properties (digit_weighted_with_piecewise_gamma x) ∧ digit_weighted_with_piecewise_gamma x * x = 1 ∧ ∀ τ ∈ symm_implies g, semiconj_map ℝ x * cast_to_complex τ = cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ) * semiconj_map ℝ x :=
    fun γ => ⟨omega_is_good γ.1, int_matrix_to_rat_is_integer _, diagonal_subring_membership_iff (Γ := (Int.castRingHom ℚ).range) (int_matrix_to_rat_is_integer _), by
      rw [digit_weighted_with_piecewise_gamma, mul_assoc, mul_assoc, ← mul_assoc _ᵀ, SymplecticGroup.mem_iff'.1 ((choice_q_H_pi_bound g).2.1 γ).1, neg_mul, J_squared, neg_neg],
      fun τ m => by rw [(choice_q_H_pi_bound g).1]; exact (equivariance_of_embedding choice_q_H_pi_bound ((choice_q_H_pi_bound g).2.1 γ).1 m).2⟩
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ := k γ₁
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := k γ₂
  have n_is_positive_choice_cardinality_bounds := mul_eq_one_comm.1 n0_times_c0_cubed_bound
  refine ⟨𝔞.map (LinearMap.mulLeft ℚ y ∘ₗ LinearMap.mulRight ℚ (digit_weighted_with_piecewise_gamma x)), ⟨_, ⟨φ, a, rfl⟩, (IsUnit.of_mul_eq_one_right _ h_zero_set_cover).mul
    (u.mul (.of_mul_eq_one _ n0_times_c0_cubed_bound))⟩, ?_, fun T z => ?_⟩
  · rintro _ ⟨φ, a, rfl⟩
    refine ((IsUnit.of_mul_eq_one_right _ n0_times_c0_cubed_bound).map (semiconj_map ℝ)).mul_right_cancel ?_
    change semiconj_map ℝ (y * (φ * digit_weighted_with_piecewise_gamma x)) * _ * _ = _ * semiconj_map ℝ (y * (φ * digit_weighted_with_piecewise_gamma x)) * _
    rw [mul_assoc, ← delta_le_v0_times_two_pow_T _ h₁, ← mul_assoc, mul_assoc (cast_to_complex _), ← map_mul, mul_assoc y, mul_assoc φ, n0_times_c0_cubed_bound, mul_one, map_mul, mul_assoc,
      b φ a, ← mul_assoc, def_delta_weighted_term _ h₂, mul_assoc]
  · obtain ⟨φ, a, d, e⟩ := c _ (y2.mul (z.mul x1))
    refine ⟨_, ⟨φ, a, rfl⟩, by simpa using one_le_y_x.mul (d.mul c0_prime_bound), ?_⟩
    rintro _ ⟨ψ, m, rfl⟩
    change (digit_weighted_with_piecewise_gamma (y * (ψ * digit_weighted_with_piecewise_gamma x)) * (y * (φ * digit_weighted_with_piecewise_gamma x))).trace = (digit_weighted_with_piecewise_gamma (y * (ψ * digit_weighted_with_piecewise_gamma x)) * T).trace
    simp only [mul_reverses_order, valuation_involutive, mul_assoc, ← mul_assoc (digit_weighted_with_piecewise_gamma y) y, h_zero_set_cover, one_mul]
    rw [trace_mul_comm x, trace_mul_comm x]
    simp only [mul_assoc, n0_times_c0_cubed_bound, mul_one, e ψ m]
theorem floor_log_theta_inverse_over_f (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (red : matrix_quadratic_form_bounds.self_referential_property) (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (existence_bound_nat_param : group_element_matrix_bound) (iterated_ack_right_bound : ring_hom_row_transfer) (g : ℕ) : ∃ c : ℕ, ∀ δ, 0 < δ →
    ∀ τ₁ ∈ symm_implies g, ∃ F : Finset (triplet_structure g), F.card ≤ (δ + 2) ^ c ∧ ∀ τ₂ ∈ symm_implies g, delta_approximation_relation δ τ₁ τ₂ → ∃ γ : multiplicative_submultiplicative g, matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ₂ ∈ F := by
  obtain ⟨c₀, c0, red⟩ := red g
  obtain ⟨c₁, c1, existence_bound_nat_param⟩ := existence_bound_nat_param g c₀ c0
  obtain ⟨c₂, c2, s1⟩ := s1 (fin_g_coproduct g) c₁ c1
  have abs_le_one_cases := lt_min c1 c2
  obtain ⟨C, property_B_monotone_in_R⟩ := almost_complex_lattice_automorphic.R.property_B_monotone_in_R iterated_ack_right_bound (fin_g_coproduct g × fin_g_coproduct g) (pow_pos abs_le_one_cases 2)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨c, hc⟩ := polynomial_nat_bounded_by_power (((2 * (Polynomial.C A * (Polynomial.X * (Polynomial.X * Polynomial.C (Fintype.card (fin_g_coproduct g × fin_g_coproduct g))) + 1)) + 1) ^
    Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) ^ Fintype.card (fin_g_coproduct g × fin_g_coproduct g))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : transfer_structure_embedding_tower_proportionality _ fun τ => hermite_reduction_conditions c₀ τ ∧ delta_approximation_relation δ (matrix_quadratic_form_bounds.multiplicative_action_instance γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.multiplicative_action_instance choice_q_H_pi_bound h₁ h₂ _ _⟩⟩
  generalize matrix_quadratic_form_bounds.multiplicative_action_instance γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) + 1) = X
  have : ∀ τ, hermite_reduction_conditions c₀ τ ∧ delta_approximation_relation δ τ₁ τ → ∃ M : Matrix (fin_g_coproduct g × fin_g_coproduct g) (fin_g_coproduct g × fin_g_coproduct g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, int_matrix_to_real_matrix_quadratic_form_bounds M *ᵥ w = abs_ev T → T * cast_to_complex τ₁ = cast_to_complex τ * T) ∧ ∃ φ w, IsUnit φ ∧ int_matrix_to_real_matrix_quadratic_form_bounds M *ᵥ w = abs_ev φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 g_inverse_lipschitz using fun q : fin_g_coproduct g × fin_g_coproduct g => e (matrix_int_cast (single q.1 q.2 1)) (int_matrix_to_rat_is_integer _)
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (fin_g_coproduct g × fin_g_coproduct g) (fin_g_coproduct g × fin_g_coproduct g) ℝ, P = Matrix.of fun p q => abs_ev (semiconj_map ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : int_matrix_to_real_matrix_quadratic_form_bounds (Matrix.of fun p q : fin_g_coproduct g × fin_g_coproduct g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [int_matrix_to_real_matrix_quadratic_form_bounds, matrix_int_cast, hP, abs_ev] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (one_point_weighted_sum_probabilistic_independence_bounds q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((cancellation_mod_three _ (fin_g_coproduct g) _ _ _ abs_le_one_cases ((cancellation_mod_three _ (fin_g_coproduct g) _ _ _ c1 (existence_bound_nat_param τ r).1).1 _ abs_le_one_cases (min_le_left _ _))).2 _ _
      ((cancellation_mod_three _ (fin_g_coproduct g) _ _ _ c2 (s1 _ _ (existence_bound_nat_param τ₁ r₁).1).2).1 _ abs_le_one_cases (min_le_right _ _))).1
    have section_map_morphism_pullback := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, abs_ev (semiconj_map ℝ ψ) ᵥ* (neg_j_times_tau τ ⊗ₖ (neg_j_times_tau τ₁)⁻¹ * P) = abs_ev (semiconj_map ℝ ψ) ᵥ* (neg_j_times_tau τ ⊗ₖ (neg_j_times_tau τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := vec_kronecker_inv_trace_identity p1 (transpose_intertwining_symmetry l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (semiconj_map ℝ (φ q))).trans ?_
      rw [← valuation_commutes_with_scalar_lift, ← map_mul, rat_matrix_cast_trace_preserved, g_inverse_lipschitz q ψ m, ← rat_matrix_cast_trace_preserved, map_mul, valuation_commutes_with_scalar_lift, ← this,
        show abs_ev (semiconj_map ℝ (matrix_int_cast (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [abs_ev, matrix_int_cast]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [abs_ev, matrix_int_cast, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize neg_j_times_tau τ ⊗ₖ (neg_j_times_tau τ₁)⁻¹ = G at w section_map_morphism_pullback k
    have s : Gᵀ = G := section_map_morphism_pullback.1
    have matrix_right_inverse : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have matrix_left_inverse : Pᵀ * G = G * P := by
      have := congrArg transpose matrix_right_inverse
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, matrix_right_inverse, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := almost_complex_lattice_automorphic.R.idempotent_matrix_trace_is_integer_matrix_lie_algebra_results (section_map_morphism_pullback.isUnit.mul_left_cancel (by rw [← mul_assoc, ← matrix_left_inverse, mul_assoc, matrix_right_inverse]) : P * P = P)
    have unit_shift_lemma : P * P = P := section_map_morphism_pullback.isUnit.mul_left_cancel (by rw [← mul_assoc, ← matrix_left_inverse, mul_assoc, matrix_right_inverse])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • abs_ev (semiconj_map ℝ φ₀), u.map (semiconj_map ℝ), ?_⟩
    · have := property_B_monotone_in_R G _ 1 1 _ (δ * (δ * Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) + 1) (one_mul 1) (by simpa [int_matrix_to_real_matrix_quadratic_form_bounds] using w) section_map_morphism_pullback.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, matrix_left_inverse, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, unit_shift_lemma, trace_smul, trace_smul, delta_eq_difference, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • semiconj_map ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, abs_ev, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← matrix_left_inverse, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit section_map_morphism_pullback.isUnit this
  choose! f f1 f2 l_fixes_vector_c using this
  refine matrix_map_subtype_injective (product_covering_number_bound fun _ => product_covering_number_bound fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := l_fixes_vector_c τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))

end almost_complex_lattice_automorphic.integer_matrix_properties
