import Proofs.theta_weighted_homogeneity

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ} {F G G' : V ν → ℂ}

structure periodic_invariant_function (m : ℕ) (Ω : Matrix ν ν ℂ) (G : V ν → ℂ) : Prop where
  c_prime_is_valid : structure_differentiable_at_zero Ω 1 G
  period : ∀ l, sqrt_eight_lambda_eta 1 ((m : ℝ) • lattice_span l) G = G
  h_periodic_invariance : ∀ u, sqrt_eight_lambda_eta 1 (lattice_span (u, 0)) G = G

theorem shift_operators_commute (l l' : (ν → ℤ) × (ν → ℤ)) (G : V ν → ℂ) :
    sqrt_eight_lambda_eta 1 (lattice_span l) (sqrt_eight_lambda_eta 1 (lattice_span l') G) = sqrt_eight_lambda_eta 1 (lattice_span l') (sqrt_eight_lambda_eta 1 (lattice_span l) G) := by
  rw [gaussian_shift_composition, gaussian_shift_composition, add_comm, sym_antisymmetric_theta_exponential_symmetry (lattice_span l), sym_of_embed_pair_formula, ex_periodic_mod_two (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem periodic_invariant_function.even_m_vanishing_second_component [NeZero m] (hG : periodic_invariant_function m Ω G) (h : symmetric_positive_definite_imaginary Ω) (hm : Even m) {b : extended_index_type_sieve_bilinear_intersection_axioms ν m}
    (hb : P b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := theta_projection_eigenvalue h hm hG.c_prime_is_valid hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : sqrt_eight_lambda_eta 1 (lattice_span (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, sum_compat]
    exact Finset.sum_congr rfl fun c _ => by rw [S, smul_compat_theta_exponential_symmetry, smul_compat_theta_exponential_symmetry, shift_operators_commute, hG.h_periodic_invariance]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [sqrt_eight_lambda_eta, Pi.smul_apply, theta_quasi_periodicity_complex_exponential_fundamentals h, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at e₁
  have e₂ : ex ((1 : ℝ) * sym (lattice_span (Pi.single i 1, 0)) w) * ex (-(sym (lattice_span (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← ex_additive_law, Complex.ofReal_one, one_mul, add_neg_cancel, ex_zero]
  obtain ⟨z, hz⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (r := sym (scaled_y0 b) (lattice_span (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - ex ((2 * sym (scaled_y0 b) (lattice_span (Pi.single i 1, 0)) : ℝ) : ℂ) * c * sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) w * e₂))
  rw [embedding_first_component] at hz
  simp only [sym, dotProduct_zero, dotProduct_single, mul_one, zero_sub, scaled_y0] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem periodic_invariant_function.quadratic_func_zero_at_zero (hG : periodic_invariant_function m Ω G) (hG' : periodic_invariant_function m Ω G') (h : symmetric_positive_definite_imaginary Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) : G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((theta_projection_sum_identity (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := theta_projection_eigenvalue h hm hG.c_prime_is_valid hG.period b
  have hP : ∀ u : ν → ℤ, P b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [P, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : V ν) + lattice_span (up d) =
        (fun i => (((u + (m : ℤ) • (up d).1) i : ℤ) : ℝ) / m, fun i => ((up d).2 i : ℝ)) := by
      ext i
      · simp only [lattice_span, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [lattice_span]
    simp only [S, sqrt_eight_lambda_eta, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (theta_projection_sum_identity (m := m) (F := G')) 0).symm.trans ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := theta_projection_eigenvalue h hm hG'.c_prime_is_valid hG'.period b'
  have e : ((fun i => ((up b').1 - (up b).1) i / m, 0) : V ν) + scaled_y0 b = 0 + scaled_y0 b' := by
    ext i
    · simp [scaled_y0, up, sub_div]
    · simp [scaled_y0, hG.even_m_vanishing_second_component h hm hb, hG'.even_m_vanishing_second_component h hm (Function.ne_iff.2 ⟨0, hb'⟩)]
  have e' := hP ((up b').1 - (up b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, sqrt_eight_lambda_eta, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb), mul_eq_zero_iff_left (exp_complex_nonzero _)] at e'
  rw [hc', Pi.smul_apply, sqrt_eight_lambda_eta, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem periodic_eigenform_structure.scaled_function_is_periodic_invariant (hF : periodic_eigenform_structure N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    periodic_invariant_function (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : V ν) l, ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • lattice_span l →
      (sqrt_eight_lambda_eta 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [sqrt_eight_lambda_eta, sym, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.c_prime_is_valid
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : affine_transform Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • affine_transform ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [affine_transform, real_to_complex_smul, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, real_to_complex_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [lattice_span]
    · simp only [lattice_span, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [lattice_span]

theorem periodic_eigenform_structure.even_integer_representation (hF : periodic_eigenform_structure N Ω k F) (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (main_result_degree_four M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : symmetric_positive_definite_imaginary ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients h hN N₀ 0)
  have hF' := (theta_weighted_homogeneous h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.scaled_function_is_periodic_invariant N₀ k₀).quadratic_func_zero_at_zero (hF'.scaled_function_is_periodic_invariant N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [main_result_degree_four, lattice_span, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem periodic_eigenform_structure.nonvanishing_of_factorial_divisibility (hF : periodic_eigenform_structure N Ω k F) (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (main_result_degree_four M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := theta_weighted_homogeneous h hN b
    exact ((hF.mul hb').even_integer_representation h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.c_prime_is_valid.mul_T_ne_zero h hb'.c_prime_is_valid F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l => left_ne_zero_of_mul
  · exact hF.even_integer_representation h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end matrix_quadratic_forms_2
