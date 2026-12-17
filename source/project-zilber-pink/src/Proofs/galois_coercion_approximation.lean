import Proofs.automorphic_forms_symplectic
import Proofs.gauss_sum_transcendence

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.galois_coercion_approximation
open Matrix matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

lemma rational_matrix_denominator_bound (f : matrix_over g ℚ) : ∃ d : ℚ, d ≠ 0 ∧ ∃ z : matrix_over g ℤ, omega_is_good z = d • f := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : fin_g_coproduct g × fin_g_coproduct g => f p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), of fun i j => z (i, j), ?_⟩
  ext i j
  simpa [omega_is_good] using hz (i, j)
lemma coercion_mul_is_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := Matrix.map_mul (f := Int.castRingHom ℚ)
lemma coercion_trace_eq_int_trace (A : matrix_over g ℤ) : (omega_is_good A).trace = (A.trace : ℤ) := by simp [omega_is_good, trace]
lemma inst_mem_setOf (m_divisible_by_three : pade_approximation_main) (𝔥 𝔨 : Lie g) : ∃ M : ℕ, 0 < M ∧ ∀ ε ε' : matrix_over g ℤ, approx_mod_integer M ε 1 → approx_mod_integer M ε' 1 →
    (∀ A ∈ 𝔥, omega_is_good ε * A * omega_is_good ε' ∈ 𝔨) → 𝔥 ≤ 𝔨 := by
  by_cases c : 𝔥 ≤ 𝔨
  · exact ⟨1, one_pos, fun _ _ _ _ _ => c⟩
  obtain ⟨A, hA, bound_chain_for⟩ := SetLike.not_le_iff_exists.1 c
  obtain ⟨T, hT⟩ := ((m_divisible_by_three g).1 𝔨.toSubmodule).2
  obtain ⟨B, hB, t0⟩ : ∃ B ∈ T, (B * A).trace ≠ 0 := by
    by_contra! h; exact bound_chain_for ((hT A).2 h)
  obtain ⟨a, a0, A', eA⟩ := rational_matrix_denominator_bound A
  obtain ⟨b, index_three, B', eB⟩ := rational_matrix_denominator_bound B
  refine ⟨(B' * A').trace.natAbs + 1, Nat.succ_pos _, fun ε ε' h1 h2 h => (t0 ?_).elim⟩
  have z := (hT _).1 (h _ (eA ▸ 𝔥.smul_mem a hA)) B hB
  have z' : (B' * (ε * A' * ε')).trace = 0 := Int.cast_injective (α := ℚ) (by
    rw [← coercion_trace_eq_int_trace, coercion_mul_is_mul, coercion_mul_is_mul, coercion_mul_is_mul, eB, smul_mul_assoc, trace_smul, z, smul_zero, Int.cast_zero])
  obtain ⟨C, hC⟩ := valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.1 h1
  obtain ⟨C', hC'⟩ := valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.1 h2
  generalize hM : (((B' * A').trace.natAbs + 1 : ℕ) : ℤ) = M at hC hC'
  simp only [hC, hC', add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul,
    smul_eq_mul] at z'
  have t : (B' * A').trace = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := M)
    ⟨-((B' * (C * A')).trace + (B' * (A' * C')).trace + M * (B' * (C * A' * C')).trace), by linear_combination z'⟩
    (by rw [← hM, Int.natAbs_natCast]; omega)
  have := coercion_trace_eq_int_trace (B' * A')
  rw [t, coercion_mul_is_mul, eA, eB, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, Int.cast_zero] at this
  simpa [a0, index_three] using this
lemma ultraproduct_inv (γ : multiplicative_submultiplicative g) : omega_is_good γ⁻¹.1 * omega_is_good γ.1 = 1 := by
  rw [← coercion_mul_is_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
lemma conjugation_preserves_pairing {M : ℕ} (γ : multiplicative_submultiplicative g) {δ : multiplicative_submultiplicative g} (h : approx_mod_integer M δ.1 1) : approx_mod_integer M (γ * δ * γ⁻¹).1 1 := by
  obtain ⟨C, hC⟩ := valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.1 h
  refine valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.2 ⟨γ.1 * C * γ⁻¹.1, ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hC, mul_add, add_mul, mul_one, ← Submonoid.coe_mul, mul_inv_cancel,
    mul_smul_comm, smul_mul_assoc]; rfl
lemma congruent_inv_preserved {M : ℕ} {δ : multiplicative_submultiplicative g} (h : approx_mod_integer M δ.1 1) : approx_mod_integer M δ⁻¹.1 1 := by
  obtain ⟨C, hC⟩ := valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.1 h
  refine valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.2 ⟨-(δ⁻¹.1 * C), ?_⟩
  have : δ⁻¹.1 * δ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  rw [hC, mul_add, mul_one, mul_smul_comm] at this
  rw [smul_neg, ← sub_eq_add_neg]; exact eq_sub_of_add_eq this

theorem invertible_diagonalization (red : self_referential_property) (fin : axiom_finite_centers_finite) (choice_q_H_pi_bound : symplectic_action_axiom) (m_divisible_by_three : pade_approximation_main) (le_H_plus_one_times_pi : gram_matrix_determinant) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) : automorphic_forms.galois_coercion_approximation := by
  intro g 𝔥 τ₀ adm
  obtain ⟨top_divides_y0, -, -, dom, -⟩ := (lie_algebra_decomp g τ₀).2.1 𝔥 adm
  obtain ⟨N, hN⟩ := (le_H_plus_one_times_pi g 𝔥 τ₀ top_divides_y0).2.2.1
  obtain ⟨c, c0, red⟩ := red g
  have F := fin g c N c0
  choose M M0 hM using fun p : Lie g × Lie g => inst_mem_setOf m_divisible_by_three p.1 p.2
  refine ⟨∏ p ∈ F.toFinset ×ˢ F.toFinset, M p, Finset.prod_pos fun p _ => M0 p, fun δ hδ τ hτ hτ' A hA => ?_⟩
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := choice_q_H_pi_bound g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : multiplicative_submultiplicative g), ∀ σ ∈ h_omega_set 𝔥, hermite_reduction_conditions c (multiplicative_action_instance α.1 σ) → ∃ 𝔨 ∈ F.toFinset, ∀ X,
      X ∈ 𝔥 ↔ omega_is_good α.1 * X * omega_is_good α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := action_preserves_subspace_and_rank g _ (a2 α).1
    obtain ⟨𝔨, matrix_conjugate⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ matrix_conjugate
    refine ⟨𝔨, F.mem_toFinset.2 ⟨f1 α rfl N hN, _, r, a1 _ _ ▸ (f2 σ hσ.1).1 ((lie_algebra_decomp g σ).2.1 𝔥 ((dom σ).1 hσ)).1⟩, ?_⟩
    rw [← Matrix.inv_eq_left_inv (ultraproduct_inv α)]; exact matrix_conjugate
  obtain ⟨𝔨, matrix_right_inverse, matrix_left_inverse⟩ := k γ _ hτ' hγ
  obtain ⟨h_finite_sub, unit_shift_lemma, pair_four_eq_neg_2⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, coercion_mul_is_mul, ((a_le_t_minus_invR_times_J_with_Q _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have h_card_bound_27 : approx_mod_integer (M (h_finite_sub, 𝔨)) δ.1 1 := fun i j => dvd_trans (Int.natCast_dvd_natCast.2
    (Finset.dvd_prod_of_mem M (Finset.mem_product.2 ⟨unit_shift_lemma, matrix_right_inverse⟩))) (hδ i j)
  have mod_p_map : ∀ α β : multiplicative_submultiplicative g, omega_is_good (α * β).1 = omega_is_good α.1 * omega_is_good β.1 := fun α β => coercion_mul_is_mul _ _
  have le := hM (h_finite_sub, 𝔨) _ _ (conjugation_preserves_pairing γ (congruent_inv_preserved h_card_bound_27)) (conjugation_preserves_pairing γ h_card_bound_27) fun X hX => by
    have i := ultraproduct_inv (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (matrix_left_inverse _).1 ((pair_four_eq_neg_2 (omega_is_good (γ * δ)⁻¹.1 * X * omega_is_good (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, mod_p_map, mul_assoc] using this
  refine ⟨omega_is_good δ.1 * A * omega_is_good δ⁻¹.1, (matrix_left_inverse _).2 (by
    simpa only [_root_.mul_inv_rev, mod_p_map, mul_assoc] using le ((pair_four_eq_neg_2 A).1 hA)), ?_⟩
  have : delta_to_real_matrix δ = (omega_is_good δ.1).map (Rat.castHom ℝ) := by ext i j; simp [delta_to_real_matrix, omega_is_good]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, ultraproduct_inv, mul_one]

end automorphic_forms.galois_coercion_approximation
