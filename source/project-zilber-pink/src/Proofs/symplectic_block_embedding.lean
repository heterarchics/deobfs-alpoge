import Proofs.bounded_power_estimates
import Proofs.abelian_scheme_isogeny
import Proofs.galois_descent_theta_functions
import Proofs.symplectic_embedding_props
import Proofs.symplectic_mobius_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series hiding map_ofReal_formula over_morphism_component_properties cast_vec_int_to_rat
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar)
open W.matrix_determinant_and_nullspace
variable {g : ℕ} {τ : triplet_structure g} {s : ℂ} {B : ℝ}

theorem nodal_derivative_expansion (A : matrix_over g ℤ) {K : ℤ} (hK : K ≠ 0) (h : Aᵀ * J (Fin g) ℤ * A = K • J (Fin g) ℤ) :
    ∃ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, (γ.1 * A).toBlocks₂₁ = 0 := by
  rw [← fromCols_toCols A] at h ⊢
  generalize A.toCols₁ = V at h ⊢
  generalize A.toCols₂ = W at h ⊢
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, show K • J (Fin g) ℤ = fromBlocks 0 (-K • 1) (K • 1) 0 by
    simp [J, fromBlocks_smul], fromBlocks_inj] at h
  obtain ⟨h1, h2, -⟩ := h
  have h3 : Vᵀ * J (Fin g) ℤ * (J (Fin g) ℤ * (Vᵀ * J (Fin g) ℤ)ᵀ) = 0 := by
    rw [transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc (J _ _), Matrix.mul_neg, J_squared, neg_neg,
      Matrix.one_mul, h1]
  generalize Vᵀ * J (Fin g) ℤ = F at h1 h2 h3
  have hr : Module.finrank ℤ (LinearMap.range F.mulVecLin) = g := by
    refine le_antisymm (by simpa using (LinearMap.range F.mulVecLin).finrank_le) ?_
    have := LinearMap.finrank_le_finrank_of_injective (f := F.mulVecLin.rangeRestrict ∘ₗ W.mulVecLin) fun x y e => by
      have : F *ᵥ W *ᵥ x = F *ᵥ W *ᵥ y := congrArg Subtype.val e
      rw [mulVec_mulVec, mulVec_mulVec, h2, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec] at this
      exact smul_right_injective _ (neg_ne_zero.2 hK) this
    simpa using this
  let d := Module.finBasisOfFinrankEq ℤ _ hr
  let c := d.equivFun.toLinearMap ∘ₗ F.mulVecLin.rangeRestrict
  have hc : Function.Surjective c := d.equivFun.surjective.comp F.mulVecLin.surjective_rangeRestrict
  have hC : ∀ x, LinearMap.toMatrix' c *ᵥ x = c x := fun x => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have kill : ∀ U : Matrix (fin_g_coproduct g) (Fin g) ℤ, F * U = 0 → LinearMap.toMatrix' c * U = 0 := fun U hU => by
    ext i j
    have : F.mulVecLin.rangeRestrict (fun k => U k j) = 0 := Subtype.ext (funext fun l => congrFun (congrFun hU l) j)
    exact congrFun ((hC fun k => U k j).trans ((congrArg d.equivFun this).trans (map_zero _))) i
  choose f hf using fun j => hc (Pi.single j 1)
  have cf : LinearMap.toMatrix' c * (Matrix.of f)ᵀ = 1 := by
    ext i j
    change (LinearMap.toMatrix' c *ᵥ f j) i = _
    rw [hC, hf, one_apply, Pi.single_apply]
  generalize LinearMap.toMatrix' c = C at kill cf
  have tr : ∀ X Y : Matrix (Fin g) (fin_g_coproduct g) ℤ, X * J (Fin g) ℤ * Yᵀ = -(Y * J (Fin g) ℤ * Xᵀ)ᵀ := fun X Y => by
    rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have cc : C * J (Fin g) ℤ * Cᵀ = 0 := by
    rw [Matrix.mul_assoc, kill]
    rw [← Matrix.mul_assoc, tr, Matrix.mul_assoc, kill _ h3, transpose_zero, neg_zero]
  obtain ⟨X, hX⟩ : ∃ X, C * J (Fin g) ℤ * Xᵀ = 1 := ⟨Matrix.of f * J (Fin g) ℤ, by
    rw [transpose_mul, J_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc C, Matrix.mul_neg, J_squared, neg_neg, Matrix.mul_one, cf]⟩
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin g) (Fin g) ℤ, X * J (Fin g) ℤ * Xᵀ = T - Tᵀ := by
    have hs := tr X X
    generalize X * J (Fin g) ℤ * Xᵀ = S at hs
    refine ⟨Matrix.of fun i j => if i < j then S i j else 0, ?_⟩
    ext i j
    have h1 : S i j = -S j i := congrFun (congrFun hs i) j
    simp only [Matrix.sub_apply, transpose_apply, of_apply]
    rcases lt_trichotomy i j with a | rfl | a
    · simp [a, a.not_gt]
    · simp; omega
    · simp [a, a.not_gt, h1]
  have c1 : C * J (Fin g) ℤ * (X - T * C)ᵀ = 1 := by
    rw [transpose_sub, Matrix.mul_sub, hX, transpose_mul, ← Matrix.mul_assoc, cc, Matrix.zero_mul, sub_zero]
  refine ⟨⟨fromRows (X - T * C) C, SymplecticGroup.mem_iff.2 ?_⟩, by
    rw [fromRows_mul_fromCols, toBlocks_fromBlocks₂₁, kill _ h1]⟩
  rw [transpose_fromRows, fromRows_mul, fromRows_mul_fromCols, c1, cc, tr _ C, c1, transpose_one, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_assoc T, Matrix.mul_assoc T, c1, transpose_sub, Matrix.mul_sub, hT, transpose_mul, ← Matrix.mul_assoc, tr X C, hX]
  simp [J]

theorem clear {a b : Type} {N : ℕ} {α : Matrix a b ℚ} (h : ∀ i j, (α i j).den ∣ N) :
    ∃ A : Matrix a b ℤ, A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • α := by
  choose m hm using h
  refine ⟨Matrix.of fun i j => (α i j).num * m i j, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hm i j, map_apply, of_apply]
  push_cast
  rw [← Rat.mul_den_eq_num, smul_eq_mul]
  ring
theorem mapMatrix_mul {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (C : Matrix b c ℚ) : map_ofReal_formula (A * C) = map_ofReal_formula A * map_ofReal_formula C :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem numerator_map_smul {a b : Type} (q : ℚ) (A : Matrix a b ℚ) : map_ofReal_formula (q • A) = (q : ℂ) • map_ofReal_formula A := by ext; simp [map_ofReal_formula]
theorem integral_map_commutes_with_reduction (A : matrix_over g ℤ) : map_ofReal_formula (omega_is_good A) = torus_fourier_theta_series.map_ofReal_formula A := by ext; simp [map_ofReal_formula, omega_is_good, torus_fourier_theta_series.int_matrix_to_complex_entry]

theorem proportional_entries_from {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ symm_implies g) (s0 : s ≠ 0) (h : holds_free_lattice_evaluation s B τ)
    {α : matrix_over g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      bounded_integral_element_conjecture_hypothesis_coercions (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => rational_theta_series M (mobius_transform_matrix_quadratic_form_bounds α τ) i ^ 2)
        (fun i => ((map_ofReal_formula α).toBlocks₂₁ * τ + (map_ofReal_formula α).toBlocks₂₂).det * rational_theta_series M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : omega_is_good A = _⟩ := clear hd
  have sp : ∀ (α : matrix_over g ℚ) (A : matrix_over g ℤ), α ∈ symplecticGroup (Fin g) ℚ → omega_is_good A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => intEmbed_injective (by
    rw [int_to_rat_mul, int_to_rat_mul, intEmbed_transpose, int_to_rat_smul, intEmbed_symplectic_form, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := nodal_derivative_expansion A (by positivity) (sp α A hα hA)
  obtain ⟨l1, choice_q_H_pi_bound, -, m_divisible_by_three⟩ := helper_lemma g
  have hp := mul_mem (choice_q_H_pi_bound γ).1 hα
  have hP : omega_is_good (γ.1 * A) = (N : ℚ) • (omega_is_good γ.1 * α) := by rw [int_to_rat_mul, hA, mul_smul_comm]
  have ha : α = omega_is_good γ⁻¹.1 * (omega_is_good γ.1 * α) := by
    rw [← mul_assoc, ← int_to_rat_mul, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [omega_is_good]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, omega_is_good γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have mem_A_j_div_mem_A_j : ((N : ℂ)⁻¹ • (torus_fourier_theta_series.map_ofReal_formula a)ᵀ) * ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula d) = 1 := by
    rw [smul_mul_smul_comm, ← int_to_complex_matrix_transpose, ← map_mul, ad, torus_fourier_theta_series.numerator_map_smul, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : map_ofReal_formula p = fromBlocks ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula a) ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula b') 0 ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula d) := by
    have := congrArg map_ofReal_formula hP
    rw [numerator_map_smul, integral_map_commutes_with_reduction, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [torus_fourier_theta_series.int_matrix_to_complex_entry]
  have ap : mobius_transform_matrix_quadratic_form_bounds p τ = ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula a * τ + (N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula b') * ((N : ℂ)⁻¹ • (torus_fourier_theta_series.map_ofReal_formula a)ᵀ) := by
    change ((map_ofReal_formula p).toBlocks₁₁ * τ + (map_ofReal_formula p).toBlocks₁₂) * ((map_ofReal_formula p).toBlocks₂₁ * τ + (map_ofReal_formula p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv mem_A_j_div_mem_A_j]
    simp
  obtain ⟨p1, -, p2⟩ := (m_divisible_by_three p hp).2 τ hτ
  have bounded_of_succ : (map_ofReal_formula α).toBlocks₂₁ * τ + (map_ofReal_formula α).toBlocks₂₂ = den δ.1 (mobius_transform_matrix_quadratic_form_bounds p τ) * ((N : ℂ)⁻¹ • torus_fourier_theta_series.map_ofReal_formula d) := by
    rw [ha, mapMatrix_mul, integral_map_commutes_with_reduction, ← fromBlocks_toBlocks (torus_fourier_theta_series.map_ofReal_formula δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, mem_A_j_div_mem_A_j, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := three_way_shifted_sum hτ h hN hM aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, int_to_complex_matrix_transpose, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, integer_matrix_one, -, total_scale⟩ := b.mono δ
  obtain ⟨t, t2, sum_bounded_by_next_growth⟩ := total_scale _ p1
  have d0 := ((choice_q_H_pi_bound δ).2 _ p1).1
  have pair_relation_def : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [bounded_of_succ, ha, p2 _ (choice_q_H_pi_bound δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (mobius_transform_matrix_quadratic_form_bounds p τ)).det = Δ at *
  have bad_reduction_condition : (R : ℂ) ≠ 0 := by exact_mod_cast pair_relation_def.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [bad_reduction_condition, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (height_bound_for_power N g) (root_bound (z := t ^ 2 / Δ * ζ i ^ 2) (n := 8 * M ^ 2) (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, sum_bounded_by_next_growth]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), integer_matrix_one, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have indicator_vec : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (nat_pow_le_exp N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (height_bound_for_power R (2 * g)) (integer_bounded_in_field _ indicator_vec)) (pow (h fun j => ((i j : ℕ) : ℚ) / M) 2) using 1
      rw [Sum.elim_inr, show (torus_fourier_theta_series.map_ofReal_formula d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, rational_theta_series, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]

theorem nonzero_coordinate_exists_symplectic_block_embedding {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hτ : τ ∈ symm_implies g) : ∃ i, rational_theta_series M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := b.Z_F_family τ hτ
  obtain ⟨i, hi⟩ := Finset.card_pos.1 ((b.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  exact ⟨i, Finset.prod_ne_zero_iff.1 h i hi⟩

theorem coefficient_true_branch (base : matrix_quadratic_form_bounds.divisibility_base_property) : quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ⟨15 * g + 8 * g * M ^ 2 + 2 + 4, fun τ hτ B N hB hN ⟨_, s, s0, hs⟩ => ?_⟩⟩
  obtain ⟨⟨m, hm⟩, 𝒯, b⟩ := H M hM hd
  obtain ⟨m', hl_bound, b'⟩ := H (M * N) (by positivity) (hd.mul_right N)
  have a : holds_free_lattice_evaluation (2 ^ g * s) (6 * g + B) τ := by
    obtain rfl : M = 2 * (2 * m) := by omega
    exact all (gaussian_sum_period_domain.period_domain_gaussian_sum_triple_product period_domain_axiom_holds_matrix_quadratic_form_bounds base (gaussian_sum_period_domain.D1_lt_d period_domain_axiom_holds_matrix_quadratic_form_bounds)) hτ (by omega) s0 hs
  have s1 : 2 ^ g * s ≠ 0 := by simp [s0]
  have c0_prime_bound : 2 ≤ B + N + 2 := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  have extract_witness_from_existential_bounded_field_degree_framework : 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * (6 * g + B) ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) := by
    refine le_trans ?_ (poly_eval_comp _ 4 c0_prime_bound)
    have h1 := le_self_pow₀ (one_le_two.trans c0_prime_bound) four_ne_zero
    have h2 := pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 4
    have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
    generalize (B + N + 2) ^ 4 = y at h1 h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ g * M ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity),
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity)]
  refine ⟨⟨Function.ne_iff.2 (nonzero_coordinate_exists_symplectic_block_embedding b' hτ), _, s1, fun i => mono (a _) (le_trans ?_ extract_witness_from_existential_bounded_field_degree_framework)⟩, fun α hα hn => ?_⟩
  · have : (0 : ℝ) ≤ 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + (6 * g + B) := by positivity
    linarith
  · obtain ⟨s', h0, h1⟩ := proportional_entries_from b hM hN hτ s1 a hα hn
    obtain ⟨i, hi⟩ := nonzero_coordinate_exists_symplectic_block_embedding b (equivariance_of_embedding helper_lemma hα hτ).1
    exact ⟨Function.ne_iff.2 ⟨.inl i, pow_ne_zero 2 hi⟩, s', h0, fun i => mono (h1 i) extract_witness_from_existential_bounded_field_degree_framework⟩

theorem matrix_succ_pred_embedding (base : matrix_quadratic_form_bounds.divisibility_base_property) : symmetric_nonempty_conjecture := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM hd
  refine ⟨⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (separating_model_data g M)), by have := Fintype.card_pos (α := Equiv.Perm (separating_model_data g M)); positivity,
    fun δ s τ hτ _ h => ?_⟩, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, integer_matrix_one, -, total_scale⟩ := b.mono δ
    obtain ⟨t, t2, sum_bounded_by_next_growth⟩ := total_scale _ hτ
    obtain ⟨i, hi⟩ := nonzero_coordinate_exists_symplectic_block_embedding b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * rational_theta_series M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * rational_theta_series M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (sum_bounded_by_next_growth ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, integer_matrix_one, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (separating_model_data g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, kappa_injective, v⟩ := (conj_equiv_refl_under_invariance period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma δ hτ (norm_preservation_mod_2N period_domain_axiom_holds_matrix_quadratic_form_bounds (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero kappa_injective, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := compatible_complex_real_algebra_structure.matrix_action_mod_n h (compatible_complex_real_algebra_structure.nat_seq_to_real_seq c)
    have := v M _ (by positivity) dvd_rfl (compatible_complex_real_algebra_structure.nat_seq_to_real_seq c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      compatible_complex_real_algebra_structure.theta_shift_identity_galois_descent_theta_functions _ _ _ hM, ← compatible_complex_real_algebra_structure.coefficient_sum_formula, ← compatible_complex_real_algebra_structure.coefficient_sum_formula, number_theoretic_transfer.closure_transfer_across_spans, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), exp_int_one, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ kappa_injective]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
