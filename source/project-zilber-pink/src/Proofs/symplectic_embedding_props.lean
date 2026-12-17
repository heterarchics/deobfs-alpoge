import Proofs.complexified_matrix_symplectic
import Proofs.theta_series_torus
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {g : ℕ}

theorem avg_eq_smul_inv (τ : triplet_structure g) (m : fin_g_coproduct g → ℤ) (N : ℕ) : (coefficient_true_branch τ fun i => (m i : ℚ) / N) = base_scale_factor τ ((N : ℂ)⁻¹ • cast_vec_int_to_rat m) := by
  rw [eval_monomial_eq_theta]; congr 1; ext i; simp [int_vec_to_complex_entry, div_eq_inv_mul]
theorem equiv_iff_symplectic_conj {σ : ℂ ≃+* ℂ} {τ τ' : triplet_structure g} {u : ℕ → matrix_over g ℤ} :
    is_Galois_equivariant_pair σ τ τ' u ↔ τ ∈ symm_implies g ∧ τ' ∈ symm_implies g ∧ spectral_data_structure_torus_fourier_theta_series (J (Fin g) ℤ) σ (base_scale_factor τ) (base_scale_factor τ') u := by
  have h0 : ∀ {N N' : ℕ}, 0 < N' → 2 * N ^ 2 ∣ N' → (N : ℂ) ≠ 0 := fun a b => by
    have := Nat.pos_of_dvd_of_pos b a
    rw [Nat.cast_ne_zero]; rintro rfl; simp at this
  refine ⟨fun h => ⟨h.src, h.tgt, h.galois_equivariant_pair_implies_approx_sequence, h.mul, ?_⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.galois_equivariant_pair_implies_approx_sequence, h.mul, ?_⟩⟩
  · obtain ⟨κ, hκ, boolean_component_weight⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
    have := boolean_component_weight N N' a b m
    rwa [avg_eq_smul_inv, avg_eq_smul_inv, ← int_matrix_vec_mul_compat_complex, ← mulVec_smul, hm, inv_smul_smul₀ (h0 a b)] at this
  · obtain ⟨κ, hκ, boolean_component_weight⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b m => ?_⟩
    rw [avg_eq_smul_inv, avg_eq_smul_inv, ← int_matrix_vec_mul_compat_complex, ← mulVec_smul]
    exact boolean_component_weight N N' a b _ (by rw [smul_inv_smul₀ (h0 a b)]; exact integer_vector_in_lattice m)
theorem toR_map_int_cast (A : matrix_over g ℤ) : toR (omega_is_good A) = over_morphism_component_properties A := by ext i j; simp [toR, omega_is_good, int_matrix_to_real_entry]
theorem toR_map_smul (c : ℚ) (A : matrix_over g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
theorem int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := by ext i j; simp [omega_is_good, mul_apply]
theorem int_to_rat_smul (c : ℤ) (A : matrix_over g ℤ) : omega_is_good (c • A) = (c : ℚ) • omega_is_good A := by
  ext i j; rw [omega_is_good, omega_is_good, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem intEmbed_transpose (A : matrix_over g ℤ) : omega_is_good Aᵀ = (omega_is_good A)ᵀ := rfl
theorem intEmbed_symplectic_form : omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ := by
  ext (i | i) (j | j) <;> simp [J, omega_is_good, one_apply]
theorem intEmbed_injective {A B : matrix_over g ℤ} (h : omega_is_good A = omega_is_good B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem rational_finite_set_common_denominator (α : matrix_over g ℚ) : ∃ (D : ℕ) (A : matrix_over g ℤ), 0 < D ∧ omega_is_good A = (D : ℚ) • α := by
  refine ⟨α.den, α.num, Nat.pos_of_ne_zero α.den_ne_zero, ?_⟩
  have h : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  exact (inv_smul_eq_iff₀ h).1 α.inv_denom_smul_num
theorem symplectic_real_det_isUnit {α : matrix_over g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) : IsUnit (toR α).det := by
  have := (SymplecticGroup.symplectic_det h).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at this
theorem equivariance_of_embedding (choice_q_H_pi_bound : symplectic_action_axiom) {α : matrix_over g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    mobius_transform_matrix_quadratic_form_bounds α τ ∈ symm_implies g ∧ toR α * cast_to_complex τ = cast_to_complex (mobius_transform_matrix_quadratic_form_bounds α τ) * toR α := by
  obtain ⟨a, b, -⟩ := ((choice_q_H_pi_bound g).2.2.2 α h).2 τ hτ
  exact ⟨a, by rw [b, nonsing_inv_mul_cancel_right _ _ (symplectic_real_det_isUnit h)]⟩
theorem integral_conj_preserves_set_and_commutation (choice_q_H_pi_bound : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 τ ∈ symm_implies g ∧ over_morphism_component_properties γ.1 * cast_to_complex τ = cast_to_complex (multiplicative_action_instance γ.1 τ) * over_morphism_component_properties γ.1 := by
  rw [(choice_q_H_pi_bound g).1, ← toR_map_int_cast]; exact equivariance_of_embedding choice_q_H_pi_bound ((choice_q_H_pi_bound g).2.1 γ).1 hτ
theorem theta_eq_smul (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (hχ : ∀ m, Z_F_family (γ.1 *ᵥ m) = Z_F_family m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, base_scale_factor τ y = κ * base_scale_factor (multiplicative_action_instance γ.1 τ) (map_ofReal_formula γ.1 *ᵥ y) :=
  proportional_forms_via_isometry (lattice_polarization_property l1 hτ) (lattice_polarization_property l1 (integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ hτ).1) (SymplecticGroup.mem_iff'.1 γ.2) hχ (integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ hτ).2
theorem norm_preservation_mod_2N (l1 : inverse_sq_list) {γ : matrix_over g ℤ} {N : ℕ} (h : approx_mod_integer (2 * N) γ 1 ∨ approx_mod_integer (2 * N) γ (-1)) (m : fin_g_coproduct g → ℤ) :
    Z_F_family (γ *ᵥ m) = Z_F_family m := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  have h2 : congruent_mod_n 2 γ 1 := by
    rcases h with h | h
    · exact congruent_mod_n.congruent_mod_divisor h (Dvd.intro _ rfl)
    · intro i j
      have := dvd_sub (congruent_mod_n.congruent_mod_divisor h (Dvd.intro N rfl) i j) (Dvd.intro ((1 : matrix_over g ℤ) i j) rfl)
      have e : (γ - 1) i j = (γ - -1) i j - ((2 : ℕ) : ℤ) * (1 : matrix_over g ℤ) i j := by simp; ring
      rwa [e]
  choose K hK using h2
  have : γ = 1 + (Matrix.of K + Matrix.of K) := by
    ext i j; have := hK i j; simp only [Matrix.sub_apply, Matrix.add_apply, of_apply] at this ⊢; push_cast at this; linarith
  rw [this, add_mulVec, add_mulVec, one_mulVec, (lattice_polarization_property l1 hτ).chi_mod_2]
theorem conj_equiv_refl_under_invariance (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (hχ : ∀ m, Z_F_family (γ.1 *ᵥ m) = Z_F_family m) :
    is_Galois_equivariant_pair (RingEquiv.refl ℂ) τ (multiplicative_action_instance γ.1 τ) fun _ => γ.1 :=
  equiv_iff_symplectic_conj.2 ⟨hτ, (integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ hτ).1, isometry_witnesses_relation (SymplecticGroup.mem_iff'.1 γ.2) (theta_eq_smul l1 choice_q_H_pi_bound γ hτ hχ)⟩

theorem automorphism_transitivity_and_group_action_torus_fourier_theta_series (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds := fun _ =>
  ⟨fun _ _ _ _ _ _ _ h h' => equiv_iff_symplectic_conj.2 ⟨h.src, h'.tgt, (equiv_iff_symplectic_conj.1 h).2.2.trans (equiv_iff_symplectic_conj.1 h').2.2⟩,
    fun γ _ hτ h => conj_equiv_refl_under_invariance l1 choice_q_H_pi_bound γ hτ (norm_preservation_mod_2N l1 (N := 2) h)⟩
theorem automorphism_symplectic_coherence_torus_fourier_theta_series (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) : automorphism_symplectic_coherence_matrix_quadratic_form_bounds := by
  intro g σ τ τ' τ'' u u'' α hα h h'
  obtain ⟨D, A, hD, hA⟩ := rational_finite_set_common_denominator α
  have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨B, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := mem_open_map_mul (lattice_polarization_property l1 h.src) (lattice_polarization_property l1 h'.src) (lattice_polarization_property l1 h.tgt) (lattice_polarization_property l1 h'.tgt)
    (equiv_iff_symplectic_conj.1 h).2.2 (equiv_iff_symplectic_conj.1 h').2.2 (A := A) hD (intEmbed_injective (by
      rw [int_to_rat_mul, int_to_rat_mul, intEmbed_transpose, int_to_rat_smul, intEmbed_symplectic_form, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)) (by
      rw [← toR_map_int_cast, hA, toR_map_smul, smul_mul_assoc, mul_smul_comm, (equivariance_of_embedding choice_q_H_pi_bound hα h.src).2])
  have hβ : (D : ℚ)⁻¹ • omega_is_good B ∈ symplecticGroup (Fin g) ℚ := by
    rw [SymplecticGroup.mem_iff', transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← intEmbed_symplectic_form, ← intEmbed_transpose,
      ← int_to_rat_mul, ← int_to_rat_mul, bound_iterated, int_to_rat_smul, smul_smul, smul_smul]
    convert one_smul ℚ _; push_cast; field_simp
  obtain ⟨c1, c2⟩ := equivariance_of_embedding choice_q_H_pi_bound hβ h.tgt
  refine ⟨_, hβ, ⟨D, A, B, hD, hA, (smul_inv_smul₀ h0 _).symm, k_leq_R_bound⟩, (l1 g).2.1 h'.tgt c1 ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (symplectic_real_det_isUnit hβ)).mul_right_cancel ?_
  rw [← c2, toR_map_smul, toR_map_int_cast, smul_mul_assoc, mul_smul_comm, card_le_two_pow_T]
theorem automorphism_inverse_symplectic_torus_fourier_theta_series (l1 : inverse_sq_list) : automorphism_inverse_symplectic_matrix_quadratic_form_bounds := by
  intro g σ τ τ' u h
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨w, a, b⟩ := (equiv_iff_symplectic_conj.1 h).2.2.action_preserves_membership (lattice_polarization_property l1 h.tgt)
    exact ⟨w, equiv_iff_symplectic_conj.2 ⟨h.tgt, h.src, a⟩, fun N hN => zmod_matrix_equiv_iff.2 (by simpa using (b N hN).1)⟩
  · obtain ⟨D, A, hD, hA⟩ := rational_finite_set_common_denominator φ
    obtain ⟨Δ, T, a, b, c⟩ := existence_of_scaled_commuting_matrix (lattice_polarization_property l1 h.src) (lattice_polarization_property l1 h.tgt) (equiv_iff_symplectic_conj.1 h).2.2 (φ := A) (by
      rw [← toR_map_int_cast, hA, toR_map_smul, smul_mul_assoc, mul_smul_comm, hφ])
    have hp : 0 < Δ.natAbs ^ 2 * D := by positivity
    refine ⟨((Δ.natAbs ^ 2 * D : ℕ) : ℚ)⁻¹ • omega_is_good (Δ • T), ⟨_, Δ • Δ • A, Δ • T, hp, ?_,
      (smul_inv_smul₀ (by exact_mod_cast hp.ne') _).symm, fun N hN => zmod_matrix_equiv_iff.2 ?_⟩, ?_⟩
    · rw [int_to_rat_smul, int_to_rat_smul, hA, smul_smul, smul_smul]
      congr 1; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sq]
    · rw [mul_smul_comm, smul_mul_assoc, int_matrix_to_zmod_smul, int_matrix_to_zmod_smul N Δ (T * _), zmod_matrix_equiv_iff.1 (b N hN)]
    · rw [toR_map_smul, toR_map_int_cast, complexification_respects_scalar_mult]
      simp only [smul_mul_assoc, mul_smul_comm, c]

end matrix_quadratic_form_bounds.torus_fourier_theta_series
