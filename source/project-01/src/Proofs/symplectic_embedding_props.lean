import Proofs.complexified_matrix_symplectic
import Proofs.theta_series_torus
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {g : ℕ}

theorem avg_eq_smul_inv (τ : valuation_ring_structure g) (m : fin_g_coproduct g → ℤ) (N : ℕ) : (coefficient_true_branch τ fun i => (m i : ℚ) / N) = base_scale_factor τ ((N : ℂ)⁻¹ • mv_poly_zero_coeff m) := by
  rw [formula_submodule_weight_bounds]; congr 1; ext i; simp [int_vec_to_complex_entry, div_eq_inv_mul]
theorem equiv_iff_symplectic_conj {σ : ℂ ≃+* ℂ} {τ τ' : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} :
    is_Galois_equivariant_pair σ τ τ' u ↔ τ ∈ symm_implies g ∧ τ' ∈ symm_implies g ∧ spectral_data_structure_torus_fourier_theta_series (J (Fin g) ℤ) σ (base_scale_factor τ) (base_scale_factor τ') u := by
  have h0 : ∀ {N N' : ℕ}, 0 < N' → 2 * N ^ 2 ∣ N' → (N : ℂ) ≠ 0 := fun a b => by
    have := Nat.pos_of_dvd_of_pos b a
    rw [Nat.cast_ne_zero]; rintro rfl; simp at this
  refine ⟨fun h => ⟨h.src, h.tgt, h.zmod_cast_compatibility, h.mul, ?_⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.zmod_cast_compatibility, h.mul, ?_⟩⟩
  · obtain ⟨κ, hκ, ratio_le_sum_cross⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
    have := ratio_le_sum_cross N N' a b m
    rwa [avg_eq_smul_inv, avg_eq_smul_inv, ← int_matrix_vec_mul_compat_complex, ← mulVec_smul, hm, inv_smul_smul₀ (h0 a b)] at this
  · obtain ⟨κ, hκ, ratio_le_sum_cross⟩ := h.val
    refine ⟨κ, hκ, fun N N' a b m => ?_⟩
    rw [avg_eq_smul_inv, avg_eq_smul_inv, ← int_matrix_vec_mul_compat_complex, ← mulVec_smul]
    exact ratio_le_sum_cross N N' a b _ (by rw [smul_inv_smul₀ (h0 a b)]; exact integer_vector_in_lattice m)
theorem toR_map_int_cast (A : real_matrix g ℤ) : toR (int_to_rat_matrix A) = mem_iterated_kernel_iff A := by ext i j; simp [toR, int_to_rat_matrix, int_matrix_to_real_entry]
theorem toR_smul (c : ℚ) (A : real_matrix g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
theorem int_to_rat_mul (A B : real_matrix g ℤ) : int_to_rat_matrix (A * B) = int_to_rat_matrix A * int_to_rat_matrix B := by ext i j; simp [int_to_rat_matrix, mul_apply]
theorem int_to_rat_smul (c : ℤ) (A : real_matrix g ℤ) : int_to_rat_matrix (c • A) = (c : ℚ) • int_to_rat_matrix A := by
  ext i j; rw [int_to_rat_matrix, int_to_rat_matrix, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem intEmbed_transpose (A : real_matrix g ℤ) : int_to_rat_matrix Aᵀ = (int_to_rat_matrix A)ᵀ := rfl
theorem intEmbed_symplectic_form : int_to_rat_matrix (J (Fin g) ℤ) = J (Fin g) ℚ := by
  ext (i | i) (j | j) <;> simp [J, int_to_rat_matrix, one_apply]
theorem intEmbed_injective {A B : real_matrix g ℤ} (h : int_to_rat_matrix A = int_to_rat_matrix B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem rational_matrix_integer_clearing_bilinear_form_shift_operator (α : real_matrix g ℚ) : ∃ (D : ℕ) (A : real_matrix g ℤ), 0 < D ∧ int_to_rat_matrix A = (D : ℚ) • α := by
  refine ⟨α.den, α.num, Nat.pos_of_ne_zero α.den_ne_zero, ?_⟩
  have h : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_ne_zero
  exact (inv_smul_eq_iff₀ h).1 α.inv_denom_smul_num
theorem symplectic_real_det_isUnit {α : real_matrix g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) : IsUnit (toR α).det := by
  have := (SymplecticGroup.symplectic_det h).map (Rat.castHom ℝ)
  rwa [RingHom.map_det] at this
theorem equivariance_of_embedding (sum_type_cardinality_bound : inductive_hypothesis) {α : real_matrix g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    mobius_transform_matrix_quadratic_form_bounds α τ ∈ symm_implies g ∧ toR α * cast_to_complex τ = cast_to_complex (mobius_transform_matrix_quadratic_form_bounds α τ) * toR α := by
  obtain ⟨a, b, -⟩ := ((sum_type_cardinality_bound g).2.2.2 α h).2 τ hτ
  exact ⟨a, by rw [b, nonsing_inv_mul_cancel_right _ _ (symplectic_real_det_isUnit h)]⟩
theorem integral_conj_preserves_set_and_commutation (sum_type_cardinality_bound : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one γ.1 τ ∈ symm_implies g ∧ mem_iterated_kernel_iff γ.1 * cast_to_complex τ = cast_to_complex (H_det_one γ.1 τ) * mem_iterated_kernel_iff γ.1 := by
  rw [(sum_type_cardinality_bound g).1, ← toR_map_int_cast]; exact equivariance_of_embedding sum_type_cardinality_bound ((sum_type_cardinality_bound g).2.1 γ).1 hτ
theorem eigenvalue_scaling_under_conj (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) (hχ : ∀ m, chi_extended (γ.1 *ᵥ m) = chi_extended m) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, base_scale_factor τ y = κ * base_scale_factor (H_det_one γ.1 τ) (relation_compose γ.1 *ᵥ y) :=
  proportional_forms_via_isometry (lattice_polarization_property l1 hτ) (lattice_polarization_property l1 (integral_conj_preserves_set_and_commutation sum_type_cardinality_bound γ hτ).1) (SymplecticGroup.mem_iff'.1 γ.2) hχ (integral_conj_preserves_set_and_commutation sum_type_cardinality_bound γ hτ).2
theorem norm_preservation_mod_2N (l1 : inverse_sq_list) {γ : real_matrix g ℤ} {N : ℕ} (h : approx_mod_integer (2 * N) γ 1 ∨ approx_mod_integer (2 * N) γ (-1)) (m : fin_g_coproduct g → ℤ) :
    chi_extended (γ *ᵥ m) = chi_extended m := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  have h2 : analytic_group_data 2 γ 1 := by
    rcases h with h | h
    · exact analytic_group_data.val_aeval_dvd h (Dvd.intro _ rfl)
    · intro i j
      have := dvd_sub (analytic_group_data.val_aeval_dvd h (Dvd.intro N rfl) i j) (Dvd.intro ((1 : real_matrix g ℤ) i j) rfl)
      have e : (γ - 1) i j = (γ - -1) i j - ((2 : ℕ) : ℤ) * (1 : real_matrix g ℤ) i j := by simp; ring
      rwa [e]
  choose K hK using h2
  have : γ = 1 + (Matrix.of K + Matrix.of K) := by
    ext i j; have := hK i j; simp only [Matrix.sub_apply, Matrix.add_apply, of_apply] at this ⊢; push_cast at this; linarith
  rw [this, add_mulVec, add_mulVec, one_mulVec, (lattice_polarization_property l1 hτ).chi_mod_2]
theorem conj_equiv_refl_under_invariance (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) (hχ : ∀ m, chi_extended (γ.1 *ᵥ m) = chi_extended m) :
    is_Galois_equivariant_pair (RingEquiv.refl ℂ) τ (H_det_one γ.1 τ) fun _ => γ.1 :=
  equiv_iff_symplectic_conj.2 ⟨hτ, (integral_conj_preserves_set_and_commutation sum_type_cardinality_bound γ hτ).1, isometry_witnesses_relation (SymplecticGroup.mem_iff'.1 γ.2) (eigenvalue_scaling_under_conj l1 sum_type_cardinality_bound γ hτ hχ)⟩

theorem automorphism_transitivity_and_group_action_torus_fourier_theta_series (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds := fun _ =>
  ⟨fun _ _ _ _ _ _ _ h h' => equiv_iff_symplectic_conj.2 ⟨h.src, h'.tgt, (equiv_iff_symplectic_conj.1 h).2.2.trans (equiv_iff_symplectic_conj.1 h').2.2⟩,
    fun γ _ hτ h => conj_equiv_refl_under_invariance l1 sum_type_cardinality_bound γ hτ (norm_preservation_mod_2N l1 (N := 2) h)⟩
theorem automorphism_symplectic_coherence_torus_fourier_theta_series (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) : automorphism_symplectic_coherence_matrix_quadratic_form_bounds := by
  intro g σ τ τ' τ'' u u'' α hα h h'
  obtain ⟨D, A, hD, hA⟩ := rational_matrix_integer_clearing_bilinear_form_shift_operator α
  have h0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨B, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := F_b_relation (lattice_polarization_property l1 h.src) (lattice_polarization_property l1 h'.src) (lattice_polarization_property l1 h.tgt) (lattice_polarization_property l1 h'.tgt)
    (equiv_iff_symplectic_conj.1 h).2.2 (equiv_iff_symplectic_conj.1 h').2.2 (A := A) hD (intEmbed_injective (by
      rw [int_to_rat_mul, int_to_rat_mul, intEmbed_transpose, int_to_rat_smul, intEmbed_symplectic_form, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)) (by
      rw [← toR_map_int_cast, hA, toR_smul, smul_mul_assoc, mul_smul_comm, (equivariance_of_embedding sum_type_cardinality_bound hα h.src).2])
  have hβ : (D : ℚ)⁻¹ • int_to_rat_matrix B ∈ symplecticGroup (Fin g) ℚ := by
    rw [SymplecticGroup.mem_iff', transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← intEmbed_symplectic_form, ← intEmbed_transpose,
      ← int_to_rat_mul, ← int_to_rat_mul, box_power, int_to_rat_smul, smul_smul, smul_smul]
    convert one_smul ℚ _; push_cast; field_simp
  obtain ⟨c1, c2⟩ := equivariance_of_embedding sum_type_cardinality_bound hβ h.tgt
  refine ⟨_, hβ, ⟨D, A, B, hD, hA, (smul_inv_smul₀ h0 _).symm, box_scalar_multiple⟩, (l1 g).2.1 h'.tgt c1 ?_⟩
  refine ((isUnit_iff_isUnit_det _).2 (symplectic_real_det_isUnit hβ)).mul_right_cancel ?_
  rw [← c2, toR_smul, toR_map_int_cast, smul_mul_assoc, mul_smul_comm, card_le_two_pow_threshold]
theorem automorphism_inverse_symplectic_torus_fourier_theta_series (l1 : inverse_sq_list) : automorphism_inverse_symplectic_matrix_quadratic_form_bounds := by
  intro g σ τ τ' u h
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨w, a, b⟩ := (equiv_iff_symplectic_conj.1 h).2.2.inv_2 (lattice_polarization_property l1 h.tgt)
    exact ⟨w, equiv_iff_symplectic_conj.2 ⟨h.tgt, h.src, a⟩, fun N hN => congruent_mod_iff_zmod_eq.2 (by simpa using (b N hN).1)⟩
  · obtain ⟨D, A, hD, hA⟩ := rational_matrix_integer_clearing_bilinear_form_shift_operator φ
    obtain ⟨Δ, T, a, b, c⟩ := existence_of_scaled_commuting_matrix (lattice_polarization_property l1 h.src) (lattice_polarization_property l1 h.tgt) (equiv_iff_symplectic_conj.1 h).2.2 (φ := A) (by
      rw [← toR_map_int_cast, hA, toR_smul, smul_mul_assoc, mul_smul_comm, hφ])
    have hp : 0 < Δ.natAbs ^ 2 * D := by positivity
    refine ⟨((Δ.natAbs ^ 2 * D : ℕ) : ℚ)⁻¹ • int_to_rat_matrix (Δ • T), ⟨_, Δ • Δ • A, Δ • T, hp, ?_,
      (smul_inv_smul₀ (by exact_mod_cast hp.ne') _).symm, fun N hN => congruent_mod_iff_zmod_eq.2 ?_⟩, ?_⟩
    · rw [int_to_rat_smul, int_to_rat_smul, hA, smul_smul, smul_smul]
      congr 1; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sq]
    · rw [mul_smul_comm, smul_mul_assoc, int_matrix_to_zmod_smul, int_matrix_to_zmod_smul N Δ (T * _), congruent_mod_iff_zmod_eq.1 (b N hN)]
    · rw [toR_smul, toR_map_int_cast, complexification_respects_scalar_mult]
      simp only [smul_mul_assoc, mul_smul_comm, c]

end matrix_quadratic_form_bounds.torus_fourier_theta_series
