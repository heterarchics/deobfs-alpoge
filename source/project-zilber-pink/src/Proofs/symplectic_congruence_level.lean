module
public import Proofs.gaussian_theta_transformations_9

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix

theorem congruence_implies_fixed_point_identity (g M : ℕ) (hmul : spinning_action_laws)
    (hfin : spinning_fixed_point_torsion) (finite_order_impl : finite_order_implies_identity_n3)
    (hcong : spinning_order3_trace_condition g M) : spinning_fixed_implies_identity_or_negation g M := by
  intro γ τ hγ hτ hfix
  rcases hcong γ hγ with h | h
  · left
    obtain ⟨k, hk, house_pow_le_pow_house⟩ := hfin g γ τ hγ.1 hτ hfix
    exact finite_order_impl _ γ 3 k le_rfl hk house_pow_le_pow_house h
  · right
    have hneg : -γ ∈ symplecticGroup (Fin g) ℤ := SymplecticGroup.neg_mem hγ.1
    have numerator_block_neg : numerator_block (-γ) τ = τ := by
      rw [(hmul g γ γ τ hγ.1 hγ.1 hτ).2]
      exact hfix
    obtain ⟨k, hk, house_pow_le_pow_house⟩ := hfin g (-γ) τ hneg hτ numerator_block_neg
    have h1 : -γ = 1 := finite_order_impl _ (-γ) 3 k le_rfl hk house_pow_le_pow_house h
    rw [← neg_neg γ, h1]

theorem symplectic_reduction_modular_existence (hB : theta_modular_transformation_gaussian_theta_transformations_3) (hE : theta_equivalence_periodic)
    (h_inj_result : existence_differentiable_theta_correspondence) (h_applied_result : continuous_theta_map_quasi_periodicity) (h_periodic_affine : periodic_differentiable_is_affine)
    (hInj : theta_proportional_implies_lattice_shift) (left_kernel_of_one_minus_eps : affine_theta_implies_symplectic) (g : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
      ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → symmetric_positive_definite_imag τ' → theta_proportional_gaussian_theta_transformations_2 M τ τ' →
        ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
          congruent_identity_mod_n (M * 2) γ ∧ τ' = numerator_block γ τ := by
  obtain ⟨K, hK, h_k_exists_3⟩ := hE g 2 le_rfl
  refine ⟨K, hK, fun M hM eval_homogeneous_division_equivalence τ τ' hτ hτ' log_height_div => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ eval_homogeneous_division_equivalence
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ eval_homogeneous_division_equivalence
  have bound_helper := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 log_height_div
  obtain ⟨F, h_exists_f, hF⟩ := h_inj_result g 2 τ τ' le_rfl hτ hτ' (h_k_exists_3 M hM hKM τ τ' hτ hτ' bound_helper)
  have hper := h_applied_result g 2 τ τ' F le_rfl hτ hτ' h_exists_f.continuous hF
  obtain ⟨R, b, hRb⟩ := h_periodic_affine g 2 τ F two_pos hτ h_exists_f hper
  have hF' : ∀ z, theta_proportional_gaussian_theta_transformations_3 2 τ τ' z (R *ᵥ z + b) := fun z => by
    rw [← hRb z]
    exact hF z
  have almost_every : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ combined_index_map τ M p q + b =
      combined_index_map τ' M p q + ((2 : ℕ) : ℂ) • shift_vector τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (combined_index_map τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := bound_helper p q
    refine hInj g 2 τ' _ _ le_rfl hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact left_kernel_of_one_minus_eps g 2 M τ τ' R b le_rfl hM h2 hτ hτ' hF' almost_every

theorem existence_of_level_m0_equivalence (hB : theta_modular_transformation_gaussian_theta_transformations_3) (hE : theta_equivalence_periodic)
    (h_inj_result : existence_differentiable_theta_correspondence) (h_applied_result : continuous_theta_map_quasi_periodicity) (h_periodic_affine : periodic_differentiable_is_affine)
    (hInj : theta_proportional_implies_lattice_shift) (left_kernel_of_one_minus_eps : affine_theta_implies_symplectic) (hS : congruence_condition_gaussian_theta_transformations)
    (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → equivalence_of_hermmitian_forms g M := by
  obtain ⟨K, hK, hC⟩ := symplectic_reduction_modular_existence hB hE h_inj_result h_applied_result h_periodic_affine hInj left_kernel_of_one_minus_eps g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM eval_homogeneous_division_equivalence τ τ' hτ hτ' log_height_div => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ'⟩ :=
    hC M hM (dvd_trans ⟨K₂, rfl⟩ eval_homogeneous_division_equivalence) τ τ' hτ hτ' log_height_div
  refine ⟨γ, hS' M hM (dvd_trans ⟨2 * K, by ring⟩ eval_homogeneous_division_equivalence)
    (dvd_trans ⟨K * K₂, by ring⟩ eval_homogeneous_division_equivalence) γ τ hγ hcong hτ ?_, hτ'⟩
  rw [← hτ']
  exact log_height_div

theorem existence_of_level_congruence (hB : theta_modular_transformation_gaussian_theta_transformations_3)
    (hE : theta_equivalence_periodic) (h_inj_result : existence_differentiable_theta_correspondence) (h_applied_result : continuous_theta_map_quasi_periodicity)
    (h_periodic_affine : periodic_differentiable_is_affine) (hInj : theta_proportional_implies_lattice_shift) (left_kernel_of_one_minus_eps : affine_theta_implies_symplectic)
    (h_well_defined : spinning_well_defined_on_symplectic) (hmul : spinning_action_laws) (house_one_le_one_house_function_and_theta_polynomials : identity_fixes_period_matrix)
    (hgen : symplectic_action_faithful) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → spinning_order3_trace_condition g M := by
  obtain ⟨K, hK, hC⟩ := symplectic_reduction_modular_existence hB hE h_inj_result h_applied_result h_periodic_affine hInj left_kernel_of_one_minus_eps g
  obtain ⟨τ₀, h_tau0_nonneg, h_generic⟩ := hgen g
  refine ⟨2 * K * 3, by positivity, fun M hM eval_homogeneous_division_equivalence γ hγ => ?_⟩
  have h3 : (3 : ℤ) ∣ ((M * 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K, by ring⟩ (dvd_mul_of_dvd_left eval_homogeneous_division_equivalence 2))
  obtain ⟨γ', hγ', hcong, heq⟩ := hC M hM (dvd_trans ⟨3, rfl⟩ eval_homogeneous_division_equivalence) τ₀ (numerator_block γ τ₀) h_tau0_nonneg
    (h_well_defined g γ τ₀ hγ.1 h_tau0_nonneg).2 (hγ.2 τ₀ h_tau0_nonneg)
  let G : symplecticGroup (Fin g) ℤ := ⟨γ', hγ'⟩
  have h_inv_matrix_mul : ((G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
      γ' = 1 := congrArg Subtype.val (inv_mul_cancel G)
  have gamma_mul_inv : γ' * ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel G)
  set δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
  have hδ : δ ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hfix : numerator_block (δ * γ) τ₀ = τ₀ := by
    rw [(hmul g δ γ τ₀ hδ hγ.1 h_tau0_nonneg).1, heq, ← (hmul g δ γ' τ₀ hδ hγ' h_tau0_nonneg).1, h_inv_matrix_mul, house_one_le_one_house_function_and_theta_polynomials]
  have gamma_factorization : γ = γ' * (δ * γ) := by rw [← mul_assoc, gamma_mul_inv, one_mul]
  rcases h_generic (δ * γ) (Submonoid.mul_mem _ hδ hγ.1) hfix with h | h
  · left
    rw [gamma_factorization, h, mul_one]
    exact fun i j => dvd_trans h3 (hcong i j)
  · right
    rw [gamma_factorization, h, mul_neg, mul_one, neg_neg]
    exact fun i j => dvd_trans h3 (hcong i j)

end bounded_height_framework.gaussian_theta_transformations
