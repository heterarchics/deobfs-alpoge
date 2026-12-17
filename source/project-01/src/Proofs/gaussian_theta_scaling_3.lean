module
public import Proofs.divisibility_height_bound_3

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

private lemma eval_homogeneous_smul_gaussian_theta_transformations {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
    (hG : G.IsHomogeneous k) (κ : ℂ) (v : σ → ℂ) :
    eval (κ • v) G = κ ^ k * eval v G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private lemma smul_int {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    shift_vector τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • shift_vector τ p q := by
  unfold shift_vector
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma scaling_invariance_gaussian_theta_transformations {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    combined_index_map τ m p q =
      combined_index_map τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold combined_index_map
  rw [smul_int, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

private lemma divisibility_implies_property_g_M (hV : theta_nonvanishing_gaussian_theta_transformations_5) {k : ℕ → ℕ}
    {m : ℕ → ℕ → ℕ → ℕ} (hk : homogeneous_vanishing_implies_proportionality k) (hm : uniform_vanishing_bound_height_discriminant_degree_bounds m)
    (g M : ℕ) (hM : 0 < M) (hmM : m g 2 (k g) ∣ M) : quadratic_relation_preservation g M := by
  have h_k_g_snd := (hk g).2
  have h_second_component_20 := (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).2
  intro τ τ' hτ hτ' log_height_div z
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := h_k_g_snd τ' hτ' (theta_function_gaussian_theta_transformations_3 2 τ z) hy fun G hG h_homogeneous_in_set => by
    refine h_second_component_20 τ G hτ hG (fun p q => ?_) z
    rw [scaling_invariance_gaussian_theta_transformations τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := log_height_div (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := h_homogeneous_in_set
      (combined_index_map τ' (m g 2 (k g) * c) (fun j => (c : ℤ) * p j) fun j => (c : ℤ) * q j)
    rw [heq, eval_homogeneous_smul_gaussian_theta_transformations hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

private lemma property_g_M_implies_property_g_M_strong (hB : theta_modular_transformation_gaussian_theta_transformations_3)
    (h_inj_result : theta_equiv_is_affine) (hInj : two_congruence_implies_lattice_membership)
    (left_kernel_of_one_minus_eps : theta_equiv_implies_symplectic) {g M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (hT : quadratic_relation_preservation g M) : symplectic_equivalence_implies_matrix_transform g M := by
  intro τ τ' hτ hτ' log_height_div
  have bound_helper := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 log_height_div
  obtain ⟨R, b, hF'⟩ := h_inj_result g τ τ' hτ hτ' (hT τ τ' hτ hτ' bound_helper)
  have almost_every : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ combined_index_map τ M p q + b =
      combined_index_map τ' M p q + ((2 : ℕ) : ℂ) • shift_vector τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (combined_index_map τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := bound_helper p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact left_kernel_of_one_minus_eps g M τ τ' R b hM h2 hτ hτ' hF' almost_every

theorem base_divisibility_condition_instance : base_divisibility_condition := by
  intro three_n_le_gn h_theta_transformations_2 h_theta_affine h_two_congruence_lattice hJ2 k m hk hm g M hM hd
  exact property_g_M_implies_property_g_M_strong three_n_le_gn h_theta_affine h_two_congruence_lattice hJ2 hM
    (dvd_trans (dvd_mul_right 2 _) hd)
    (divisibility_implies_property_g_M h_theta_transformations_2 hk hm g M hM (dvd_trans (dvd_mul_left _ 2) hd))

end bounded_height_framework_2.gaussian_theta_transformations
