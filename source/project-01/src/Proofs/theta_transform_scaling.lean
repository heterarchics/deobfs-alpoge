module
public import Proofs.gaussian_theta_transformations_9

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial

private lemma eval_homogeneous_scalar_mul_gaussian_theta_transformations {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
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

private lemma bilinear_form_integer_scaling {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    shift_vector τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • shift_vector τ p q := by
  unfold shift_vector
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma invariance_under_integer_rescaling {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    combined_index_map τ m p q =
      combined_index_map τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold combined_index_map
  rw [bilinear_form_integer_scaling, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

theorem theta_equivalence_periodic_chain : main_implication_chain_1_gaussian_theta_transformations := by
  intro hD hV hC g N hN
  obtain ⟨k, hk, h_k_g_snd⟩ := hC g N hN
  obtain ⟨m, hm, h_second_component_20⟩ := hD g N k hN hk
  refine ⟨m, hm, fun M hM hmM τ τ' hτ hτ' log_height_div z => ?_⟩
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g N τ z hN hτ
  obtain ⟨z', κ, hz'⟩ := h_k_g_snd τ' hτ' (theta_function_gaussian_theta_transformations_3 N τ z) hy fun G hG h_homogeneous_in_set => by
    refine h_second_component_20 τ G hτ hG (fun p q => ?_) z
    rw [invariance_under_integer_rescaling τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := log_height_div (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := h_homogeneous_in_set (combined_index_map τ' (m * c) (fun j => (c : ℤ) * p j) fun j => (c : ℤ) * q j)
    rw [heq, eval_homogeneous_scalar_mul_gaussian_theta_transformations hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

end bounded_height_framework_2.gaussian_theta_transformations
