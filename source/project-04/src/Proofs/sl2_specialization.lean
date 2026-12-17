module
public import Proofs.weierstrass_isogeny_lattice
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.qexp_galois_equivariance
public import Proofs.theta_sl2z_orbit
public import Proofs.additive_char_cyclotomic

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem sl2z_det_mod_p {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem algebraic_specialization_existence (h_intro_var_19 : symmetric_function_factorization_valuation_height_bounds_5) (scaled_lambda_bound_2 : integrality_condition_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv)
    {p : ℕ} [Fact p.Prime] {A r : ℕ} {b : Fin r → ℍ → ℂ} {ι : Type}
    [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (γ : ι → ℕ → cyclotomic_subring p)
    (c : Fin r → ι) (hfc : ∀ i, f (c i) = b i) (hsurj : ∀ a, ∃ i, c i = a)
    (exp_nilpotent_intertiner : ∀ a, qexp_weakly_holomorphic p A (f a) fun k => (γ a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : cyclotomic_subring p ≃+* cyclotomic_subring p) (u : Equiv.Perm (Fin r)) (l : ι ≃ ι)
    (hl : ∀ a k, σ (γ a k) = γ (l a) k)
    (hlc : ∀ i, l (c i) = c (u i)) (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomic_subring p, x ∈ E)
    (s : E →+* ℂ) (hs : ∀ x (hx : x ∈ cyclotomic_subring p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ : ℍ) (hb : ∀ i, b i τ₀ ∈ E) (hj : modular_j_invariant_ratio τ₀ ∈ E) :
    ∃ (τ' : ℍ) (g : SL(2, ℤ)), modular_j_invariant_ratio τ' = s ⟨modular_j_invariant_ratio τ₀, hj⟩ ∧
      ∀ i (h : b i (g⁻¹ • τ₀) ∈ E), s ⟨b i (g⁻¹ • τ₀), h⟩ = b (u i) τ' := by
  have := Fintype.ofFinite ι
  have fatou_component : ∀ a, f a τ₀ ∈ E := by
    intro a
    obtain ⟨i, rfl⟩ := hsurj a
    rw [hfc]
    exact hb i
  obtain ⟨τ', hτ'⟩ := left_kernel_of_one_minus_eps.1 (s ⟨modular_j_invariant_ratio τ₀, hj⟩)
  obtain ⟨g, hg⟩ :=
    sl2z_action_realizes_galois_permutation h_intro_var_19 scaled_lambda_bound_2 f γ A exp_nilpotent_intertiner hinv σ l hl E hE s hs τ₀ τ' fatou_component hj hτ'
  refine ⟨τ', g, hτ', fun i h => ?_⟩
  have e₁ : f (g • c i) τ₀ = b i (g⁻¹ • τ₀) := by
    rw [← hfc i, ← hinv g (c i) (g⁻¹ • τ₀), smul_inv_smul]
  rw [← hfc (u i), ← hlc, ← hg (c i)]
  exact congrArg s (Subtype.ext e₁.symm)

theorem kohnen_structure.matrix_det_specialization_existence (h_intro_var_19 : symmetric_function_factorization_valuation_height_bounds_5) (scaled_lambda_bound_2 : integrality_condition_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv)
    {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ ι.fieldRange) (hL : kohnen_structure t N A r b β n m R)
    (τ₁ τ₂ : ℍ) (hb : ∀ i, b i τ₁ ∈ ι.fieldRange ∧ b i τ₂ ∈ ι.fieldRange) (j₁ j₂ : L)
    (hj₁ : ι j₁ = modular_j_invariant_ratio τ₁) (hj₂ : ι j₂ = modular_j_invariant_ratio τ₂) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ τ₁ τ₂) (σ : L →+* ℂ) :
    ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁' τ₂' : ℍ), ψ'.det = t ∧ modular_j_invariant_ratio τ₁' = σ j₁ ∧
      modular_j_invariant_ratio τ₂' = σ j₂ ∧ σ ρ = R ψ' τ₁' τ₂' := by
  let s : ι.fieldRange →+* ℂ := σ.comp ι.rangeRestrictFieldEquiv.symm.toRingHom
  have h_card_le_4 : ∀ (x : L) (h : ι x ∈ ι.fieldRange), s ⟨ι x, h⟩ = σ x := by
    intro x h
    change σ (ι.rangeRestrictFieldEquiv.symm ⟨ι x, h⟩) = σ x
    congr 1
    apply ι.injective
    exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply ι _
  have h_witness_2 : ∀ (x : L) (z : ℂ) (hz : z ∈ ι.fieldRange), ι x = z → s ⟨z, hz⟩ = σ x := by
    rintro x z hz rfl
    exact h_card_le_4 x hz
  obtain ⟨h_sigma_ne_zero, h_derivation_in⟩ := cyclotomic_embedding_extends ι.fieldRange hcyc s
  obtain ⟨u, hu, h_const_apply⟩ := hL.twist h_sigma_ne_zero
  obtain ⟨ι', _, _, f, γ, c, hfc, -, hsurj, exp_nilpotent_intertiner, hinv, hrel⟩ := hL.sl2z_orbit_extension_of_theta_data
  obtain ⟨l, hl, hlc⟩ := hrel h_sigma_ne_zero u hu
  have h_modular_in_range : modular_j_invariant_ratio τ₁ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₁, hj₁⟩
  have j_invariant_in_range : modular_j_invariant_ratio τ₂ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₂, hj₂⟩
  obtain ⟨τ₁', g₁, h_tau_7, hg₁⟩ := algebraic_specialization_existence h_intro_var_19 scaled_lambda_bound_2 left_kernel_of_one_minus_eps f γ c hfc hsurj
    exp_nilpotent_intertiner hinv h_sigma_ne_zero u l hl hlc ι.fieldRange hcyc s h_derivation_in τ₁ (fun i => (hb i).1) h_modular_in_range
  obtain ⟨τ₂', g₂, tau_witness, hg₂⟩ := algebraic_specialization_existence h_intro_var_19 scaled_lambda_bound_2 left_kernel_of_one_minus_eps f γ c hfc hsurj
    exp_nilpotent_intertiner hinv h_sigma_ne_zero u l hl hlc ι.fieldRange hcyc s h_derivation_in τ₂ (fun i => (hb i).2) j_invariant_in_range
  have hψ₁ : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [det_mul, sl2z_det_mod_p, hψ, mul_one]
  set integral_lift := (g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) with h_integral_def
  have hψs : integral_lift.det = t := by
    rw [h_integral_def, det_mul, hψ₁, sl2z_det_mod_p, one_mul]
  have hR : R ψ τ₁ τ₂ = R integral_lift (g₁⁻¹ • τ₁) (g₂⁻¹ • τ₂) := by
    have e₁ := (hL.isometry_equivariance_of_bilinear_form ψ g₁ 1 (g₁⁻¹ • τ₁) τ₂ hψ).2
    have e₂ := (hL.isometry_equivariance_of_bilinear_form _ 1 g₂⁻¹ (g₁⁻¹ • τ₁) τ₂ hψ₁).1
    rw [smul_inv_smul] at e₁
    rw [e₁, ← e₂]
  obtain ⟨ψ', h_psi_prime, hψ'⟩ := h_const_apply integral_lift hψs
  refine ⟨ψ', τ₁', τ₂', h_psi_prime, ?_, ?_, ?_⟩
  · rw [h_tau_7]
    exact h_witness_2 j₁ _ h_modular_in_range hj₁
  · rw [tau_witness]
    exact h_witness_2 j₂ _ j_invariant_in_range hj₂
  have hbx : ∀ (g : SL(2, ℤ)) (τ : ℍ), (∀ i, b i τ ∈ ι.fieldRange) →
      ∀ i, b i (g⁻¹ • τ) ∈ ι.fieldRange := by
    intro g τ h i
    obtain ⟨i', hi'⟩ := hL.equiv_index g⁻¹ i
    rw [hi']
    exact h i'
  have hbx_apply := hbx g₁ τ₁ fun i => (hb i).1
  have hb_applied_3 := hbx g₂ τ₂ fun i => (hb i).2
  choose μ hμ using fun i i' => RingHom.mem_fieldRange.1 (hcyc _ (m integral_lift i i').2)
  choose α₁ hα₁ using fun i => RingHom.mem_fieldRange.1 (hbx_apply i)
  choose α₂ hα₂ using fun i => RingHom.mem_fieldRange.1 (hb_applied_3 i)
  have key : (n : L) * ρ = ∑ i, ∑ i', μ i i' * α₁ i * α₂ i' := by
    apply ι.injective
    rw [map_mul, map_natCast, hρ, hR, hL.tensor integral_lift _ _ hψs]
    simp only [map_sum, map_mul, hμ, hα₁, hα₂]
  have sigma_mu_eq : ∀ i i', σ (μ i i') = h_sigma_ne_zero (m integral_lift i i') :=
    fun i i' => (h_witness_2 _ _ (hcyc _ (m integral_lift i i').2) (hμ i i')).symm.trans (h_derivation_in _ _)
  have h_sigma_eq : ∀ i, σ (α₁ i) = b (u i) τ₁' :=
    fun i => (h_witness_2 _ _ (hbx_apply i) (hα₁ i)).symm.trans (hg₁ i _)
  have h_sigma_eq_b : ∀ i, σ (α₂ i) = b (u i) τ₂' :=
    fun i => (h_witness_2 _ _ (hb_applied_3 i) (hα₂ i)).symm.trans (hg₂ i _)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
  apply mul_left_cancel₀ hn
  rw [hψ' τ₁' τ₂', ← map_natCast σ n, ← map_mul, key]
  simp only [map_sum, map_mul, sigma_mu_eq, h_sigma_eq, h_sigma_eq_b]

end valuation_height_bounds_4
