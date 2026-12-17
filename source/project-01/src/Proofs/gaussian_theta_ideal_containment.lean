module
public import Proofs.theta_modular_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private theorem ideal_membership_iff_vanishing_gaussian_theta_transformations_6 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    P ∈ extended_vanishing_ideal L i τ M ↔
      ∀ z, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (P.map i) = 0 := by
  rw [extended_vanishing_ideal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P
  rw [MvPolynomial.coe_eval₂Hom, Pi.zero_apply, MvPolynomial.eval_map]
  exact Eq.congr_left h

private theorem coefficient_extract_one (hM : 0 < M) (c : derivation_rank_kernel_structure g M) :
    cone_element_scalar_mult hM 1 c = c := by
  refine Prod.ext rfl (funext fun j => Fin.ext ?_)
  simp [cone_element_scalar_mult, Nat.mod_eq_of_lt (c.2 j).isLt]

private theorem coefficient_extract_one_is_one (c : derivation_rank_kernel_structure g M) : twisting_factor M 1 c = 1 := by
  simp [twisting_factor, Nat.div_eq_of_lt (c.2 _).isLt]

private theorem automorphism_fixes_root_of_unity_gaussian_theta_transformations (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (φ : ℂ ≃+* ℂ) (hφ : ∀ a, φ (i a) = i a) :
    φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero _ hM.ne'
  have hi : IsPrimitiveRoot (i ζ) (M ^ 2) := hζ.map_of_injective i.injective
  have he : IsPrimitiveRoot (root_of_unity_gaussian_theta_transformations M 1) (M ^ 2) := by
    have := Complex.isPrimitiveRoot_exp (M ^ 2) hM2
    simpa [root_of_unity_gaussian_theta_transformations, mul_div_assoc] using this
  have : NeZero (M ^ 2) := ⟨hM2⟩
  obtain ⟨j, -, hj⟩ := hi.eq_pow_of_pow_eq_one he.pow_eq_one
  rw [← hj, ← map_pow, hφ]

variable (M) in
private theorem ideal_containment_main_hypotheses (hM : 0 < M)
    (nonvanishing_period : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → theta_series_zero_linear_term M τ ≠ 0)
    (hC : twisted_period_equivalence g M hM) (hS : equivalence_of_hermmitian_forms g M)
    (hR : ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      level_M_symplectic_condition M γ → symmetric_positive_definite_complex_matrix τ →
        extended_vanishing_ideal ℂ (RingHom.id ℂ) (numerator_block γ τ) M = extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M)
    (hD : ideal_map_comap_property) : ideal_containment_property_gaussian_theta_transformations g M := by
  intro τ hτ L _ _ i y hy hζ
  obtain ⟨infinite_place_coefficient_data, h_second_component_14⟩ := hy
  have h_patch : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) →
      ∀ P ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M,
        P.map (φ : ℂ →+* ℂ) ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M := by
    intro φ hφ P hP
    obtain ⟨τ', κ, hτ', hθ, hrel⟩ := hC φ 1 (Nat.coprime_one_left M)
      (by simpa using automorphism_fixes_root_of_unity_gaussian_theta_transformations hM i hζ φ hφ) (Equiv.refl _)
      (fun c => (coefficient_extract_one hM c).symm) τ hτ
    simp only [coefficient_extract_one_is_one, one_mul, Equiv.refl_apply] at hθ hrel
    have h_theta_5 : theta_series_zero_linear_term M τ' = (κ * φ infinite_place_coefficient_data) • (i ∘ y) := by
      funext c
      have := congrFun hθ c
      rw [h_second_component_14] at this
      simpa [hφ, mul_assoc] using this
    have h_nonzero_3 : infinite_place_coefficient_data ≠ 0 := by
      rintro rfl
      exact nonvanishing_period τ hτ (by simpa using h_second_component_14)
    have log_height_div : theta_series_zero_linear_term M τ' = (κ * φ infinite_place_coefficient_data / infinite_place_coefficient_data) • theta_series_zero_linear_term M τ := by
      rw [h_theta_5, h_second_component_14, smul_smul, div_mul_cancel₀ _ h_nonzero_3]
    have kernel_nonzero : κ * φ infinite_place_coefficient_data / infinite_place_coefficient_data ≠ 0 := by
      intro h0
      exact nonvanishing_period τ' hτ' (by rw [log_height_div, h0, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hS τ τ' hτ hτ' ⟨_, kernel_nonzero, log_height_div⟩
    rw [← hR γ τ hγ hτ, ideal_membership_iff_vanishing_gaussian_theta_transformations_6, MvPolynomial.map_id]
    rw [ideal_membership_iff_vanishing_gaussian_theta_transformations_6, MvPolynomial.map_id] at hP
    exact (hrel P).mp hP
  have hcomap : Ideal.comap (MvPolynomial.map i) (extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M) =
      extended_vanishing_ideal L i τ M := by
    ext P
    rw [Ideal.mem_comap, ideal_membership_iff_vanishing_gaussian_theta_transformations_6, ideal_membership_iff_vanishing_gaussian_theta_transformations_6, MvPolynomial.map_id]
  rw [← hcomap]
  exact hD L i _ _ h_patch

theorem final_main_implication : main_implication_chain_gaussian_theta_transformations_6 := by
  intro nonvanishing_period hC hS hR hD g
  obtain ⟨M₁, hM₁, h₁⟩ := hC g
  obtain ⟨M₂, hM₂, h₂⟩ := hS g
  obtain ⟨M₃, h_m3_exists, h₃⟩ := hR g
  obtain ⟨M₄, m4_exists, h₄⟩ := nonvanishing_period g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M :=
    (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₂ : M₂ ∣ M :=
    (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₃ : M₃ ∣ M := (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdvd)
  have h_dvd_trans : M₄ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  exact ideal_containment_main_hypotheses M hM (h₄ M hM h_dvd_trans) (h₁ M hM d₁) (h₂ M hM d₂)
    (fun γ τ hγ hτ => h₃ M hM d₃ γ τ hγ hτ) hD

end bounded_height_framework_2.gaussian_theta_transformations
