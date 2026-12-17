module
public import Proofs.gaussian_theta_height_bound_4

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain

variable {g : ℕ}

private lemma valuability_preserved_under_extension {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : transcendence_basis_data_gaussian_theta_transformations K E g)
    (m' : transcendence_basis_data_gaussian_theta_transformations L E' g) (hm : m.analytic_extension_into_cone)
    (gauss_theta_result : ∀ s : L →+* ℂ, m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L))) :
    m'.analytic_extension_into_cone := fun s => by
  rw [gauss_theta_result]
  exact hm _

private lemma height_one_ideal_lies_over_gaussian_theta_transformations {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, h_lies_over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun h => w.ne_bot ?_⟩, h_lies_over⟩
  rw [← h_lies_over, h]
  simp [← RingHom.ker_eq_comap_bot]

private lemma ramification_inertia_positive {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    0 < w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) :=
  Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

theorem conditional_result_a_public : conditional_result_a := by
  intro h_last_component_16 h_regularization h_intro_g h_extra_37 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := h_last_component_16 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ m hm w => ?_⟩
  have d₁ : M₁ ∣ M := (dvd_mul_right _ _).trans hdvd
  have d₂ : M₂ ∣ M := (dvd_mul_left _ _).trans hdvd
  obtain ⟨N, N₁, -, h_remainder_31, hloc⟩ := h₁ M hM d₁
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, cubic_diophantine_bound_for_helper_fn⟩ := h_remainder_31 τ hτ L i y hy hζ h_ih_result_6
  have hclosed := h₂ M hM d₂ τ hτ L i y hy h_ih_result_6 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_psi_prop_3, h_comp_condition, hcomp⟩ :=
    h_regularization g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_ih_result_6 hclosed
  obtain ⟨m', hypothesis_name, hcoeff, gauss_theta_result⟩ := h_intro_g g L L₁ _ _ φ hcomp m
  have hm' := valuability_preserved_under_extension m m' hm gauss_theta_result
  have hy₁ : proportional_to_embedding i₁ (theta_series_zero_linear_term M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, -, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_comp_condition F₁ ρ₁ h_psi_prop_3 (cubic_diophantine_bound_for_helper_fn F₁ ρ₁ h_psi_prop_3) m' hm'
  obtain ⟨w', hw'⟩ := height_one_ideal_lies_over_gaussian_theta_transformations (L := L₁) w
  have heq := h_extra_37 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    hypothesis_name hcoeff w w' hw'
  have hpos : (0 : ℝ) <
      ((w'.asIdeal.ramificationIdx (𝓞 L) * w'.asIdeal.inertiaDeg (𝓞 L) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (ramification_inertia_positive w')
  intro hbot
  rw [hbot, EReal.coe_mul_bot_of_pos hpos] at heq
  have hle := hbound w'
  rw [heq, le_bot_iff] at hle
  exact EReal.coe_ne_bot _ hle

end bounded_height_framework_2.gaussian_theta_transformations
