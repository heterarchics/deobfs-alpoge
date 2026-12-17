module
public import Proofs.gaussian_theta_height_bound_4

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain

private lemma finite_place_trivial_eventually {L : Type} [Field L] [NumberField L] {x : L}
    (hx : x ≠ 0) : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite, FinitePlace.mk w x = 1 := by
  rw [Filter.eventually_cofinite]
  exact (FinitePlace.hasFiniteMulSupport hx).preimage
    (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)

private lemma finite_place_trivial_finitely_many {L ι : Type} [Field L] [NumberField L]
    [Finite ι] (y : ι → L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ c, y c ≠ 0 → FinitePlace.mk w (y c) = 1 := by
  refine Filter.eventually_all.2 fun c => ?_
  by_cases h : y c = 0
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  · exact (finite_place_trivial_eventually h).mono fun _ hw _ => hw

private lemma log_sup_zero_one_valued {ι : Type} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) : Real.log (⨆ i, f i) = 0 := by
  by_cases h : ∃ i, f i = 1
  · obtain ⟨i, hi⟩ := h
    have : Nonempty ι := ⟨i⟩
    have hsup : ⨆ j, f j = 1 := le_antisymm
      (ciSup_le fun j => by rcases hf j with h | h <;> simp [h])
      (hi ▸ le_ciSup (Set.finite_range f).bddAbove i)
    simp [hsup]
  · push Not at h
    have house_zero_eq_zero_house_function_and_theta_polynomials : f = fun _ => 0 := funext fun i => (hf i).resolve_right (h i)
    simp [house_zero_eq_zero_house_function_and_theta_polynomials]

private lemma positivity_transfer_algebra {g : ℕ} {K L E E' : Type} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : transcendence_basis_data_gaussian_theta_transformations K E g)
    (m' : transcendence_basis_data_gaussian_theta_transformations L E' g) (hm : m.analytic_extension_into_cone)
    (gauss_theta_result : ∀ s : L →+* ℂ, m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L))) :
    m'.analytic_extension_into_cone := fun s => by
  rw [gauss_theta_result]
  exact hm _

private lemma place_extension_exists_gaussian_theta_transformations {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, h_lies_over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun hbot => w.ne_bot ?_⟩, h_lies_over⟩
  rw [← h_lies_over, hbot]
  simp [← RingHom.ker_eq_comap_bot]

private lemma ramification_inertia_positive {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    (0 : ℝ) < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := w'.isPrime
  exact_mod_cast Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

private lemma positive_times_negative_in_ereal {r : ℝ} (hr : 0 < r) {x : EReal} (hx : x < 0) :
    (r : EReal) * x < 0 :=
  EReal.mul_neg_iff.2 (Or.inl ⟨EReal.coe_pos.2 hr, hx⟩)

theorem conditional_result_b_nonneg_height_primitive_root : conditional_result_b := by
  intro h_last_component_16 h_regularization hBC h_extra_37 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := h_last_component_16 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨N, N₁, hN, h_remainder_31, hloc⟩ := h₁ M hM ((dvd_mul_right _ _).trans hdvd)
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, cubic_diophantine_bound_for_helper_fn⟩ := h_remainder_31 τ hτ L i y hy hζ h_ih_result_6
  have hclosed : ∀ k : intermediate_field_from_ratio hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediate_field_from_ratio hM ρ)) :=
    h₂ M hM ((dvd_mul_left _ _).trans hdvd) τ hτ L i y hy h_ih_result_6 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_psi_prop_3, h_comp_condition, hcomp⟩ :=
    h_regularization g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_ih_result_6 hclosed
  obtain ⟨m', hypothesis_name, hcoeff, gauss_theta_result⟩ := hBC g L L₁ _ _ φ hcomp m
  have hm' : m'.analytic_extension_into_cone := positivity_transfer_algebra m m' hm gauss_theta_result
  have hy₁ : proportional_to_embedding i₁ (theta_series_zero_linear_term M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, ha, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_comp_condition F₁ ρ₁ h_psi_prop_3 (cubic_diophantine_bound_for_helper_fn F₁ ρ₁ h_psi_prop_3) m' hm'
  have valuation_bound_submodule : (N : L₁) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_product_bound_2 : ∀ᶠ w' in Filter.cofinite, 0 ≤ m'.global_height_at_place w' := by
    filter_upwards [finite_place_trivial_eventually ha, finite_place_trivial_eventually valuation_bound_submodule,
      finite_place_trivial_finitely_many (algebraMap L L₁ ∘ y)] with w' hwa h_eval_eq_one hwy
    have hsup : Real.log (⨆ c, FinitePlace.mk w' ((algebraMap L L₁ ∘ y) c)) = 0 := by
      refine log_sup_zero_one_valued _ fun c => ?_
      by_cases hc : (algebraMap L L₁ ∘ y) c = 0
      · left
        rw [hc, map_zero]
      · exact Or.inr (hwy c hc)
    have := hbound w'
    rw [hwa, h_eval_eq_one, hsup] at this
    simpa using this
  have hfac := h_extra_37 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    hypothesis_name hcoeff
  choose p hp using fun w : HeightOneSpectrum (𝓞 L) => place_extension_exists_gaussian_theta_transformations (L := L₁) w
  have hinj : Function.Injective p := fun w v h =>
    HeightOneSpectrum.ext (by rw [← hp w, ← hp v, h])
  rw [Filter.eventually_cofinite] at h_product_bound_2 ⊢
  refine (h_product_bound_2.preimage hinj.injOn).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_le] at hw ⊢
  rw [hfac w (p w) (hp w)]
  exact positive_times_negative_in_ereal (ramification_inertia_positive (p w)) hw

end bounded_height_framework_2.gaussian_theta_transformations
