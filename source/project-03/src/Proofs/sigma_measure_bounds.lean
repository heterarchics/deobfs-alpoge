module
public import Proofs.product_entropy_bounds
public import Proofs.valuation_algebraic_laws
public import Proofs.measure_fiber_decomposition
public import Proofs.valuation_round_down

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.sigma_measure_properties
open Finset NumberField IsDedekindDomain valuation_algebraic_properties_2 valuation_rounding_grid
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem uniform_measure_full_support {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun _ => by simp [finitely_supported_weighted_measure.uniformly_bounded_finite_collection], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [finitely_supported_weighted_measure.uniformly_bounded_finite_collection, this]

theorem sigma_pair_has_property {B C : Finset K} {σ : galois_descent_data_galois_descent_heights K} (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (σ.C_measure_equals B C).is_probability_measure_entropy_mutual_information_fundamentals :=
  uniform_measure_full_support (hA.product (hB.product hC))

theorem measure_monotone_on_support {Ω : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.measure_of_event E ≤ μ.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω
  intro ω hω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem measure_nonneg_on_pair {Ω γ : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (μ.indicator_embed W).w p := by
  unfold finitely_supported_weighted_measure.indicator_embed
  exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (sum_nonneg fun ω _ => hμ.1 ω)

theorem sigma_count_well_defined {C : Finset K} (σ : galois_descent_data_galois_descent_heights K) {ω ω' : K × K × K} (h : σ.sigma_triple_map ω = σ.sigma_triple_map ω') :
    σ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2 = σ.fiber_count_sigma_approximation_and_partition C ω'.1 ω'.2.2 := by
  simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq, Quotient.eq] at h
  obtain ⟨hz, hl, hm⟩ := h
  unfold galois_descent_data_galois_descent_heights.fiber_count_sigma_approximation_and_partition
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans (σ.lam.iseqv.symm hl) h2, σ.mu.iseqv.trans (σ.mu.iseqv.symm hm) h3⟩
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans hl h2, σ.mu.iseqv.trans hm h3⟩


theorem lower_bound_on_sigma_quantity {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : galois_descent_data_galois_descent_heights K}
    (hB : B.Nonempty) (hC : C.Nonempty) (h_log_nonneg_15 : (0 : K) ∉ C) (boolean_component_weight : σ.valid_basis_conditions P A C) (q : HeightOneSpectrum (𝓞 K))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ) (R₀ : ℕ) (τ : Quotient σ.F → ℤ × Set K) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (h : κ' ≤ (σ.C_measure_equals B C).measure_of_event fun ω =>
      (step_three q m Δ ω.2.2, translate_set_by_valuation q (lift Δ + step_three q m Δ ω.2.2) ω.2.2) = τ (Quotient.mk σ.F (ω.1, ω.2.2)) ∧
        R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2) :
    κ' ^ 2 ≤ σ.sigma_separation_measure B C q Δ R₀ := by
  set μ := σ.C_measure_equals B C with h_mu_def
  have hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals := sigma_pair_has_property boolean_component_weight.2.1 hB hC
  set T : K × K × K → ℤ × Set K := fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (lift Δ + step_three q m Δ ω.2.2) ω.2.2)
  let rep : K × Quotient σ.lam × Quotient σ.mu → K × K × K := fun w =>
    if hw : ∃ ω ∈ μ.supp, σ.sigma_triple_map ω = w then hw.choose else (0, 0, 0)
  have hrep : ∀ ω ∈ μ.supp, rep (σ.sigma_triple_map ω) ∈ μ.supp ∧ σ.sigma_triple_map (rep (σ.sigma_triple_map ω)) = σ.sigma_triple_map ω := by
    intro ω hω
    have hw : ∃ ω' ∈ μ.supp, σ.sigma_triple_map ω' = σ.sigma_triple_map ω := ⟨ω, hω, rfl⟩
    simp only [rep, hw, ↓reduceDIte]
    exact hw.choose_spec
  let τ' : K × Quotient σ.lam × Quotient σ.mu → ℤ × Set K := fun w =>
    τ (Quotient.mk σ.F ((rep w).1, (rep w).2.2))
  let G : K × Quotient σ.lam × Quotient σ.mu → Prop := fun w => R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C (rep w).1 (rep w).2.2
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
    intro ω hω
    simpa [h_mu_def, galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, mem_product] using hω
  have hF : ∀ ω ∈ μ.supp, Quotient.mk σ.F ((rep (σ.sigma_triple_map ω)).1, (rep (σ.sigma_triple_map ω)).2.2) = Quotient.mk σ.F (ω.1, ω.2.2) := by
    intro ω hω
    obtain ⟨hr, hw⟩ := hrep ω hω
    have h1 := hsupp _ hr
    have h2 := hsupp ω hω
    simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq, Quotient.eq] at hw
    exact Quotient.sound (boolean_component_weight.2.2.2.1 _ h1.1 _ h2.1 _ h1.2.2 _ h2.2.2 hw.1 hw.2.2)
  have hG : ∀ ω ∈ μ.supp, G (σ.sigma_triple_map ω) ↔ R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2 := by
    intro ω hω
    simp only [G]
    rw [sigma_count_well_defined σ (hrep ω hω).2]
  have h' : κ' ≤ μ.measure_of_event fun ω => T ω = τ' (σ.sigma_triple_map ω) ∧ G (σ.sigma_triple_map ω) := by
    refine h.trans (measure_monotone_on_support μ hμ.1 fun ω hω hE => ?_)
    refine ⟨?_, (hG ω hω).2 hE.2⟩
    simp only [τ', T]
    rw [hF ω hω]
    exact hE.1
  have hsq := measure_fiber_decomposition.measure_product_bound_measure_fiber_decomposition μ σ.sigma_triple_map T τ' G hμ hκ' h'
  refine hsq.trans (measure_monotone_on_support _ (measure_nonneg_on_pair μ hμ σ.sigma_triple_map) fun x hx hE => ?_)
  have hx' : x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp := by
    simp only [finitely_supported_weighted_measure.indicator_embed, mem_filter, mem_product] at hx
    exact hx.1
  refine ⟨(hG x.1 hx'.1).1 hE.2, ?_⟩
  have hc0 : x.1.2.2 ≠ 0 := fun h0 => h_log_nonneg_15 (h0 ▸ (hsupp _ hx'.1).2.2)
  obtain ⟨hl, hs⟩ := Prod.mk.injEq _ _ _ _ ▸ hE.1
  have hmem : x.2.2.2 ∈ translate_set_by_valuation q (lift Δ + step_three q m Δ x.1.2.2) x.1.2.2 := by
    rw [hs]
    simp [translate_set_by_valuation]
  exact valuation_separation_dichotomy q m hΔ hc0 hmem

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.sigma_measure_properties
