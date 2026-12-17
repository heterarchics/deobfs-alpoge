import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical

namespace base_case_generators_span

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]

theorem integral_if_in_all_valuation_subrings_integrality_valuation_subring (f : K) (h : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) → f ∈ V) :
    IsIntegral Ω f := by
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap Ω K) ⊆ V.toSubring},
      V.1.toSubring) := Subring.mem_iInf.2 fun V => h V.1 fun a => V.2 ⟨a, rfl⟩
  rw [iInf_valuationSubring_superset] at hmem
  have e : Subring.closure (Set.range (algebraMap Ω K)) = (algebraMap Ω K).range := by
    rw [← RingHom.coe_range]; exact Subring.closure_eq _
  have hI : IsIntegral (Subring.closure (Set.range (algebraMap Ω K))) f := hmem
  rw [e] at hI
  let φ : Ω ≃+* (algebraMap Ω K).range := RingEquiv.ofBijective (algebraMap Ω K).rangeRestrict
    ⟨fun a b hab => (algebraMap Ω K).injective (congrArg Subtype.val hab),
      (algebraMap Ω K).rangeRestrict_surjective⟩
  exact (RingEquiv.isIntegral_iff φ (by ext a; rfl) f).2 hI

theorem span_scalar_cancellation {W : Type} [AddCommGroup W] [Module K W] {V : ValuationSubring K} {u : K} (hu : u ≠ 0)
    {ι : Type} (g : ι → W) (S : Set ι) {y : W} (hy : y ∈ Submodule.span V ((fun f => u • g f) '' S)) :
    u⁻¹ • y ∈ Submodule.span V (g '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, hf, rfl⟩ := hz
    rw [inv_smul_smul₀ hu]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a z _ hz =>
    rw [smul_comm]
    exact Submodule.smul_mem _ a hz

def submodule_def_for_approximation {ρ : ℕ} (V : ValuationSubring K) (u σ : K) (w' : Fin ρ → K) : Submodule V (multiplicative_submultiplicative K ρ) where
  carrier := {z | z.2 / σ ∈ V ∧ ∀ j, (z.1 j - z.2 / σ * w' j) / u ∈ V}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa [add_div] using add_mem ha hb, fun j => ?_⟩
    have : ((a + b).1 j - (a + b).2 / σ * w' j) / u =
        (a.1 j - a.2 / σ * w' j) / u + (b.1 j - b.2 / σ * w' j) / u := by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    rw [this]; exact add_mem (ha' j) (hb' j)
  zero_mem' := by simp
  smul_mem' := by
    rintro c z ⟨hz, hz'⟩
    refine ⟨?_, fun j => ?_⟩
    · have : (c • z).2 / σ = (c : K) * (z.2 / σ) := by
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h2, mul_div_assoc]
      rw [this]; exact mul_mem c.2 hz
    · have : ((c • z).1 j - (c • z).2 / σ * w' j) / u = (c : K) * ((z.1 j - z.2 / σ * w' j) / u) := by
        have h1 : (c • z).1 j = (c : K) * z.1 j := rfl
        have h2 : (c • z).2 = (c : K) * z.2 := rfl
        rw [h1, h2]; ring
      rw [this]; exact mul_mem c.2 (hz' j)

end base_case_generators_span

open base_case_generators_span in
theorem implication_chain_a_holds_extended_scheme_cofinal_bounds : implication_chain_four_hypotheses_to_conclusion_a := by
  intro extended_scheme_structure_instance valuation_extension_property_via_adjoin product_gaussian_measure nb L Ω K _ _ _ _ _ t x hL sym_implies A A' hD r κ ν P G D full_reduction_construction admissible_degree_instances hS
  have := sym_implies.closed
  intro w hw m hm s hs H
  by_cases hρ : valuation_subring_ring_hom_quadratic_adjoin_valuation κ w = 0
  ·
    have exists_lift_with_decomposition : w.2 = 0 := (Prod.ext_iff.1 hρ).2
    obtain ⟨j, hj⟩ : ∃ j, w.1 j ≠ 0 := by
      by_contra! h
      exact hw (Prod.ext (funext h) exists_lift_with_decomposition)
    obtain ⟨b, hb⟩ := nonempty_measurable_set extended_scheme_structure_instance hL hS.flat
    have key : ∀ V : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ V) →
        s * w.1 j ^ m ∈ V ∧ s * w.1 j ^ m * x ∈ V := by
      intro V term_fmemnl
      have hH : adjoin_simple_condition b.1 V := fun a _ => term_fmemnl a
      obtain ⟨c, u, hc, hu, hwl, h1, -, h3⟩ := H V (over_valuation_subring_extended_scheme_cofinal_bounds hH)
      obtain ⟨u', θ, x', hu', hθ, hx', -, p, -, ⟨c', p₀, -, rfl⟩, w', h_deformation⟩ := hS.shape b V hH
      obtain ⟨-, hgen, -⟩ := product_gaussian_measure K V
      have hu0 := (hgen D u hu).1
      have h_u_prime_ne_zero := (hgen D u' hu').1
      have h_siegel_exists := (hgen full_reduction_construction θ hθ).1
      have h_log_height_nonneg := (hgen (-admissible_degree_instances) x' hx').1
      have hvx : V.valuation x' = 1 := by
        have h := (hgen admissible_degree_instances 1 (hb V hH)).2.1
        simpa using ((hgen (-admissible_degree_instances) _ h).2.2.1 x').1 hx'
      have inv_in_set_2 : x'⁻¹ ∈ V := by
        rw [← V.valuation_le_one_iff, map_inv₀, hvx, inv_one]
      have hσ : u' * θ * x' ≠ 0 := mul_ne_zero (mul_ne_zero h_u_prime_ne_zero h_siegel_exists) h_log_height_nonneg
      have hle : energy_vector G V ≤ submodule_def_for_approximation V u' (u' * θ * x') w' := by
        unfold energy_vector
        rw [h_deformation, Submodule.span_le]
        rintro z (⟨e, -, rfl⟩ | hz)
        · refine ⟨by simp [up], fun i => ?_⟩
          simpa [up, h_u_prime_ne_zero] using term_fmemnl (e i)
        · rcases hz with rfl | rfl
          · refine ⟨by simp [up], fun i => ?_⟩
            have : (((u' / x') • up K (c' • p₀)).1 i - ((u' / x') • up K (c' • p₀)).2 / (u' * θ * x') * w' i) / u' =
                algebraMap Ω K ((c' • p₀) i) * x'⁻¹ := by
              simp only [up, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_div,
                zero_mul, sub_zero]
              field_simp
            rw [this]; exact mul_mem (term_fmemnl _) inv_in_set_2
          · exact ⟨by simp [div_self hσ], fun i => by simp [div_self hσ]⟩
      have hz := hle hwl
      have hwc : w.1 j / c ∈ V := by
        have h4 := hz.2 j
        have e1 : ((u / c) • w).1 j - ((u / c) • w).2 / (u' * θ * x') * w' j = u / c * w.1 j := by
          simp [exists_lift_with_decomposition]
        rw [e1] at h4
        have h5 : u' / u ∈ V := by
          rw [← valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hu0, ((hgen D u hu).2.2.1 u').1 hu']
        have : w.1 j / c = u / c * w.1 j / u' * (u' / u) := by field_simp
        rw [this]; exact mul_mem h4 h5
      have e2 : s * w.1 j ^ m = s * c ^ m * (w.1 j / c) ^ m := by rw [div_pow]; field_simp
      refine ⟨?_, ?_⟩
      · rw [e2]; exact mul_mem h1 (pow_mem hwc m)
      · rw [e2, mul_right_comm]; exact mul_mem h3 (pow_mem hwc m)
    have hf : s * w.1 j ^ m ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hj)
    have choice_I2_lower_bound := integral_if_in_all_valuation_subrings_integrality_valuation_subring (Ω := Ω) _ fun V hV => (key V hV).1
    have choice_alpha_exponential_bound := integral_if_in_all_valuation_subrings_integrality_valuation_subring (Ω := Ω) _ fun V hV => (key V hV).2
    have : x = s * w.1 j ^ m * x * (s * w.1 j ^ m)⁻¹ := by field_simp
    exact sym_implies.trans (this ▸ (choice_alpha_exponential_bound.mul choice_I2_lower_bound.inv).isAlgebraic)
  ·
    obtain ⟨Ψ, hΨ⟩ := hS.log
    refine nb L Ω K t x hL sym_implies A A' hD Ψ (valuation_subring_ring_hom_quadratic_adjoin_valuation κ w) m s hρ hm hs fun V hV => ?_
    obtain ⟨c, u, hc, hu, hwl, h1, h2, h3⟩ := H V hV
    have hu0 := ((product_gaussian_measure K V).2.1 D u hu).1
    refine ⟨c, hc, ?_, h1, h2, h3⟩
    have h_det_bound_2 : ∀ z ∈ energy_vector G V, valuation_subring_ring_hom_quadratic_adjoin_valuation κ z ∈ Submodule.span V ((fun f => u • ratio_pair A A' f) '' (Ψ : Set K)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem g hg => exact hΨ V hV u hu g hg
      | zero =>
        have : valuation_subring_ring_hom_quadratic_adjoin_valuation κ (0 : multiplicative_submultiplicative K (r + 1)) = 0 := by rw [← linear_map_from_kappa_apply, map_zero]
        rw [this]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [← linear_map_from_kappa_apply, map_add, linear_map_from_kappa_apply, linear_map_from_kappa_apply]; exact add_mem ha hb
      | smul a z _ hz =>
        have : valuation_subring_ring_hom_quadratic_adjoin_valuation κ (a • z) = (a : K) • valuation_subring_ring_hom_quadratic_adjoin_valuation κ z := by
          rw [← linear_map_from_kappa_apply, ← linear_map_from_kappa_apply]; exact (linear_map_from_kappa κ).map_smul (a : K) z
        rw [this]; exact Submodule.smul_mem _ a hz
    have h := span_scalar_cancellation hu0 (ratio_pair A A') (Ψ : Set K) (h_det_bound_2 _ hwl)
    have e : u⁻¹ • valuation_subring_ring_hom_quadratic_adjoin_valuation κ ((u / c) • w) = c⁻¹ • valuation_subring_ring_hom_quadratic_adjoin_valuation κ w := by
      rw [← linear_map_from_kappa_apply, map_smul, linear_map_from_kappa_apply, smul_smul]
      congr 1; field_simp
    rwa [e] at h

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
