import Mathlib
import Proofs.inertia_core_valuation
import Proofs.additive_valuation_construction
import Proofs.adic_valuation_spectrum

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.discriminant_and_local_ring_bounds

open NumberField IsDedekindDomain

theorem real_pow_eq_one_iff {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c = 1 ↔ t = 1 :=
  pow_eq_one_iff_of_nonneg ht hc.ne'

theorem real_pow_lt_one_iff_discriminant_and_local_ring_bounds {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c < 1 ↔ t < 1 :=
  pow_lt_one_iff_of_nonneg ht hc.ne'

theorem pow_le_one_iff_le_one {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c ≤ 1 ↔ t ≤ 1 :=
  pow_le_one_iff_of_nonneg ht hc.ne'

theorem valuation_power_compatibility {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (φ : E →+* L) (w : HeightOneSpectrum (𝓞 L)) (kronecker_delta_index : HeightOneSpectrum (𝓞 E)) (c : ℕ)
    (hc : 0 < c) (hwc : ∀ x : E, Core.adic_abv_on_spectrum w (φ x) = Core.adic_abv_on_spectrum kronecker_delta_index x ^ c) (p : ℕ)
    (h_submodule_pow_le : (p : 𝓞 L) ∈ w.asIdeal) : (p : 𝓞 E) ∈ kronecker_delta_index.asIdeal := by
  obtain ⟨_, _, _, analytic_coord_subalg, _, _⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds L w
  obtain ⟨_, _, _, weight_decomp_proximity, _, _⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds E kronecker_delta_index
  have h1 : Core.adic_abv_on_spectrum w ((p : ℤ) : L) < 1 := ((analytic_coord_subalg (p : ℤ)).2).mp (by simpa using h_submodule_pow_le)
  have h2 : Core.adic_abv_on_spectrum kronecker_delta_index ((p : ℤ) : E) < 1 := by
    have h3 := hwc ((p : ℤ) : E)
    rw [map_intCast] at h3
    rw [h3] at h1
    exact (real_pow_lt_one_iff_discriminant_and_local_ring_bounds (AbsoluteValue.nonneg _ _) hc).1 h1
  simpa using ((weight_decomp_proximity (p : ℤ)).2).mpr h2

theorem discr_prime_dichotomy : ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L]
    [NumberField L] [IsGalois ℚ L] (ι : F →+* L),
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (adjoin_singleton_over_rat lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (finite_index_full_lattice ι τ)),
          (p : 𝓞 (finite_index_full_lattice ι τ)) ∈ w.asIdeal ∧ approx_mod_integer w (finite_index_full_lattice.left ι τ lam) (finite_index_full_lattice.right ι τ lam) ∧
          ∀ a : F, Core.adic_abv_on_spectrum w (finite_index_full_lattice.left ι τ a) ≤ 1 →
            Core.adic_abv_on_spectrum w (finite_index_full_lattice.right ι τ a - finite_index_full_lattice.left ι τ a) < 1) := by
  intro F _ _ lam L _ _ _ ι p hp hp2 hdvd
  rcases elliptic_torsion_conjecture.F.prime_discriminant_height_or_galois F lam L ι p hp hp2 hdvd with ⟨v, h_selector_def, ratio_le_sum_cross⟩ | ⟨s, hs, w, h_submodule_pow_le, hcong, opaque_X_property_from_group_data⟩
  · left
    obtain ⟨kronecker_delta_index, c, hc, hwc⟩ := elliptic_torsion_conjecture.G.dual_valuation_lifting_height_bounds_and_derivations F L ι v
    obtain ⟨spectrum_map_composition, _, _, _, h_height_valuation_2, _⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds F kronecker_delta_index
    have hp0 := valuation_power_compatibility ι v kronecker_delta_index c hc hwc p h_selector_def
    refine ⟨kronecker_delta_index, hp0, ?_, ?_⟩
    · by_contra hno
      simp only [not_or, not_not] at hno
      have e1 : Core.adic_abv_on_spectrum kronecker_delta_index lam = 1 := (spectrum_map_composition lam).2 hno.1
      have e2 : Core.adic_abv_on_spectrum kronecker_delta_index (1 - lam) = 1 := (spectrum_map_composition _).2 hno.2
      rcases ratio_le_sum_cross with h | h
      · exact h (by rw [hwc, e1, one_pow])
      · exact h (by rw [← map_one ι, ← map_sub, hwc, e2, one_pow])
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (h_height_valuation_2 p hp hp0).1
  · right
    set τ : F →+* L := (s : L →+* L).comp ι with hτ
    refine ⟨τ, hs, ?_⟩
    obtain ⟨kronecker_delta_index, c, hc, hwc⟩ := elliptic_torsion_conjecture.G.dual_valuation_lifting_height_bounds_and_derivations (finite_index_full_lattice ι τ) L (algebraMap (finite_index_full_lattice ι τ) L) w
    have hl : ∀ a : F, algebraMap (finite_index_full_lattice ι τ) L (finite_index_full_lattice.left ι τ a) = ι a := fun _ => rfl
    have hr : ∀ a : F, algebraMap (finite_index_full_lattice ι τ) L (finite_index_full_lattice.right ι τ a) = s (ι a) := fun _ => rfl
    have hnn : ∀ y : finite_index_full_lattice ι τ, 0 ≤ Core.adic_abv_on_spectrum kronecker_delta_index y := fun _ => AbsoluteValue.nonneg _ _
    have hdiff : ∀ a : F, algebraMap (finite_index_full_lattice ι τ) L (finite_index_full_lattice.right ι τ a - finite_index_full_lattice.left ι τ a) = s (ι a) - ι a :=
      fun a => by rw [map_sub, hl, hr]
    refine ⟨kronecker_delta_index, valuation_power_compatibility _ w kronecker_delta_index c hc hwc p h_submodule_pow_le, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have h := hcong.1
      rw [show (2 : L) = algebraMap (finite_index_full_lattice ι τ) L 2 from (map_ofNat _ 2).symm, hwc] at h
      exact (real_pow_eq_one_iff (hnn _) hc).1 h
    · have h := hcong.2.1
      rw [← hl, hwc] at h
      exact (real_pow_eq_one_iff (hnn _) hc).1 h
    · have h := hcong.2.2.1
      rw [← hl, ← map_one (algebraMap (finite_index_full_lattice ι τ) L), ← map_sub, hwc] at h
      exact (real_pow_eq_one_iff (hnn _) hc).1 h
    · have h := hcong.2.2.2
      rw [← hdiff, hwc] at h
      exact (real_pow_lt_one_iff_discriminant_and_local_ring_bounds (hnn _) hc).1 h
    · intro a ha
      have h1 : Core.adic_abv_on_spectrum w (ι a) ≤ 1 := by
        rw [← hl, hwc]
        exact (pow_le_one_iff_le_one (hnn _) hc).2 ha
      have h2 := opaque_X_property_from_group_data (ι a) h1
      rw [← hdiff, hwc] at h2
      exact (real_pow_lt_one_iff_discriminant_and_local_ring_bounds (hnn _) hc).1 h2

end elliptic_torsion_conjecture.F.discriminant_and_local_ring_bounds
