module
public import Proofs.valuation_heights_kahler

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Polynomial IntermediateField

namespace prop_forall_n_implies

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem ratio_transcendental_from_nonproportionality (h_separation : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) {s₁ s₂ : K}
    (hli : LinearIndependent k ![s₁, s₂]) : Transcendental k (s₂ / s₁) := by
  intro halg
  obtain ⟨c, hc⟩ := h_separation.2 _ halg
  have hs₁ : s₁ ≠ 0 := hli.ne_zero 0
  have h := (LinearIndependent.pair_iff.mp hli) c (-1) (by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hs₁, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h.2)

theorem exists_r_mu_bound (hsmooth : basis_with_valuation_existence) (h_deformation : basis_properties_conjecture) (h_separation : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K)
    (hg : 2 ≤ kaehler_differential_rank k K) : ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ kaehler_differential_condition_heights_valuations_kahler k t s ∧ kaehler_differential_condition_heights_valuations_kahler k t (t * s) := by
  obtain ⟨t₀, ht₀, -⟩ := h_separation.1
  obtain ⟨𝓑, h_basis, h_cover_5⟩ := hsmooth k K h_separation t₀ ht₀
  obtain ⟨hli, -, -, hcard, h_card⟩ := h_deformation k K 𝓑
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by rw [← hcard h_cover_5]; omega)
  have h_lift_preserves_pair : LinearIndependent k ![𝓑.s a, 𝓑.s b] := by
    have := hli.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have hs₁ : 𝓑.s a ≠ 0 := h_lift_preserves_pair.ne_zero 0
  set t := 𝓑.s b / 𝓑.s a with ht
  have pred_trace : Transcendental k t := ratio_transcendental_from_nonproportionality h_separation h_lift_preserves_pair
  obtain ⟨𝓒, smooth_witness, set_c⟩ := hsmooth k K h_separation t pred_trace
  obtain ⟨-, -, -, -, hbij⟩ := h_deformation k K 𝓒
  obtain ⟨s, hs⟩ := hbij.2 (𝓑.s a • KaehlerDifferential.D k K t₀)
  simp only [smooth_witness] at hs
  refine ⟨t, s, pred_trace, ?_, ?_, ?_⟩
  · rintro rfl
    refine hs₁ (h_card.1 ?_)
    simp only [h_basis, ← hs, zero_smul]
  · unfold kaehler_differential_condition_heights_valuations_kahler; rw [hs, ← h_basis]; exact h_cover_5 a
  · unfold kaehler_differential_condition_heights_valuations_kahler
    rw [mul_smul, hs, smul_smul, ht, div_mul_cancel₀ _ hs₁, ← h_basis]
    exact h_cover_5 b

end prop_forall_n_implies

open prop_forall_n_implies in
theorem trivial_eventually_dominated : prop_forall_n_implies := by
  intro hsmooth h_deformation n h_smooth_arg k K _ _ _ _ h_separation hg
  obtain ⟨t, s, pred_trace, hs, hreg, h_level_bounds⟩ := exists_r_mu_bound hsmooth h_deformation h_separation hg
  obtain ⟨𝓑, h_basis, h_cover_5⟩ := hsmooth k K h_separation t pred_trace
  obtain ⟨hli, -, -, hcard, -⟩ := h_deformation k K 𝓑
  let e : Fin (kaehler_differential_rank k K) ≃ 𝓑.witt_polynomial_data_index_type := (Fintype.equivFinOfCardEq (hcard h_cover_5).symm).symm
  obtain ⟨_, G, -, height_bounds_all, total_coeff_degree, -⟩ := h_smooth_arg k K h_separation t s pred_trace hs hreg h_level_bounds (𝓑.s ∘ e)
    (hli.comp e e.injective) (fun a => h_basis ▸ h_cover_5 (e a))
  exact ⟨G, t, _, height_bounds_all, total_coeff_degree⟩

end valuation_height_bounds_4.heights_valuations_kahler
