module
public import Proofs.derivation_valuation_transcendence_2
public import Proofs.transcendental_valuation_trdeg
public import Proofs.kaehler_differential_valuation_2
public import Proofs.valuation_transcendental_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
namespace derivations_and_valuation_subrings

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem derivation_unit_implies_transcendental (hK : valuation_height_bounds_3.heights_valuations_kahler.transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) {D : Derivation k K K} {t : K}
    (ht : D t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hK.2 t halg
  rw [← hc, Derivation.map_algebraMap] at ht
  exact zero_ne_one ht

theorem derivation_of_transcendental_element [CharZero k] (hK : intermediate_field_condition k K) {w : K} (hw : Transcendental k w)
    (D : Derivation k K K) (u : K) : D u = kaehler_differential_ratio_valuation_transcendence_main k K w u * D w := by
  have := valuation_linear_independence_2.adjoin_transcendental_finite_dimensional hK w hw
  obtain ⟨kernel_nonzero, -⟩ := irreducible_polynomial_valuation_ratio.kaehler_differential_generator hw
  have h := congrArg D.liftKaehlerDifferential (irreducible_polynomial_valuation_ratio.kaehler_differential_proportional hw kernel_nonzero u)
  simpa [Derivation.liftKaehlerDifferential_comp_D] using h

theorem inverse_of_small_valuation_in_subring {V : ValuationSubring K} {x : K} (hx : V.valuation x < 1) : (1 + x)⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, Valuation.map_one_add_of_lt _ hx, inv_one]

end derivations_and_valuation_subrings

open derivations_and_valuation_subrings in
theorem kaehler_differential_valuation_implication : derivations_and_valuation_subrings := by
  intro hU h_mem_ideal_3 factorization_eq hCF k K _ _ _ _ hK D t h_diff_det_2 A _ s hs V hV
  have hCK := hCF k K hK
  have ht : Transcendental k t := derivation_unit_implies_transcendental hK h_diff_det_2
  have hfin := valuation_linear_independence_2.adjoin_transcendental_finite_dimensional hCK t ht
  by_cases hx : ∃ x : K, x ∉ V
  · obtain ⟨π, hπ⟩ := hU k K t ht hfin V hV hx
    have pi_t_ne_zero := transcendental_degree_one_fundamentals.uniformizer_transcendental_transcendental_degree_one_fundamentals hV hπ
    have h_val_bound_4 : D π ≠ 0 := by
      intro h0
      have h := derivation_of_transcendental_element hCK pi_t_ne_zero D t
      rw [h0, mul_zero, h_diff_det_2] at h
      exact one_ne_zero h
    have hu : D (1 + π) = D π := by simp
    have hlt : V.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, V.one_mem, (mul_one π).symm⟩
    have c_in_span : ∀ a, s a / D π ∈ V := by
      intro a
      have hreg : mem_kahler_span_of_valuation_subring k K V (s a • KaehlerDifferential.D k K t) :=
        (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hs a) V) hV
      have h := (factorization_eq h_mem_ideal_3 k K t ht hfin V π hV hπ (s a)).1 hreg
      rwa [derivation_of_transcendental_element hCK ht D π, h_diff_det_2, mul_one]
    obtain ⟨c, c_in_span, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ : ∃ c : A → K, (∀ a, c a ∈ V) ∧ ∀ a, s a = c a * D π :=
      ⟨fun a => s a / D π, c_in_span, fun a => (div_mul_cancel₀ _ h_val_bound_4).symm⟩
    refine ⟨1 + π, V.add_mem _ _ V.one_mem hπ.1, inverse_of_small_valuation_in_subring hlt, hu ▸ h_val_bound_4, fun a => ?_, ?_⟩
    · rw [hu, eval2_homogeneous_scaling_compatible_embedding_lifting a, mul_div_cancel_right₀ _ h_val_bound_4]
      exact c_in_span a
    · intro a b
      have he : ∀ a, kaehler_differential_ratio_valuation_transcendence_main k K π (c a) ∈ V := fun a => h_mem_ideal_3 k K t ht hfin V π hV hπ (c a) (c_in_span a)
      have hW : s a * D (s b) - s b * D (s a) =
          D π ^ 3 * (c a * kaehler_differential_ratio_valuation_transcendence_main k K π (c b) - c b * kaehler_differential_ratio_valuation_transcendence_main k K π (c a)) := by
        simp only [eval2_homogeneous_scaling_compatible_embedding_lifting, Derivation.leibniz, smul_eq_mul, derivation_of_transcendental_element hCK pi_t_ne_zero D (c a),
          derivation_of_transcendental_element hCK pi_t_ne_zero D (c b)]
        ring
      rw [hu, hW, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_val_bound_4)]
      exact V.sub_mem (V.mul_mem _ _ (c_in_span a) (he b)) (V.mul_mem _ _ (c_in_span b) (he a))
  · push Not at hx
    exact ⟨t, hx t, hx _, by rw [h_diff_det_2]; exact one_ne_zero, fun _ => hx _, fun _ _ => hx _⟩

end bounded_height_framework.valuation_transcendence_main
