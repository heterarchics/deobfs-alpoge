module
public import Proofs.height_bound_assembly

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

private theorem membership_monotone_in_upper_bound {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem prime_not_divides_smaller_abs {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem main_result_placeholder_height_bound_assembly : prime_condition_prop := by
  intro univ hom loc γ Φ B _ _ _ s 𝓜 hs
  classical
  obtain ⟨g, ρ, hU⟩ := univ γ Φ B s 𝓜
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, 100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' :=
    ⟨_, (100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s).lt_two_pow_self⟩
  refine ⟨27 * g * s ^ 2 * (4 * c'), 4 * c', fun l => ?_⟩
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * c') + 4 * c',
    max (s * (l + 4 * c' + 1))
      (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)),
    Nat.succ_pos _, fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have lt_max_right := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, algebraic_closure_witness, h_alg_closure, M, hM⟩ := hU I hI (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) c hc
  obtain ⟨Q, h_log_height_nonneg_2, hq_exists, hQ⟩ :=
    loc p (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜 Φ B s g ρ l c' M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * c' + 1))
        (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, h_log_height_nonneg_2, membership_monotone_in_upper_bound hq_exists (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g ρ M hM l (2 ^ l) (27 * g * s ^ 2 * (4 * c'))
    (4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, h_has_fderiv_2, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, membership_monotone_in_upper_bound h_has_fderiv_2 hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := prime_not_divides_smaller_abs hi (lt_of_le_of_lt (hA i) lt_max_right)
    obtain ⟨R, h_has_fderiv_2, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, membership_monotone_in_upper_bound h_has_fderiv_2 hR, hF⟩
  · obtain ⟨R, h_has_fderiv_2, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, membership_monotone_in_upper_bound h_has_fderiv_2 hR, hF⟩

end bounded_height_framework.V.height_bound_assembly
