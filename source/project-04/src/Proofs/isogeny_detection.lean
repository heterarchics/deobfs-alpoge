module
public import Proofs.adjugate_trace_zmod
public import Proofs.modular_relation_rank_one

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem isogeny_detection_via_adjugate_trace (hLP : galois_descent_bound_j_invariant_torsion_2) (adjoin_le_sup : anti_commuting_matrix_cover) {B : ℕ → ℕ}
    (hB : add_order_bound_j_invariant_torsion B) {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : Frame W p L) (hW : good_reduction_condition_j_invariant_torsion W p)
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (factorial_smul_divided_power : 6 * d < p) (d_pow_d_pos : 1000 * B (60 * d ^ 2) < p)
    {a b : F →+* L} (hab : a ≠ b) :
    ∃ (Ψ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) (M : ℕ), 0 < M ∧ M ≤ p ^ 2 ∧
      Ψ.card ≤ 6 * d ^ 2 + 2 ∧ (∀ ψ ∈ Ψ, ψ.det ≠ 0 ∧ modular_matrix_vanishing ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valuation_log_at w (6 * p * M : L) = 0 →
        0 ≤ valuation_log_at w (a (j_invariant_variant W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ, ((f.S s a).adjugate * ψ).trace = 0 := by
  have hp2 : p ≠ 2 := by omega
  have p_ge_five : 5 ≤ p := by omega
  have h_bad_prime : ∀ (s : L ≃ₐ[ℚ] L) (c : F →+* L), (f.S s c).det ≠ 0 := by
    intro s c h
    have h1 := f.det s c
    rw [h, ZMod.val_zero, pow_zero] at h1
    have h2 : f.ζ = 1 := s.injective (h1.trans (map_one s).symm)
    have h3 := f.root
    rw [h2, IsPrimitiveRoot.one_left_iff] at h3
    exact (Fact.out : p.Prime).one_lt.ne' h3
  have h_intro_17 : ∀ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b →
      f.S s a * f.J a = f.J b * f.S s a ∨ f.S s a * f.J a = -(f.J b * f.S s a) := by
    intro s hs
    have h := f.sj_comm_or s a
    rwa [hs] at h
  have a_sq_le_j : (f.J a).det ≠ 0 := zmodp_matrix_nonsingular_det (f.conjunction_of_three_properties_weierstrass_torsion_effective_bo a)
  obtain ⟨⟨K, h_det_nonzero_3, hK⟩, Φ, h_card_le_pow, hΦ, torsion_bound⟩ := adjoin_le_sup p (f.J a) d (f.conjunction_of_three_properties_weierstrass_torsion_effective_bo a) p_ge_five factorial_smul_divided_power
  by_cases hl : ∃ X, perm_preserves_agreement_sets X (f.τ a) (f.τ b)
  · obtain ⟨X₀, Y, M, hY, h_x_nonneg, det_is_unit, h_anti_commute, omega1_relation, hMp, opaque_X_property_from_group_data⟩ :=
      hLP B hB F W p d L f a b hW hd hp d_pow_d_pos hab hl
    refine ⟨Φ.image (Y * ·), M, omega1_relation, hMp, (Finset.card_image_le).trans h_card_le_pow, ?_, ?_⟩
    · intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      refine ⟨?_, ?_⟩
      · rw [det_mul]
        exact mul_ne_zero det_is_unit (hΦ φ hφ).1
      · rw [hY] at det_is_unit ⊢
        exact rank_one_implies_modular_relation h_x_nonneg det_is_unit (hΦ φ hφ).2.1 (hΦ φ hφ).2.2
    · intro w s hw hj hs hsab
      obtain ⟨h_property_2, m, hm1, h_half_dim, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := opaque_X_property_from_group_data w s hw hj hs hsab
      have h_adj_det_ne_zero : (Y.adjugate * f.S s a).det ≠ 0 := by
        rw [det_mul, det_adjugate]
        exact mul_ne_zero (pow_ne_zero _ det_is_unit) (h_bad_prime s a)
      obtain ⟨φ, hφ, pred_trace⟩ := torsion_bound (Y.adjugate * f.S s a) m h_adj_det_ne_zero
        (adjugate_intertwining_composition det_is_unit h_anti_commute (h_intro_17 s hsab)) h_property_2 hm1 h_half_dim eval2_homogeneous_scaling_compatible_embedding_lifting
      exact ⟨Y * φ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩, by rw [adjugate_trace_cyclic_identity, pred_trace]⟩
  · have hnc : ∀ X, ¬ perm_preserves_agreement_sets X (f.τ a) (f.τ b) := fun X hX => hl ⟨X, hX⟩
    have h2 : 2 ≤ 6 * d ^ 2 + 2 := Nat.le_add_left 2 _
    have hM : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    by_cases hs₀ : ∃ s₀ : L ≃ₐ[ℚ] L, (s₀ : L →+* L).comp a = b
    · obtain ⟨s₀, hs₀⟩ := hs₀
      refine ⟨{f.S s₀ a, f.S s₀ a * K}, 1, one_pos, hM, Finset.card_le_two.trans h2, ?_, ?_⟩
      · intro ψ hψ
        refine ⟨?_, no_relation_implies_modular_relation ψ hnc⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact h_bad_prime s₀ a
        · rw [Finset.mem_singleton.mp hψ, det_mul]
          exact mul_ne_zero (h_bad_prime s₀ a) h_det_nonzero_3
      · intro w s _ _ _ hsab
        rcases adjugate_trace_zero_or_with_anti_commutation hp2 a_sq_le_j hK (h_bad_prime s a) (h_intro_17 s hsab) (h_intro_17 s₀ hs₀)
          with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
    · refine ⟨∅, 1, one_pos, hM, by simp, by simp, ?_⟩
      intro w s _ _ _ hsab
      exact absurd ⟨s, hsab⟩ hs₀

end valuation_height_bounds_4.entropy_structure
