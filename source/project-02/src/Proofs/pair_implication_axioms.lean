import Proofs.injective_finite_family

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open IntermediateField Module pair_valuation_extension_galois
open scoped NNReal

theorem pair_implication_from_axioms : pair_implication_galois_bound := by
  intro _ hA L Ω _ _ _ t hB N
  have hM := hA.mean L Ω t hB
  have hI := hM.integral_axioms_2
  refine ⟨fun σ hσ => twisted_valuation_is_valuation hB hM N σ hσ, fun h1 => ?_, fun h1 => ?_⟩
  · have hN : N.1 = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
    have h0 : (fun b : ring_hom_data L t => 1 - b.stdBasis_x N) = 0 :=
      funext fun b => by rw [valuation_extension_trivial_is_one hB hM N hN b]; simp
    rw [finite_intermediate_fields.defect_value, h0, hI.zero_2]
    norm_num
  classical
  have := field_extension_is_torsion_free (L := L) (t := t)
  have := normal_form hB
  have := hB.alg
  have := hB.closed
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have := N.2
  have hnc : Nat.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed _ _ Ω, Field.finSepDegree_eq_finrank_of_isSeparable]
  have : Finite (N.1 →ₐ[L⟮t⟯] Ω) :=
    Nat.finite_of_card_ne_zero (by rw [hnc]; exact Module.finrank_pos.ne')
  let _ : Fintype (N.1 →ₐ[L⟮t⟯] Ω) := Fintype.ofFinite _
  have hcard : Fintype.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [Fintype.card_eq_nat_card, hnc]
  let lift : (N.1 →ₐ[L⟮t⟯] Ω) → (Ω ≃ₐ[L⟮t⟯] Ω) := fun τ =>
    AlgEquiv.ofBijective (τ.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _)
  have hlift : ∀ τ (c : N.1), lift τ c = τ c := fun τ c => by
    have h := τ.liftNormal_commutes Ω c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  let incl : N.1 →ₐ[L⟮t⟯] Ω := N.1.val
  let T := (Finset.univ : Finset (N.1 →ₐ[L⟮t⟯] Ω)).erase incl
  have norm_bound_exp : ∀ τ ∈ T, ∃ c ∈ N.1, lift τ c ≠ c := by
    intro τ hτ
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact (Finset.mem_erase.1 hτ).1 (AlgHom.ext fun c => (hlift τ c).symm.trans (h c c.2))
  have h_valuation_prop_3 : ∀ τ ∈ T, finite_dg_structure (galois_invariant_weight N (lift τ)) := fun τ hτ => twisted_valuation_is_valuation hB hM N _ (norm_bound_exp τ hτ)
  let S : ring_hom_data L t → Finset (N.1 →ₐ[L⟮t⟯] Ω) := fun b =>
    Finset.univ.filter fun τ => ∀ c : N.1, b.1 (τ c) = b.1 c
  have injective_mod_p : ∀ τ b, galois_invariant_weight N (lift τ) b = if τ ∈ S b then b.stdBasis_x N else 0 := by
    intro τ b
    have key : (∀ c ∈ N.1, b.1 (lift τ c) = b.1 c) ↔ τ ∈ S b := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h c => by rw [← hlift]; exact h c c.2, fun h c hc => by
        have := h ⟨c, hc⟩
        rwa [← hlift] at this⟩
    by_cases h : τ ∈ S b
    · rw [galois_action_on_valuation_invariant N _ (key.2 h)]
      simp [h]
    · rw [galois_action_on_valuation_noninvariant_gives_zero N _ (mt key.1 h)]
      simp [h]
  have h_sum_eq_3 : ∀ b, ∑ τ ∈ T, galois_invariant_weight N (lift τ) b = ((S b).card - 1 : ℝ) * b.stdBasis_x N := by
    intro b
    have opaque_X_property_from_group_data : incl ∈ S b := by simp [S, incl]
    simp only [injective_mod_p]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : T.filter (· ∈ S b) = (S b).erase incl := by
      ext τ
      simp [T, and_comm]
    rw [this, Finset.card_erase_of_mem opaque_X_property_from_group_data, Nat.cast_sub (Finset.card_pos.2 ⟨incl, opaque_X_property_from_group_data⟩)]
    simp
  have h_point_eq : ∀ b, 1 - b.stdBasis_x N ≤ ∑ τ ∈ T, galois_invariant_weight N (lift τ) b := by
    intro b
    obtain ⟨m, f, hf, hk, h1⟩ := derivation_pair_finite_exceptions hB hM N b
    have h_mem_filter_5 : m ≤ (S b).card := by
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S b)
        (fun j _ => by simp [S, hk j]) (fun i _ j _ h => hf h)
      simpa using this
    have hu := (hM.pair_AD_satisfies N b).1
    rw [h_sum_eq_3 b]
    have : (m : ℝ) * b.stdBasis_x N ≤ (S b).card * b.stdBasis_x N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_filter_5) hu.le
    linarith
  obtain ⟨hψ, h_sieve_weight⟩ := hI.growth_bound_finset_sum hM.both T (fun τ => galois_invariant_weight N (lift τ)) h_valuation_prop_3
  have hφ : finite_dg_structure fun b : ring_hom_data L t => 1 - b.stdBasis_x N := by
    refine ⟨⟨N, fun b b' h => by show 1 - b.stdBasis_x N = 1 - b'.stdBasis_x N; rw [equiv_val_eq N h]⟩, ?_⟩
    obtain ⟨a, ha, hp⟩ := finite_conjunction_preserves_condition hM T (fun τ b => galois_invariant_weight N (lift τ) b = 0)
      fun τ hτ => twisted_valuation_vanishes_on_nonfixed hM N _ (norm_bound_exp τ hτ)
    refine ⟨a, ha, fun b hb => ?_⟩
    have h0 : ∑ τ ∈ T, galois_invariant_weight N (lift τ) b = 0 := Finset.sum_eq_zero (hp b hb)
    have := h_point_eq b
    have := valuation_extension_bounded_by_one N b
    linarith
  have hle : N.defect_value + 2 ≤ ∑ τ ∈ T, step_mean (galois_invariant_weight N (lift τ)) := by
    rw [← h_sieve_weight, finite_intermediate_fields.defect_value, sub_add_cancel]
    exact hI.mono hM.both hφ hψ fun b => by rw [Finset.sum_apply]; exact h_point_eq b
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have := Module.finrank_pos (R := L⟮t⟯) (M := N.1)
    omega
  obtain ⟨τ₀, h_tau0_nonneg, hmax⟩ := T.exists_max_image (fun τ => step_mean (galois_invariant_weight N (lift τ))) hT
  have h0 : 0 ≤ step_mean (galois_invariant_weight N (lift τ₀)) :=
    hI.nonneg _ (h_valuation_prop_3 τ₀ h_tau0_nonneg) fun b => pair_valuation_nonneg hM N _ b
  have h_continuous_4 : (T.card : ℝ) ≤ finrank L⟮t⟯ N.1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    exact_mod_cast Nat.sub_le _ _
  refine ⟨lift τ₀, norm_bound_exp τ₀ h_tau0_nonneg, ?_⟩
  calc N.defect_value + 2 ≤ ∑ τ ∈ T, step_mean (galois_invariant_weight N (lift τ)) := hle
    _ ≤ T.card • step_mean (galois_invariant_weight N (lift τ₀)) := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = T.card * step_mean (galois_invariant_weight N (lift τ₀)) := nsmul_eq_mul _ _
    _ ≤ finrank L⟮t⟯ N.1 * step_mean (galois_invariant_weight N (lift τ₀)) := mul_le_mul_of_nonneg_right h_continuous_4 h0

end bounded_height_framework.reduced_basis_valuation.Pair
