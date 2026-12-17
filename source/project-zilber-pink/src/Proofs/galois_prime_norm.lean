import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.unramified_frobenius_abelian
import Proofs.field_ramification_frobenius
import Proofs.arithmetic_frobenius_restriction

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

theorem galois_subgroup_prime_membership {K M : Type} [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a)
    (D : Subgroup Gal(M/K)) {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (h_diff_det_hyp : ¬ has_ramification_above K M p) :
    main_conclusion_under_induction K M p ∈ D ↔ ∃ P : Ideal (𝓞 (IntermediateField.fixedField D)), P.IsMaximal ∧
      Ideal.relNorm (𝓞 K) P = p := by
  set F := IntermediateField.fixedField D with h_theta_zero_linear
  constructor
  · intro hF
    obtain ⟨P', h_witness_85, h_maximal_lies_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hP' : P'.under (𝓞 K) = p := (Ideal.over_def P' p).symm
    obtain ⟨h1, -, -⟩ := abelian_frobenius_relative_norm hab D hp h_diff_det_hyp hF P' hP'
    exact ⟨P'.under (𝓞 F), Ideal.IsMaximal.under _ P', h1⟩
  · rintro ⟨P, prime_annihilator_max, h_find_spec_3⟩
    have surj_witness_2 : P.under (𝓞 K) = p := by
      have hle : p ≤ P.under (𝓞 K) := by rw [← h_find_spec_3]; exact Ideal.relNorm_le_comap (𝓞 K) P
      have kernel_nonzero : P.under (𝓞 K) ≠ ⊤ := (Ideal.IsMaximal.under (𝓞 K) P).ne_top
      exact (hp.eq_of_le kernel_nonzero hle).symm
    have : P.LiesOver p := ⟨surj_witness_2.symm⟩
    have hf : P.inertiaDeg (𝓞 K) = 1 := by
      have h := Ideal.relNorm_eq_pow_of_isMaximal P p
      rw [h_find_spec_3] at h
      have h2 := congrArg Ideal.absNorm h
      rw [map_pow] at h2
      have hp0 : p ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
      have independent_on_Z : 2 ≤ Ideal.absNorm p := by
        have a0 : Ideal.absNorm p ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.mp h)
        have a1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
        omega
      exact (Nat.pow_right_injective independent_on_Z (by simpa using h2.symm))
    obtain ⟨Q, h_q_maximal, ideal_le_lies_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
    have hQP : Q.under (𝓞 F) = P := (Ideal.over_def Q P).symm
    have h_rat_in_o : Q.under (𝓞 K) = p := by rw [← Ideal.under_under Q (B := 𝓞 F), hQP, surj_witness_2]
    have : Q.IsPrime := h_q_maximal.isPrime
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(M/F) Q
    have hτ := unramified_frobenius_is_arith_frob hab hp h_diff_det_hyp Q h_rat_in_o
    have hmem := frob_restriction_inertia_decomp Q σ hσ (main_conclusion_under_induction K M p) hτ
    rw [hQP, hf, pow_one, inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp Q h_rat_in_o, Subgroup.mem_bot,
      mul_inv_eq_one] at hmem
    rw [← hmem, ← IntermediateField.fixingSubgroup_fixedField D, ← h_theta_zero_linear,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩

end

end artin_l_frobenius

end invariant_function_structure
