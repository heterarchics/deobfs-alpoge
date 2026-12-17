import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.artin_l_function_characters
import Proofs.dedekind_zeta_series
import Proofs.split_primes_equal_norm
import Proofs.height_one_spectrum_bound
import Proofs.ramification_different_ideal
import Proofs.frobenius_uniqueness

namespace invariant_function_structure
namespace smooth_sum_bound_property

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem nontrivial_character_not_vanishing_artin_l_function_frobenius (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {ψ : Gal(L/K) →* ℂˣ} (hψ : ψ ≠ 1) : ¬ (choose_artin_l_function hr ψ).is_trivial := by
  classical
  intro hP
  set N : Subgroup Gal(L/K) := ψ.ker with hN
  set M : IntermediateField K L := IntermediateField.fixedField N with hM
  have hfix : M.fixingSubgroup = N := IntermediateField.fixingSubgroup_fixedField N
  have hspec := (hr K L ψ).choose_spec.1
  set S : Finset (HeightOneSpectrum (𝓞 K)) := (ramified_primes_finite_artin_l_function_frobenius (K := K) (L := L)).toFinset with hS
  have hsplit : ∀ v ∈ ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ),
      (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal := by
    intro v boolean_component_weight
    have hv' : v ∉ ramified_primes_set K L := fun h => boolean_component_weight (Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr h))
    obtain ⟨Q, h_witness_exists_2, h_q_exists_5, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
        Q.inertia Gal(L/K) = ⊥ := by
      by_contra hcon
      apply hv'
      show ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥
      intro Q h_witness_exists_2 h_q_exists_5 hI
      exact hcon ⟨Q, h_witness_exists_2, h_q_exists_5, hI⟩
    have := h_witness_exists_2
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have hc := hspec Q σ hσ
    have cubic_diophantine_bound_for_helper_fn : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 := by
      intro g hg
      rw [hI] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_of_eq_true _ _ (eq_true cubic_diophantine_bound_for_helper_fn), h_q_exists_5] at hc
    have kernel_nonzero_2 : (choose_artin_l_function hr ψ).toFun v.asIdeal ≠ 0 := by
      change (hr K L ψ).choose.toFun v.asIdeal ≠ 0
      rw [hc]
      exact Units.ne_zero _
    have hcop : IsCoprime v.asIdeal (choose_artin_l_function hr ψ).modulus := by
      by_contra h
      exact kernel_nonzero_2 (((choose_artin_l_function hr ψ).eq_zero_iff v.asIdeal v.ne_bot).mpr h)
    have h1 := hP v.asIdeal v.ne_bot hcop
    have h_scale_result : σ ∈ N := by
      rw [hN, MonoidHom.mem_ker]
      apply Units.ext
      change ((ψ σ : ℂˣ) : ℂ) = 1
      rw [← hc]
      exact h1
    have hD : MulAction.stabilizer Gal(L/K) Q ≤ M.fixingSubgroup := by
      rw [frob_stabilizer_is_zpowers hI hσ, hfix]
      exact (Subgroup.zpowers_le).mpr h_scale_result
    exact split_primes_equal_norm hab M Q v.asIdeal h_q_exists_5 hD
  have total_coeff_degree : Module.finrank K M = 1 := by
    apply counting_inequality_implies_trivial_extension K M S
    intro n
    have hsum := height_one_spectrum_log_sum_bound K M ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ) hsplit n
    refine le_trans (le_of_eq ?_) hsum
    congr 1
    set f : HeightOneSpectrum (𝓞 K) → ℝ := fun v => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 with hf
    have hfin : (Function.support f).Finite := by
      refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
        (fun a _ b _ h => HeightOneSpectrum.ext h)).subset ?_
      intro v boolean_component_weight
      rw [Function.mem_support] at boolean_component_weight
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero boolean_component_weight
      show Ideal.absNorm v.asIdeal ≤ n
      split_ifs at hk' with h
      · by_cases h0 : Ideal.absNorm v.asIdeal = 0
        · exact absurd (by rw [h0]; simp) hk'
        · rw [← h]
          have from_membership := (Finset.mem_Icc.mp hk).1
          exact le_self_pow (Nat.one_le_iff_ne_zero.mpr h0) (by omega)
      · exact absurd rfl hk'
    show (∑ᶠ v, f v) - ∑ v ∈ S, f v = ∑ᶠ v ∈ (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ, f v
    rw [← finsum_mem_univ, ← finsum_mem_inter_add_sdiff' (t := (S : Set (HeightOneSpectrum (𝓞 K))))
      (by simpa using hfin), Set.univ_inter, finsum_mem_coe_finset, ← Set.compl_eq_univ_sdiff]
    ring
  have hbot : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp total_coeff_degree
  have htop : N = ⊤ := by rw [← hfix, hbot, IntermediateField.fixingSubgroup_bot]
  apply hψ
  refine MonoidHom.ext fun g => ?_
  rw [MonoidHom.one_apply]
  have hg : g ∈ N := htop ▸ Subgroup.mem_top g
  exact MonoidHom.mem_ker.mp hg

end

end smooth_sum_bound_property
end invariant_function_structure
