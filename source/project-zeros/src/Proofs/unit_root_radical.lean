import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.congruence_unit_subgroup

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem unit_root_in_radical (S : Finset (Ideal (𝓞 K))) {n : ℕ} (hn : 0 < n) (β : Kˣ)
    (h : β ^ n ∈ artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S) : β ∈ artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S := by
  classical
  unfold artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup at h ⊢
  simp only [Subgroup.mem_iInf] at h ⊢
  intro q hq
  have q_in_set := h q hq
  obtain ⟨hqm, -⟩ := hq
  have kernel_nonzero_2 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hqm (RingOfIntegers.not_isField K)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨q, hqm.isPrime, kernel_nonzero_2⟩
  have h_val_pos : v.asIdeal = q := rfl
  have : q.IsPrime := hqm.isPrime
  rw [artin_l_frobenius.congruence_subgroups_units.unit_membership_in_congruence_subgroup] at q_in_set ⊢
  obtain ⟨x, y, hx, hy, he, -⟩ := q_in_set
  have hvx : v.valuation K (algebraMap (𝓞 K) K x) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hx
  have hvy : v.valuation K (algebraMap (𝓞 K) K y) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 hy
  have house_pow_le_pow_house : v.valuation K (β : K) ^ n = 1 := by
    have := congrArg (v.valuation K) he
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow] at this
    have hx' : v.valuation K (x : K) = 1 := hvx
    have hy' : v.valuation K (y : K) = 1 := hvy
    rw [hx', hy', mul_one] at this
    exact this
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hv1 : v.valuation K (β : K) = 1 := by
    rcases lt_trichotomy (v.valuation K (β : K)) 1 with hlt | heq | hgt
    · exfalso
      have := pow_lt_one₀ zero_le hlt quadratic_form_real_part_nonnegativity
      rw [house_pow_le_pow_house] at this
      exact lt_irrefl _ this
    · exact heq
    · exfalso
      have := one_lt_pow₀ hgt quadratic_form_real_part_nonnegativity
      rw [house_pow_le_pow_house] at this
      exact lt_irrefl _ this
  obtain ⟨a, d, block_sign_matrix⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v (β : K) hv1.le
  have h_forall_k_j : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).2 d.2
  have hav : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [← block_sign_matrix, map_mul, hv1, h_forall_k_j, mul_one]
  have ha : a ∉ q :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (v := v)).1 hav
  refine ⟨a, d, ha, d.2, block_sign_matrix, ?_⟩
  simp

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
