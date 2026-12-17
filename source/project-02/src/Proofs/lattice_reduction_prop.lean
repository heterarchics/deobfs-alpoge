import Proofs.pushforward_finsupp
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem prop_i_holds_lattice_reduction_core : prop_i_lattice_reduction_core := by
  intro cl ad convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 L Ω F _ _ _ _ _ _ t ht hg X b S M hM
  refine ⟨fun c => ⟨(ad.mean L Ω t ht).residue b c, fun ⟨_, h⟩ => h.le⟩, fun _ _ _ => witt_congruence_pair.unique_2,
    fun _ _ _ _ h h' => ⟨h.add h', h.mul h'⟩, fun _ _ _ _ => valuation_smul_module hM, fun i f g n hf hg => ?_,
    fun i _ s f h => (hM.tocompatible_valuation_axioms.red_sum_integral s f h).symm, fun β n q => ?_, push_additive M, push_single_formula M, fun D₀ => ?_⟩
  · rw [hM.cast_zmod_mul i _ _ hf (by simp [hg]), hM.tocompatible_valuation_axioms.valuation_pow_unit hg]
  · obtain ⟨h1, -, h0⟩ := convolution_shift_identity_witt_vector_measure.vertex L Ω F t ht X b S M hM.pre β.1
    have h2 := (h1 _ (hM.par β).1.2.1 fun c hc => by
      have := (hM.par β).2.1
      by_cases c0 : c = 0
      · simp [hc, c0, β.2.valuation_alt_zero_maps_to_zero] at this
      · simp [hc, cl.trivial_on_base L _ β.2 c c0] at this).2
    have h3 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) = 1 := by
      rw [map_div₀, h2, div_self (by simpa using h0)]
    have h4 : q / X.D (M.par β) ^ n = q / X.D (M.z β.1) ^ n / (X.D (M.par β) / X.D (M.z β.1)) ^ n := by
      rw [div_zpow, div_div_div_cancel_right₀ (zpow_ne_zero _ h0)]
    have h5 := (instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).1 β.1 _ (hM.par β).1.2.1
    rw [reduction_problem_data.scaled_reduction, zpow_one] at h5
    rw [h4]
    refine ⟨by rw [map_div₀, map_zpow₀, h3, one_zpow, div_one, reduction_problem_data.minimal_bound_implies_main], fun hq => ?_⟩
    rw [hM.tocompatible_valuation_axioms.red_div hq (by rw [map_zpow₀, h3, one_zpow]), hM.tocompatible_valuation_axioms.valuation_pow_unit h3, h5]
    rfl
  · have : ∀ i, ∃ x, (M.sp x).1 = i ∧ M.sp x ∉ S.count_in_N ∧ x ∉ D₀ := fun i => by
      obtain ⟨P, hP, hP'⟩ := (S.non_ramified_polynomials_infinite cl.infinitely_many_valuations_2 i).exists_notMem_finite
        ((D₀.image M.sp).finite_toSet.preimage (sigma_mk_injective (β := fun i => valuation_subring_data_reduced_basis_valuation L (S.K i)) (i := i)).injOn)
      obtain ⟨x, hx⟩ := hM.is_match_at ⟨i, P⟩
      have hx : M.sp x = ⟨i, P⟩ := hx.elim id fun h => h.trans (S.not_mem_ramification_iff_fixed.1 hP)
      exact ⟨x, by rw [hx], hx ▸ hP, fun h => hP' (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, h, hx⟩))⟩
    choose y h1 h2 h3 using this
    refine ⟨Finset.univ.image y, ⟨?_, by simpa using h2, fun i => ⟨y i, by simp, h1 i⟩⟩,
      Finset.disjoint_right.2 (by simpa using h3)⟩
    intro x hx x' hx' h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx'
    rw [← h1 i, h, h1 j]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
