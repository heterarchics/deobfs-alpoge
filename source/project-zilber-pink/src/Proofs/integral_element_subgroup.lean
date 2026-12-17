import Mathlib
import Proofs.adic_filtration_units
import Proofs.valuation_lattice_bounds_3
import Proofs.congruence_norm_subgroups
import Proofs.congruence_unit_subgroup
import Proofs.galois_denominator_clearing
import Proofs.ideal_power_containment_4
import Proofs.valuation_basis_bounds

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem integral_element_subgroup_construction (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (hint : IsIntegral ℤ α) (c : ℕ) (h1 : (1 : (v.adicCompletion K ⊗[K] M)) ∈ energy_vector K M v α (-(c : ℤ)))
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ energy_vector K M v α i → y ∈ energy_vector K M v α j →
      x * y ∈ energy_vector K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) :
    let W : Subgroup Mˣ := (period_range_submodule K M v α j).comap
      (Units.map (Algebra.TensorProduct.includeRight : M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom)
    (∀ σ : Gal(M/K), ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W) ∧
    (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → W ≤ congruence_unit_subgroup M Q 0) ∧
    ∃ k : ℕ, (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal), congruence_unit_subgroup M Q k) ≤ W := by
  intro W
  classical
  obtain ⟨B, hB, h_valuation_char⟩ := adic_tensor_basis_and_valuation_characterization (v := v) α hα
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b : Module.Basis Gal(M/K) K M := basisOfLinearIndependentOfCardEqFinrank hα hcard
  have hb : ∀ τ, b τ = τ α := fun τ => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hypothesis_name : ∀ (m : M) τ, B.repr ((1 : v.adicCompletion K) ⊗ₜ[K] m) τ =
      algebraMap K (v.adicCompletion K) (b.repr m τ) := by
    intro m τ
    have hsum : (1 : v.adicCompletion K) ⊗ₜ[K] m =
        ∑ σ, algebraMap K (v.adicCompletion K) (b.repr m σ) • B σ := by
      conv_lhs => rw [← b.sum_repr m]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hB σ, TensorProduct.tmul_smul, algebraMap_smul, hb σ]
    rw [hsum, B.repr_sum_self]
  have complex_sign_to_zmod2 : ∀ a : K, Valued.v (algebraMap K (v.adicCompletion K) a) = v.valuation K a := fun a =>
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v a
  have hmem : ∀ (m : M) (i : ℤ), (1 : v.adicCompletion K) ⊗ₜ[K] m ∈ energy_vector K M v α i ↔
      ∀ τ, v.valuation K (b.repr m τ) ≤ to_with_zero_multiplicative_neg i := by
    intro m i
    rw [h_valuation_char]
    simp only [hypothesis_name, complex_sign_to_zmod2]
  have hWl : ∀ y : Mˣ, y ∈ W ↔ (1 : v.adicCompletion K) ⊗ₜ[K] ((y : M) - 1) ∈ energy_vector K M v α j := by
    intro y
    change Units.map _ y ∈ period_range_submodule K M v α j ↔ _
    rw [unit_iff_minus_one_in_filtration α hα c hmul j hj]
    simp only [Units.coe_map, MonoidHom.coe_coe, AlgHom.coe_toMonoidHom,
      Algebra.TensorProduct.includeRight_apply]
    rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def]
    rfl
  have hW : ∀ y : Mˣ, y ∈ W ↔ ∀ τ, v.valuation K (b.repr ((y : M) - 1) τ) ≤ to_with_zero_multiplicative_neg j := by
    intro y
    rw [hWl, hmem]
  have hcoe : ∀ r : 𝓞 K, algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) r) =
      algebraMap K M (algebraMap (𝓞 K) K r) := fun r => rfl
  have exp_nilpotent_intertiner : to_with_zero_multiplicative_neg j < 1 := by
    unfold to_with_zero_multiplicative_neg
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
    omega
  refine ⟨fun σ w hw => ?_, fun Q hQ hQp => ?_, ?_⟩
  · rw [hWl] at hw ⊢
    have hact : (1 : v.adicCompletion K) ⊗ₜ[K] ((Units.map (σ : M →* M) w : M) - 1) =
        multiplicative_action_instance K M (v.adicCompletion K) σ ((1 : v.adicCompletion K) ⊗ₜ[K] ((w : M) - 1)) := by
      simp [multiplicative_action_instance, map_sub]
    rw [hact]
    exact filtration_galois_invariance α σ j _ hw
  · intro y hy
    rw [hW] at hy
    have one_minus_eps_commutes_with_ad : ∀ r : 𝓞 K, r ∈ v.asIdeal → algebraMap (𝓞 K) (𝓞 M) r ∈ Q := by
      intro r hr
      rw [← hQp] at hr
      exact hr
    have key : ∀ s : Finset Gal(M/K), ∃ (t : 𝓞 K) (z : 𝓞 M), t ∉ v.asIdeal ∧ z ∈ Q ∧
        algebraMap K M (t : K) * (∑ τ ∈ s, b.repr ((y : M) - 1) τ • τ α) = (z : M) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, 0, v.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr, Q.zero_mem, by simp⟩
      | insert τ s hτ ih =>
        obtain ⟨t, z, ht, hz, h_height_pair_u_one⟩ := ih
        have hle : v.valuation K (b.repr ((y : M) - 1) τ) ≤ 1 := (hy τ).trans exp_nilpotent_intertiner.le
        obtain ⟨n, d, hnd⟩ :=
          IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v _ hle
        have moller_column_decomposition : v.valuation K (algebraMap (𝓞 K) K (d : 𝓞 K)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
          exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr d.2
        have hn : n ∈ v.asIdeal := by
          rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
          have := congrArg (v.valuation K) hnd
          rw [map_mul, moller_column_decomposition, mul_one] at this
          change v.valuation K (algebraMap (𝓞 K) K n) < 1
          rw [← this]
          exact (hy τ).trans_lt exp_nilpotent_intertiner
        have integral_tau : IsIntegral ℤ (τ α) := hint.map (τ : M →ₐ[K] M)
        refine ⟨t * d, z * algebraMap (𝓞 K) (𝓞 M) d + algebraMap (𝓞 K) (𝓞 M) (t * n) * ⟨τ α, integral_tau⟩,
          ?_, ?_, ?_⟩
        · intro hmem
          rcases v.isPrime.mem_or_mem hmem with h | h
          · exact ht h
          · exact d.2 h
        · exact Q.add_mem (Q.mul_mem_right _ hz) (Q.mul_mem_right _ (one_minus_eps_commutes_with_ad _ (v.asIdeal.mul_mem_left _ hn)))
        · have h_not_diff := congrArg (algebraMap K M) hnd
          rw [map_mul] at h_not_diff
          rw [Finset.sum_insert hτ]
          simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, hcoe, RingOfIntegers.map_mk,
            Algebra.smul_def] at h_height_pair_u_one h_not_diff ⊢
          have hp : (algebraMap (𝓞 M) M) ((algebraMap (𝓞 K) (𝓞 M)) t * (algebraMap (𝓞 K) (𝓞 M)) n *
              ⟨τ α, integral_tau⟩) = algebraMap K M (algebraMap (𝓞 K) K t) *
              algebraMap K M (algebraMap (𝓞 K) K n) * τ α := rfl
          linear_combination (algebraMap K M (algebraMap (𝓞 K) K d)) * h_height_pair_u_one +
            (algebraMap K M (algebraMap (𝓞 K) K t) * τ α) * h_not_diff - hp
    obtain ⟨t, z, ht, hz, h_height_pair_u_one⟩ := key Finset.univ
    have hsum : (∑ τ ∈ Finset.univ, b.repr ((y : M) - 1) τ • τ α) = (y : M) - 1 := by
      conv_rhs => rw [← b.sum_repr ((y : M) - 1)]
      simp only [hb]
    rw [hsum] at h_height_pair_u_one
    have h_subalgebra_incl : algebraMap (𝓞 K) (𝓞 M) t ∉ Q := by
      intro h
      apply ht
      rw [← hQp]
      exact h
    apply Subgroup.subset_closure
    refine ⟨z + algebraMap (𝓞 K) (𝓞 M) t, algebraMap (𝓞 K) (𝓞 M) t, ?_, h_subalgebra_incl, ?_, by simp⟩
    · intro h
      exact h_subalgebra_incl (by simpa using Q.sub_mem h hz)
    · simp only [RingOfIntegers.coe_eq_algebraMap, map_add, hcoe] at h_height_pair_u_one ⊢
      rw [← h_height_pair_u_one]
      ring
  · obtain ⟨N, hN⟩ := valuation_bounds_denominator.ideal_power_containment_valuation_bounds_denominator (M := M) v.isMaximal v.ne_bot
    obtain ⟨e, he⟩ := valuation_bounds_denominator.ideal_power_valuation_bound_valuation_bounds_denominator b v
    refine ⟨N * (j + e).toNat, fun y hy => ?_⟩
    rw [hW]
    have hloc : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal →
        ∃ y' z : 𝓞 M, y' ∉ Q ∧ z ∈ Q ^ (N * (j + e).toNat) ∧ ((y : M) - 1) * (y' : M) = (z : M) := by
      intro Q hQ hQp
      have ih_witness := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hy Q) ⟨hQ, hQp⟩
      haveI := hQ.isPrime
      obtain ⟨x, y', hx, hy', hxy, hsub⟩ := (unit_membership_in_congruence_subgroup Q _ y).mp ih_witness
      refine ⟨y', x - y', hy', hsub, ?_⟩
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hxy ⊢
      rw [sub_mul, one_mul, hxy]
    obtain ⟨t, w, ht, hw, h_const_apply⟩ := valuation_bounds_denominator.denominator_clearing_galois v.isMaximal _ _ hloc
    have h_wm_formula := hN _ w hw
    intro τ
    have h2 := he _ w h_wm_formula τ
    rw [← h_const_apply, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] at h2
    have main_hypothesis_bundle_instance : v.valuation K (t : K) = 1 := by
      rw [RingOfIntegers.coe_eq_algebraMap, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact (v.intValuation_eq_one_iff_mem_primeCompl _).mpr ht
    rw [main_hypothesis_bundle_instance, one_mul] at h2
    refine h2.trans ?_
    unfold to_with_zero_multiplicative_neg
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
    omega

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
