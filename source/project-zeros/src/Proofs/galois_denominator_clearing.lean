import Mathlib
import Proofs.adic_unit_subgroups

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

namespace valuation_bounds_denominator

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem denominator_clearing_galois [IsGalois K M] {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (k : ℕ)
    (m : M) (h : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∃ y z : 𝓞 M, y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M)) :
    ∃ (t : 𝓞 K) (w : 𝓞 M), t ∉ p ∧
      (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → w ∈ Q ^ k) ∧
      algebraMap K M (t : K) * m = (w : M) := by
  classical
  have : p.IsMaximal := hp
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have primes_over_iff_maximal : ∀ Q : Ideal (𝓞 M), Q ∈ p.primesOver (𝓞 M) ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
    intro Q
    constructor
    · rintro ⟨hQp, hQl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hQl.over.symm⟩
    · rintro ⟨h_witness_exists_2, q_rewrite⟩
      exact ⟨h_witness_exists_2.isPrime, ⟨q_rewrite.symm⟩⟩
  set S : Finset (Ideal (𝓞 M)) := (IsDedekindDomain.primesOver_finite p (𝓞 M)).toFinset with h_s_def_2
  have kernel_in_ideal : ∀ Q, Q ∈ S ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := fun Q => by
    rw [h_s_def_2, Set.Finite.mem_toFinset]
    exact primes_over_iff_maximal Q
  have h' : ∀ Q : Ideal (𝓞 M), ∃ y z : 𝓞 M,
      Q ∈ S → y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M) := by
    intro Q
    by_cases hQ : Q ∈ S
    · obtain ⟨y, z, h1, h2, h3⟩ := h Q ((kernel_in_ideal Q).1 hQ).1 ((kernel_in_ideal Q).1 hQ).2
      exact ⟨y, z, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hQ⟩
  choose y z hyz using h'
  have he : ∀ Q ∈ S, ∃ e : 𝓞 M, e ∈ ∏ Q' ∈ S.erase Q, Q' ^ (k + 1) ∧ e ∉ Q := by
    intro Q hQ
    have h_witness_exists_2 := ((kernel_in_ideal Q).1 hQ).1
    have hnle : ¬ (∏ Q' ∈ S.erase Q, Q' ^ (k + 1)) ≤ Q := by
      rw [Ideal.IsPrime.prod_le h_witness_exists_2.isPrime]
      rintro ⟨Q', hQ', hle⟩
      have h1 : Q' ≤ Q := Ideal.IsPrime.le_of_pow_le (hP := h_witness_exists_2.isPrime) hle
      exact (Finset.ne_of_mem_erase hQ')
        ((((kernel_in_ideal Q').1 (Finset.mem_of_mem_erase hQ')).1).eq_of_le h_witness_exists_2.ne_top h1)
    obtain ⟨e, he1, e2_intertwining⟩ := SetLike.not_le_iff_exists.1 hnle
    exact ⟨e, he1, e2_intertwining⟩
  choose! e he using he
  have left_kernel_of_one_minus_eps : ∀ Q ∈ S, ∀ Q' ∈ S, Q' ≠ Q → e Q' ∈ Q ^ (k + 1) := by
    intro Q hQ Q' hQ' kernel_nonzero_2
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q'' => Q'' ^ (k + 1))
      (Finset.mem_erase.2 ⟨kernel_nonzero_2.symm, hQ⟩)) (he Q' hQ').1
  set Y : 𝓞 M := ∑ Q ∈ S, e Q * y Q with hY
  set W : 𝓞 M := ∑ Q ∈ S, e Q * z Q with hW
  have hWY : (W : M) = m * (Y : M) := by
    rw [hW, hY]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have h3 := (hyz Q hQ).2.2
    linear_combination (-((e Q : 𝓞 M) : M)) * h3
  have h_y_eq_2 : ∀ Q ∈ S, Y ∉ Q := by
    intro Q hQ h_y_exists_3
    have h_witness_exists_2 := ((kernel_in_ideal Q).1 hQ).1
    have h_prod_bound : ∑ Q' ∈ S.erase Q, e Q' * y Q' ∈ Q :=
      Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
        (Ideal.pow_le_self (Nat.succ_ne_zero k)
          (left_kernel_of_one_minus_eps Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
    rw [hY, ← Finset.add_sum_erase _ _ hQ] at h_y_exists_3
    have h2 : e Q * y Q ∈ Q := by
      have h3 := Q.sub_mem h_y_exists_3 h_prod_bound
      simpa using h3
    rcases h_witness_exists_2.isPrime.mem_or_mem h2 with h3 | h3
    · exact (he Q hQ).2 h3
    · exact (hyz Q hQ).1 h3
  have subgroup_le : ∀ Q ∈ S, W ∈ Q ^ k := by
    intro Q hQ
    rw [hW, ← Finset.add_sum_erase _ _ hQ]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hyz Q hQ).2.1) ?_
    exact Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.le_succ k)
        (left_kernel_of_one_minus_eps Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ Y =
      algebraMap (𝓞 K) (𝓞 M) t := ⟨_, prod_galRestrict_eq_norm (𝓞 K) K M (𝓞 M) Y⟩
  have hdvd : Y ∣ algebraMap (𝓞 K) (𝓞 M) t := by
    rw [← ht]
    have h1 := Finset.dvd_prod_of_mem (fun σ : Gal(M/K) => galRestrict (𝓞 K) K M (𝓞 M) σ Y)
      (Finset.mem_univ 1)
    simpa using h1
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨t, W * c, ?_, fun Q h_witness_exists_2 q_rewrite => Ideal.mul_mem_right _ _ (subgroup_le Q ((kernel_in_ideal Q).2 ⟨h_witness_exists_2, q_rewrite⟩)), ?_⟩
  · intro htp
    obtain ⟨vandermonde_and_nonvanishing, h_lies_over, h_lies_over_4⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have h_under_eq_p_2 : vandermonde_and_nonvanishing.under (𝓞 K) = p := h_lies_over_4.over.symm
    have hmem : algebraMap (𝓞 K) (𝓞 M) t ∈ vandermonde_and_nonvanishing := by
      rw [← h_under_eq_p_2] at htp
      exact Ideal.mem_comap.1 htp
    rw [← ht] at hmem
    obtain ⟨σ, -, hσ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := h_lies_over.isPrime)).1 hmem
    set product_manifold_block_decomposition : Ideal (𝓞 M) := vandermonde_and_nonvanishing.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with h_q_plus_one_bound
    have h_is_maximal : product_manifold_block_decomposition.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (EquivLike.surjective _)
    have block_under_eq_p : product_manifold_block_decomposition.under (𝓞 K) = p := by
      rw [← h_under_eq_p_2]
      ext x
      change algebraMap (𝓞 K) (𝓞 M) x ∈ product_manifold_block_decomposition ↔ algebraMap (𝓞 K) (𝓞 M) x ∈ vandermonde_and_nonvanishing
      rw [h_q_plus_one_bound, Ideal.mem_comap, AlgEquiv.commutes]
    exact h_y_eq_2 product_manifold_block_decomposition ((kernel_in_ideal product_manifold_block_decomposition).2 ⟨h_is_maximal, block_under_eq_p⟩) (Ideal.mem_comap.2 hσ)
  · have h1 : algebraMap K M (t : K) = ((algebraMap (𝓞 K) (𝓞 M) t : 𝓞 M) : M) := rfl
    rw [h1, hc, show ((Y * c : 𝓞 M) : M) = (Y : M) * (c : M) from rfl,
      show ((W * c : 𝓞 M) : M) = (W : M) * (c : M) from rfl, hWY]
    ring

end valuation_bounds_denominator

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
