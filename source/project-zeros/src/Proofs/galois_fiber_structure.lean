module

public import Proofs.galois_frobenius_lift
public import Proofs.galois_frobenius_invariant
public import Proofs.galois_action_ideals

@[expose] public section

namespace spectral_character_approximation.galois_l_function.galois_fiber_structure

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

theorem galois_finite_level_set (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (prime_ideal_frobenius_condition_set (L := L) v j).Finite := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod Set.finite_univ).subset ?_
  rintro ⟨P, g⟩ ⟨h1, h2, -⟩
  exact ⟨⟨h1, ⟨h2.symm⟩⟩, Set.mem_univ _⟩

theorem galois_fiber_finite [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : (fiber_of_map_over_level_set M v j y).Finite :=
  (galois_finite_level_set (L := M) v j).subset fun _ hx => hx.1

theorem galois_fiber_nonempty [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    {y : Ideal (𝓞 L) × Gal(L/K)} (hy : y ∈ prime_ideal_frobenius_condition_set (L := L) v j) :
    (fiber_of_map_over_level_set M v j y).Nonempty := by
  obtain ⟨P, h⟩ := y
  obtain ⟨hP, h_matrix_identity, hh⟩ := hy
  have hinj : Function.Injective (algebraMap (𝓞 L) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have h_prime_le : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = P := hQP
  have h_q_exists_5 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) (𝓞 M), ← Ideal.comap_comap, h_prime_le, h_matrix_identity]
  obtain ⟨g, hg, h_cond⟩ := galois_extension_frobenius_lift (L := L) v j Q h_q_exists_5 h (by rw [h_prime_le]; exact hh)
  exact ⟨(Q, g), ⟨hQ, h_q_exists_5, h_cond⟩, Prod.ext h_prime_le hg⟩

theorem galois_fiber_constant_cardinality [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K))
    (j : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ y ∈ prime_ideal_frobenius_condition_set (L := L) v j, (fiber_of_map_over_level_set M v j y).ncard = c := by
  have hpos : ∀ y ∈ prime_ideal_frobenius_condition_set (L := L) v j, 0 < (fiber_of_map_over_level_set M v j y).ncard := fun y hy =>
    (Set.ncard_pos (galois_fiber_finite v j y)).2 (galois_fiber_nonempty v j hy)
  by_cases kernel_nonzero_2 : (prime_ideal_frobenius_condition_set (L := L) v j).Nonempty
  swap
  · exact ⟨1, one_pos, fun y hy => (kernel_nonzero_2 ⟨y, hy⟩).elim⟩
  obtain ⟨y₀, hy₀⟩ := kernel_nonzero_2
  refine ⟨(fiber_of_map_over_level_set M v j y₀).ncard, hpos y₀ hy₀, fun y hy => ?_⟩
  have under_eq_p'' : y₀.1.under (𝓞 K) = y.1.under (𝓞 K) := hy₀.2.1.trans hy.2.1.symm
  have : y₀.1.IsPrime := hy₀.1
  have : y.1.IsPrime := hy.1
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) y₀.1 y.1 under_eq_p''
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M γ
  have hc := galois_action_preserves_set_cardinality (M := M) v j y₀ τ
  have hy' : (lift_to_power L τ • y₀.1, lift_to_power L τ * y₀.2 * (lift_to_power L τ)⁻¹) ∈ prime_ideal_frobenius_condition_set (L := L) v j := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hc ▸ (hpos y₀ hy₀).ne')
    exact hx.2 ▸ map_preserves_level_set hx.1
  rw [galois_frobenius_card_invariant v j hy hy' hγ, hc]

end spectral_character_approximation.galois_l_function.galois_fiber_structure
