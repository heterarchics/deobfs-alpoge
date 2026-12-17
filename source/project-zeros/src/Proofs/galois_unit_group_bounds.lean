import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.galois_unit_homomorphism
import Proofs.congruence_unit_subgroup
import Proofs.norm_positivity_conjugate

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem unit_in_localization_iff_fraction (F : Type) [Field F] [NumberField F] (p : Ideal (𝓞 F))
    [p.IsPrime] (a : Fˣ) :
    a ∈ congruence_unit_subgroup F p 0 ↔ ∃ x y : 𝓞 F, x ∉ p ∧ y ∉ p ∧ (a : F) * (y : F) = (x : F) := by
  rw [unit_membership_in_congruence_subgroup]
  simp

private theorem galRestrict_coeq_galAction (σ : Gal(M/K)) (y : 𝓞 M) :
    ((galRestrict (𝓞 K) K M (𝓞 M) σ y : 𝓞 M) : M) = σ (y : M) :=
  algebraMap_galRestrict_apply (𝓞 K) σ y

private theorem galRestrict_comap_maximal_ideal (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).IsMaximal ∧
      (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).under (𝓞 K) = Q.under (𝓞 K) := by
  refine ⟨Ideal.comap_isMaximal_of_surjective _ (galRestrict (𝓞 K) K M (𝓞 M) σ).surjective, ?_⟩
  ext c
  simp [Ideal.under, Ideal.mem_comap]

theorem galAction_preserves_integral_units (σ : Gal(M/K)) : ∀ x ∈ image_of_oeM_units M, galois_unit_homomorphism K M σ x ∈ image_of_oeM_units M := by
  rintro x ⟨u, rfl⟩
  refine ⟨Units.map ((galRestrict (𝓞 K) K M (𝓞 M) σ : 𝓞 M ≃ₐ[𝓞 K] 𝓞 M) : 𝓞 M →* 𝓞 M) u, ?_⟩
  ext
  simp [galois_unit_homomorphism, galRestrict_coeq_galAction]

theorem galAction_preserves_S_unit_group (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    ∀ x ∈ unit_group_avoiding_ideals K M S, galois_unit_homomorphism K M σ x ∈ unit_group_avoiding_ideals K M S := by
  intro x hx
  simp only [unit_group_avoiding_ideals, Subgroup.mem_iInf] at hx ⊢
  rintro Q ⟨h_witness_exists_2, h_q_lt_two_pow⟩
  obtain ⟨h1, h2⟩ := galRestrict_comap_maximal_ideal σ Q h_witness_exists_2
  have hx' := hx _ ⟨h1, h2 ▸ h_q_lt_two_pow⟩
  have := h_witness_exists_2.isPrime
  have := h1.isPrime
  rw [unit_in_localization_iff_fraction] at hx' ⊢
  obtain ⟨a, b, ha, hb, hab⟩ := hx'
  refine ⟨galRestrict (𝓞 K) K M (𝓞 M) σ a, galRestrict (𝓞 K) K M (𝓞 M) σ b, ha, hb, ?_⟩
  rw [galRestrict_coeq_galAction, galRestrict_coeq_galAction, ← hab]
  simp [galois_unit_homomorphism]

theorem minkowski_bound_le_norm_set (S : Finset (Ideal (𝓞 K))) : image_of_oeM_units M ≤ unit_group_avoiding_ideals K M S := by
  rintro x ⟨u, rfl⟩
  simp only [unit_group_avoiding_ideals, Subgroup.mem_iInf]
  rintro Q ⟨h_witness_exists_2, -⟩
  have := h_witness_exists_2.isPrime
  rw [unit_in_localization_iff_fraction]
  refine ⟨u, 1, fun h => h_witness_exists_2.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit),
    fun h => h_witness_exists_2.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  simp

private theorem norm_not_in_ideal_if_avoids_galois_conjugates (q : Ideal (𝓞 K)) (Q₀ : Ideal (𝓞 M)) (prod_monic : Q₀.IsMaximal)
    (h_q_times_pow_le : Q₀.under (𝓞 K) = q) (c : 𝓞 M)
    (hc : ∀ σ : Gal(M/K), c ∉ Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    RingOfIntegers.norm K c ∉ q := by
  intro hn
  have := prod_monic.isPrime
  have hmem : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) ∈ Q₀ := by
    rw [← h_q_times_pow_le] at hn
    exact hn
  have heq : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) =
      ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c := by
    apply RingOfIntegers.coe_injective
    refine (RingOfIntegers.coe_algebraMap_norm K c).trans ?_
    rw [Algebra.norm_eq_prod_automorphisms]
    change _ = algebraMap (𝓞 M) M (∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c)
    rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ => (galRestrict_coeq_galAction σ c).symm
  rw [heq] at hmem
  obtain ⟨σ, -, hσ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact hc σ hσ

theorem unit_norm_in_target_set (S : Finset (Ideal (𝓞 K))) (x : Mˣ) (hx : x ∈ unit_group_avoiding_ideals K M S) :
    Units.map (Algebra.norm K : M →* K) x ∈ comaximal_congruence_subgroup K S := by
  simp only [unit_group_avoiding_ideals, Subgroup.mem_iInf] at hx
  simp only [comaximal_congruence_subgroup, Subgroup.mem_iInf]
  rintro q ⟨hqm, q_in_set⟩
  have := hqm.isPrime
  rw [unit_in_localization_iff_fraction]
  have existence_of_differentiable_determinant_function : RingHom.ker (algebraMap (𝓞 K) (𝓞 M)) ≤ q := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 M))).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le
  obtain ⟨Q₀, lies_over_maximal, h_q_times_pow_le⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral q existence_of_differentiable_determinant_function
  set f : Gal(M/K) → Ideal (𝓞 M) := fun σ => Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hf
  have hfm : ∀ σ, (f σ).IsMaximal := fun σ => (galRestrict_comap_maximal_ideal σ Q₀ lies_over_maximal).1
  have hxf : ∀ σ, ∃ u v : 𝓞 M, u ∉ f σ ∧ v ∉ f σ ∧ (x : M) * (v : M) = (u : M) := by
    intro σ
    have := (hfm σ).isPrime
    have h := hx (f σ) ⟨hfm σ, by rw [(galRestrict_comap_maximal_ideal σ Q₀ lies_over_maximal).2, h_q_times_pow_le]; exact q_in_set⟩
    rwa [unit_in_localization_iff_fraction] at h
  let I : Ideal (𝓞 M) :=
    { carrier := {b | ∃ c : 𝓞 M, (b : M) * (x : M) = (c : M)}
      add_mem' := by
        rintro b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        exact ⟨c₁ + c₂, by push_cast; rw [add_mul, h₁, h₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨c₁, h₁⟩
        exact ⟨c * c₁, by simp only [smul_eq_mul]; push_cast; rw [mul_assoc, h₁]⟩ }
  have hnot : ¬ ((I : Set (𝓞 M)) ⊆ ⋃ σ ∈ (↑(Finset.univ : Finset Gal(M/K)) : Set Gal(M/K)), f σ) := by
    rw [Ideal.subset_union_prime 1 1 (fun σ _ _ _ => (hfm σ).isPrime)]
    rintro ⟨σ, -, hσ⟩
    obtain ⟨u, v, -, boolean_component_weight, huv⟩ := hxf σ
    exact boolean_component_weight (hσ ⟨u, by rw [mul_comm]; exact huv⟩)
  rw [Set.not_subset] at hnot
  obtain ⟨b, ⟨a, hab⟩, hb⟩ := hnot
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    not_exists] at hb
  have ha : ∀ σ, a ∉ f σ := by
    intro σ h_mem_a
    have := (hfm σ).isPrime
    obtain ⟨u, v, hu, boolean_component_weight, huv⟩ := hxf σ
    have hbu : b * u = a * v := by
      have e : ((b * u : 𝓞 M) : M) = ((a * v : 𝓞 M) : M) := by
        change algebraMap (𝓞 M) M (b * u) = algebraMap (𝓞 M) M (a * v)
        rw [map_mul, map_mul]
        linear_combination (-(b : M)) * huv + (v : M) * hab
      exact RingOfIntegers.coe_injective e
    have : b * u ∈ f σ := hbu ▸ Ideal.mul_mem_right _ _ h_mem_a
    rcases (hfm σ).isPrime.mem_or_mem this with h | h
    · exact hb σ h
    · exact hu h
  refine ⟨RingOfIntegers.norm K a, RingOfIntegers.norm K b, norm_not_in_ideal_if_avoids_galois_conjugates q Q₀ lies_over_maximal h_q_times_pow_le a ha,
    norm_not_in_ideal_if_avoids_galois_conjugates q Q₀ lies_over_maximal h_q_times_pow_le b hb, ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, RingOfIntegers.coe_norm]
  rw [← map_mul, mul_comm, hab]

theorem unit_norm_in_weighted_set (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) (x : Mˣ) :
    Units.map (Algebra.norm K : M →* K) x ∈ restricted_congruence_subgroup K M S k := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.subset_closure fun v boolean_component_weight => ?_, ?_⟩
  · simpa using norm_real_embedding_pos (x : M) x.ne_zero v boolean_component_weight
  · simp only [Subgroup.mem_iInf]
    intro p _
    exact Subgroup.mem_sup_right ⟨x, rfl⟩

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
