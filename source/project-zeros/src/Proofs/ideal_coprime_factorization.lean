import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

open UniqueFactorizationMonoid in
private def ideal_coprime_part (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  open scoped Classical in ((normalizedFactors I).filter (fun P => P ∉ S)).prod

private lemma normalized_factor_is_maximal {I P : Ideal (𝓞 K)}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) : P.IsMaximal := by
  have hpr : P.IsPrime :=
    Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
  have kernel_nonzero_2 : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
  exact Ideal.isMaximal_of_isPrime_of_ne_bot P kernel_nonzero_2

private lemma ideal_coprime_part_multiplicative (S : Finset (Ideal (𝓞 K))) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (left_kernel_of_one_minus_eps : J ≠ ⊥) : ideal_coprime_part S (I * J) = ideal_coprime_part S I * ideal_coprime_part S J := by
  classical
  unfold ideal_coprime_part
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI left_kernel_of_one_minus_eps, Multiset.filter_add,
    Multiset.prod_add]

private lemma ideal_coprime_part_top (S : Finset (Ideal (𝓞 K))) : ideal_coprime_part S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  classical
  unfold ideal_coprime_part
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private lemma ideal_coprime_part_product_special (S : Finset (Ideal (𝓞 K))) {A B : Ideal (𝓞 K)} (hI : A * B ≠ ⊥)
    (hA : maximal_ideals_covered K S A) (hB : ideal_not_contained_in_finset K S B) : ideal_coprime_part S (A * B) = B := by
  classical
  have h_poly_coeff_nonneg : A ≠ ⊥ := by rintro rfl; simp at hI
  have hB0 : B ≠ ⊥ := by rintro rfl; simp at hI
  rw [ideal_coprime_part_multiplicative S h_poly_coeff_nonneg hB0]
  have h1 : ideal_coprime_part S A = ⊤ := by
    unfold ideal_coprime_part
    have : (UniqueFactorizationMonoid.normalizedFactors A).filter (fun P => P ∉ S) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro P hP
      simp only [not_not]
      exact hA P (normalized_factor_is_maximal hP)
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    simp
  have h2 : ideal_coprime_part S B = B := by
    unfold ideal_coprime_part
    have : (UniqueFactorizationMonoid.normalizedFactors B).filter (fun P => P ∉ S) =
        UniqueFactorizationMonoid.normalizedFactors B := by
      rw [Multiset.filter_eq_self]
      intro P hP h_weighted_homog_sum
      exact hB P h_weighted_homog_sum (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    exact Ideal.prod_normalizedFactors_eq_self hB0
  rw [h1, h2, Ideal.top_mul]

private lemma ideal_coprime_part_nonzero (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : ideal_coprime_part S I ≠ ⊥ := by
  classical
  unfold ideal_coprime_part
  refine Multiset.prod_ne_zero_of_prime _ ?_
  intro P hP
  exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 hP).1

private lemma ideal_coprime_part_is_coprime (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) : ideal_not_contained_in_finset K S (ideal_coprime_part S I) := by
  classical
  intro p hp hle
  unfold ideal_coprime_part at hle
  obtain ⟨Q, hQ, hQp⟩ := ((hS p hp).isPrime.multiset_prod_le).1 hle
  rw [Multiset.mem_filter] at hQ
  have h_witness_exists_2 := normalized_factor_is_maximal hQ.1
  have : Q = p := h_witness_exists_2.eq_of_le (hS p hp).ne_top hQp
  exact hQ.2 (this ▸ hp)

theorem dirichlet_character_ideal_factorization (d : HeckeCharacter K) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S) :
    ∃ δ : Kˣ →* ℂˣ, ∀ (x : 𝓞 K) (u : Kˣ) (A B : Ideal (𝓞 K)), (u : K) = (x : K) →
      Ideal.span {x} = A * B → maximal_ideals_covered K S A → ideal_not_contained_in_finset K S B → (δ u : ℂ) = d.toFun B := by
  classical
  have kernel_nonzero_2 : ∀ I : Ideal (𝓞 K), d.toFun (ideal_coprime_part S I) ≠ 0 := by
    intro I h0
    rw [d.eq_zero_iff _ (ideal_coprime_part_nonzero S I), Ideal.isCoprime_iff_sup_eq] at h0
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h0
    exact ideal_coprime_part_is_coprime S hS I M (hsupp M hM (le_sup_right.trans hle)) (le_sup_left.trans hle)
  let g : 𝓞 K →* ℂ :=
    { toFun := fun x => if x = 0 then 0 else d.toFun (ideal_coprime_part S (Ideal.span {x}))
      map_one' := by
        simp only [one_ne_zero, ite_false, Ideal.span_singleton_one, ideal_coprime_part_top, d.map_top]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ite_false]
        rw [← Ideal.span_singleton_mul_span_singleton,
          ideal_coprime_part_multiplicative S (Ideal.span_singleton_eq_bot.not.2 hx) (Ideal.span_singleton_eq_bot.not.2 hy),
          d.map_mul] }
  have hg : ∀ y : nonZeroDivisors (𝓞 K), IsUnit (g y) := by
    intro y
    have hy : (y : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    rw [isUnit_iff_ne_zero]
    show (if (y : 𝓞 K) = 0 then 0 else d.toFun (ideal_coprime_part S (Ideal.span {(y : 𝓞 K)}))) ≠ 0
    simp only [hy, ↓reduceIte]
    exact kernel_nonzero_2 _
  let F : K →* ℂ := (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift hg
  refine ⟨Units.map F, ?_⟩
  intro x u A B h_tendsto_sum hAB hA hB
  have hx : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using h_tendsto_sum)
  have h_deformation : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
  rw [Units.coe_map, h_tendsto_sum, RingOfIntegers.coe_eq_algebraMap]
  have hF : F (algebraMap (𝓞 K) K x) = g x :=
    (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift_eq hg x
  rw [hF]
  show (if x = 0 then 0 else d.toFun (ideal_coprime_part S (Ideal.span {x}))) = d.toFun B
  simp only [hx, ↓reduceIte]
  rw [hAB, ideal_coprime_part_product_special S (hAB ▸ h_deformation) hA hB]

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
