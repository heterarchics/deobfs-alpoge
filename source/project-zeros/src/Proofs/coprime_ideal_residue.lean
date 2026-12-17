import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.coprime_ideal_quotient
import Proofs.ideal_class_nonempty

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

noncomputable def product_of_coprime_factors (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  (Multiset.filter (· ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod

theorem coprime_part_nonzero_and_coprime (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (hS : support_function_set K m ⊆ S)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : product_of_coprime_factors S I ≠ ⊥ ∧ IsCoprime (product_of_coprime_factors S I) m := by
  constructor
  · intro h
    have hd : product_of_coprime_factors S I ∣ I := by
      have h1 : product_of_coprime_factors S I ∣ (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hd
    exact hI (by rw [hd, Ideal.zero_eq_bot])
  · refine Multiset.prod_induction (fun x => IsCoprime x m) _ (fun a b ha hb => ha.mul_left hb)
      isCoprime_one_left ?_
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨hqf, q_in_set⟩ := hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hqf
    have zero_character_bounded_denominator : q ≠ ⊥ := by
      intro h0
      apply UniqueFactorizationMonoid.zero_notMem_normalizedFactors I
      rw [Ideal.zero_eq_bot, ← h0]
      exact hqf
    have neg_j_tau_product : q.IsPrime := (Ideal.prime_iff_isPrime zero_character_bounded_denominator).mp hqp
    have q_in_span : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime zero_character_bounded_denominator neg_j_tau_product
    have hnot : ¬ m ≤ q := by
      intro hle
      have hdvd : q ∣ m := Ideal.dvd_iff_le.mpr hle
      have hm0 : m ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hm
      obtain ⟨q', h_monic_2, h_q_3⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hm0 hqp.irreducible hdvd
      rw [associated_iff_eq] at h_q_3
      apply q_in_set
      apply hS
      unfold support_function_set
      rw [Multiset.mem_toFinset, h_q_3]
      exact h_monic_2
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra kernel_nonzero_2
    exact hnot ((q_in_span.eq_of_le kernel_nonzero_2 le_sup_left).symm ▸ le_sup_right)

private theorem coprime_part_mul (S : Finset (Ideal (𝓞 K))) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (left_kernel_of_one_minus_eps : J ≠ ⊥) : product_of_coprime_factors S (I * J) = product_of_coprime_factors S I * product_of_coprime_factors S J := by
  unfold product_of_coprime_factors
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by rwa [Ideal.zero_eq_bot])
    (by rwa [Ideal.zero_eq_bot]), Multiset.filter_add, Multiset.prod_add]

private theorem coprime_part_top (S : Finset (Ideal (𝓞 K))) : product_of_coprime_factors S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  unfold product_of_coprime_factors
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private theorem coprime_part_well_defined (m : Ideal (𝓞 K)) (I J : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (left_kernel_of_one_minus_eps : J ≠ ⊥ ∧ IsCoprime J m) (h : I = J) : sign_maps_zeta_bounds.mk_coprime_ideal_class (M := M) hI = sign_maps_zeta_bounds.mk_coprime_ideal_class left_kernel_of_one_minus_eps := by
  subst h
  rfl

private theorem residue_class_is_unit (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) :
    IsUnit x := by
  have : IsCancelMul (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) := sign_maps_zeta_bounds.coprime_ideal_quotient_cancel_mul K M m
  have : Finite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [sign_maps_zeta_bounds.card_coprime_ideal_quotient]
    exact (target_set_nonempty (K := K) (M := M) m hm).ne'
  have hinj : Function.Injective (fun y : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m => x * y) :=
    fun a b h => mul_left_cancel h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

theorem exists_hom_from_units_to_residue (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (S : Finset (Ideal (𝓞 K)))
    (hS : support_function_set K m ⊆ S) :
    ∃ Φ : Kˣ →* (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m)ˣ, ∀ (a : Kˣ) (x : 𝓞 K) (hx : x ≠ 0), (a : K) = x →
      (Φ a : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) =
        sign_maps_zeta_bounds.mk_coprime_ideal_class (coprime_part_nonzero_and_coprime m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)) := by
  classical
  let U : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m →* (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m)ˣ :=
    IsUnit.liftRight (MonoidHom.id _) (fun x => residue_class_is_unit m hm x)
  let c : 𝓞 K → (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m)ˣ := fun x => if hx : x = 0 then 1 else
    U (sign_maps_zeta_bounds.mk_coprime_ideal_class (coprime_part_nonzero_and_coprime m hm S hS _ (Ideal.span_singleton_eq_bot.not.mpr hx)))
  have hc1 : c 1 = 1 := by
    simp only [c, dif_neg (one_ne_zero (α := 𝓞 K))]
    rw [← map_one U]
    congr 1
    rw [← sign_maps_zeta_bounds.mk_top_ideal_eq_one (K := K) (M := M) (m := m)]
    apply coprime_part_well_defined
    rw [Ideal.span_singleton_one, coprime_part_top]
  have h_mul_le_mul_card : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y := by
    intro x y hx hy
    simp only [c, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    rw [← sign_maps_zeta_bounds.mk_mul_homomorphism]
    apply coprime_part_well_defined
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact coprime_part_mul S _ _ (Ideal.span_singleton_eq_bot.not.mpr hx)
      (Ideal.span_singleton_eq_bot.not.mpr hy)
  have key : ∀ x y x' y' : 𝓞 K, x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 → x * y' = x' * y →
      c x / c y = c x' / c y' := by
    intro x y x' y' hx hy hx' hy' h
    rw [div_eq_div_iff_mul_eq_mul, ← h_mul_le_mul_card x y' hx hy', ← h_mul_le_mul_card x' y hx' hy, h]
  have h_alg_map_injective : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have hrep : ∀ a : Kˣ, ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a := by
    intro a
    obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
    refine ⟨x, y, ?_, nonZeroDivisors.ne_zero hy, h⟩
    rintro rfl
    rw [map_zero, zero_div] at h
    exact a.ne_zero h.symm
  choose num den hnum hden hrep using hrep
  have h_wd_eq : ∀ (a : Kˣ) (x y : 𝓞 K), x ≠ 0 → y ≠ 0 →
      algebraMap (𝓞 K) K x / algebraMap (𝓞 K) K y = a → c (num a) / c (den a) = c x / c y := by
    intro a x y hx hy h
    apply key _ _ _ _ (hnum a) (hden a) hx hy
    apply h_alg_map_injective
    have hd' : algebraMap (𝓞 K) K (den a) ≠ 0 := (map_ne_zero_iff _ h_alg_map_injective).mpr (hden a)
    have hy' : algebraMap (𝓞 K) K y ≠ 0 := (map_ne_zero_iff _ h_alg_map_injective).mpr hy
    have e := (hrep a).trans h.symm
    rw [div_eq_div_iff hd' hy'] at e
    rw [map_mul, map_mul]
    exact e
  let Φ : Kˣ →* (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m)ˣ :=
    { toFun := fun a => c (num a) / c (den a)
      map_one' := by
        rw [h_wd_eq 1 1 1 one_ne_zero one_ne_zero (by simp), div_self']
      map_mul' := by
        intro a b
        rw [h_wd_eq (a * b) (num a * num b) (den a * den b) (mul_ne_zero (hnum a) (hnum b))
          (mul_ne_zero (hden a) (hden b))
          (by rw [map_mul, map_mul, mul_div_mul_comm, hrep a, hrep b, Units.val_mul]),
          h_mul_le_mul_card _ _ (hnum a) (hnum b), h_mul_le_mul_card _ _ (hden a) (hden b), mul_div_mul_comm] }
  refine ⟨Φ, fun a x hx hax => ?_⟩
  change ((c (num a) / c (den a) : (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m)ˣ) : sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) = _
  rw [h_wd_eq a x 1 hx one_ne_zero (by rw [map_one, div_one, hax]), hc1, div_one]
  simp only [c, dif_neg hx]
  rfl

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
