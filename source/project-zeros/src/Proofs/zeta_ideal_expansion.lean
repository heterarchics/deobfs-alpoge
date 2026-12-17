import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.normalized_valuation_ideal
import Proofs.ideal_norm_zeta_decomposition
import Proofs.ideal_class_group_sum
import Proofs.ideal_norm_series_convergence
import Proofs.ideal_classgroup_tsum

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem dedicated_zeta_function_expansion (c : HeckeCharacter K) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (left_kernel_of_one_minus_eps : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) {s : ℂ} (hs : 1 < s.re) :
    c.LSeries_2 s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
      ∑ i, ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
        zeta_integral_sum (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
          (fun x ↦ normalized_valuation_at_ideal c (J i) x * real_place_product c.real_infinite_places x) s := by
  classical
  set w : ℂ := ((Units.torsionOrder K : ℕ) : ℂ) with hw
  have hw0 : w ≠ 0 := by
    rw [hw, Nat.cast_ne_zero]
    exact Nat.card_pos.ne'
  set g : Ideal (𝓞 K) → ℂ := fun P ↦ c.toFun P * ((Ideal.absNorm P : ℕ) : ℂ) ^ (-s) with hg
  have key : ∀ J : (Ideal (𝓞 K))⁰, IsCoprime (J : Ideal (𝓞 K)) c.modulus →
      ∑' I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
          c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        w⁻¹ * (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s *
          zeta_integral_sum (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
            (fun x ↦ normalized_valuation_at_ideal c J x * real_place_product c.real_infinite_places x) s) := by
    intro J h_j_2
    have j_squared_eq_neg_one : (J : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
    have h_extra_6 : c.toFun J ≠ 0 := fun h ↦ ((c.eq_zero_iff _ j_squared_eq_neg_one).1 h) h_j_2
    have abs_norm_pos_2 : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact fun h ↦ j_squared_eq_neg_one (Ideal.absNorm_eq_zero_iff.1 h)
    have h_abs_norm_pow_ne_zero : ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h ↦ abs_norm_pos_2 h.1
    have log_height_bound : ∀ I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹},
        c.toFun ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) *
            ((Ideal.absNorm ((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
          (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ) ^ s * (c.toFun J)⁻¹) *
            g (((I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) * J) := by
      intro I
      simp only [hg]
      rw [map_mul Ideal.absNorm, Nat.cast_mul, natCast_mul_natCast_cpow, c.map_mul,
        cpow_neg ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℂ)]
      field_simp
    have hW : ∀ a : 𝓞 K, a ≠ 0 →
        (fun x ↦ normalized_valuation_at_ideal c J x * real_place_product c.real_infinite_places x) (a : K) =
          (fun P ↦ c.toFun P / c.toFun J) (Ideal.span {a}) := by
      intro a ha
      simp only
      rw [normalized_valuation_of_integral_element, toFun_span_singleton_eq_map_times_norm c ha]
      ring
    rw [tsum_congr log_height_bound, tsum_mul_left, ideal_class_group_sum_identity J g,
      zeta_function_ideal_sum J _ (fun P ↦ c.toFun P / c.toFun J) hW s]
    have hinner : ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
        c.toFun ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) / c.toFun J *
          ((Ideal.absNorm ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) =
        (c.toFun J)⁻¹ * ∑' P : {P : (Ideal (𝓞 K))⁰ //
          (J : Ideal (𝓞 K)) ∣ P ∧ (P : Ideal (𝓞 K)).IsPrincipal},
            g ((P : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun P ↦ ?_
      simp only [hg]
      ring
    rw [hinner]
    field_simp
    rw [hw]
  rw [L_function_equals_tsum c hs, tsum_ideal_classgroup_decomp (summable_ideal_series_re_s_gt_one c hs)]
  let e : ι ≃ ClassGroup (𝓞 K) := (Equiv.ofBijective _ left_kernel_of_one_minus_eps).trans (Equiv.inv _)
  rw [← e.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact key (J i) (hcop i)

end mellin_transform_zeta

end invariant_function_structure
