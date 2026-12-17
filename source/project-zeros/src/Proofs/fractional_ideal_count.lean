import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.congruence_unit_subgroup

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma count_span_singleton_eq_ideal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) =
      FractionalIdeal.count F v ((Ideal.span {x} : Ideal (𝓞 F)) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]

private lemma count_nonneg {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    0 ≤ FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  rw [count_span_singleton_eq_ideal]
  exact FractionalIdeal.count_coe_nonneg F v _

private lemma ideal_membership_iff_count_ge {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (x : 𝓞 F) (hx : x ≠ 0) :
    x ∈ v.asIdeal ^ k ↔
      (k : ℤ) ≤ FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) := by
  classical
  have h_deformation : (Ideal.span {x} : Ideal (𝓞 F)) ≠ 0 := by simp [hx]
  rw [count_span_singleton_eq_ideal, FractionalIdeal.count_coe F v h_deformation, Nat.cast_le,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h_deformation) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_span_singleton]

private lemma count_multiplicative {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (b * c)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) +
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) c) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul F v (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff])]

private lemma count_zero_iff_not_in_ideal {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) (hx : x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (x : F)) = 0 ↔
      x ∉ v.asIdeal := by
  have h1 := ideal_membership_iff_count_ge v 1 x hx
  rw [pow_one] at h1
  have h0 := count_nonneg v x
  rw [h1]
  push_cast
  omega

theorem unit_count_zero_iff {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    a ∈ congruence_unit_subgroup F v.asIdeal 0 ↔
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F)) = 0 := by
  classical
  have kernel_nonzero_2 : ∀ x : 𝓞 F, x ∉ v.asIdeal → x ≠ 0 := fun x hx h => hx (h ▸ v.asIdeal.zero_mem)
  have successor_nonzero : ∀ x : 𝓞 F, x ≠ 0 → (x : F) ≠ 0 := fun x hx h =>
    hx (FaithfulSMul.algebraMap_injective (𝓞 F) F (by simpa using h))
  constructor
  · intro h
    change a ∈ Subgroup.closure _ at h
    induction h using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨x, y, hx, hy, hxy, -⟩ := hb
      have h1 := count_multiplicative v (b : F) (y : F) b.ne_zero (successor_nonzero y (kernel_nonzero_2 y hy))
      rw [hxy, (count_zero_iff_not_in_ideal v x (kernel_nonzero_2 x hx)).mpr hx,
        (count_zero_iff_not_in_ideal v y (kernel_nonzero_2 y hy)).mpr hy] at h1
      omega
    | one => simp [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    | mul b c _ _ hb hc =>
      rw [Units.val_mul, count_multiplicative v _ _ b.ne_zero c.ne_zero, hb, hc, add_zero]
    | inv b _ hb =>
      rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv,
        hb, neg_zero]
  · intro h
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
    have moller_character_formula : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have h_g_bound_2 : (d : F) ≠ 0 := successor_nonzero d moller_character_formula
    have hna : (n : F) = (a : F) * (d : F) := by
      rw [← hnd]
      field_simp
    have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
      rintro rfl
      have : (a : F) * (d : F) = 0 := by rw [← hna]; simp
      exact mul_ne_zero a.ne_zero h_g_bound_2 this
    obtain ⟨e, he⟩ : ∃ e : ℕ, FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (d : F)) = e :=
      ⟨_, (Int.toNat_of_nonneg (count_nonneg v d)).symm⟩
    have derivation_valuation_transfer_from_hypotheses : FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (n : F)) = e := by
      rw [hna, count_multiplicative v _ _ a.ne_zero h_g_bound_2, h, he, zero_add]
    have hdP : d ∈ v.asIdeal ^ e := (ideal_membership_iff_count_ge v e d moller_character_formula).mpr he.ge
    have h_nat_degree_eq : d ∉ v.asIdeal ^ (e + 1) := by
      intro h'
      have := (ideal_membership_iff_count_ge v (e + 1) d moller_character_formula).mp h'
      rw [he] at this
      push_cast at this
      omega
    have h_remaining_assumption : n ∈ v.asIdeal ^ e := (ideal_membership_iff_count_ge v e n quadratic_form_real_part_nonnegativity).mpr derivation_valuation_transfer_from_hypotheses.ge
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Ideal.dvd_span_singleton.mpr hdP
    have hJP : ¬ J ≤ v.asIdeal := by
      intro hle
      apply h_nat_degree_eq
      rw [← Ideal.dvd_span_singleton, left_kernel_of_one_minus_eps, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨y, h_alg_map_mem_2, h_y_exists_4⟩ := SetLike.not_le_iff_exists.mp hJP
    have hny : n * y ∈ Ideal.span {d} := left_kernel_of_one_minus_eps ▸ Ideal.mul_mem_mul h_remaining_assumption h_alg_map_mem_2
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hny
    have hxF : (x : F) * (d : F) = (n : F) * (y : F) := by
      have := congrArg (fun t : 𝓞 F => (t : F)) hx
      simpa using this
    have hay : (a : F) * (y : F) = (x : F) := by
      apply mul_right_cancel₀ h_g_bound_2
      rw [hxF, hna]
      ring
    have hy0 : y ≠ 0 := kernel_nonzero_2 y h_y_exists_4
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : (a : F) * (y : F) = 0 := by rw [hay]; simp
      exact mul_ne_zero a.ne_zero (successor_nonzero y hy0) this
    have hxP : x ∉ v.asIdeal := by
      rw [← count_zero_iff_not_in_ideal v x hx0, ← hay, count_multiplicative v _ _ a.ne_zero (successor_nonzero y hy0), h,
        (count_zero_iff_not_in_ideal v y hy0).mpr h_y_exists_4, add_zero]
    refine Subgroup.subset_closure ⟨x, y, hxP, h_y_exists_4, hay, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
