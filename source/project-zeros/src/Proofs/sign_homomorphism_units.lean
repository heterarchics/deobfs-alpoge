import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.approx_sign_congruence

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma sign_mul_split (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (if 0 < x * y then (1 : ℤˣ) else -1) =
      (if 0 < x then (1 : ℤˣ) else -1) * (if 0 < y then (1 : ℤˣ) else -1) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · rw [if_pos (mul_pos_of_neg_of_neg hx hy), if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos hx hy).le), if_neg (not_lt.mpr hx.le),
      if_pos hy]
    decide
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg hx hy).le), if_pos hx,
      if_neg (not_lt.mpr hy.le)]
    decide
  · rw [if_pos (mul_pos hx hy), if_pos hx, if_pos hy]
    decide

private noncomputable def sign_homomorphism_congruence_subgroups_units (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] : Kˣ →* (↥(complex_places_filter K M) → ℤˣ) where
  toFun a v := if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1
  map_one' := by
    funext v
    simp
  map_mul' a b := by
    funext v
    simp only [Units.val_mul, map_mul, Pi.mul_apply]
    exact sign_mul_split _ _ (by simp) (by simp)

omit [IsGalois K M] in
private lemma sign_homomorphism_apply (a : Kˣ) (v : ↥(complex_places_filter K M)) :
    sign_homomorphism_congruence_subgroups_units K M a v = if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1 := rfl

private lemma sign_homomorphism_ker : (sign_homomorphism_congruence_subgroups_units K M).ker = totally_positive_units_subgroup K M := by
  ext a
  rw [MonoidHom.mem_ker, total_positivity_characterization, funext_iff]
  constructor
  · intro h v boolean_component_weight
    have := h ⟨v, boolean_component_weight⟩
    rw [sign_homomorphism_apply, Pi.one_apply] at this
    by_contra hc
    rw [if_neg hc] at this
    exact absurd this (by decide : (-1 : ℤˣ) ≠ 1)
  · intro h v
    rw [sign_homomorphism_apply, Pi.one_apply, if_pos (h v.1 v.2)]

private lemma sign_homomorphism_surjective : Function.Surjective (sign_homomorphism_congruence_subgroups_units K M) := by
  classical
  intro f
  let s : {v : InfinitePlace K // v.IsReal} → Kˣ := fun v =>
    if h : v ∈ complex_places_filter K M then (if f ⟨v, h⟩ = 1 then 1 else -1) else 1
  obtain ⟨b, -, hb⟩ := field_large_sieve_bound_2 (K := K) ∅ (by simp) (fun _ => 0) (fun _ => 1) s
  refine ⟨b, ?_⟩
  funext v
  rw [sign_homomorphism_apply]
  have integrality_under_hasse_derivative_property : s v.1 = if f v = 1 then 1 else -1 := by
    simp only [s, dif_pos v.2]
  have hb' := hb v.1
  rw [integrality_under_hasse_derivative_property] at hb'
  rcases Int.units_eq_one_or (f v) with h1 | h1
  · rw [if_pos h1] at hb'
    rw [h1, if_pos (hb'.mpr (by simp))]
  · have kernel_nonzero_2 : f v ≠ 1 := by rw [h1]; decide
    rw [if_neg kernel_nonzero_2] at hb'
    rw [h1, if_neg]
    rw [hb']
    simp

theorem kernel_index_eq_two_pow : (totally_positive_units_subgroup K M).index = 2 ^ (complex_places_filter K M).card := by
  rw [← sign_homomorphism_ker, Subgroup.index_ker,
    (MonoidHom.range_eq_top (f := sign_homomorphism_congruence_subgroups_units K M)).mpr sign_homomorphism_surjective, Subgroup.card_top,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int,
    Nat.card_eq_fintype_card, Fintype.card_coe]

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
