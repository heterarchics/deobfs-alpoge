module

public import Proofs.valuation_trace_equivalence
public import Proofs.integral_closure_transcendental

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace uniformizer_existence

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem uniformizer_from_valuation_condition {O : ValuationSubring K} {π : K} (hπ : π ∈ O) (hlt : O.valuation π < 1)
    (kernel_nonzero : π ≠ 0)
    (fraction_surj : ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    is_uniformizer_valuation_transcendence_main K O π := by
  refine ⟨hπ, kernel_nonzero, fun x _ ↦ ⟨fun hxl ↦ ?_, ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact ⟨0, O.zero_mem, by rw [hx0, mul_zero]⟩
    obtain ⟨a, b, hab⟩ := fraction_surj x hx0
    have h_diag_bound : O.valuation π ≠ 0 := (_root_.map_ne_zero _).2 kernel_nonzero
    have h_gamma_bound_4 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 hπ
    have hba : b < a := by
      by_contra h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [pow_add, ← mul_assoc, mul_comm (O.valuation x), mul_assoc] at hab
      have h1 : O.valuation x * O.valuation π ^ d = 1 :=
        mul_left_cancel₀ (pow_ne_zero a h_diag_bound) (hab.trans (mul_one _).symm)
      exact absurd h1 (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h_gamma_bound_4 d)) hxl))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hba
    have hvx : O.valuation x = O.valuation π ^ (d + 1) := by
      rw [add_assoc, pow_add, mul_comm (O.valuation π ^ b)] at hab
      exact mul_right_cancel₀ (pow_ne_zero b h_diag_bound) hab
    refine ⟨x / π, (O.valuation_le_one_iff _).1 ?_, by field_simp⟩
    rw [map_div₀, hvx, pow_succ, mul_div_cancel_right₀ _ h_diag_bound]
    exact pow_le_one' h_gamma_bound_4 d
  · rintro ⟨y, hy, rfl⟩
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff y).2 hy)) hlt

theorem existence_of_uniformizer_uniformizer_existence [CharZero k] {s : K} (hs : Transcendental k s) [FiniteDimensional k⟮s⟯ K]
    {O : ValuationSubring K} (hO : valuation_subring_contains_base k K O) (h_remainder_6 : s ∈ O) (hx : ∃ x : K, x ∉ O) :
    ∃ π : K, is_uniformizer_valuation_transcendence_main K O π := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let A := Algebra.adjoin k ({s} : Set K)
  have : IsPrincipalIdealRing A := integral_closure_module_basis.principal_ideal_ring_for_transcendental_adjoin hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := k⟮s⟯) (L := K)
  have : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension (A := A) (K := k⟮s⟯) (L := K)
  have h_param_scheme : ∀ c : C, (c : K) ∈ O := fun c ↦ (integral_closure_module_basis.integral_closure_characterization_transcendental_adjoin_structure s c).2 c.2 O hO h_remainder_6
  let φ : C →+* O := (algebraMap C K).codRestrict O h_param_scheme
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, h_x_ne_zero⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply h_x_ne_zero
    have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have uniform_height_bound_for_large_k : b ∉ p := by rw [hp, Ideal.mem_bot]; exact corollary_Q
    rw [← O.valuation_le_one_iff, map_div₀, show O.valuation (algebraMap C K b) = 1 from hunit b uniform_height_bound_for_large_k, div_one]
    exact (O.valuation_le_one_iff _).2 (h_param_scheme a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have house_pow_le_pow_house : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
      (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have fraction_surj : ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := house_pow_le_pow_house a ha0
    obtain ⟨n, hn⟩ := house_pow_le_pow_house b corollary_Q
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 corollary_Q)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have h_val_lt_one_3 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := house_pow_le_pow_house c hc0
  have h_gamma_bound_4 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    rw [hn, pow_zero] at h_val_lt_one_3
    exact lt_irrefl _ h_val_lt_one_3
  have h_diag_bound : O.valuation π ≠ 0 := by
    intro h
    have h_c0_ne_zero : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow quadratic_form_real_part_nonnegativity] at hn
    exact h_c0_ne_zero ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := by
    refine lt_of_le_of_ne h_gamma_bound_4 fun h ↦ ?_
    rw [hn, h, one_pow] at h_val_lt_one_3
    exact lt_irrefl _ h_val_lt_one_3
  exact ⟨π, uniformizer_from_valuation_condition (ψ ϖ).2 hlt (fun h ↦ h_diag_bound (by rw [h, map_zero])) fraction_surj⟩

end uniformizer_existence

open uniformizer_existence in
theorem valuation_subring_uniformizer_main : uniformizer_existence := by
  intro k K _ _ _ _ t ht hfin O hO hx
  rcases O.mem_or_inv_mem t with h | h
  · exact existence_of_uniformizer_uniformizer_existence ht hO h hx
  · have ht' : Transcendental k t⁻¹ := fun h' ↦ ht (by simpa using h'.inv)
    have heq : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))
    have : FiniteDimensional k⟮t⁻¹⟯ K := by rw [heq]; exact hfin
    exact existence_of_uniformizer_uniformizer_existence ht' hO h hx

end bounded_height_framework.valuation_transcendence_main
