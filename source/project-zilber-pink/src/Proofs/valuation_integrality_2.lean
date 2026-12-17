import Mathlib
import Proofs.galois_subgroup_conditions
import Proofs.padic_valuation_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open weight_decomposition_proximity (transcendental_witness)

theorem valuation_of_prime_nondisible_is_one {l : ℕ} [Fact l.Prime] (v : transcendental_witness l) (m : ℕ) (h : ¬ l ∣ m) : v.ν (m : ℂ) = 1 := by
  have e := v.nm (m : ℚ_[l])
  rw [map_natCast] at e
  rw [e]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)

theorem integrality_from_coprime_scaling (auxiliary_result_B : weight_decomposition_proximity.uniform_bounded_prime_existence) (p : ℕ) (w : ℂ)
    (hw : ∀ (l : ℕ) [Fact l.Prime] (v : transcendental_witness l), l ≠ p → v.ν w ≤ 1) :
    ∀ m : ℕ, 0 < m → m.Coprime p → IsIntegral ℤ ((m : ℂ) * w) → IsIntegral ℤ w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro m0 map_ofReal_formula hm
  by_cases h1 : m = 1
  · subst h1; simpa using hm
  obtain ⟨l, hl, hlm⟩ := Nat.exists_prime_and_dvd h1
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨e, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' l hl.ne_one
  have lp : l ≠ p := by
    rintro rfl
    have : l ∣ Nat.gcd (l ^ e * k) l := Nat.dvd_gcd hlm dvd_rfl
    rw [map_ofReal_formula] at this
    exact hl.ne_one (Nat.dvd_one.1 this)
  have kappa_injective : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at m0)
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hlm
    exact hk hlm
  have hex : ∃ a : ℕ, IsIntegral ℤ ((l : ℂ) ^ a * ((k : ℂ) * w)) :=
    ⟨e, by simpa [mul_assoc] using hm⟩
  classical
  have key : IsIntegral ℤ ((k : ℂ) * w) := by
    rcases h : Nat.find hex with _ | a
    · have := Nat.find_spec hex
      rw [h] at this
      simpa using this
    · have s := Nat.find_spec hex
      rw [h] at s
      have subgroup_finiteness_property_base := Nat.find_min hex (show a < Nat.find hex by omega)
      obtain ⟨v, boolean_component_weight⟩ := (auxiliary_result_B l).2.2 _ a _ le_rfl s subgroup_finiteness_property_base
      have h2 : v.ν ((k : ℂ) * w) ≤ 1 := by
        rw [map_mul, valuation_of_prime_nondisible_is_one v k hk, one_mul]
        exact hw l v lp
      have h3 : v.ν ((k : ℂ) * w) ^ (2 * (minpoly ℚ ((k : ℂ) * w)).natDegree) ≤ 1 :=
        pow_le_one₀ (v.ν.nonneg _) h2
      have h4 : (1 : ℝ) < (l : ℝ) ^ (a + 1) :=
        one_lt_pow₀ (by exact_mod_cast hl.one_lt) (Nat.succ_ne_zero a)
      linarith
  have extend_valuation_bound_existence : k < l ^ e * k := by
    have : 1 < l ^ e := Nat.one_lt_pow e0 hl.one_lt
    nlinarith
  exact ih k extend_valuation_bound_existence kappa_injective (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) map_ofReal_formula) key

theorem valuation_implication (auxiliary_result_B : weight_decomposition_proximity.uniform_bounded_prime_existence) : main_axiom_system := by
  intro p z hp hz boolean_component_weight
  obtain ⟨y, y0_in_domain_X, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz).exists_integral_multiple
  have hN : IsIntegral ℤ (((y.natAbs : ℕ) : ℂ) * z) := by
    rcases Int.natAbs_eq y with h | h
    · rw [h] at hy; simpa [zsmul_eq_mul] using hy
    · have : IsIntegral ℤ (-(y • z)) := hy.neg
      rw [h] at this; simpa [zsmul_eq_mul] using this
  have triangular_action_conditions : y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 y0_in_domain_X
  obtain ⟨j, m, hmp, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd triangular_action_conditions p hp.ne_one
  rw [hm] at hN
  refine ⟨j, integrality_from_coprime_scaling auxiliary_result_B p _ ?_ m ?_ ?_ ?_⟩
  · intro l _ v hl
    have lp : ¬ l ∣ p := fun h => hl ((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 h)
    rw [map_mul, map_pow, valuation_of_prime_nondisible_is_one v p lp, one_pow, one_mul]
    exact boolean_component_weight l v hl
  · exact Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hm; exact triangular_action_conditions hm)
  · exact ((Nat.Prime.coprime_iff_not_dvd hp).2 hmp).symm
  · convert hN using 1; push_cast; ring

theorem valuation_instance_unconditional_frame_derivation_lift : main_axiom_system := valuation_implication weight_decomposition_proximity.contraction_like_map.auxiliary_result_B

end almost_complex_lattice_automorphic.valuation_integrality_spectral
