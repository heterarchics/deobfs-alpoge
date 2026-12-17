module

public import Proofs.weierstrass_addition_formula_2

public section

namespace valuation_height_bounds_3

open PeriodPair

private lemma cubic_roots_factorization_and_discriminant {g₂ g₃ e₁ e₂ e₃ : ℂ} (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0)
    (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0) (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0 ∧
      ∀ x : ℂ, 4 * x ^ 3 - g₂ * x - g₃ = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
  have h_eqn_zero : 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂ = 0 := by
    have : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂) = 0 := by linear_combination h₁ - h₂
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h₁₂)
  have h_quadratic_eq_2 : 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂ = 0 := by
    have : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂) = 0 := by linear_combination h₁ - h₃
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h₁₃)
  have h_e_def : e₃ = -e₁ - e₂ := by
    have : (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination (h_eqn_zero - h_quadratic_eq_2) / 4
    linear_combination (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h₂₃)
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by linear_combination -h_eqn_zero
  have hg₃ : g₃ = -4 * e₁ * e₂ * (e₁ + e₂) := by linear_combination e₁ * h_eqn_zero - h₁
  subst h_e_def hg₂ hg₃
  refine ⟨?_, fun x ↦ by ring⟩
  have h₁₃' : 2 * e₁ + e₂ ≠ 0 := fun h ↦ h₁₃ (by linear_combination h)
  have h₂₃' : e₁ + 2 * e₂ ≠ 0 := fun h ↦ h₂₃ (by linear_combination h)
  rw [show (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2)) ^ 3 - 27 * (-4 * e₁ * e₂ * (e₁ + e₂)) ^ 2 =
    16 * ((e₁ - e₂) * (2 * e₁ + e₂) * (e₁ + 2 * e₂)) ^ 2 by ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr h₁₂) h₁₃') h₂₃'))

private lemma noninteger_rational_combination_not_in_lattice (L : PeriodPair) (α β : ℚ) (h : α.den ≠ 1 ∨ β.den ≠ 1)
    {x : ℂ} (hx : x = α * L.ω₁ + β * L.ω₂) : x ∉ L.lattice := by
  rw [hx, mul_ω₁_add_mul_ω₂_mem_lattice]
  tauto

private lemma derivative_weierstrassP_vanishes_on_half_lattice (L : PeriodPair) {z : ℂ}
    (h : 2 * z ∈ L.lattice) : L.derivWeierstrassP z = 0 := by
  have h' := L.derivWeierstrassP_sub_coe z ⟨2 * z, h⟩
  rw [show z - ((⟨2 * z, h⟩ : L.lattice) : ℂ) = -z by push_cast; ring,
    derivWeierstrassP_neg] at h'
  linear_combination -h' / 2

private lemma weierstrass_p_cubic_equation (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice)
    (h : 2 * z ∈ L.lattice) :
    4 * L.weierstrassP z ^ 3 - L.g₂ * L.weierstrassP z - L.g₃ = 0 := by
  have h' := L.derivWeierstrassP_sq z hz
  rw [derivative_weierstrassP_vanishes_on_half_lattice L h] at h'
  linear_combination -h'

private lemma equal_weierstrassP_implies_half_lattice (hF : weierstrass_p_surjectivity_and_fiber_structure) {L : PeriodPair}
    {z h : ℂ} (hz : z ∉ L.lattice) (hh : h ∉ L.lattice) (h₂ : 2 * h ∈ L.lattice)
    (he : L.weierstrassP z = L.weierstrassP h) : 2 * z ∈ L.lattice := by
  rcases (hF L).2 z hz h hh he with h' | h'
  · rw [show 2 * z = z - h + (z - h) + 2 * h by ring]
    exact add_mem (add_mem h' h') h₂
  · rw [show 2 * z = z + h + (z + h) - 2 * h by ring]
    exact sub_mem (add_mem h' h') h₂

private lemma weierstrassP_injective_mod_lattice (hF : weierstrass_p_surjectivity_and_fiber_structure) {L : PeriodPair} {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (h₁ : z - w ∉ L.lattice) (h₂ : z + w ∉ L.lattice) :
    L.weierstrassP z ≠ L.weierstrassP w :=
  fun h ↦ ((hF L).2 z hz w hw h).elim h₁ h₂

theorem discriminant_zeros_main_result : discriminant_zeros_implication := by
  intro hF L
  have ha : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hb : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hc : L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice :=
    noninteger_rational_combination_not_in_lattice L (1 / 2) (1 / 2) (by norm_num) (by push_cast; ring)
  have ha₂ : 2 * (L.ω₁ / 2) ∈ L.lattice := by convert L.ω₁_mem_lattice using 1; ring
  have hb₂ : 2 * (L.ω₂ / 2) ∈ L.lattice := by convert L.ω₂_mem_lattice using 1; ring
  have hc₂ : 2 * (L.ω₁ / 2 + L.ω₂ / 2) ∈ L.lattice := by
    convert add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice using 1; ring
  have hab := weierstrassP_injective_mod_lattice hF ha hb
    (noninteger_rational_combination_not_in_lattice L (1 / 2) (-1 / 2) (by norm_num) (by push_cast; ring))
    (noninteger_rational_combination_not_in_lattice L (1 / 2) (1 / 2) (by norm_num) (by push_cast; ring))
  have hac := weierstrassP_injective_mod_lattice hF ha hc
    (noninteger_rational_combination_not_in_lattice L 0 (-1 / 2) (by norm_num) (by push_cast; ring))
    (noninteger_rational_combination_not_in_lattice L 1 (1 / 2) (by norm_num) (by push_cast; ring))
  have hbc := weierstrassP_injective_mod_lattice hF hb hc
    (noninteger_rational_combination_not_in_lattice L (-1 / 2) 0 (by norm_num) (by push_cast; ring))
    (noninteger_rational_combination_not_in_lattice L (1 / 2) 1 (by norm_num) (by push_cast; ring))
  obtain ⟨hdisc, eval_depth_eq⟩ := cubic_roots_factorization_and_discriminant (weierstrass_p_cubic_equation L ha ha₂)
    (weierstrass_p_cubic_equation L hb hb₂) (weierstrass_p_cubic_equation L hc hc₂) hab hac hbc
  refine ⟨hdisc, fun z hz ↦ ⟨fun hz₀ ↦ ?_, derivative_weierstrassP_vanishes_on_half_lattice L⟩⟩
  have hP := L.derivWeierstrassP_sq z hz
  rw [hz₀, eval_depth_eq, sq, zero_mul, eq_comm] at hP
  rcases mul_eq_zero.mp hP with h | h
  · norm_num at h
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact equal_weierstrassP_implies_half_lattice hF hz ha ha₂ (sub_eq_zero.mp h)
    · exact equal_weierstrassP_implies_half_lattice hF hz hb hb₂ (sub_eq_zero.mp h)
  · exact equal_weierstrassP_implies_half_lattice hF hz hc hc₂ (sub_eq_zero.mp h)

end valuation_height_bounds_3
