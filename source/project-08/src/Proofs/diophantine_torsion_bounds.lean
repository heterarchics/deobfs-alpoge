module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds

theorem conclusion_from_conditions_diophantine_approximation_and_torsion_2 {B C : ℕ} (hr : canonical_subgroup_is_algebraic) (ho : weierstrass_abc_bound)
    (he : number_field_torsion_height_bound B) (hc : j_invariant_height_bound_diophantine_approximation_and_torsion B C) : curve_j_invariant_height_bound_zmultiples C := by
  intro F _ _ W p T hΔ hp h3 hT hst
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hc F p _ ρ hp h3 h0 hw (he F W p T ρ hΔ hp h3 hT hρ)

theorem conclusion_from_conditions_diophantine_approximation_and_torsion_3 {C : ℕ} (ho : valuation_divisibility_bound_for_torsion) (hc : valuation_divisibility_height_bound_diophantine_approximation_and_torsion_3 C) :
    curve_j_invariant_height_bound_galois C := fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
  hc F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)

theorem conclusion_bound_diophantine_approximation_and_torsion_2 (hs : epsilon_bound_derivation) (hl : local_bound_inequality)
    (hz : global_height_bounds) (hj : degenerate_curve_height_bound) {A : ℕ → ℕ → ℕ} (hA : diophantine_approximation_property_diophantine_approximation_and_torsion A) (d : ℕ) :
    height_bound_with_error_term_valuation_height_bounds_5 d (1 / 3600) (A d 3599) := by
  refine hs d _ _ (by norm_num) (by norm_num) ?_ hl hz hj
  have h := hA d 3599
  norm_num at h ⊢
  exact h

theorem K_n_at_least_one {K : ℕ → ℕ} (hK : growth_bound_property_diophantine_approximation_and_torsion K) (n : ℕ) : 1 ≤ K n := by
  by_contra h
  have h0 : K n = 0 := by omega
  have h2 := hK n 1 1 2 one_pos one_pos (by norm_num) rfl
  rw [h0] at h2
  norm_num at h2

theorem conclusion_bound_diophantine_approximation_and_torsion_3 (hi : abc_inequality_implies_abc_variant) (hh : abc_implies_hall_with_radical)
    (hm : bounded_sixth_power_divisor) (hg : hall_implies_curve_bound_valuation_height_bounds_5_2) {K : ℕ → ℕ} (hK : growth_bound_property_diophantine_approximation_and_torsion K) :
    curve_coefficient_bound_via_hall (1 / 83) (K 82) := by
  have h1 : (1 : ℝ) ≤ K 82 := by exact_mod_cast K_n_at_least_one hK 82
  refine hg _ _ (by norm_num) (by norm_num) h1 hm
    (hh _ _ (by norm_num) (by norm_num) h1 (hi _ _ ?_))
  have h := hK 82
  norm_num at h ⊢
  exact h

theorem conclusion_from_H (he : height_bound_conjecture_diophantine_approximation_and_torsion) {H : ℕ → ℕ → ℕ}
    (hH : height_bound_by_H H) :
    algebraic_bound_by_c fun d g => bound_27_pow_dH_pow_d d (H d g) := fun F _ _ S g hS j hj =>
  he F _ j (hH F S g hS j hj)

theorem conclusion_from_c (hc : finite_solution_set_bound_diophantine_approximation_and_torsion) {c : ℕ → ℕ → ℕ}
    (he : algebraic_bound_by_c c) : cardinality_bound_by_m fun d g => bound_d_times_odd_pow d (c d g) :=
  fun F _ _ S g hS => (Set.encard_le_encard fun j hj => he F S g hS j hj).trans (hc F _ _)

end valuation_height_bounds_4.diophantine_approximation_and_torsion
