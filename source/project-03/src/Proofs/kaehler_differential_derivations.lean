module
public import Proofs.dual_derivations_polynomial

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.dual_derivations_frobenius

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ}

theorem kaehler_differential_linear_independent_dual_derivations_frobenius (hB : dual_kaehler_jacobian_transcendence) {T : Fin g → F} (h : AlgebraicIndependent dual_algebraic_closure_Q T) :
    LinearIndependent F fun i => KaehlerDifferential.D dual_algebraic_closure_Q F (T i) := by
  by_contra hn
  apply ((hB dual_algebraic_closure_Q F g T).2.1.1 h)
  simp only [eval_2, one_smul]
  exact (exteriorPower.ιMulti F g).map_linearDependent _ hn

public theorem dual_derivations_exist_instance : dual_derivations_exist_dual_derivations_frobenius := by
  intro F _ _ s v g T hB boolean_component_weight hT
  obtain ⟨-, -, D, hD⟩ := (hB dual_algebraic_closure_Q F g T).2.2 hT.basis
  have hli := kaehler_differential_linear_independent_dual_derivations_frobenius hB hT.basis.1
  have coeff : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D dual_algebraic_closure_Q F f = ∑ j, a j • KaehlerDifferential.D dual_algebraic_closure_Q F (T j) → ∀ j, D j f = a j := by
    intro f a ha j
    have := Fintype.linearIndependent_iff.1 hli (fun j => D j f - a j) (by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← ha, sub_self])
    exact sub_eq_zero.1 (this j)
  have hint : ∀ j f, v f ≤ 1 → v (D j f) ≤ 1 := by
    intro j f hf
    obtain ⟨a, ha, hda⟩ := hT.span f hf
    rw [coeff f a hda j]
    exact ha j
  refine ⟨D, fun i j =>
    coeff (T i) (fun j => if i = j then 1 else 0) (by simp [ite_smul, Finset.sum_ite_eq]) j, hint, fun j f hf => ?_⟩
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · simp [rational_in_zmultiples_implies_zero]
  obtain ⟨K, π, hSK, -, pi_ne_zero_2, h_level_bound_2, complex_sign_to_zmod2⟩ := boolean_component_weight.level {f}
  obtain ⟨n, hn⟩ := complex_sign_to_zmod2 f (hSK (by simp)) rational_in_zmultiples_implies_zero
  have zero_character_bounded_denominator : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 pi_ne_zero_2)
  have hn1 : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ zero_character_bounded_denominator h_level_bound_2).1 (hn ▸ hf)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn1.le
  rw [zpow_natCast] at hn
  have hm : m ≠ 0 := by omega
  have hc : π ^ m ≠ 0 := pow_ne_zero _ pi_ne_zero_2
  have hvc : v (algebraMap dual_algebraic_closure_Q F (π ^ m)) = s.v π ^ m := by rw [boolean_component_weight.const, map_pow]
  obtain ⟨u, hu⟩ : ∃ u, u = (algebraMap dual_algebraic_closure_Q F (π ^ m))⁻¹ * f := ⟨_, rfl⟩
  have hfu : f = π ^ m • u := by
    rw [Algebra.smul_def, hu, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hc), one_mul]
  have hu1 : v u ≤ 1 := by
    rw [hu, map_mul, map_inv₀, hvc, hn, inv_mul_cancel₀ (pow_ne_zero _ zero_character_bounded_denominator.ne')]
  rw [hfu, (D j).map_smul, Algebra.smul_def, map_mul, hvc]
  calc s.v π ^ m * v (D j u) ≤ s.v π ^ m * 1 := mul_le_mul_of_nonneg_left (hint j u hu1) zero_le
    _ < 1 := by rw [mul_one]; exact pow_lt_one₀ zero_character_bounded_denominator.le h_level_bound_2 hm

end bounded_height_framework.gaussian_theta_transformations.Dual.dual_derivations_frobenius
