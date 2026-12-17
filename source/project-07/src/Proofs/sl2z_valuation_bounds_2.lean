module
public import Proofs.modular_invariant_axioms
public import Proofs.sl2z_theta_modular_action
import Proofs.sl2_integrality_bound
import Proofs.q_expansion_conjecture

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma sl2z_mul_vec_compat {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma exists_prime_det_matrix_for_special_point (c : ℕ) : ∃ (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ),
    l.Prime ∧ A.det = l ∧ perm_preserves_agreement_sets A (special_point_in_upper_half_plane c) (special_point_in_upper_half_plane c) := by
  by_cases hc : c = 0
  · refine ⟨3, !![1, -1; 1, 2], Nat.prime_three, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [special_point_in_upper_half_plane, hc, ↓reduceIte, UpperHalfPlane.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp <;> nlinarith [h3]
  · refine ⟨2, !![1, -1; 1, 1], Nat.prime_two, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    simp only [special_point_in_upper_half_plane, hc, ↓reduceIte, UpperHalfPlane.coe_I, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp

private lemma cyclotomic_subring_member_is_integral {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ cyclotomic_subring p) : IsIntegral ℤ y := by
  have hle : cyclotomic_subring p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold cyclotomic_subring
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have house_pow_le_pow_house : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [house_pow_le_pow_house]
  exact hle hy

private lemma valuation_of_divisor_is_one {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

theorem valuation_of_difference_is_one (hT : axiom_bundle_for_modular_invariant_program) {M : Type} [Field M]
    [NumberField M] (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (c : ℕ)
    (g : SL(2, ℤ)) (Ξ : (Fin 2 → ZMod p) → M)
    (h_stabilizer_3 : ∀ v, v ≠ 0 → ιM (Ξ v) = power_of_twelve_p (index_select_by_c c) p *
      scaled_weierstrass_triple (index_select_by_c c) p v (g • special_point_in_upper_half_plane c))
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U : SL(2, ℤ), U • (g • special_point_in_upper_half_plane c) = g • special_point_in_upper_half_plane c →
      b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := index_select_by_c c with hk
  set τ := special_point_in_upper_half_plane c with hτ
  have hpre : ∀ v : Fin 2 → ZMod p, ∃ v', (g.1.map ((↑) : ℤ → ZMod p)).mulVec v' = v := fun v =>
    ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec v, by rw [← sl2z_mul_vec_compat, mul_inv_cancel]; simp⟩
  obtain ⟨a', rfl⟩ := hpre a
  obtain ⟨b', rfl⟩ := hpre b
  have ha' : a' ≠ 0 := fun h => ha (by rw [h, Matrix.mulVec_zero])
  have hb' : b' ≠ 0 := fun h => hb (by rw [h, Matrix.mulVec_zero])
  have hab' : ∀ U ∈ stabilizer_generators c, b' ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a' := by
    intro U hU h_exists_3
    have hfix : (g * U * g⁻¹) • (g • τ) = g • τ := by
      rw [mul_smul, mul_smul, inv_smul_smul, (stabilizer_characterization_valuation_height_bounds_5 c U).2 hU]
    apply hab _ hfix
    rw [h_exists_3]
    simp only [← sl2z_mul_vec_compat, inv_mul_cancel_right]
  obtain ⟨kernel_nonzero, m, hm⟩ :=
    theta_distinct_and_integrality_general single_function_q_expansion_conjecture_valuation_height_bounds_5_2 ha' hb' hab'
  have ih_conclusion : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a')) =
      power_of_twelve_p k p * scaled_weierstrass_triple k p a' τ := by
    rw [h_stabilizer_3 _ ha, hT.theta_covariance]
  have h_witness_40 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b')) =
      power_of_twelve_p k p * scaled_weierstrass_triple k p b' τ := by
    rw [h_stabilizer_3 _ hb, hT.theta_covariance]
  obtain ⟨l, A, hl, hA, h_tau_pos⟩ := exists_prime_det_matrix_for_special_point c
  have h_coeff_bound_9 : IsIntegral ℤ (modular_j_invariant_ratio (g • τ)) := by
    rw [(hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding.2 τ (g • τ)).2 ⟨g, rfl⟩ |>.symm]
    exact integral_j_invariant_from_matrix hT hl hA h_tau_pos
  have hint : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := by
    intro v boolean_component_weight
    have hC : IsIntegral ℤ (ιM.toIntAlgHom (Ξ v)) := by
      rw [RingHom.toIntAlgHom_apply, h_stabilizer_3 v boolean_component_weight]
      exact integrality_of_special_value hT k p h_coeff_bound_9 boolean_component_weight
    exact w'.valuation_le_one (K := M)
      (⟨Ξ v, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
  have h_val_divisor_one : w'.valuation M ((6 * p : ℕ) : M) = 1 := valuation_of_divisor_is_one hw' dvd_rfl
  have v_comp_mu_eq : w'.valuation M (power_of_twelve_p k p : M) = 1 := by
    rw [power_of_twelve_p, Nat.cast_pow, map_pow, show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul,
      map_mul, valuation_of_divisor_is_one hw' (Dvd.dvd.mul_right (by norm_num) p), h_val_divisor_one,
      one_mul, one_pow]
  set d : M := Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b') -
    Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a') with hd
  have hμ0 : ((power_of_twelve_p k p : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (by positivity))
  have h_w_nonneg : scaled_weierstrass_triple k p b' τ - scaled_weierstrass_triple k p a' τ ≠ 0 := sub_ne_zero.2 kernel_nonzero
  have h_inv_eq : ιM d = power_of_twelve_p k p * (scaled_weierstrass_triple k p b' τ - scaled_weierstrass_triple k p a' τ) := by
    rw [hd, map_sub, ih_conclusion, h_witness_40]
    ring
  have moller_character_formula : d ≠ 0 := fun h => by
    have h' := h_inv_eq
    rw [h, map_zero] at h'
    exact mul_ne_zero hμ0 h_w_nonneg h'.symm
  set y : M := (power_of_twelve_p k p : M) * ((6 * p : ℕ) : M) ^ m / d with hy
  have y_eq_xi_a : ιM y = (6 * p : ℂ) ^ m / (scaled_weierstrass_triple k p b' τ - scaled_weierstrass_triple k p a' τ) := by
    rw [hy, map_div₀, map_mul, map_pow, map_natCast, map_natCast, h_inv_eq]
    push_cast
    field_simp
  have h_decomp_2 : IsIntegral ℤ (ιM y) := by
    have : Algebra.IsIntegral ℤ (cyclotomic_subring p) := ⟨fun z =>
      (isIntegral_algHom_iff (cyclotomic_subring p).subtype.toIntAlgHom Subtype.val_injective).1
        (cyclotomic_subring_member_is_integral z.2)⟩
    rw [y_eq_xi_a]
    exact isIntegral_trans _ hm
  have hy1 : w'.valuation M y ≤ 1 :=
    w'.valuation_le_one (K := M) (⟨y, (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 h_decomp_2⟩ : 𝓞 M)
  have hdy : d * y = (power_of_twelve_p k p : M) * ((6 * p : ℕ) : M) ^ m := by
    rw [hy, mul_div_cancel₀ _ moller_character_formula]
  have independent_on_Z : 1 ≤ w'.valuation M d := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) hdy
    rw [map_mul, map_mul, map_pow, v_comp_mu_eq, h_val_divisor_one, one_pow, one_mul] at h
    exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
  have hle : w'.valuation M d ≤ 1 :=
    ((w'.valuation M).map_sub _ _).trans (max_le (hint _ hb) (hint _ ha))
  rw [Valuation.map_sub_swap]
  exact le_antisymm hle independent_on_Z

end valuation_height_bounds_4
