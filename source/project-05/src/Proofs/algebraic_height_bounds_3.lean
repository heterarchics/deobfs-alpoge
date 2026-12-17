module
public import Proofs.orbit_prime_divisors
public import Proofs.height_valuation_lower_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Real Module Height Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding rigid_pair

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_lt_one_bounded (v : HeightOneSpectrum (𝓞 F)) {y : F}
    (hy : v.valuation F y < 1) : v.valuation F y ≤ WithZero.exp (-1) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  simpa using hy

private lemma valuation_strictly_smaller_bounded (v : HeightOneSpectrum (𝓞 F)) {y z : F}
    (hz : v.valuation F z < 1) (hyz : v.valuation F y < v.valuation F z) :
    v.valuation F y ≤ WithZero.exp (-2) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  exact hyz.trans_le ((valuation_lt_one_bounded v hz).trans (by norm_num))

private lemma small_valuation_log_bound (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0)
    (k : ℕ) (hk : v.valuation F y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal) ≤ log⁺ (FinitePlace.mk v y⁻¹) := by
  have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal :=
    mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hle : FinitePlace.mk v y ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(k : ℤ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hk
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at this
    exact_mod_cast this
  have hpos : 0 < FinitePlace.mk v y := FinitePlace.pos_iff.2 hy
  rw [map_inv₀, ← log_pow, posLog_apply]
  refine (log_le_log (by positivity) ?_).trans (le_max_right _ _)
  rw [zpow_neg, zpow_natCast] at hle
  exact le_inv_of_le_inv₀ hpos (by simpa using hle)

private lemma finite_place_support_finite_algebraic_height_bounds_2 {y : F} (hy : y ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => log⁺ (FinitePlace.mk v y⁻¹)).Finite := by
  have h := FinitePlace.hasFiniteMulSupport (K := F) (inv_ne_zero hy)
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v boolean_component_weight => ?_
  contrapose! boolean_component_weight
  simp only [Set.mem_preimage, Function.mem_mulSupport, not_not] at boolean_component_weight
  simp only [Function.mem_support, not_not]
  exact boolean_component_weight ▸ posLog_one

private lemma sum_finite_place_log_le_height {y : F} :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ (FinitePlace.mk v y⁻¹) ≤ logHeight₁ y := by
  have h : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ (FinitePlace.mk v y⁻¹) =
      ∑ᶠ w : FinitePlace F, log⁺ (w y⁻¹) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w => log⁺ (w y⁻¹))
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq, h, le_add_iff_nonneg_left]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg

private lemma height_bound_via_eval_nonzero (P : F[X]) {x : F} (hx : P.eval x ≠ 0) :
    2 * count_roots_mod_n P x - minimal_valuation_sum P x ≤ ht (P.eval x) := by
  classical
  rw [count_roots_mod_n, minimal_valuation_sum, ht]
  set y := P.eval x
  have ha := finite_place_support_finite_algebraic_height_bounds_2 hx
  have hsub (Q : HeightOneSpectrum (𝓞 F) → Prop) [DecidablePred Q]
      (hQ : ∀ v, Q v → v.valuation F y < 1) :
      (fun v => if Q v then log (Ideal.absNorm v.asIdeal) else 0).support ⊆ ha.toFinset := by
    intro v boolean_component_weight
    have h_q_exists_5 : Q v := by_contra fun h => boolean_component_weight (ite_eq_right_iff.2 fun h' => (h h').elim)
    have := small_valuation_log_bound v hx 1 (by simpa using valuation_lt_one_bounded v (hQ v h_q_exists_5))
    have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
      log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    push_cast at this
    linarith
  simp only [finsum_eq_if]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub _ fun v h => h.2),
    finsum_eq_finsetSum_of_support_subset _ (hsub _ fun v h => h.2.1), mul_div_assoc',
    ← sub_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ sum_finite_place_log_le_height) (Nat.cast_nonneg _)
  rw [finsum_eq_finsetSum_of_support_subset (fun v => log⁺ (FinitePlace.mk v y⁻¹))
    ha.coe_toFinset.ge, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := small_valuation_log_bound v hx 1
  have h2 := small_valuation_log_bound v hx 2
  push_cast at h1 h2
  split_ifs with hA hB hB
  · linarith [h1 (by simpa using valuation_lt_one_bounded v hA.2)]
  · push Not at hB
    obtain ⟨z, hz, hyz⟩ := hB hA.1 hA.2
    linarith [h2 (by simpa using valuation_strictly_smaller_bounded v hz hyz)]
  · exact (hA ⟨hB.1, hB.2.1⟩).elim
  · simpa using posLog_nonneg

private lemma aux_function_upper_bound_algebraic_height_bounds_2 (P : F[X]) {x : F} (hx : P.eval x ≠ 0) :
    normalized_log_height_at P x ≤ large_valuation_log_sum x + count_roots_mod_n P x := by
  classical
  let A : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hA (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ A v := log_natCast_nonneg _
  let s := support_finset x ∪ support_finset (P.eval x)
  have degree_bound_eq_2 (v : HeightOneSpectrum (𝓞 F)) (h : 1 < v.valuation F x) : v ∈ s := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    exact Finset.mem_union_left _ ((mem_support_iff_valuation_ne_one hx0).2 h.ne')
  have house_zero_eq_zero_house_function_and_theta_polynomials (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (P.eval x) < 1) : v ∈ s :=
    Finset.mem_union_right _ ((mem_support_iff_valuation_ne_one hx).2 h.ne)
  have hfin (Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : ∀ v, Q v → v ∈ s) :
      (Function.support fun v => ∑ᶠ (_ : Q v), A v).Finite := by
    refine s.finite_toSet.subset fun v boolean_component_weight => ?_
    by_contra h
    exact boolean_component_weight (show ∑ᶠ (_ : Q v), A v = 0 by rw [finsum_eq_if, ite_eq_right fun hv' => h (hQ v hv')])
  have hT := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1)
    fun v h => h.elim (degree_bound_eq_2 v) (house_zero_eq_zero_house_function_and_theta_polynomials v)
  have hP := hfin (fun v => 1 < v.valuation F x) degree_bound_eq_2
  have hR := hfin (fun v => v.valuation F x ≤ 1 ∧ v.valuation F (P.eval x) < 1)
    fun v h => house_zero_eq_zero_house_function_and_theta_polynomials v h.2
  have existence_special_eigenvector (v : HeightOneSpectrum (𝓞 F)) :
      ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1), A v ≤
        ∑ᶠ (_ : 1 < v.valuation F x), A v +
          ∑ᶠ (_ : v.valuation F x ≤ 1 ∧ v.valuation F (P.eval x) < 1), A v := by
    simp only [finsum_eq_if]
    split_ifs with h₁ h₂ h₃ h₃ h₂ h₃ <;> first
      | linarith [hA v]
      | exact absurd ⟨not_lt.1 h₂, h₁.resolve_left h₂⟩ h₃
  rw [normalized_log_height_at, large_valuation_log_sum, count_roots_mod_n, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← finsum_add_distrib hP hR]
  exact finsum_le_finsum hT ((hP.union hR).subset (Function.support_add _ _)) existence_special_eigenvector

private lemma lift_growth_inequality_algebraic_height_bounds_2_3 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * G g + (g + 1) ^ 2 ≤ G' g := by
  have h₀ := hG.1.grows_at_least_b_plus_two g
  have h₁ : G g ≤ G^[1] g := le_rfl
  have h₂ : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have h₃ : 2 ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have h₄ : G g + G g ≤ G^[2] g := hG.1.c_plus_8_le_C h₁ h₁
  have h₅ : (g + 1) ^ 2 ≤ G^[2] g := hG.1.two_pow_q_le_C h₂ h₃
  have : G g + G g + (g + 1) ^ 2 ≤ G^[3] g := hG.1.c_plus_8_le_C h₄ h₅
  rw [two_mul]
  exact Lift.le hG this (by norm_num)

theorem lift_preserves_height_inequality_algebraic_height_bounds_2_2 : lift_preserves_height_inequality_algebraic_height_bounds_2_3 := by
  intro G G' hG complex_sign_to_zmod2 F _ _ g₀ has_deriv_at_smul_single g P hg hP hsep x hx
  have h_applied_2 := has_deriv_at_smul_single g P hg hP hsep x hx
  have log_height_division_bound := aux_function_upper_bound_algebraic_height_bounds_2 P hx
  have degree_bound_eq_2 := height_lower_bound_valuation_height_bounds_5_2 F x
  have h_approx_bound_12 := height_elem_nonneg x
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [g.cast_nonneg (α := ℝ)]
  have eps_bound_sum := mul_le_mul_of_nonneg_right hε h_approx_bound_12
  have hC : (2 * G g + (g + 1) ^ 2 : ℝ) ≤ G' g := by exact_mod_cast lift_growth_inequality_algebraic_height_bounds_2_3 hG g
  have h_thousand_le : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have bounded_integral_power_and_root : ((P.natDegree : ℝ) - 3) * ht x ≤ count_roots_mod_n P x + G g := by nlinarith
  refine ⟨by nlinarith [sq_nonneg ((g : ℝ) + 1)], ?_⟩
  have v_le_bound_expr := height_bound_via_eval_nonzero P hx
  have h_main_result_2 := complex_sign_to_zmod2 F P P.natDegree g x le_rfl fun k => hP.2 k
  have hn : (P.natDegree : ℝ) ≤ g := by exact_mod_cast hP.1
  have hsq : ((P.natDegree : ℝ) + 1) * ((g : ℝ) + 1) ≤ ((g : ℝ) + 1) ^ 2 := by
    rw [sq]
    gcongr
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
