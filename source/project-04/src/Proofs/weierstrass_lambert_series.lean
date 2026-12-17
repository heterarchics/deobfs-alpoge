import Mathlib
import Proofs.weierstrass_elliptic_functions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z

noncomputable section

theorem lambert_series_cast_add_eval {l : ℂ} (Λ : lattice_relation_data l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.teichmuller_product z (Fin.castAdd 4 i) = Λ.shifted_weierstrass_p_lattice_relation_evaluation i (z i) := by
  rw [lattice_relation_data.teichmuller_product, Fin.addCases_left]

theorem lambert_series_nat_add_eval {l : ℂ} (Λ : lattice_relation_data l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.teichmuller_product z (Fin.natAdd 4 i) = Λ.half_deriv_weierstrass_p_lattice_relation_evaluation i (z i) := by
  rw [lattice_relation_data.teichmuller_product, Fin.addCases_right]

theorem weierstrass_polynomial_eval_identity (L : PeriodPair) (c w : ℂ) (hw : w ∉ L.lattice) :
    (shifted_weierstrass_polynomial L c).eval (PeriodPair.weierstrassP L w - c / 3) =
      (PeriodPair.derivWeierstrassP L w / 2) ^ 2 := by
  simp only [shifted_weierstrass_polynomial, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  rw [div_pow, PeriodPair.derivWeierstrassP_sq L w hw]
  ring

theorem weierstrass_polynomial_monic (L : PeriodPair) (c : ℂ) : (shifted_weierstrass_polynomial L c).Monic := by
  unfold shifted_weierstrass_polynomial
  monicity!

theorem weierstrass_polynomial_degree_le_3 (L : PeriodPair) (c : ℂ) : (shifted_weierstrass_polynomial L c).natDegree ≤ 3 := by
  unfold shifted_weierstrass_polynomial
  compute_degree

theorem monic_cubic_distinct_roots_separable (P : Polynomial ℂ) (hm : P.Monic) (hd : P.natDegree ≤ 3) (r1 r2 real_inequality_convexity : ℂ)
    (h1 : P.eval r1 = 0) (h2 : P.eval r2 = 0) (h3 : P.eval real_inequality_convexity = 0) (h12 : r1 ≠ r2)
    (h13 : r1 ≠ real_inequality_convexity) (h23 : r2 ≠ real_inequality_convexity) : P.Separable := by
  have kernel_nonzero : P ≠ 0 := hm.ne_zero
  have hnd : (r1 ::ₘ r2 ::ₘ {real_inequality_convexity} : Multiset ℂ).Nodup := by simp [h12, h13, h23]
  have hle : (r1 ::ₘ r2 ::ₘ {real_inequality_convexity} : Multiset ℂ) ≤ P.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rw [Polynomial.mem_roots kernel_nonzero]
    rcases hx with rfl | rfl | rfl <;> assumption
  have heq : (r1 ::ₘ r2 ::ₘ {real_inequality_convexity} : Multiset ℂ) = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using (P.card_roots').trans hd)
  rw [← Polynomial.nodup_roots_iff_of_splits kernel_nonzero (IsAlgClosed.splits P), ← heq]
  exact hnd

def sup_icIci_family (L : PeriodPair) (a b : ℚ) : ℂ := (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂

theorem rational_lattice_point_mem_iff_integer (L : PeriodPair) (a b : ℚ) :
    sup_icIci_family L a b ∈ L.lattice ↔ a.den = 1 ∧ b.den = 1 :=
  PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice

theorem rational_lattice_point_sub (L : PeriodPair) (a b a' b' : ℚ) :
    sup_icIci_family L a b - sup_icIci_family L a' b' = sup_icIci_family L (a - a') (b - b') := by
  simp only [sup_icIci_family]
  push_cast
  ring

theorem deriv_wp_vanishes_at_half_lattice (L : PeriodPair) (a b : ℚ) (ha : (2 * a).den = 1) (hb : (2 * b).den = 1) :
    PeriodPair.derivWeierstrassP L (sup_icIci_family L a b) = 0 := by
  have h2 : sup_icIci_family L (2 * a) (2 * b) ∈ L.lattice := (rational_lattice_point_mem_iff_integer L _ _).2 ⟨ha, hb⟩
  have hneg := PeriodPair.derivWeierstrassP_neg L (sup_icIci_family L a b)
  have hsub := PeriodPair.derivWeierstrassP_sub_coe L (sup_icIci_family L a b) ⟨_, h2⟩
  have e : sup_icIci_family L a b - sup_icIci_family L (2 * a) (2 * b) = -sup_icIci_family L a b := by
    simp only [sup_icIci_family]
    push_cast
    ring
  simp only at hsub
  rw [e, hneg] at hsub
  have : (2 : ℂ) * PeriodPair.derivWeierstrassP L (sup_icIci_family L a b) = 0 := by
    linear_combination -hsub
  simpa using this

theorem modular_polynomial_is_separable (hinj : injectivity_on_nonlattice) (L : PeriodPair) (c : ℂ) : (shifted_weierstrass_polynomial L c).Separable := by
  have hr : ∀ a b : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (shifted_weierstrass_polynomial L c).eval (PeriodPair.weierstrassP L (sup_icIci_family L a b) - c / 3) = 0 := by
    intro a b ha hb hn
    rw [weierstrass_polynomial_eval_identity L c _ (fun h => hn ((rational_lattice_point_mem_iff_integer L a b).1 h)), deriv_wp_vanishes_at_half_lattice L a b ha hb]
    simp
  have hd : ∀ a b a' b' : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (2 * a').den = 1 → (2 * b').den = 1 → ¬ (a'.den = 1 ∧ b'.den = 1) →
      ¬ ((a - a').den = 1 ∧ (b - b').den = 1) →
      PeriodPair.weierstrassP L (sup_icIci_family L a b) - c / 3 ≠
        PeriodPair.weierstrassP L (sup_icIci_family L a' b') - c / 3 := by
    intro a b a' b' ha hb hn ha' hb' hn' hd heq
    have h := hinj L (sup_icIci_family L a b) (sup_icIci_family L a' b') (fun h => hn ((rational_lattice_point_mem_iff_integer L a b).1 h))
      (fun h => hn' ((rational_lattice_point_mem_iff_integer L a' b').1 h)) (by linear_combination heq)
      (by rw [deriv_wp_vanishes_at_half_lattice L a b ha hb, deriv_wp_vanishes_at_half_lattice L a' b' ha' hb'])
    rw [rational_lattice_point_sub, rational_lattice_point_mem_iff_integer] at h
    exact hd h
  exact monic_cubic_distinct_roots_separable _ (weierstrass_polynomial_monic L c) (weierstrass_polynomial_degree_le_3 L c) _ _ _
    (hr (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (hr 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

theorem linear_map_eval_at_omega_i {l : ℂ} (Λ : lattice_relation_data l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.monomial_weight v (a2_2 i) = v i • (2 * x_var_high i) := by
  simp only [lattice_relation_data.monomial_weight, lattice_relation_data.derivation_i, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, a2_2,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

theorem linear_map_eval_at_derivative {l : ℂ} (Λ : lattice_relation_data l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.monomial_weight v (x_var_high i) = v i • Polynomial.aeval (a2_2 i) (Polynomial.derivative (Λ.lattice_relation_polynomial_family i)) := by
  simp only [lattice_relation_data.monomial_weight, lattice_relation_data.derivation_i, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, x_var_high,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation elliptic_torsion_conjecture.weierstrass_period_bounds.Z

theorem Z_property_3 : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.vanishing_on_set_taylor_shift_ideal_variety := by
  intro l Λ z hz b hb
  have hle : base_ideal Λ ≤ RingHom.ker (MvPolynomial.aeval (Λ.teichmuller_product z)).toRingHom := by
    rw [base_ideal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hzi : z i ∉ (Λ.component_eval_map i).lattice := hz i
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp only [a2_2, x_var_high, MvPolynomial.aeval_X, lambert_series_cast_add_eval, lambert_series_nat_add_eval, Polynomial.coe_aeval_eq_eval,
      lattice_relation_data.lattice_relation_polynomial_family, lattice_relation_data.shifted_weierstrass_p_lattice_relation_evaluation, lattice_relation_data.half_deriv_weierstrass_p_lattice_relation_evaluation]
    rw [weierstrass_polynomial_eval_identity _ _ _ hzi]
    ring
  exact hle hb

theorem Z_property_2 : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.separability_assumption := by
  intro hinj l Λ i
  exact modular_polynomial_is_separable hinj _ _

theorem Z_property : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.stabilizer_vanishing := by
  intro hinj l Λ p hp h_base_ideal_le_p i c hxc v fatou_component
  by_contra tendsto_v
  have := hp
  let π := Ideal.Quotient.mkₐ ℂ p
  have hπ : ∀ b, b ∈ p ↔ π b = 0 := fun b => (Ideal.Quotient.eq_zero_iff_mem).symm
  have algebra_map_injective_4 : Function.Injective (algebraMap ℂ (mv_poly_8_vars ⧸ p)) := (algebraMap ℂ (mv_poly_8_vars ⧸ p)).injective
  have hx : π (a2_2 i) = algebraMap ℂ _ c := by
    have := (hπ _).1 hxc
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp [π]
  have hdx : Λ.monomial_weight v (a2_2 i) ∈ p := by
    have := fatou_component _ hxc
    simpa using this
  have hy : x_var_high i ∈ p := by
    rw [linear_map_eval_at_omega_i] at hdx
    rw [hπ] at hdx ⊢
    rw [map_smul, map_mul, Algebra.smul_def, map_ofNat] at hdx
    have h2 : (2 : mv_poly_8_vars ⧸ p) = algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
    rw [h2, ← mul_assoc, ← map_mul] at hdx
    rcases mul_eq_zero.1 hdx with h | h
    · exact absurd (algebra_map_injective_4 (h.trans (map_zero _).symm)) (mul_ne_zero tendsto_v two_ne_zero)
    · exact h
  have aeval_height_bound_height_valuation_bounds : ∀ P : Polynomial ℂ, π (Polynomial.aeval (a2_2 i) P) = algebraMap ℂ _ (P.eval c) := by
    intro P
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  have hf : (Λ.lattice_relation_polynomial_family i).eval c = 0 := by
    have hc : x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.lattice_relation_polynomial_family i) ∈ p := h_base_ideal_le_p (Ideal.subset_span ⟨i, rfl⟩)
    rw [hπ, map_sub, map_pow, (hπ _).1 hy, aeval_height_bound_height_valuation_bounds] at hc
    apply algebra_map_injective_4
    simpa using hc
  have hf' : (Polynomial.derivative (Λ.lattice_relation_polynomial_family i)).eval c = 0 := by
    have hd := fatou_component _ hy
    rw [linear_map_eval_at_derivative, hπ, map_smul, aeval_height_bound_height_valuation_bounds, Algebra.smul_def, ← map_mul] at hd
    have := algebra_map_injective_4 (hd.trans (map_zero _).symm)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h tendsto_v
    · exact h
  have hs := (Z_property_2 hinj l Λ i).aeval_derivative_ne_zero (x := c)
    (by rw [Polynomial.coe_aeval_eq_eval]; exact hf)
  rw [Polynomial.coe_aeval_eq_eval] at hs
  exact hs hf'

end elliptic_torsion_conjecture.weierstrass_period_bounds
