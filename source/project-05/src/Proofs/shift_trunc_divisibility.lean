module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation

open Polynomial

namespace polynomial_shift_divisibility

variable {K : Type} [Field K]

theorem aeval_shift_eq_comp (x : K) (q : K[X]) :
    aeval (PowerSeries.C x + PowerSeries.X) q = ((q.comp (X + C x) : K[X]) : PowerSeries K) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_comp]
  | monomial k a => simp [add_comm]

theorem coeff_zero_aeval_shift_eq_eval (x : K) (q : K[X]) :
    PowerSeries.coeff 0 (aeval (PowerSeries.C x + PowerSeries.X) q) = q.eval x := by
  rw [aeval_shift_eq_comp, Polynomial.coeff_coe, coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem divisibility_shift_transfer {x : K} {q : K[X]} {m : ℕ}
    (h : PowerSeries.X ^ m ∣ aeval (PowerSeries.C x + PowerSeries.X) q) : (X - C x) ^ m ∣ q := by
  rw [aeval_shift_eq_comp, PowerSeries.X_pow_dvd_iff] at h
  obtain ⟨s, hs⟩ : X ^ m ∣ q.comp (X + C x) :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => by simpa [Polynomial.coeff_coe] using h d hd
  refine ⟨s.comp (X - C x), ?_⟩
  have hq : q = (q.comp (X + C x)).comp (X - C x) := by simp [comp_assoc]
  rw [hq, hs, mul_comp, X_pow_comp]

theorem X_pow_m_dvd_eta_minus_trunc (η : PowerSeries K) (m : ℕ) :
    PowerSeries.X ^ m ∣ η - (PowerSeries.trunc m η : PowerSeries K) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hd]

theorem polynomial_factor_theorem (p : K[X][X]) (g : K[X]) : ∃ A, p = C (p.eval g) + (X - C g) * A := by
  obtain ⟨A, hA⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := g)
  exact ⟨A, by rw [← hA]; ring⟩

theorem alg_hom_eval_eval_mul {Q : Type*} [CommRing Q] [Algebra K Q] (π : K[X][X] →ₐ[K] Q)
    (w : Q) (x' y' : K) (hx : π (C X) * w = algebraMap K Q x' * w)
    (hy : π X * w = algebraMap K Q y' * w) (p : K[X][X]) :
    π p * w = algebraMap K Q (p.evalEval x' y') * w := by
  obtain ⟨A, hA⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C y')
  obtain ⟨B, hB⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C y')) (a := x')
  have hp : p = (X - C (C y')) * A + C ((X - C x') * B) + C (C (p.evalEval x' y')) := by
    rw [← hA, ← hB]
    simp only [evalEval, map_sub]
    ring
  have hcc : ∀ c : K, π (C (C c)) = algebraMap K Q c := fun c => π.commutes c
  conv_lhs => rw [hp]
  simp only [map_add, map_mul, map_sub, hcc]
  linear_combination π A * hy + π (C B) * hx

end polynomial_shift_divisibility

open polynomial_shift_divisibility in
theorem trunc_divisibility_corollary : polynomial_shift_divisibility := by
  intro K _ F Φ x η n hF subfield_gen_le hΦ hdim
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  set y₀ := PowerSeries.constantCoeff η with hy₀
  set ψ : K[X][X] →ₐ[K] PowerSeries K := aevalAeval (PowerSeries.C x + PowerSeries.X) η
  set I : Ideal K[X][X] := Ideal.span {F, Φ} with hI
  set π : K[X][X] →ₐ[K] K[X][X] ⧸ I := Ideal.Quotient.mkₐ K I
  have h_fixes : ∀ q : K[X], ψ (C q) = aeval (PowerSeries.C x + PowerSeries.X) q :=
    fun q => aevalAeval_C _ _ q
  have psi_root_eq_yb : ψ X = η := aevalAeval_Y _ _
  have h_period_pair_eq : ψ (C (X - C x)) = PowerSeries.X := by
    rw [h_fixes, aeval_shift_eq_comp]
    simp
  have h_phi_in_subalg : PowerSeries.X ^ n ∣ ψ Φ := by
    have h := PowerSeries.X_pow_order_dvd (φ := ψ Φ)
    rwa [hΦ, ENat.toNat_natCast] at h
  let T : K[X][X] →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i => (PowerSeries.coeff (R := K) (i : ℕ)) ∘ₗ ψ.toLinearMap
  have hT : ∀ p, T p = 0 ↔ PowerSeries.X ^ n ∣ ψ p := fun p => by
    rw [PowerSeries.X_pow_dvd_iff, funext_iff]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h i => h i i.2⟩
  have h_subset_2 : I.restrictScalars K ≤ LinearMap.ker T := by
    intro p hp
    rw [Submodule.restrictScalars_mem, hI, Ideal.mem_span_pair] at hp
    obtain ⟨a, b, rfl⟩ := hp
    rw [LinearMap.mem_ker, hT, map_add, map_mul, map_mul, hF, mul_zero, zero_add]
    exact dvd_mul_of_dvd_right h_phi_in_subalg _
  let good_subring_structure : (K[X][X] ⧸ I) →ₗ[K] (Fin n → K) :=
    ((I.restrictScalars K).liftQ T h_subset_2).comp
      (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap
  have hmem : ∀ p, π p ∈ LinearMap.ker good_subring_structure ↔ PowerSeries.X ^ n ∣ ψ p := fun p => by
    rw [LinearMap.mem_ker, ← hT]
    rfl
  have hsurj : Function.Surjective good_subring_structure := by
    intro v
    refine ⟨π (∑ i : Fin n, v i • C (X - C x) ^ (i : ℕ)), funext fun j => ?_⟩
    change PowerSeries.coeff (j : ℕ) (ψ (∑ i : Fin n, v i • C (X - C x) ^ (i : ℕ))) = v j
    simp only [map_sum, map_smul, map_pow, h_period_pair_eq, smul_eq_mul, PowerSeries.coeff_X_pow]
    simp [Fin.val_inj]
  have existence_of_differentiable_determinant_function : Module.finrank K (LinearMap.ker good_subring_structure) = 1 := by
    have : FiniteDimensional K (K[X][X] ⧸ I) := Module.finite_of_finrank_pos (by omega)
    have h := LinearMap.finrank_range_add_finrank_ker good_subring_structure
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hdim] at h
    omega
  obtain ⟨⟨w, hw⟩, hw0, h_deformation⟩ := finrank_eq_one_iff'.mp existence_of_differentiable_determinant_function
  have h_weighted_hom : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have has_deriv_at_smul_single : ∀ q ∈ LinearMap.ker good_subring_structure, ∃ c : K, q = algebraMap K _ c * w := fun q hq => by
    obtain ⟨c, hc⟩ := h_deformation ⟨q, hq⟩
    exact ⟨c, by rw [← Algebra.smul_def]; exact (congrArg Subtype.val hc).symm⟩
  have h_ideal_vanishes : ∀ a, a * w ∈ LinearMap.ker good_subring_structure := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I w
    rw [← map_mul, hmem, map_mul]
    exact dvd_mul_of_dvd_right ((hmem b).mp hw) _
  have left_cancellation_x : ∀ c : K, algebraMap K _ c * w = 0 → c = 0 := fun c h => by
    rw [← Algebra.smul_def, smul_eq_zero] at h
    exact h.resolve_right h_weighted_hom
  obtain ⟨x', hx'⟩ := has_deriv_at_smul_single _ (h_ideal_vanishes (π (C X)))
  obtain ⟨y', hy'⟩ := has_deriv_at_smul_single _ (h_ideal_vanishes (π X))
  have hact := alg_hom_eval_eval_mul π w x' y' hx' hy'
  have h_pi_base_change : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h_pi_phi_zero : π Φ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h_nonzero_11 : F.evalEval x' y' = 0 := left_cancellation_x _ (by rw [← hact, h_pi_base_change, zero_mul])
  obtain ⟨hxx, h_eval_pair⟩ := Prod.mk.inj (kernel_nonzero x' y' h_nonzero_11)
  subst x' y'
  have huw : π (C (X - C x)) * w = 0 := by
    rw [hact, evalEval_C]
    simp
  obtain ⟨d, hd⟩ := has_deriv_at_smul_single _ ((hmem (C (X - C x) ^ n)).mpr (by rw [map_pow, h_period_pair_eq]))
  have h_pi_vanishes : π (C (X - C x) ^ (n + 1)) = 0 := by
    rw [pow_succ, map_mul, hd, mul_assoc, mul_comm w, huw, mul_zero]
  have h_forall_b_y : ∀ (q : K[X]) (m : ℕ), PowerSeries.X ^ m ∣ ψ (C q) →
      ∃ s, π (C q) = π (C (X - C x) ^ m) * π (C s) := fun q m h => by
    obtain ⟨s, rfl⟩ := divisibility_shift_transfer (by rwa [← h_fixes])
    exact ⟨s, by rw [C_mul, map_mul, C_pow]⟩
  set G : K[X] := (PowerSeries.trunc (n + 1) η).comp (X - C x) with hG
  have h_finsupp_weight : PowerSeries.X ^ (n + 1) ∣ ψ (X - C G) := by
    have map_degree : ψ (C G) = (PowerSeries.trunc (n + 1) η : PowerSeries K) := by
      rw [h_fixes, aeval_shift_eq_comp, hG, comp_assoc]
      simp
    rw [map_sub, map_degree, psi_root_eq_yb]
    exact X_pow_m_dvd_eta_minus_trunc η (n + 1)
  have h_pow_dvd_psi : PowerSeries.X ^ n ∣ ψ (X - C G) := (pow_dvd_pow _ n.le_succ).trans h_finsupp_weight
  have scaled_denominator_result : G.eval x = y₀ := by
    rw [hG, eval_comp, eval_sub, eval_X, eval_C, sub_self, ← coeff_zero_eq_eval_zero]
    simp [PowerSeries.coeff_trunc, hy₀]
  obtain ⟨c, hc⟩ := has_deriv_at_smul_single _ ((hmem (X - C G)).mpr h_pow_dvd_psi)
  obtain ⟨A, hA⟩ := polynomial_factor_theorem F G
  have hAx : A.evalEval x y₀ ≠ 0 := by
    rw [hA] at subfield_gen_le
    simpa [derivative_mul, evalEval_C, scaled_denominator_result] using subfield_gen_le
  have rational_in_zmultiples_implies_zero : π (C (F.eval G)) = 0 := by
    have h : ψ (C (F.eval G)) = ψ F - ψ (X - C G) * ψ A := by
      conv_rhs => rw [hA]
      rw [map_add, map_mul]
      ring
    obtain ⟨s, hs⟩ := h_forall_b_y _ (n + 1) (by
      rw [h, hF, zero_sub]
      exact (dvd_mul_of_dvd_left h_finsupp_weight _).neg_right)
    rw [hs, h_pi_vanishes, zero_mul]
  have hc0 : c = 0 := by
    have h := congrArg π hA
    rw [h_pi_base_change, map_add, rational_in_zmultiples_implies_zero, zero_add, map_mul, hc, mul_assoc, mul_comm w, hact, ← mul_assoc,
      ← map_mul] at h
    exact (mul_eq_zero.mp (left_cancellation_x _ h.symm)).resolve_right hAx
  rw [hc0, map_zero, zero_mul] at hc
  obtain ⟨B, hB⟩ := polynomial_factor_theorem Φ G
  have hφ : ψ (C (Φ.eval G)) = ψ Φ - ψ (X - C G) * ψ B := by
    conv_rhs => rw [hB]
    rw [map_add, map_mul]
    ring
  obtain ⟨r, hr⟩ : (X - C x) ^ n ∣ Φ.eval G := divisibility_shift_transfer (by
    rw [← h_fixes, hφ]
    exact dvd_sub h_phi_in_subalg (dvd_mul_of_dvd_left h_pow_dvd_psi _))
  have hrx : r.eval x ≠ 0 := by
    have h_measure_bound : ψ Φ ≠ 0 := fun h => by
      rw [h, PowerSeries.order_zero] at hΦ
      exact ENat.top_ne_natCast n hΦ
    have h1 := PowerSeries.coeff_order h_measure_bound
    rw [hΦ, ENat.toNat_natCast] at h1
    have h2 : PowerSeries.coeff n (ψ (X - C G) * ψ B) = 0 :=
      PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left h_finsupp_weight _) n n.lt_succ_self
    have h3 := congrArg (PowerSeries.coeff n) hφ
    rw [map_sub, h2, sub_zero, hr, C_mul, map_mul, C_pow, map_pow, h_period_pair_eq,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, h_fixes,
      coeff_zero_aeval_shift_eq_eval] at h3
    rw [h3]
    exact h1
  have moller_character_formula : d = 0 := by
    have h := congrArg π hB
    rw [h_pi_phi_zero, map_add, map_mul, hc, zero_mul, add_zero, hr, C_mul, map_mul, C_pow, hd, mul_assoc,
      mul_comm w, hact, evalEval_C, ← mul_assoc, ← map_mul] at h
    exact (mul_eq_zero.mp (left_cancellation_x _ h.symm)).resolve_right hrx
  rw [moller_character_formula, map_zero, zero_mul] at hd
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective K I w
  obtain ⟨A', hA'⟩ := polynomial_factor_theorem p G
  have hpn : PowerSeries.X ^ n ∣ ψ p := (hmem p).mp (by rw [hp]; exact hw)
  have hq : ψ (C (p.eval G)) = ψ p - ψ (X - C G) * ψ A' := by
    conv_rhs => rw [hA']
    rw [map_add, map_mul]
    ring
  obtain ⟨s, hs⟩ := h_forall_b_y _ n (by rw [hq]; exact dvd_sub hpn (dvd_mul_of_dvd_left h_pow_dvd_psi _))
  apply h_weighted_hom
  rw [← hp, hA', map_add, map_mul, hc, zero_mul, add_zero, hs, hd, zero_mul]

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
