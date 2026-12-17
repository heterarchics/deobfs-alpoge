import Proofs.hahn_nonneg_subalgebra

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.hahn_series_root_existence_2
open nonneg_hahn_subalgebra

variable {R : Type} [CommRing R]

private lemma aeval_fin_bot_in_adjoin {A σ : Type} [CommRing A] [Algebra R A] (B : Subalgebra R A) (P : MvPolynomial σ R)
    (v : σ → A) (frame_derivative_formula : ∀ i, v i ∈ B) : aeval v P ∈ B := by
  have h : aeval v P = B.val (aeval (fun i => (⟨v i, frame_derivative_formula i⟩ : B)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  rw [h]; exact (aeval (fun i => (⟨v i, frame_derivative_formula i⟩ : B)) P).2

theorem aeval_perturbation_second_order {A σ : Type} [CommRing A] [Algebra R A] [DecidableEq σ]
    (B : Subalgebra R A) (P : MvPolynomial σ R) (v : σ → A) (k : σ) (d : A) (frame_derivative_formula : ∀ i, v i ∈ B)
    (hd : d ∈ B) : ∃ r ∈ B, aeval (Function.update v k (v k + d)) P =
      aeval v P + d * aeval v (pderiv k P) + d ^ 2 * r := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, B.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr, h⟩ := hp
    obtain ⟨r', hr', h'⟩ := hq
    exact ⟨r + r', B.add_mem hr hr', by rw [map_add, map_add, map_add, map_add, h, h']; ring⟩
  | mul_X p j hp =>
    obtain ⟨r, hr, h⟩ := hp
    by_cases hj : j = k
    · subst hj
      refine ⟨r * (v j + d) + aeval v (pderiv j p),
        B.add_mem (B.mul_mem hr (B.add_mem (frame_derivative_formula j) hd)) (aeval_fin_bot_in_adjoin B _ v frame_derivative_formula), ?_⟩
      simp only [map_mul, aeval_X, Function.update_self, Derivation.leibniz, pderiv_X_self,
        smul_eq_mul, map_add, mul_one, h]
      ring
    · refine ⟨r * v j, B.mul_mem hr (frame_derivative_formula j), ?_⟩
      simp only [map_mul, aeval_X, Function.update_of_ne hj, Derivation.leibniz,
        pderiv_X_of_ne hj, smul_eq_mul, mul_zero, zero_add, h]
      ring

private lemma constantCoeff_aeval_commutes {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    PowerSeries.constantCoeff (aeval p P) = eval (fun i => PowerSeries.constantCoeff (p i)) P := by
  rw [MvPolynomial.map_aeval]
  have h : (PowerSeries.constantCoeff (R := R)).comp (algebraMap R (PowerSeries R)) = RingHom.id R := by
    ext r; simp
  rw [h]; rfl

private lemma hahn_series_aeval_commutes {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    HahnSeries.ofPowerSeries ℤ R (aeval p P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (p i)) P := by
  rw [MvPolynomial.map_aeval, aeval_def]
  congr 1

private lemma hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation (q : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R q).coeff 0 = PowerSeries.constantCoeff q := by
  simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) q 0

private lemma hensels_lemma_power_series {σ : Type} [DecidableEq σ] (P : MvPolynomial σ R)
    (p : σ → PowerSeries R) (k : σ) (h0 : PowerSeries.constantCoeff (aeval p P) = 0)
    (hu : IsUnit (PowerSeries.constantCoeff (aeval p (pderiv k P)))) :
    ∃ e : PowerSeries R, PowerSeries.constantCoeff e = 0 ∧
      aeval (Function.update p k (p k + e)) P = 0 := by
  obtain ⟨u, hu⟩ := hu
  let F : PowerSeries R → PowerSeries R := fun e => aeval (Function.update p k (p k + e)) P
  let D : PowerSeries R → PowerSeries R := fun e => aeval (Function.update p k (p k + e)) (pderiv k P)
  have taylor : ∀ e t, ∃ r, F (e + t) = F e + t * D e + t ^ 2 * r := by
    intro e t
    obtain ⟨r, -, h⟩ := aeval_perturbation_second_order ⊤ P (Function.update p k (p k + e)) k t
      (fun _ => Algebra.mem_top) Algebra.mem_top
    refine ⟨r, ?_⟩
    simp only [F, D]
    rw [← h, Function.update_idem, Function.update_self, add_assoc]
  have hD : ∀ e, PowerSeries.constantCoeff e = 0 → PowerSeries.constantCoeff (D e) = u := by
    intro e he
    simp only [D]
    rw [constantCoeff_aeval_commutes, hu, constantCoeff_aeval_commutes]
    congr 1
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi; simp [he]
    · simp [Function.update_of_ne hi]
  let e : ℕ → PowerSeries R := fun n => Nat.rec 0 (fun _ a => a - PowerSeries.C (↑u⁻¹ : R) * F a) n
  have e_succ : ∀ n, e (n + 1) = e n + -(PowerSeries.C (↑u⁻¹ : R) * F (e n)) := fun n => by
    simp only [e]; ring
  have key : ∀ n, PowerSeries.constantCoeff (e n) = 0 ∧ PowerSeries.X ^ (n + 1) ∣ F (e n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [e], ?_⟩
      rw [zero_add, pow_one, PowerSeries.X_dvd_iff]
      simpa [F, e] using h0
    | succ n ih =>
      obtain ⟨he, hd⟩ := ih
      have ht : PowerSeries.X ^ (n + 1) ∣ -(PowerSeries.C (↑u⁻¹ : R) * F (e n)) :=
        (dvd_mul_of_dvd_right hd _).neg_right
      refine ⟨?_, ?_⟩
      · rw [e_succ, map_add, he, zero_add, ← PowerSeries.X_dvd_iff]
        exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) ht
      · obtain ⟨r, hr⟩ := taylor (e n) (-(PowerSeries.C (↑u⁻¹ : R) * F (e n)))
        rw [e_succ, hr]
        have hc : PowerSeries.X ∣ 1 - PowerSeries.C (↑u⁻¹ : R) * D (e n) := by
          rw [PowerSeries.X_dvd_iff, map_sub, map_mul, hD _ he, PowerSeries.constantCoeff_C, map_one,
            Units.inv_mul, sub_self]
        have h2 : PowerSeries.X ^ (n + 1 + 1) ∣ (-(PowerSeries.C (↑u⁻¹ : R) * F (e n))) ^ 2 := by
          refine dvd_trans (pow_dvd_pow _ (by omega : n + 1 + 1 ≤ (n + 1) * 2)) ?_
          rw [pow_mul]
          exact pow_dvd_pow_of_dvd ht 2
        have : F (e n) + -(PowerSeries.C (↑u⁻¹ : R) * F (e n)) * D (e n) +
            (-(PowerSeries.C (↑u⁻¹ : R) * F (e n))) ^ 2 * r =
            F (e n) * (1 - PowerSeries.C (↑u⁻¹ : R) * D (e n)) +
            (-(PowerSeries.C (↑u⁻¹ : R) * F (e n))) ^ 2 * r := by ring
        rw [this, pow_succ]
        exact dvd_add (mul_dvd_mul hd hc) (dvd_mul_of_dvd_left (by rw [← pow_succ]; exact h2) r)
  have step : ∀ n, PowerSeries.X ^ (n + 1) ∣ e (n + 1) - e n := fun n => by
    rw [e_succ, add_sub_cancel_left]
    exact (dvd_mul_of_dvd_right (key n).2 _).neg_right
  have upper_range_set_is_closed : ∀ m j, PowerSeries.coeff m (e (m + 1 + j)) = PowerSeries.coeff m (e (m + 1)) := by
    intro m j
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := PowerSeries.X_pow_dvd_iff.1 (step (m + 1 + j)) m (by omega)
      rw [map_sub, sub_eq_zero] at h
      rw [← ih, ← h]
      rfl
  let E : PowerSeries R := PowerSeries.mk fun m => PowerSeries.coeff m (e (m + 1))
  have lim : ∀ n, PowerSeries.X ^ n ∣ E - e n := by
    intro n
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + j := ⟨n - (m + 1), by omega⟩
    rw [map_sub, PowerSeries.coeff_mk, upper_range_set_is_closed, sub_self]
  refine ⟨E, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (key 1).1
  · have cubic_diophantine_bound_for_helper_fn : ∀ n, PowerSeries.X ^ n ∣ F E := by
      intro n
      obtain ⟨r, hr⟩ := taylor (e n) (E - e n)
      rw [add_sub_cancel] at hr
      rw [hr]
      refine dvd_add (dvd_add (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) (key n).2)
        (dvd_mul_of_dvd_left (lim n) _)) (dvd_mul_of_dvd_left ?_ r)
      exact dvd_trans (lim n) (dvd_pow_self _ two_ne_zero)
    ext m
    have := PowerSeries.X_pow_dvd_iff.1 (cubic_diophantine_bound_for_helper_fn (m + 1)) m (by omega)
    simpa using this

theorem hahn_series_root_uniqueness {σ : Type} [DecidableEq σ] (P : MvPolynomial σ R) (v w : σ → R⸨X⸩) (k : σ)
    (frame_derivative_formula : ∀ i, v i ∈ hahn_series_nonneg_subalgebra R) (hw : ∀ i, w i ∈ hahn_series_nonneg_subalgebra R) (hvw : ∀ i ≠ k, v i = w i)
    (h0 : (v k).coeff 0 = (w k).coeff 0) (h_matrix_identity : aeval v P = 0) (sup_tangent_det_pos : aeval w P = 0)
    (hu : IsUnit ((aeval v (pderiv k P)).coeff 0)) : v = w := by
  set d := w k - v k with d_finrank
  have hd : d ∈ hahn_series_nonneg_subalgebra R := Subalgebra.sub_mem _ (hw k) (frame_derivative_formula k)
  have moller_character_formula : d.coeff 0 = 0 := by simp [d, h0]
  have hwv : w = Function.update v k (v k + d) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d]
    · simp [Function.update_of_ne hi, hvw i hi]
  obtain ⟨r, hr, h⟩ := aeval_perturbation_second_order (hahn_series_nonneg_subalgebra R) P v k d frame_derivative_formula hd
  rw [← hwv, sup_tangent_det_pos, h_matrix_identity, zero_add] at h
  have preservation : aeval v (pderiv k P) + d * r ∈ hahn_series_nonneg_subalgebra R :=
    Subalgebra.add_mem _ (aeval_mem_of_mem_nonneg_hahn_subalgebra _ v frame_derivative_formula) (Subalgebra.mul_mem _ hd hr)
  have hcu : IsUnit ((aeval v (pderiv k P) + d * r).coeff 0) := by
    rw [HahnSeries.coeff_add, coeff_zero_mul_of_mem hd hr, moller_character_formula, zero_mul, add_zero]
    exact hu
  obtain ⟨z, -, hz⟩ := is_unit_of_coeff_zero_unit preservation hcu
  have hd' : d = 0 := by
    calc d = d * ((aeval v (pderiv k P) + d * r) * z) := by rw [hz, mul_one]
      _ = (d * aeval v (pderiv k P) + d ^ 2 * r) * z := by ring
      _ = 0 := by rw [← h, zero_mul]
  rw [hwv, hd', add_zero, Function.update_eq_self]

theorem hahn_series_root_existence {σ : Type} [DecidableEq σ] (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (k : σ) (frame_derivative_formula : ∀ i, v i ∈ hahn_series_nonneg_subalgebra R) (h0 : (aeval v P).coeff 0 = 0)
    (hu : IsUnit ((aeval v (pderiv k P)).coeff 0)) :
    ∃ d ∈ hahn_series_nonneg_subalgebra R, d.coeff 0 = 0 ∧ aeval (Function.update v k (v k + d)) P = 0 := by
  choose p hp using frame_derivative_formula
  obtain rfl : v = fun i => HahnSeries.ofPowerSeries ℤ R (p i) := funext fun i => (hp i).symm
  rw [← hahn_series_aeval_commutes, hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation] at h0 hu
  obtain ⟨e, he0, he⟩ := hensels_lemma_power_series P p k h0 hu
  refine ⟨HahnSeries.ofPowerSeries ℤ R e, ⟨e, rfl⟩, by rw [hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation, he0], ?_⟩
  have h_update_col : Function.update (fun i => HahnSeries.ofPowerSeries ℤ R (p i)) k
      (HahnSeries.ofPowerSeries ℤ R (p k) + HahnSeries.ofPowerSeries ℤ R e) =
      fun i => HahnSeries.ofPowerSeries ℤ R (Function.update p k (p k + e) i) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [h_update_col, ← hahn_series_aeval_commutes, he, map_zero]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.hahn_series_root_existence_2
