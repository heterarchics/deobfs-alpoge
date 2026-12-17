import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

variable {R : Type} [CommRing R]

private def hahn_truncation_property (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) : Prop :=
  ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
    (∀ m < n, (f y).coeff m = 0) ∧ (f y).coeff n = (μ ^ n : Rˣ) * y.coeff n

private theorem power_series_shift_decomposition_hahn_series_coefficient_bounds {n : ℤ} {y : R⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    y = single n 1 * HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k => y.coeff (n + k)) := by
  ext m
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs with h
  · exact hy m (by omega)
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (by omega)]
    congr 1
    omega

private def hahn_iterative_correction (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) (k : ℤ) : ℕ → R⸨X⸩
  | 0 => 0
  | i + 1 => hahn_iterative_correction μ f z k i + single (k + i)
      ((((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (hahn_iterative_correction μ f z k i)).coeff (k + i))

private theorem hahn_correction_vanishing (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    (hm : m < k) (i : ℕ) : (hahn_iterative_correction μ f z k i).coeff m = 0 := by
  induction i with
  | zero => simp [hahn_iterative_correction]
  | succ i ih =>
    rw [hahn_iterative_correction, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem coeff_stabilizes_below_degree (μ : Rˣ) (f : R⸨X⸩ → R⸨X⸩) (z : R⸨X⸩) {k m : ℤ}
    {i j : ℕ} (hij : i ≤ j) (hm : m < k + i) :
    (hahn_iterative_correction μ f z k j).coeff m = (hahn_iterative_correction μ f z k i).coeff m := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [hahn_iterative_correction, HahnSeries.coeff_add, ih, HahnSeries.coeff_single_of_ne (by omega), add_zero]

private theorem iterate_vanishes_low_coefficients {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : hahn_truncation_property μ f)
    {z : R⸨X⸩} {k : ℤ} (hz : ∀ m < k, z.coeff m = 0) (i : ℕ) :
    ∀ m < k + i, (z - f (hahn_iterative_correction μ f z k i)).coeff m = 0 := by
  induction i with
  | zero =>
    intro m hm
    simpa [hahn_iterative_correction] using hz m (by simpa using hm)
  | succ i ih =>
    intro m hm
    set c : R := (((μ ^ (k + i)) ⁻¹ : Rˣ) : R) * (z - f (hahn_iterative_correction μ f z k i)).coeff (k + i)
    have hs := hf (k + i) (single (k + i) c) fun m hm => by
      exact HahnSeries.coeff_single_of_ne (by omega)
    have hsplit : z - f (hahn_iterative_correction μ f z k (i + 1)) =
        (z - f (hahn_iterative_correction μ f z k i)) - f (single (k + i) c) := by
      rw [hahn_iterative_correction, map_add]
      abel
    rw [hsplit, HahnSeries.coeff_sub]
    rcases lt_or_eq_of_le (show m ≤ k + i by push_cast at hm; omega) with h | h
    · rw [ih m h, hs.1 m h, sub_zero]
    · subst h
      rw [hs.2, HahnSeries.coeff_single_same, ← mul_assoc, Units.mul_inv, one_mul, sub_self]

private theorem valuation_map_bijective_jacobian_chart_compatibility_lifting {μ : Rˣ} (f : R⸨X⸩ →+ R⸨X⸩) (hf : hahn_truncation_property μ f) :
    Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).2 fun y hy => ?_, fun z => ?_⟩
  · by_contra kernel_nonzero
    have h := (hf y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hy, HahnSeries.coeff_zero] at h
    exact kernel_nonzero (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  · set k := z.order
    have hz : ∀ m < k, z.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    set y : R⸨X⸩ := single k 1 * HahnSeries.ofPowerSeries ℤ R
      (PowerSeries.mk fun i => (hahn_iterative_correction μ f z k (i + 1)).coeff (k + i))
    have hy : ∀ (i : ℕ), ∀ m < k + i, (y - hahn_iterative_correction μ f z k i).coeff m = 0 := by
      intro i m hm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
      split_ifs with h
      · rw [hahn_correction_vanishing μ f z (by omega), sub_zero]
      · rw [PowerSeries.coeff_mk]
        have ht' : ((m - k).natAbs : ℤ) = m - k := Int.natAbs_of_nonneg (by omega)
        have ht : k + ((m - k).natAbs : ℤ) = m := by omega
        rw [ht]
        rcases le_total ((m - k).natAbs + 1) i with h' | h'
        · rw [coeff_stabilizes_below_degree μ f z h' (by rw [Nat.cast_add, ht']; omega), sub_self]
        · rw [coeff_stabilizes_below_degree μ f z h' hm, sub_self]
    refine ⟨y, ?_⟩
    ext m
    have hmi : m < k + (((m - k).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
    have e1 := iterate_vanishes_low_coefficients f hf hz _ m hmi
    have e2 := (hf _ _ (hy _)).1 m hmi
    rw [map_sub, HahnSeries.coeff_sub] at e2
    rw [HahnSeries.coeff_sub] at e1
    linear_combination e2 - e1

private theorem alg_hom_agrees_on_monomials {Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩}
    (h : Φ (single 1 1) = Ψ (single 1 1)) (n : ℤ) (c : R) : Φ (single n c) = Ψ (single n c) := by
  have e : single (-1 : ℤ) (1 : R) * single 1 1 = 1 := by simp [HahnSeries.single_mul_single]
  have a : Φ (single (-1) 1) * Φ (single 1 1) = 1 := by rw [← map_mul, e, map_one Φ]
  have b : Ψ (single (-1) 1) * Ψ (single 1 1) = 1 := by rw [← map_mul, e, map_one Ψ]
  have hinv : Φ (single (-1) 1) = Ψ (single (-1) 1) :=
    calc Φ (single (-1) 1) = Φ (single (-1) 1) * (Ψ (single (-1) 1) * Ψ (single 1 1)) := by
          rw [b, mul_one]
      _ = (Φ (single (-1) 1) * Φ (single 1 1)) * Ψ (single (-1) 1) := by
          rw [h, mul_comm (Ψ (single (-1) 1)), mul_assoc]
      _ = Ψ (single (-1) 1) := by rw [a, one_mul]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ n : ℤ, Φ (single n 1) = Ψ (single n 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hk : single ((k : ℤ) + 1) (1 : R) = single (k : ℤ) 1 * single 1 1 := by
        simp [HahnSeries.single_mul_single]
      rw [hk, map_mul, map_mul, ih, h]
    | pred k ih =>
      have hk : single (-(k : ℤ) - 1) (1 : R) = single (-(k : ℤ)) 1 * single (-1) 1 := by
        rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]
      rw [hk, map_mul, map_mul, ih, hinv]
  have hc : single n c = algebraMap R R⸨X⸩ c * single n 1 := by
    rw [hahn_algebra_map_single_zero, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hc, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, house_one_le_one_house_function_and_theta_polynomials]

private theorem alg_hom_unique_by_image_of_x {μ : Rˣ} (Φ Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hΦ : hahn_truncation_property μ Φ) (hΨ : hahn_truncation_property μ Ψ) (h : Φ (single 1 1) = Ψ (single 1 1)) :
    Φ = Ψ := by
  refine AlgHom.ext fun y => ?_
  ext m
  set p : R⸨X⸩ := ∑ j ∈ Finset.Ico y.order (m + 1), single j (y.coeff j) with poly_map_exists
  have hp : Φ p = Ψ p := by
    simp only [poly_map_exists, map_sum]
    exact Finset.sum_congr rfl fun j _ => alg_hom_agrees_on_monomials h j _
  have hr : ∀ i < m + 1, (y - p).coeff i = 0 := by
    intro i hi
    rw [HahnSeries.coeff_sub, poly_map_exists, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases hki : y.order ≤ i
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.2 ⟨hki, hi⟩)
        (fun j _ hj => by simp [Ne.symm hj])]
      simp
    · rw [Finset.sum_eq_zero (fun j hj => by
        have := (Finset.mem_Ico.1 hj).1
        simp [show i ≠ j by omega]), sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hsplit : y = p + (y - p) := by abel
  rw [hsplit, map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, hp,
    (hΦ _ _ hr).1 m (by omega), (hΨ _ _ hr).1 m (by omega)]

private def hahn_series_x_unit : (R⸨X⸩)ˣ :=
  ⟨single 1 1, single (-1) 1, by simp [HahnSeries.single_mul_single],
    by simp [HahnSeries.single_mul_single]⟩

private theorem x_unit_power_is_single (n : ℤ) : ((hahn_series_x_unit ^ n : (R⸨X⸩)ˣ) : R⸨X⸩) = single n 1 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    simp [hahn_series_x_unit, HahnSeries.single_mul_single]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    simp [hahn_series_x_unit, HahnSeries.single_mul_single, sub_eq_add_neg]

private theorem coeff_single_mul_of_power_series (n m : ℤ) (w : PowerSeries R) :
    (single n 1 * HahnSeries.ofPowerSeries ℤ R w).coeff m =
      if m < n then 0 else PowerSeries.coeff (m - n).natAbs w := by
  rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  simp only [sub_neg]

private theorem exists_alg_hom_mapping_x (μ : Rˣ) (u : R⸨X⸩) (h1 : u.coeff 1 = μ)
    (h0 : ∀ n < 1, u.coeff n = 0) :
    ∃ Φ : R⸨X⸩ →ₐ[R] R⸨X⸩, hahn_truncation_property μ Φ ∧ Φ (single 1 1) = u := by
  set v : PowerSeries R := PowerSeries.mk fun k => u.coeff (1 + k) with frame_derivative_formula
  have hu : u = single 1 1 * HahnSeries.ofPowerSeries ℤ R v := power_series_shift_decomposition_hahn_series_coefficient_bounds h0
  have cons_le_sum_pairs : PowerSeries.constantCoeff v = μ := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, frame_derivative_formula, PowerSeries.coeff_mk]
    simpa using h1
  have hvu : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.2 (cons_le_sum_pairs ▸ μ.isUnit)
  set a : PowerSeries R := PowerSeries.X * v with ha_def
  have ha0 : PowerSeries.constantCoeff a = 0 := by simp [ha_def]
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  let g : PowerSeries R →+* R⸨X⸩ := (HahnSeries.ofPowerSeries ℤ R).comp
    (PowerSeries.substAlgHom (R := R) (S := R) ha : PowerSeries R →ₐ[R] PowerSeries R).toRingHom
  have hg : ∀ f, g f = HahnSeries.ofPowerSeries ℤ R (PowerSeries.subst a f) := fun f => by
    simp [g, PowerSeries.coe_substAlgHom]
  have h_g_le_x : g PowerSeries.X = u := by
    rw [hg, PowerSeries.subst_X ha, ha_def, map_mul, HahnSeries.ofPowerSeries_X, ← hu]
  have hunit : IsUnit u := by
    rw [hu]
    exact hahn_series_x_unit.isUnit.mul (hvu.map _)
  have hgu : ∀ y : Submonoid.powers (PowerSeries.X : PowerSeries R), IsUnit (g y) := by
    rintro ⟨_, k, rfl⟩
    simpa [map_pow, h_g_le_x] using hunit.pow k
  let localization_lift : R⸨X⸩ →+* R⸨X⸩ := IsLocalization.lift (M := Submonoid.powers PowerSeries.X) hgu
  have h_phi_eq_4 : ∀ f, localization_lift (HahnSeries.ofPowerSeries ℤ R f) = g f := fun f =>
    IsLocalization.lift_eq (M := Submonoid.powers PowerSeries.X) (S := R⸨X⸩) hgu f
  let Φ : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
    { localization_lift with
      commutes' := fun r => by
        have hC : algebraMap R R⸨X⸩ r = HahnSeries.ofPowerSeries ℤ R (PowerSeries.C r) := by
          rw [hahn_algebra_map_single_zero, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
        change localization_lift (algebraMap R R⸨X⸩ r) = algebraMap R R⸨X⸩ r
        rw [hC, h_phi_eq_4, hg, PowerSeries.subst_C]
        rfl }
  have hΦ : ∀ f, Φ (HahnSeries.ofPowerSeries ℤ R f) = g f := h_phi_eq_4
  have h_truncation_agreement : Φ (single 1 1) = u := by rw [← HahnSeries.ofPowerSeries_X, hΦ, h_g_le_x]
  set V : (PowerSeries R)ˣ := hvu.unit
  have h_hahn_series_unit : Units.map (Φ : R⸨X⸩ →* R⸨X⸩) hahn_series_x_unit =
      hahn_series_x_unit * Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* R⸨X⸩) V := by
    ext
    simp [hahn_series_x_unit, V, h_truncation_agreement, ← hu]
  have h_phi_in_subalg : ∀ n : ℤ, Φ (single n 1) =
      single n 1 * HahnSeries.ofPowerSeries ℤ R ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) := by
    intro n
    have := congrArg Units.val (congrArg (· ^ n) h_hahn_series_unit)
    simp only [← map_zpow, mul_zpow, Units.val_mul, Units.coe_map, x_unit_power_is_single] at this
    simpa using this
  have hV : ∀ n : ℤ, PowerSeries.constantCoeff ((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) =
      ((μ ^ n : Rˣ) : R) := by
    intro n
    have is_unit_preserved_under_ring_map : Units.map ((PowerSeries.constantCoeff (R := R) : PowerSeries R →+* R) : PowerSeries R →* R) V = μ := by
      ext
      simp [V, cons_le_sum_pairs]
    have := congrArg Units.val (congrArg (· ^ n) is_unit_preserved_under_ring_map)
    simpa [← map_zpow] using this
  refine ⟨Φ, fun n y hy => ?_, h_truncation_agreement⟩
  set f : PowerSeries R := PowerSeries.mk fun k => y.coeff (n + k)
  have hy' : y = single n 1 * HahnSeries.ofPowerSeries ℤ R f := power_series_shift_decomposition_hahn_series_coefficient_bounds hy
  have phi_x_none_eq : Φ y = single n 1 * HahnSeries.ofPowerSeries ℤ R
      (((V ^ n : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.subst a f) := by
    rw [hy', map_mul, h_phi_in_subalg, hΦ, hg, map_mul, mul_assoc]
  have hc : PowerSeries.constantCoeff (PowerSeries.subst a f) = y.coeff n := by
    have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha0 f
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [show PowerSeries.constantCoeff (PowerSeries.subst a f) =
      MvPowerSeries.constantCoeff (PowerSeries.subst a f) from rfl, this,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [phi_x_none_eq, coeff_single_mul_of_power_series]
    simp [hm]
  · rw [phi_x_none_eq, coeff_single_mul_of_power_series]
    simp only [lt_self_iff_false, ↓reduceIte, sub_self, Int.natAbs_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hV, hc]

theorem laurent_series_jacobian_automorphism_existence : unique_automorphism_for_unit_jacobian := by
  intro R _ μ u h1 h0
  obtain ⟨Φ, hΦ, hX⟩ := exists_alg_hom_mapping_x μ u h1 h0
  have hb := valuation_map_bijective_jacobian_chart_compatibility_lifting Φ.toRingHom.toAddMonoidHom hΦ
  refine ⟨AlgEquiv.ofBijective Φ hb, ⟨hΦ, hX⟩, ?_⟩
  rintro Ψ ⟨hΨ, psi_x_eq_phi⟩
  have := alg_hom_unique_by_image_of_x (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) Φ hΨ hΦ (by simpa [hX] using psi_x_eq_phi)
  refine AlgEquiv.ext fun y => ?_
  simpa using congrArg (fun F : R⸨X⸩ →ₐ[R] R⸨X⸩ => F y) this

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
