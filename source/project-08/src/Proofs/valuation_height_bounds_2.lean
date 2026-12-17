module

public import Proofs.valuation_le_one_properties

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical
open valuation_height_bounds_4.valuation_torsion_bounds


section Main

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_extension_preserves_units {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z = 1) :
    w.valuation L (algebraMap F L z) = 1 := by
  have norm_nonneg_z : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (valuation_le_one_preserved_under_extension hvw hz.le).1
  have h2 := (valuation_le_one_preserved_under_extension hvw (z := z⁻¹) (by rw [map_inv₀, hz, inv_one])).1
  rw [map_inv₀, map_inv₀] at h2
  have kernel_nonzero : w.valuation L (algebraMap F L z) ≠ 0 := by simpa using norm_nonneg_z
  exact product_eq_one_implies_each_one h1 h2 (mul_inv_cancel₀ kernel_nonzero)

private lemma valuation_bound_from_nonneg_log_index {v : HeightOneSpectrum (𝓞 F)} {z : F} (hz : 0 ≤ local_deficiency v z) :
    v.valuation F z ≤ 1 := by
  by_cases h0 : z = 0
  · simp [h0]
  have kernel_nonzero : v.valuation F z ≠ 0 := by simpa using h0
  have hz' : local_deficiency v z = -WithZero.log (v.valuation F z) := rfl
  rw [← WithZero.exp_log kernel_nonzero, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

private lemma valuation_power_divides_log_index {v : HeightOneSpectrum (𝓞 F)} {a b : F} {n : ℕ}
    (h : v.valuation F (a ^ n) = v.valuation F b) : (n : ℤ) ∣ local_deficiency v b := by
  refine ⟨-WithZero.log (v.valuation F a), ?_⟩
  show -WithZero.log (v.valuation F b) = _
  rw [← h, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma exists_exact_power_dividing (q : ℕ) (hq : 2 ≤ q) {n : ℤ} (hn : n ≠ 0) :
    ∃ a : ℕ, (q : ℤ) ^ a ∣ n ∧ ¬ (q : ℤ) ^ (a + 1) ∣ n := by
  induction hm : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    by_cases ext_implies_cohomological_dimension_growth_bound : (q : ℤ) ∣ n
    · obtain ⟨n', rfl⟩ := ext_implies_cohomological_dimension_growth_bound
      have hn' : n' ≠ 0 := by rintro rfl; simp at hn
      have hlt : n'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'
        have : (q : ℤ).natAbs = q := Int.natAbs_natCast q
        nlinarith
      obtain ⟨a, ha, imaginary_part_inequality⟩ := ih _ hlt hn' rfl
      refine ⟨a + 1, ?_, ?_⟩
      · rw [pow_succ, mul_comm]; exact mul_dvd_mul_left _ ha
      · rw [pow_succ, mul_comm (_ ^ _) (q : ℤ)]
        intro hd
        exact imaginary_part_inequality ((mul_dvd_mul_iff_left (by exact_mod_cast (show q ≠ 0 by omega))).mp hd)
    · exact ⟨0, by simp, by simpa using ext_implies_cohomological_dimension_growth_bound⟩

end Main

theorem main_implication_galois_conjugation_torsion_valuation_height_bounds_5_2 : main_implication_galois_conjugation_torsion_valuation_height_bounds_5_3 := by
  intro hInt hInj h_main_3 F L _ _ _ _ _ _ W p e S v w hΔ hp p_ge_five he hS hvw h_val_divisor_one hj log_height_division_bound
  have h_aeval_equality : (W.baseChange L).Δ = algebraMap F L W.Δ := map_Δ W (algebraMap F L)
  have h_c4_mem : (W.baseChange L).c₄ = algebraMap F L W.c₄ := map_c₄ W (algebraMap F L)
  have c6_in_lattice : (W.baseChange L).c₆ = algebraMap F L W.c₆ := map_c₆ W (algebraMap F L)
  have base_change_b2_eq : (W.baseChange L).b₂ = algebraMap F L W.b₂ := map_b₂ W (algebraMap F L)
  have base_change_a1_eq : (W.baseChange L).a₁ = algebraMap F L W.a₁ := rfl
  have h_base_change : (W.baseChange L).a₃ = algebraMap F L W.a₃ := rfl
  have h_disc_ne_zero_2 : (W.baseChange L).Δ ≠ 0 := by rw [h_aeval_equality]; exact (map_ne_zero _).mpr hΔ
  have h_not_in_ideal_2 : w.valuation L (6 * p : L) = 1 := by
    have := valuation_extension_preserves_units hvw h_val_divisor_one
    simpa [map_ofNat] using this
  have hD0 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using h_disc_ne_zero_2
  have index_bound : v.valuation F (W.c₄ ^ 3 / W.Δ) ≤ 1 := valuation_bound_from_nonneg_log_index hj
  have h_1728_ne_zero : w.valuation L (1728 : L) = 1 := by
    obtain ⟨h2, h3⟩ := valuation_six_p_unit_implies_two_three_unit w h_not_in_ideal_2
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hrel := c_relation (W.baseChange L)
  have hcases : (w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₄ ^ 3) = w.valuation L (W.baseChange L).Δ) ∨
      (w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((W.baseChange L).c₆ ^ 2) = w.valuation L (W.baseChange L).Δ) := by
    have hstrict : ∀ z : F, v.valuation F z ≤ 1 → v.valuation F z ≠ 1 → ∀ a : F,
        a = z * W.Δ → w.valuation L (algebraMap F L a) < w.valuation L (W.baseChange L).Δ := by
      intro z coordinate_satisfies_H h_bound_23 a ha
      have hlt := (valuation_le_one_preserved_under_extension hvw coordinate_satisfies_H).2 (lt_of_le_of_ne coordinate_satisfies_H h_bound_23)
      rw [ha, map_mul, map_mul, ← h_aeval_equality, mul_comm]
      simpa using mul_lt_mul_of_pos_left_ordered_group hD0 hlt
    rcases he with rfl | rfl
    · left
      have coordinate_satisfies_H : v.valuation F (W.c₆ ^ 2 / W.Δ) ≤ 1 := by
        have e1 : W.c₆ ^ 2 / W.Δ = W.c₄ ^ 3 / W.Δ - 1728 := by
          have := c_relation W
          field_simp
          linear_combination this
        rw [e1]
        refine Valuation.map_sub_le _ index_bound ?_
        have := valuation_natural_number_le_one_valuation_torsion_bounds v 1728
        exact_mod_cast this
      have h_bound_23 : v.valuation F (W.c₆ ^ 2 / W.Δ) ≠ 1 := by
        intro h1
        apply log_height_division_bound
        have : v.valuation F (W.c₆ ^ 2) = v.valuation F W.Δ := by
          have h_aeval_cone_plus : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq h_aeval_cone_plus] at h1
          exact h1
        exact_mod_cast valuation_power_divides_log_index this
      have reduction_coordinate_height_dichotomy := hstrict _ coordinate_satisfies_H h_bound_23 (W.c₆ ^ 2) (by field_simp)
      have a6_ne_zero : w.valuation L ((W.baseChange L).c₆ ^ 2) < w.valuation L (W.baseChange L).Δ := by
        rw [c6_in_lattice, ← map_pow]; exact reduction_coordinate_height_dichotomy
      refine ⟨a6_ne_zero, ?_⟩
      have e2 : (W.baseChange L).c₄ ^ 3 = 1728 * (W.baseChange L).Δ + (W.baseChange L).c₆ ^ 2 := by
        linear_combination -hrel
      rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, h_1728_ne_zero, one_mul]; exact a6_ne_zero),
        map_mul, h_1728_ne_zero,
        one_mul]
    · right
      have h_bound_23 : v.valuation F (W.c₄ ^ 3 / W.Δ) ≠ 1 := by
        intro h1
        apply log_height_division_bound
        have : v.valuation F (W.c₄ ^ 3) = v.valuation F W.Δ := by
          have h_aeval_cone_plus : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
          rw [map_div₀, div_eq_one_iff_eq h_aeval_cone_plus] at h1
          exact h1
        exact_mod_cast valuation_power_divides_log_index this
      have h4 := hstrict _ index_bound h_bound_23 (W.c₄ ^ 3) (by field_simp)
      have h_a4_ne_zero : w.valuation L ((W.baseChange L).c₄ ^ 3) < w.valuation L (W.baseChange L).Δ := by
        rw [h_c4_mem, ← map_pow]; exact h4
      refine ⟨h_a4_ne_zero, ?_⟩
      have e2 : (W.baseChange L).c₆ ^ 2 =
          -(1728 * (W.baseChange L).Δ - (W.baseChange L).c₄ ^ 3) := by
        linear_combination hrel
      rw [e2, Valuation.map_neg,
        Valuation.map_sub_eq_of_lt_left _ (by rw [map_mul, h_1728_ne_zero, one_mul]; exact h_a4_ne_zero),
        map_mul, h_1728_ne_zero, one_mul]
  have h_cubic_valuation : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.le
    · exact h.le

  have add_order_eq_n : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      w.valuation L ((12 * x + (W.baseChange L).b₂) ^ 6) = w.valuation L (W.baseChange L).Δ ∧
        w.valuation L ((2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) ^ 4) =
          w.valuation L (W.baseChange L).Δ :=
    fun x y h hR => ⟨valuation_of_12x_plus_b2_for_torsion w hInt hInj _ h_disc_ne_zero_2 hp p_ge_five h_not_in_ideal_2 hcases h hR,
      valuation_of_2y_plus_a1x_a3_for_torsion w hInt hInj _ h_disc_ne_zero_2 hp p_ge_five h_not_in_ideal_2 h_cubic_valuation h hR⟩
  have hpS : p • S = 0 := by rw [← hS]; exact addOrderOf_nsmul_eq_zero S
  obtain ⟨valid_pair_predicate, sup_over_finset, h_point_exists, rfl⟩ : ∃ x y h, S = Affine.Point.some x y h := by
    cases S with
    | zero => rw [← Affine.Point.zero_def, addOrderOf_zero] at hS; omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  set D := w.valuation L (W.baseChange L).Δ with hd_def
  have h_valuation_pow_eq : ∀ (t : L) (n : ℕ), n ≠ 0 → w.valuation L (t ^ n) = D → t ≠ 0 ∧
      (n : ℤ) * WithZero.log (w.valuation L t) = WithZero.log D := by
    intro t n hn ht
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, zero_pow hn, map_zero] at ht
      exact hD0 ht.symm
    · rw [← ht, map_pow, WithZero.log_pow, nsmul_eq_mul]
  obtain ⟨h_entropy_subadd, h_valid_pair⟩ := add_order_eq_n valid_pair_predicate sup_over_finset h_point_exists hpS
  obtain ⟨-, h_le_bound_2⟩ := h_valuation_pow_eq _ 6 (by norm_num) h_entropy_subadd
  obtain ⟨-, h_extra_bound⟩ := h_valuation_pow_eq _ 4 (by norm_num) h_valid_pair
  push_cast at h_le_bound_2 h_extra_bound
  set c : ℤ := -(WithZero.log (w.valuation L (12 * valid_pair_predicate + (W.baseChange L).b₂)) / 2) with h_c_def_4
  have hk : WithZero.log D = -12 * c := by omega
  have hD1 : D ≠ 1 := by
    intro hD1
    have hδ : local_deficiency v W.Δ ≠ 0 := fun h0 => log_height_division_bound (h0 ▸ dvd_zero _)
    have hv1 : v.valuation F W.Δ ≠ 1 := fun h1 => hδ (by
      show -WithZero.log (v.valuation F W.Δ) = 0
      rw [h1]; rfl)
    rcases lt_or_gt_of_ne hv1 with hlt | hgt
    · have := (valuation_le_one_preserved_under_extension hvw hlt.le).2 hlt
      rw [← h_aeval_equality] at this
      exact lt_irrefl _ (hD1 ▸ this)
    · have hinv : v.valuation F W.Δ⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have := (valuation_le_one_preserved_under_extension hvw hinv.le).2 hinv
      rw [map_inv₀, map_inv₀, ← h_aeval_equality] at this
      rw [← hd_def, hD1, inv_one] at this
      exact lt_irrefl _ this
  have hc0 : c ≠ 0 := by
    intro h0
    apply hD1
    rw [← WithZero.exp_log hD0, hk, h0]
    rfl
  obtain ⟨ϖ, hϖ⟩ := w.valuation_exists_uniformizer (K := L)
  have h_varpi_ne_zero : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact WithZero.zero_ne_coe hϖ
  have local_def_eq_one : local_deficiency w ϖ = 1 := by
    show -WithZero.log (w.valuation L ϖ) = 1
    rw [hϖ, WithZero.log_exp]
    rfl
  have house_pow_le_pow_house : ∀ (t : L) (m : ℤ), t ≠ 0 → WithZero.log (w.valuation L t) = -m →
      w.valuation L t = w.valuation L ϖ ^ m := by
    intro t m ht hm
    rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_log (show w.valuation L t ≠ 0 by simpa using ht),
      hm]
    congr 1
    simp
  have hXY : ∀ (x y : L) (h : (W.baseChange L).toAffine.Nonsingular x y),
      p • (Affine.Point.some x y h : (W.baseChange L).toAffine.Point) = 0 →
      12 * x + (W.baseChange L).b₂ ≠ 0 ∧
        w.valuation L (12 * x + (W.baseChange L).b₂) = w.valuation L ϖ ^ (2 * c) ∧
        2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃ ≠ 0 ∧
        w.valuation L (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          w.valuation L ϖ ^ (3 * c) := by
    intro x y h hR
    obtain ⟨hX, hY⟩ := add_order_eq_n x y h hR
    obtain ⟨h_log_height_nonneg_2, l_sq_le_x⟩ := h_valuation_pow_eq _ 6 (by norm_num) hX
    obtain ⟨log_height_nonneg_2, h_result_8⟩ := h_valuation_pow_eq _ 4 (by norm_num) hY
    push_cast at l_sq_le_x h_result_8
    exact ⟨h_log_height_nonneg_2, house_pow_le_pow_house _ _ h_log_height_nonneg_2 (by omega), log_height_nonneg_2, house_pow_le_pow_house _ _ log_height_nonneg_2 (by omega)⟩
  have e2_intertwining : 2 ≤ e := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨a, hda, h_exact_power_div⟩ := exists_exact_power_dividing e e2_intertwining (show (12 * c : ℤ) ≠ 0 by omega)
  have moller_character_formula : 0 < e ^ a := pow_pos (by omega) a
  have h_forall_k_j : w.valuation L ((e ^ a : ℕ) : L) = 1 := by
    obtain ⟨h2, h3⟩ := valuation_six_p_unit_implies_two_three_unit w h_not_in_ideal_2
    push_cast
    rw [map_pow]
    rcases he with rfl | rfl
    · simp [h2]
    · simp [h3]
  have hdk : ((e ^ a : ℕ) : ℤ) ∣ local_deficiency w (algebraMap F L W.Δ) := by
    rw [← h_aeval_equality]
    show ((e ^ a : ℕ) : ℤ) ∣ -WithZero.log D
    rw [hk]
    push_cast
    simpa using hda
  have hcop : IsCoprime ((e ^ a : ℕ) : ℤ) (local_deficiency v W.Δ) := by
    push_cast
    apply IsCoprime.pow_left
    rcases he with rfl | rfl
    · exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr (by exact_mod_cast log_height_division_bound)
    · exact (Prime.coprime_iff_not_dvd Int.prime_three).mpr (by exact_mod_cast log_height_division_bound)
  obtain ⟨σ, ζ, hσ, zeta_m, hprim, prim_condition⟩ :=
    h_main_3 F L v w (e ^ a) W.Δ ϖ hvw moller_character_formula h_forall_k_j hΔ hdk hcop local_def_eq_one
  have hζ := (valuation_root_of_unity_classification w moller_character_formula zeta_m hprim 0).1
  have bounded_integral_power_and_root := valuation_root_of_unity_classification w moller_character_formula zeta_m hprim

  have h_d_exists : ((e ^ a : ℕ) : ℤ) = (e : ℤ) ^ a := by push_cast; rfl
  refine ⟨σ, hσ, ?_, ?_⟩
  · obtain ⟨h_log_height_nonneg_2, maps_to_approx, -, -⟩ := hXY valid_pair_predicate sup_over_finset h_point_exists hpS
    have key := iterated_galois_valuation_inequality w hσ h_varpi_ne_zero hζ prim_condition 1 (2 * c) _ h_log_height_nonneg_2 maps_to_approx
    have hnd : ¬ ((e ^ a : ℕ) : ℤ) ∣ 2 * c := by
      rw [h_d_exists]
      intro c_lt_two_pow
      apply h_exact_power_div
      rcases he with rfl | rfl
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul c_lt_two_pow (dvd_refl _)) ⟨3, by push_cast; ring⟩
      · rw [pow_succ]
        exact dvd_trans (mul_dvd_mul c_lt_two_pow (dvd_refl _)) ⟨2, by push_cast; ring⟩
    have hu := (bounded_integral_power_and_root (2 * c)).2.2 hnd
    obtain ⟨h_n_le_s, is_unit_preserved_under_ring_map⟩ : ∃ h_n_le_s : (W.baseChange L).toAffine.Nonsingular (σ valid_pair_predicate) (σ sup_over_finset),
        Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (Affine.Point.some valid_pair_predicate sup_over_finset h_point_exists) =
          Affine.Point.some (σ valid_pair_predicate) (σ sup_over_finset) h_n_le_s := ⟨_, Affine.Point.map_some _ h_point_exists⟩
    rw [is_unit_preserved_under_ring_map, Affine.Point.xRep_some, Affine.Point.xRep_some]
    intro heq
    have hx : σ valid_pair_predicate = valid_pair_predicate := by simpa using congrFun heq 0
    have h_inverse_ext : (σ ^ 1) (12 * valid_pair_predicate + (W.baseChange L).b₂) = 12 * valid_pair_predicate + (W.baseChange L).b₂ := by
      rw [pow_one, map_add, map_mul, hx, base_change_b2_eq, AlgEquiv.commutes, map_ofNat]
    rw [h_inverse_ext, Nat.cast_one, one_mul] at key
    have e1 : 12 * valid_pair_predicate + (W.baseChange L).b₂ - ζ ^ (2 * c) * (12 * valid_pair_predicate + (W.baseChange L).b₂) =
        -(ζ ^ (2 * c) - 1) * (12 * valid_pair_predicate + (W.baseChange L).b₂) := by ring
    rw [e1, map_mul, Valuation.map_neg, hu, one_mul] at key
    exact lt_irrefl _ key
  · intro R hR
    cases R with
    | zero => rfl
    | some x y h =>
      obtain ⟨h_log_height_nonneg_2, maps_to_approx, log_height_nonneg_2, h_aeval_eq_y⟩ := hXY x y h hR
      have kX := iterated_galois_valuation_inequality w hσ h_varpi_ne_zero hζ prim_condition e (2 * c) _ h_log_height_nonneg_2 maps_to_approx
      have kY := iterated_galois_valuation_inequality w hσ h_varpi_ne_zero hζ prim_condition e (3 * c) _ log_height_nonneg_2 h_aeval_eq_y
      obtain ⟨h_n_le_s, is_unit_preserved_under_ring_map⟩ : ∃ h_n_le_s : (W.baseChange L).toAffine.Nonsingular ((σ ^ e) x) ((σ ^ e) y),
          Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) (Affine.Point.some x y h) =
            Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) h_n_le_s := ⟨_, Affine.Point.map_some _ h⟩
      have h_point_smul : p • (Affine.Point.some ((σ ^ e) x) ((σ ^ e) y) h_n_le_s :
          (W.baseChange L).toAffine.Point) = 0 := by
        rw [← is_unit_preserved_under_ring_map, ← map_nsmul, hR, map_zero]
      rw [is_unit_preserved_under_ring_map, Affine.Point.xRep_some, Affine.Point.xRep_some]
      suffices h_sum_elim : (σ ^ e) x = x by rw [h_sum_elim]
      have h_mem_pair : (σ ^ e) (12 * x + (W.baseChange L).b₂) = 12 * (σ ^ e) x + (W.baseChange L).b₂ := by
        rw [map_add, map_mul, base_change_b2_eq, AlgEquiv.commutes, map_ofNat]
      have h_extra_5 : (σ ^ e) (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) =
          2 * (σ ^ e) y + (W.baseChange L).a₁ * (σ ^ e) x + (W.baseChange L).a₃ := by
        rw [map_add, map_add, map_mul, map_mul, base_change_a1_eq, h_base_change, AlgEquiv.commutes, AlgEquiv.commutes,
          map_ofNat]
      rw [h_mem_pair] at kX
      rw [h_extra_5] at kY
      have first_component := (add_order_eq_n x y h hR).1
      have h_second_component_6 := (add_order_eq_n x y h hR).2
      have h_valuation_ne_zero : w.valuation L (12 * x + (W.baseChange L).b₂) ≠ 0 := by simpa using h_log_height_nonneg_2
      rcases he with rfl | rfl
      ·
        have coprime_13m_plus_one : IsCoprime ((2 : ℤ) ^ a) 3 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have two_pow_dvd : (2 : ℤ) ^ a ∣ 4 * c * 3 := by
          have : (4 * c * 3 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have term_aozwvr : (2 : ℤ) ^ a ∣ 4 * c := coprime_13m_plus_one.dvd_of_dvd_mul_right two_pow_dvd
        have not_two_pow_dvd : ¬ (2 : ℤ) ^ a ∣ 6 * c := fun reduction_coordinate_height_dichotomy => h_exact_power_div (by
          rw [pow_succ]
          exact dvd_trans (mul_dvd_mul reduction_coordinate_height_dichotomy (dvd_refl _)) ⟨1, by push_cast; ring⟩)
        have hX1 : w.valuation L (ζ ^ ((2 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (bounded_integral_power_and_root _).2.1 (by rw [h_d_exists]; push_cast; convert term_aozwvr using 1; ring)
        have h12 : w.valuation L (ζ ^ (12 * c) - 1) < 1 :=
          (bounded_integral_power_and_root _).2.1 (by rw [h_d_exists]; exact_mod_cast hda)
        have reduction_coordinate_height_dichotomy : w.valuation L (ζ ^ (6 * c) - 1) = 1 :=
          (bounded_integral_power_and_root _).2.2 (by rw [h_d_exists]; exact_mod_cast not_two_pow_dvd)
        have h_r_bound_le_qy : w.valuation L (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) < 1 := by
          have e2 : ζ ^ (12 * c) - 1 =
              (ζ ^ (6 * c) - 1) * (ζ ^ ((2 : ℕ) * (3 * c) : ℤ) - (-1)) := by
            have : ζ ^ (12 * c) = ζ ^ (6 * c) * ζ ^ (6 * c) := by
              rw [← zpow_add₀ (by rintro rfl; simp at hζ)]; ring_nf
            rw [this]; push_cast; ring_nf
          rw [e2, map_mul, reduction_coordinate_height_dichotomy, one_mul] at h12
          exact h12
        have variable_in_iterated_poly_has_degree_one := valuation_congruence_transitivity w h_log_height_nonneg_2 kX hX1
        have discriminant_coeff := valuation_congruence_transitivity w log_height_nonneg_2 kY h_r_bound_le_qy
        have h' : (W.baseChange L).toAffine.Nonsingular x ((W.baseChange L).toAffine.negY x y) :=
          (Affine.nonsingular_neg x y).mpr h
        have hR' : p • (Affine.Point.some x ((W.baseChange L).toAffine.negY x y) h' :
            (W.baseChange L).toAffine.Point) = 0 := by
          rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
        refine (hInj L (W.baseChange L) w p _ _ _ _ h_n_le_s h' h_disc_ne_zero_2 hp h_not_in_ideal_2 h_cubic_valuation h_point_smul hR' ?_ ?_).1
        · have eval_rename_sum_inr_eq_aeval_map : 12 * ((σ ^ 2) x - x) = 12 * (σ ^ 2) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := pow_strict_mono_ordered_group variable_in_iterated_poly_has_degree_one 6 (by norm_num)
          rw [← map_pow, ← map_pow, first_component] at hlt
          rw [eval_rename_sum_inr_eq_aeval_map]
          exact hlt
        · have eval_rename_sum_inr_eq_aeval_map : 2 * ((σ ^ 2) y - (W.baseChange L).toAffine.negY x y) +
              (W.baseChange L).a₁ * ((σ ^ 2) x - x) =
              2 * (σ ^ 2) y + (W.baseChange L).a₁ * (σ ^ 2) x + (W.baseChange L).a₃ -
                (-1) * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by
            simp only [Affine.negY]; ring
          have hlt := pow_strict_mono_ordered_group discriminant_coeff 4 (by norm_num)
          rw [← map_pow, ← map_pow, h_second_component_6] at hlt
          rw [eval_rename_sum_inr_eq_aeval_map]
          exact hlt
      ·
        have h_is_coprime_3 : IsCoprime ((3 : ℤ) ^ a) 4 := IsCoprime.pow_left ⟨-1, 1, by norm_num⟩
        have two_pow_dvd : (3 : ℤ) ^ a ∣ 3 * c * 4 := by
          have : (3 * c * 4 : ℤ) = 12 * c := by ring
          rw [this]; exact_mod_cast hda
        have h_poly_expr : (3 : ℤ) ^ a ∣ 3 * c := h_is_coprime_3.dvd_of_dvd_mul_right two_pow_dvd
        have hX1 : w.valuation L (ζ ^ ((3 : ℕ) * (2 * c) : ℤ) - 1) < 1 :=
          (bounded_integral_power_and_root _).2.1 (by rw [h_d_exists]; push_cast; exact dvd_trans h_poly_expr ⟨2, by ring⟩)
        have h_r_bound_le_qy : w.valuation L (ζ ^ ((3 : ℕ) * (3 * c) : ℤ) - 1) < 1 :=
          (bounded_integral_power_and_root _).2.1 (by rw [h_d_exists]; push_cast; exact dvd_trans h_poly_expr ⟨3, by ring⟩)
        have variable_in_iterated_poly_has_degree_one := valuation_congruence_transitivity w h_log_height_nonneg_2 kX hX1
        have discriminant_coeff := valuation_congruence_transitivity w log_height_nonneg_2 kY h_r_bound_le_qy
        refine (hInj L (W.baseChange L) w p _ _ _ _ h_n_le_s h h_disc_ne_zero_2 hp h_not_in_ideal_2 h_cubic_valuation h_point_smul hR ?_ ?_).1
        · have eval_rename_sum_inr_eq_aeval_map : 12 * ((σ ^ 3) x - x) = 12 * (σ ^ 3) x + (W.baseChange L).b₂ -
              1 * (12 * x + (W.baseChange L).b₂) := by ring
          have hlt := pow_strict_mono_ordered_group variable_in_iterated_poly_has_degree_one 6 (by norm_num)
          rw [← map_pow, ← map_pow, first_component] at hlt
          rw [eval_rename_sum_inr_eq_aeval_map]
          exact hlt
        · have eval_rename_sum_inr_eq_aeval_map : 2 * ((σ ^ 3) y - y) + (W.baseChange L).a₁ * ((σ ^ 3) x - x) =
              2 * (σ ^ 3) y + (W.baseChange L).a₁ * (σ ^ 3) x + (W.baseChange L).a₃ -
                1 * (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃) := by ring
          have hlt := pow_strict_mono_ordered_group discriminant_coeff 4 (by norm_num)
          rw [← map_pow, ← map_pow, h_second_component_6] at hlt
          rw [eval_rename_sum_inr_eq_aeval_map]
          exact hlt

end valuation_height_bounds_4
