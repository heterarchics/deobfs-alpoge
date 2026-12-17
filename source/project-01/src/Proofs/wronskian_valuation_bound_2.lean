import Proofs.transcendental_derivation_valuation

namespace E291425
variable {k Φ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [transcendental_extension_class_derivation_conductor_valuation k Φ]

def wronskian_divisibility_by_gcd {r : ℕ} (D : Derivation k Φ Φ) (m : Fin r → Φ) : Φ :=
  (Matrix.of fun i j : Fin r => D^[i] (m j)).det

theorem wronskian_nonzero_for_independent {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : LinearIndependent k m) : wronskian_divisibility_by_gcd D m ≠ 0 := by
  have key : ∀ g : Fin r → Φ, (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 := by
    induction r with
    | zero => exact fun g _ => Subsingleton.elim _ _
    | succ r ih =>
      have h0 : ∀ g : Fin (r + 1) → Φ, g 0 = 0 → (∀ i < r, ∑ j, D^[i] (m j) * g j = 0) → g = 0 :=
        fun g g_at_base h => funext (Fin.cases g_at_base (congrFun (ih (hm.comp _ (Fin.succ_injective r))
          (fun j => g j.succ) fun i hi => by simpa [Fin.sum_univ_succ, g_at_base] using h i hi)))
      intro g h
      refine h0 g (by_contra fun g_at_base => ?_) fun i hi => h i (by omega)
      have h1 : ∀ i < r + 1, ∑ j, D^[i] (m j) * (g j / g 0) = 0 := fun i hi => by
        simp [← mul_div_assoc, ← Finset.sum_div, h i hi]
      choose c hc using fun j => (derivation_kernel_is_constants hD _).1 (congrFun (h0 (fun j => D (g j / g 0))
        (by simp [g_at_base]) fun i hi => by
          have h2 := congrArg D (h1 i (by omega))
          have h3 := h1 (i + 1) (by omega)
          simp only [Function.iterate_succ_apply', mul_comm (D _)] at h3
          simpa only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, h3,
            add_zero, map_zero] using h2) j)
      have h2 := Fintype.linearIndependent_iff.1 hm c (by
        simpa [hc, Algebra.smul_def, mul_comm] using h1 0 (by omega)) 0
      simpa [h2, g_at_base] using hc 0
  intro h
  obtain ⟨g, g_at_base, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact g_at_base (key g fun i hi => congrFun hg ⟨i, hi⟩)

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem wronskian_scaling_derivation_conductor_valuation {r : ℕ} (D : Derivation k Φ Φ) (g a : Φ) (m : Fin r → Φ) :
    wronskian_divisibility_by_gcd (g • D) (a • m) = a ^ r * g ^ r.choose 2 * wronskian_divisibility_by_gcd D m := by
  have key : ∀ i : ℕ, ∃ c : ℕ → Φ, c i = a * g ^ i ∧ (∀ l, i < l → c l = 0) ∧
      ∀ u, (g • D)^[i] (a * u) = ∑ l ∈ Finset.range (i + 1), c l * D^[l] u := by
    intro i
    induction i with
    | zero => exact ⟨fun l => if l = 0 then a else 0, by simp, fun l hl => if_neg hl.ne', by simp⟩
    | succ i ih =>
      obtain ⟨c, h1, h2, h3⟩ := ih
      refine ⟨fun l => g * D (c l) + g * l.casesOn 0 c, by simp [h1, h2]; ring, ?_, fun u => ?_⟩
      · rintro (_ | l) hl
        · omega
        · simp [h2 (l + 1) (by omega), h2 l (by omega)]
      · simp only [add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ, Finset.sum_range_succ' _ (i + 1), h2 _ i.lt_succ_self,
          Function.iterate_succ_apply', h3, map_sum]
        simp only [map_zero, mul_zero, zero_mul, add_zero, Nat.rec_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Function.iterate_succ_apply', Derivation.smul_apply, Derivation.leibniz,
          smul_eq_mul]
        ring
  choose c h1 h2 h3 using key
  have h4 : (Matrix.of fun i j : Fin r => (g • D)^[i] ((a • m) j)) =
      (Matrix.of fun i l : Fin r => c i l) * Matrix.of fun i j : Fin r => D^[i] (m j) := by
    ext i j
    refine (h3 i (m j)).trans ((Finset.sum_subset (Finset.range_subset_range.2 i.2)
      fun l _ hl => ?_).trans (Finset.sum_range _))
    rw [h2 i l (by simpa using hl), zero_mul]
  rw [wronskian_divisibility_by_gcd, h4, Matrix.det_mul, Matrix.det_of_isLowerTriangular
    (Matrix.of fun i l : Fin r => c i l) fun i j h => h2 i j h]
  simp only [Matrix.of_apply, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, wronskian_divisibility_by_gcd]
  rw [← Finset.sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right]

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem valuation_wronskian_bound_derivation_conductor_valuation {r : ℕ} (v : surjective_valuation_structure k Φ) (D : Derivation k Φ Φ) (m : Fin r → Φ) (n : Fin r → ℤ)
    (hm : ∀ j, v.valuation_bound_by_exp (m j) (n j)) (hD : ∀ j u, v.valuation_bound_by_exp u (n j) → v.valuation_bound_by_exp (D u) (n j)) :
    v.valuation_bound_by_exp (wronskian_divisibility_by_gcd D m) (∑ j, n j) := by
  have h : ∀ (i : ℕ) j, v.valuation_bound_by_exp (D^[i] (m j)) (n j) := fun i j => by
    induction i with
    | zero => exact hm j
    | succ i ih => exact Function.iterate_succ_apply' D i _ ▸ hD j _ ih
  rw [wronskian_divisibility_by_gcd, Matrix.det_apply']
  refine surjective_valuation_structure.valuation_bound_by_exp.G_sum fun σ _ => ?_
  simpa using (v.algebraMap_val_nonneg ((Equiv.Perm.sign σ : ℤ) : k)).mul
    (surjective_valuation_structure.valuation_bound_by_exp.prod_2 (s := Finset.univ) fun j _ => h (σ j) j)

theorem valuation_wronskian_two_bounds (v : surjective_valuation_structure k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {r : ℕ} {m : Fin r → Φ}
    (hm : wronskian_divisibility_by_gcd D m ≠ 0) : (∀ n, (∀ j, v.valuation_bound_by_exp (m j) n) → r * n + r.choose 2 * v.derivation_from_valuation D ≤ v.to_fin_conversion (wronskian_divisibility_by_gcd D m)) ∧
      ∑ j, v.to_fin_conversion (m j) + r.choose 2 * (v.derivation_from_valuation D - 1) ≤ v.to_fin_conversion (wronskian_divisibility_by_gcd D m) := by
  have t0 := v.preimage_of_exp_neg_one_ne_zero
  have d0 := (v.valuation_of_nonzero_derivation_exact hD (u := v.bool_generator) (by simp)).1
  have key : ∀ g a : Φ, g ≠ 0 → a ≠ 0 → ∀ n, v.valuation_bound_by_exp (wronskian_divisibility_by_gcd (g • D) (a • m)) n →
      n ≤ r * v.to_fin_conversion a + r.choose 2 * v.to_fin_conversion g + v.to_fin_conversion (wronskian_divisibility_by_gcd D m) := fun g a hg ha n h => by
    have h1 := mul_ne_zero (pow_ne_zero r ha) (pow_ne_zero (r.choose 2) hg)
    rwa [wronskian_scaling_derivation_conductor_valuation, v.le_valuation_iff_int (mul_ne_zero h1 hm), v.valuation_mul_valuation_padic_norm_relations h1 hm,
      v.valuation_mul_valuation_padic_norm_relations (pow_ne_zero r ha) (pow_ne_zero _ hg), v.order_of_power_lower_bound, v.order_of_power_lower_bound] at h
  refine ⟨fun n hn => ?_, ?_⟩
  · have := key _ _ (inv_ne_zero d0) (zpow_ne_zero (-n) t0) _ (valuation_wronskian_bound_derivation_conductor_valuation v _ _ (fun _ => 0)
      (fun j => by simpa using (v.at_valuation (v.bool_generator ^ (-n))).mul (hn j)) fun _ u hu => by
        simpa [surjective_valuation_structure.derivation_from_valuation] using (v.at_valuation (D v.bool_generator)⁻¹).mul (v.valuation_of_derivation_on_zero_valued D hu))
    simp [surjective_valuation_structure.derivation_from_valuation] at this ⊢
    linarith
  · have := key _ _ (div_ne_zero t0 d0) one_ne_zero _ (valuation_wronskian_bound_derivation_conductor_valuation v _ _ (fun j => v.to_fin_conversion (m j))
      (fun j => by simpa using v.at_valuation (m j)) fun _ u hu =>
        ((v.at_valuation (v.bool_generator / D v.bool_generator)).mul (v.valuation_of_derivation_general D hu)).mono (by
          simp [v.valuation_div_eq_sub t0 d0, surjective_valuation_structure.derivation_from_valuation]))
    simp [v.valuation_div_eq_sub t0 d0, surjective_valuation_structure.derivation_from_valuation] at this ⊢
    linarith

theorem choose2_times_minValuation_le_r_times_height {r : ℕ} (m : Fin r → Φ) (hm : LinearIndependent k m) :
    (r.choose 2 : ℤ) * chi_extended k Φ ≤ r * ht k m := by
  have hW := wronskian_nonzero_for_independent ne_zero_derivation_conductor_valuation hm
  have h1 : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => r * -v.neg_log_sup_val m :=
    (nonzero_eval_set_finite m).subset fun v ratio_le_sum_cross => neg_ne_zero.1 (right_ne_zero_of_mul ratio_le_sum_cross)
  have h2 : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => v.to_fin_conversion (wronskian_divisibility_by_gcd (shift_deriv k Φ) m) := nonzero_valuation_set_finite _
  rw [← add_zero (r * ht k m), ← finsum_val_eq_zero (k := k) (wronskian_divisibility_by_gcd (shift_deriv k Φ) m), chi_extended, ht, mul_finsum, mul_finsum,
    ← finsum_add_distrib h1 h2]
  refine finsum_le_finsum ((finite_nonzero_derivations_on_valuations _).subset fun v ratio_le_sum_cross => right_ne_zero_of_mul ratio_le_sum_cross) (h1.add h2)
    fun v => ?_
  linarith [(valuation_wronskian_two_bounds v ne_zero_derivation_conductor_valuation hW).1 _ (v.val_of_apply_le_val_of m)]

theorem height_upper_bound_via_valuations {r : ℕ} (m : Fin (r + 1) → Φ) (c : Fin (r + 1) → k) (hr : 0 < r) (hc : ∀ j, c j ≠ 0)
    (hsum : ∑ j, c j • m j = 0) (hm : LinearIndependent k fun j : Fin r => m j.succ) (S : Finset (surjective_valuation_structure k Φ))
    (hS : ∀ v : surjective_valuation_structure k Φ, v ∉ S → ∀ i j, v.to_fin_conversion (m i) = v.to_fin_conversion (m j)) :
    ht k m ≤ (r.choose 2 : ℤ) * (S.card - chi_extended k Φ) := by
  classical
  have hW := wronskian_nonzero_for_independent ne_zero_derivation_conductor_valuation hm
  have m0 : m 0 = ∑ j : Fin r, (-c j.succ / c 0) • m j.succ := by
    rw [Fin.sum_univ_succ, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ (hc 0)] at hsum
    simp [hsum, Finset.smul_sum, smul_smul, div_eq_inv_mul]
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ j : Fin r, wronskian_divisibility_by_gcd (shift_deriv k Φ) (Function.update (fun j : Fin r => m j.succ) j (m 0)) =
      algebraMap k Φ (-c j.succ / c 0) * wronskian_divisibility_by_gcd (shift_deriv k Φ) fun j : Fin r => m j.succ := fun j => by
    refine Eq.trans (congrArg Matrix.det (Matrix.ext fun a b => ?_))
      (Matrix.det_updateCol_sum _ j fun i => algebraMap k Φ (-c i.succ / c 0))
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs
    · have := Module.End.pow_apply (shift_deriv k Φ).toLinearMap a
      simp only [Derivation.coeFn_coe] at this
      simp only [m0, Matrix.of_apply, ← this, map_sum, map_smul, algebraMap_smul]
    · rfl
  have key : ∀ v : surjective_valuation_structure k Φ, -v.neg_log_sup_val m + ∑ j, v.to_fin_conversion (m j) ≤
      r.choose 2 * ((if v ∈ S then 1 else 0) - v.derivation_from_valuation (shift_deriv k Φ)) +
        v.to_fin_conversion (wronskian_divisibility_by_gcd (shift_deriv k Φ) fun j : Fin r => m j.succ) := fun v => by
    obtain ⟨i, -, hi⟩ := v.exists_max_val_eq_eval (y := m) fun h => hm.ne_zero ⟨0, hr⟩ (congrFun h _)
    split_ifs with ratio_le_sum_cross
    · rw [Fin.sum_univ_succ, ← hi]
      cases i using Fin.cases with
      | zero => linarith [(valuation_wronskian_two_bounds v ne_zero_derivation_conductor_valuation hW).2]
      | succ j =>
        have c0 : algebraMap k Φ (-c j.succ / c 0) ≠ 0 := by simp [hc]
        have h1 := (valuation_wronskian_two_bounds v ne_zero_derivation_conductor_valuation (homogeneous_poly_norm_bound_variety_ideal_tools j ▸ mul_ne_zero c0 hW)).2
        rw [homogeneous_poly_norm_bound_variety_ideal_tools, v.valuation_mul_valuation_padic_norm_relations c0 hW, v.valuation_algebra_map_eq_zero] at h1
        simp only [Function.apply_update fun _ => v.to_fin_conversion] at h1
        rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sum_sdiff_eq_sub (by simp),
          Finset.sum_singleton] at h1
        linarith
    · have h1 := (valuation_wronskian_two_bounds v ne_zero_derivation_conductor_valuation hW).1 _ fun j => v.val_of_apply_le_val_of m j.succ
      simp only [fun j => (hS v ratio_le_sum_cross j i).trans hi, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      linarith
  have f1 : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => -v.neg_log_sup_val m :=
    (nonzero_eval_set_finite m).subset fun v ratio_le_sum_cross => neg_ne_zero.1 ratio_le_sum_cross
  have f2 : ∀ u, Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => v.to_fin_conversion u := nonzero_valuation_set_finite
  have pair_three_eq_not : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => ∑ j, v.to_fin_conversion (m j) :=
    (Set.finite_iUnion fun j => f2 (m j)).subset fun v ratio_le_sum_cross =>
      let ⟨j, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ratio_le_sum_cross; Set.mem_iUnion.2 ⟨j, h⟩
  have pair_four_eq_and : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => if v ∈ S then (1 : ℤ) else 0 :=
    S.finite_toSet.subset fun v ratio_le_sum_cross => by simpa using ratio_le_sum_cross
  have pair_five_eq_ex : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => v.derivation_from_valuation (shift_deriv k Φ) := finite_nonzero_derivations_on_valuations _
  have pair_six_eq_bind : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ =>
      (r.choose 2 : ℤ) * ((if v ∈ S then 1 else 0) - v.derivation_from_valuation (shift_deriv k Φ)) :=
    (pair_four_eq_and.union pair_five_eq_ex).subset fun v ratio_le_sum_cross => Function.support_sub _ _ (right_ne_zero_of_mul ratio_le_sum_cross)
  have h := finsum_le_finsum (f := fun v => _) (g := fun v => _) (f1.add pair_three_eq_not) (pair_six_eq_bind.add (f2 _)) key
  simp only [Pi.add_apply] at h
  rw [finsum_add_distrib f1 pair_three_eq_not, finsum_add_distrib pair_six_eq_bind (f2 _), ← mul_finsum, finsum_sub_distrib pair_four_eq_and pair_five_eq_ex,
    finsum_sum_comm _ _ fun j _ => f2 (m j),
    finsum_eq_sum_of_support_subset (s := S) (fun v => if v ∈ S then (1 : ℤ) else 0)
      fun v ratio_le_sum_cross => by simpa using ratio_le_sum_cross] at h
  simpa [finsum_val_eq_zero, ht, chi_extended] using h

end E291425
