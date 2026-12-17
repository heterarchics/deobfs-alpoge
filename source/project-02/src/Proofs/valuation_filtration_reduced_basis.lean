import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem derivation_power_rule_reduced_basis_valuation (D : Derivation ℤ F F) {z : F} (hz : z ≠ 0) (m : ℤ) :
    D (z ^ m) = (m : F) * z ^ (m - 1) * D z := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases n with _ | n
    · simp
    · push_cast
      rw [add_sub_cancel_right, zpow_natCast]
      ring
  · rw [zpow_neg, zpow_natCast, D.leibniz_inv, D.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    rcases n with _ | n
    · simp
    · have he : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [he, zpow_neg, zpow_natCast, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

private theorem zero_index_eq_zero (hU : partial_sum_coefficient_recovery) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (i : ℤ) :
    P.basis_enum z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (Or.inl rfl) le_rfl (by simp)).1 i
    (by omega)

private theorem valuation_coeff_eq_laurent_coeff (hO : coefficient_nonvanishing_at_order) (hU : partial_sum_coefficient_recovery) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F}
    (hz : P.to_fin_conversion z = 1) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.transition_sum_vanishes z f) (f : F)
    (i : ℤ) : P.basis_enum z i f = (φ f).coeff i := by
  have support_is_pwo : (Function.support fun i => P.basis_enum z i f).IsPWO := by
    by_cases hf : f = 0
    · subst hf
      simp [zero_index_eq_zero hU P hz]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.to_fin_conversion f, fun j hj => ?_⟩)
      by_contra hlt
      exact hj ((hO k F P z f hz hf).1 j (by omega))
  simp [hφ, valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes, support_is_pwo]

private theorem valuation_vanishing_characterization_reduced_basis_valuation (hO : coefficient_nonvanishing_at_order) (hU : partial_sum_coefficient_recovery) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F}
    (hz : P.to_fin_conversion z = 1) (n : ℤ) (f : F) : P.upper_tail_sup n f ↔ ∀ i < n, P.basis_enum z i f = 0 := by
  by_cases hf : f = 0
  · subst hf
    exact ⟨fun _ i _ => zero_index_eq_zero hU P hz i, fun _ => Or.inl rfl⟩
  constructor
  · rintro (h | h) i hi
    · exact absurd h hf
    · exact (hO k F P z f hz hf).1 i (by omega)
  · intro h
    refine Or.inr (not_lt.mp fun hlt => (hO k F P z f hz hf).2 (h _ hlt))

private theorem field_valuation_mul (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {n m : ℤ} {x y : F} (hx : P.upper_tail_sup n x)
    (hy : P.upper_tail_sup m y) : P.upper_tail_sup (n + m) (x * y) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  exact Or.inr (by rw [hM k F P x y hx0 hy0]; omega)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem val_mono_valuation_algebraic_properties_3 (P : valuation_subring_data_reduced_basis_valuation k F) {n m : ℤ} {x : F} (h : P.upper_tail_sup m x) (hnm : n ≤ m) :
    P.upper_tail_sup n x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hnm h)

theorem prop_implication_chain_11_holds : implication_chain_12_prop := by
  intro hB hO hU hH _ _ hM hA _ hR _ k F _ _ _ _ P z a b hz hab
  obtain ⟨φ, hφ, h_phi_prop_3⟩ := hH k F P z hz
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_phi_prop_3
    exact HahnSeries.single_ne_zero one_ne_zero h_phi_prop_3.symm
  have hc : ∀ f i, P.basis_enum z i f = (φ f).coeff i := valuation_coeff_eq_laurent_coeff hO hU P hz φ hφ
  have house_pow_le_pow_house : ∀ m : ℤ, φ (z ^ m) = HahnSeries.single m 1 := fun m => by
    rw [map_zpow₀, h_phi_prop_3, ← RatFunc.single_zpow]
  have hφc : ∀ (r : k) (x : F) (j : ℤ),
      (φ (algebraMap k F r * x)).coeff j = r * (φ x).coeff j := fun r x j => by
    rw [map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, sub_zero]
  have h_upper_tail_7 : ∀ m : ℤ, P.upper_tail_sup m (z ^ m) := fun m => by
    rw [valuation_vanishing_characterization_reduced_basis_valuation hO hU P hz]
    intro i hi
    rw [hc, house_pow_le_pow_house, HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨c, hcb⟩ := hB k F P a b hab
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ f, P.upper_tail_sup 0 f → P.upper_tail_sup (-max c 0) (a f) := fun f hf =>
    val_mono_valuation_algebraic_properties_3 P (hcb f hf) (by omega)
  have h_z_prop : P.upper_tail_sup (-max c 0) (a z) := homogeneous_poly_eval_bound_galois_valuation_analytic_structure z (Or.inr (by omega))
  have key : ∀ (f : F) (i : ℤ), P.basis_enum z i (a f) = b (P.basis_enum z i f) +
      ∑ j ∈ Finset.Icc (P.to_fin_conversion (a z)) (i + 1 - P.to_fin_conversion f),
        P.basis_enum z j (a z) * ((i - j + 1 : ℤ) : k) * P.basis_enum z (i - j + 1) f := by
    intro f i
    by_cases hf : f = 0
    · subst hf
      simp only [map_zero, zero_index_eq_zero hU P hz, mul_zero, Finset.sum_const_zero, add_zero]
    set L := P.to_fin_conversion (a z) with hL
    set M := P.to_fin_conversion f with matrix_def_proof
    obtain ⟨N, hN⟩ : ∃ N : ℕ, |i| + |L| + max c 0 + |M| + 2 ≤ N :=
      ⟨(|i| + |L| + max c 0 + |M| + 2).toNat, Int.self_le_toNat _⟩
    have := le_abs_self i; have := neg_abs_le i; have := le_abs_self L; have := neg_abs_le L
    have := le_abs_self M; have := neg_abs_le M; have := le_max_right c 0
    set T := ∑ m ∈ Finset.Ico M (N : ℤ), algebraMap k F (P.basis_enum z m f) * z ^ m with hT
    have h_phi_zero_2 : ∀ i', (φ T).coeff i' = if i' ∈ Finset.Ico M (N : ℤ) then P.basis_enum z i' f else 0 := by
      intro i'
      rw [hT, map_sum, HahnSeries.coeff_sum]
      simp_rw [hφc, house_pow_le_pow_house, HahnSeries.coeff_single, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have h_r_exists_2 : P.upper_tail_sup N (f - T) := by
      rw [valuation_vanishing_characterization_reduced_basis_valuation hO hU P hz]
      intro i' hi'
      rw [hc, map_sub, HahnSeries.coeff_sub, h_phi_zero_2, ← hc]
      split_ifs with hm
      · ring
      · rw [Finset.mem_Ico] at hm
        rw [(hO k F P z f hz hf).1 i' (by omega), sub_zero]
    set g := (f - T) * z ^ (-(N : ℤ)) with hg
    have hg0 : P.upper_tail_sup 0 g := by
      have h := field_valuation_mul hM P h_r_exists_2 (h_upper_tail_7 (-(N : ℤ)))
      rwa [add_neg_cancel] at h
    have h_witness_10 : f - T = z ^ (N : ℤ) * g := by
      rw [hg, mul_comm, mul_assoc, ← zpow_add₀ norm_nonneg_z]
      simp
    have h_ceil_bound_2 : P.upper_tail_sup (N - 1 - max c 0) (a (f - T)) := by
      rw [h_witness_10, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_power_rule_reduced_basis_valuation a norm_nonneg_z]
      refine hA k F P _ _ _ (val_mono_valuation_algebraic_properties_3 P (field_valuation_mul hM P (h_upper_tail_7 N) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure g hg0)) (by omega)) ?_
      have hNF : P.upper_tail_sup 0 ((N : ℤ) : F) := (hR k F P _).1 (intCast_mem _ _)
      have h3 := field_valuation_mul hM P (field_valuation_mul hM P (field_valuation_mul hM P hg0 hNF) (h_upper_tail_7 ((N : ℤ) - 1))) h_z_prop
      exact val_mono_valuation_algebraic_properties_3 P (by simpa only [mul_assoc] using h3) (by omega)
    have house_zero_eq_zero_house_function_and_theta_polynomials : (φ (a (f - T))).coeff i = 0 := by
      rw [← hc]
      exact (valuation_vanishing_characterization_reduced_basis_valuation hO hU P hz _ _).1 h_ceil_bound_2 i (by omega)
    have log_height_bound : ∀ m : ℤ, (φ (a (algebraMap k F (P.basis_enum z m f) * z ^ m))).coeff i =
        P.basis_enum z m f * (m : k) * P.basis_enum z (i - m + 1) (a z) +
          (if i = m then b (P.basis_enum z m f) else 0) := by
      intro m
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_power_rule_reduced_basis_valuation a norm_nonneg_z, hab,
        ← map_intCast (algebraMap k F) m]
      rw [show algebraMap k F (P.basis_enum z m f) * (algebraMap k F (m : k) * z ^ (m - 1) * a z) =
          algebraMap k F (P.basis_enum z m f * m) * (z ^ (m - 1) * a z) by rw [map_mul]; ring,
        mul_comm (z ^ m), map_add, HahnSeries.coeff_add, hφc, hφc, map_mul, house_pow_le_pow_house, house_pow_le_pow_house,
        HahnSeries.coeff_single_mul, HahnSeries.coeff_single, one_mul,
        show i - (m - 1) = i - m + 1 by ring, ← hc, mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    have hsplit : a f = a T + a (f - T) := by rw [← map_add, add_sub_cancel]
    rw [hc, hsplit, map_add, HahnSeries.coeff_add, house_zero_eq_zero_house_function_and_theta_polynomials, add_zero, hT, map_sum, map_sum,
      HahnSeries.coeff_sum]
    simp_rw [log_height_bound]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, add_comm]
    congr 1
    · split_ifs with hasFDeriv_im_of_hasDerivAt
      · rfl
      · rw [Finset.mem_Ico] at hasFDeriv_im_of_hasDerivAt
        rw [(hO k F P z f hz hf).1 i (by omega), map_zero]
    · symm
      rw [Finset.sum_nbij' (fun j => i - j + 1) (fun m => i - m + 1)
        (t := Finset.Icc M (i + 1 - L)) (g := fun m => P.basis_enum z m f * (m : k) *
          P.basis_enum z (i - m + 1) (a z))]
      · refine Finset.sum_subset (fun m hm => ?_) (fun m hm hn => ?_)
        · simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
          omega
        · simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hm hn
          rw [(valuation_vanishing_characterization_reduced_basis_valuation hO hU P hz L (a z)).1 (Or.inr le_rfl) _ (by omega), mul_zero]
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro j _
        ring
      · intro m _
        ring
      · intro j _
        simp only [show i - (i - j + 1) + 1 = j by ring]
        ring
  refine ⟨⟨fun h => h z ((hR k F P z).2 (Or.inr (by omega))), fun h_coord_2 f hf => ?_⟩, key⟩
  have rational_in_zmultiples_implies_zero := (hR k F P f).1 hf
  have ha0 := (hR k F P (a z)).1 h_coord_2
  rw [hR, valuation_vanishing_characterization_reduced_basis_valuation hO hU P hz]
  intro i hi
  rw [key, (valuation_vanishing_characterization_reduced_basis_valuation hO hU P hz 0 f).1 rational_in_zmultiples_implies_zero i hi, map_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < 0
  · rw [(valuation_vanishing_characterization_reduced_basis_valuation hO hU P hz 0 _).1 ha0 j hj]
    ring
  by_cases hij : i - j + 1 = 0
  · rw [hij]
    simp
  · rw [(valuation_vanishing_characterization_reduced_basis_valuation hO hU P hz 0 f).1 rational_in_zmultiples_implies_zero (i - j + 1) (by omega)]
    ring

end bounded_height_framework.reduced_basis_valuation
