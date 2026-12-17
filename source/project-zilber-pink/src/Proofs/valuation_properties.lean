import Mathlib
import Proofs.valuation_subring_frobenius

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
noncomputable section

namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

section section_name_94
variable (V : ValuationSubring ℂ)

theorem integer_valuation_le_one_derivations_valuations_frobenius (n : ℤ) : V.valuation (n : ℂ) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (intCast_mem V n)

theorem coprime_integer_valuation_one {p : ℕ} (boolean_component_weight : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : ¬ p ∣ n) :
    V.valuation (n : ℂ) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  refine le_antisymm (by simpa using integer_valuation_le_one_derivations_valuations_frobenius V n) ?_
  by_contra h
  push Not at h
  have h1 : ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) = 1 := by exact_mod_cast hxy
  have h2 : V.valuation ((x : ℂ) * (p : ℂ) + (y : ℂ) * (n : ℂ)) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc V.valuation (x : ℂ) * V.valuation (p : ℂ) ≤ 1 * V.valuation (p : ℂ) :=
            mul_le_mul_of_nonneg_right (integer_valuation_le_one_derivations_valuations_frobenius V x) zero_le
        _ < 1 := by rw [one_mul]; exact boolean_component_weight
    · rw [map_mul]
      calc V.valuation (y : ℂ) * V.valuation (n : ℂ) ≤ 1 * V.valuation (n : ℂ) :=
            mul_le_mul_of_nonneg_right (integer_valuation_le_one_derivations_valuations_frobenius V y) zero_le
        _ < 1 := by rw [one_mul]; exact h
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem natural_number_valuation_power {p : ℕ} (boolean_component_weight : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, coprime_integer_valuation_one V boolean_component_weight hp n' hn', mul_one]

theorem integer_valuation_power {p : ℕ} (boolean_component_weight : V.valuation (p : ℂ) < 1) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0) :
    ∃ e : ℕ, V.valuation (n : ℂ) = V.valuation (p : ℂ) ^ e := by
  obtain ⟨e, he⟩ := natural_number_valuation_power V boolean_component_weight hp n.natAbs (Int.natAbs_ne_zero.2 hn)
  refine ⟨e, ?_⟩
  rw [← he]
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

theorem rational_valuation_power {p : ℕ} (boolean_component_weight : V.valuation (p : ℂ) < 1) (hp : p.Prime) (q : ℚ) (hq : q ≠ 0) :
    ∃ m : ℤ, V.valuation (q : ℂ) = V.valuation (p : ℂ) ^ m := by
  have h_selector_def : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨a, ha⟩ := integer_valuation_power V boolean_component_weight hp q.num (Rat.num_ne_zero.2 hq)
  obtain ⟨b, hb⟩ := natural_number_valuation_power V boolean_component_weight hp q.den q.den_nz
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [Rat.cast_def, map_div₀, ha, hb, zpow_sub₀ h_selector_def, zpow_natCast, zpow_natCast]

theorem valuation_coincidence_in_sum {s : Finset ℕ} {f : ℕ → ℂ} (h0 : ∑ i ∈ s, f i = 0) (h1 : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ f i ≠ 0 ∧ V.valuation (f i) = V.valuation (f j) := by
  obtain ⟨k, hk, finrank_pos_5⟩ := h1
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => V.valuation (f i)) ⟨k, hk⟩
  have kernel_nonzero : V.valuation (f i₀) ≠ 0 := by
    intro h
    have h' := hmax k hk
    rw [h] at h'
    exact finrank_pos_5 ((Valuation.zero_iff _).1 (le_antisymm h' zero_le))
  have g_ne_zero : f i₀ ≠ 0 := fun h => kernel_nonzero (by rw [h, map_zero])
  have hex : ∃ j ∈ s.erase i₀, V.valuation (f j) = V.valuation (f i₀) := by
    by_contra hc
    push Not at hc
    have hlt : ∀ j ∈ s.erase i₀, V.valuation (f j) < V.valuation (f i₀) :=
      fun j hj => lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj)) (hc j hj)
    have hs := Valuation.map_sum_lt V.valuation kernel_nonzero hlt
    rw [← Finset.add_sum_erase s f hi₀] at h0
    have he : ∑ j ∈ s.erase i₀, f j = - f i₀ := by linear_combination h0
    rw [he, Valuation.map_neg] at hs
    exact lt_irrefl _ hs
  obtain ⟨j, hj, index_bound⟩ := hex
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  have hjs := Finset.mem_of_mem_erase hj
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, hjs, i₀, hi₀, h, fun hz => kernel_nonzero (by rw [← index_bound, hz, map_zero]), index_bound⟩
  · exact ⟨i₀, hi₀, j, hjs, h, g_ne_zero, index_bound.symm⟩

theorem valuation_power_in_finite_extension {p : ℕ} (boolean_component_weight : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (a : ℂ) (ha : a ∈ K) (ha0 : a ≠ 0) :
    ∃ m : ℤ, V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ m := by
  have h_selector_def : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hva : V.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have all_integral : IsIntegral ℚ (⟨a, ha⟩ : K) := Algebra.IsIntegral.isIntegral _
  have hint : IsIntegral ℚ a := all_integral.map (IsScalarTower.toAlgHom ℚ K ℂ)
  have total_coeff_degree : (minpoly ℚ a).natDegree ≤ Module.finrank ℚ K := by
    have h := minpoly.natDegree_le (A := ℚ) (⟨a, ha⟩ : K)
    rwa [← minpoly.algebraMap_eq (algebraMap K ℂ).injective] at h
  have hsum : ∑ i ∈ Finset.range ((minpoly ℚ a).natDegree + 1),
      (((minpoly ℚ a).coeff i : ℚ) : ℂ) * a ^ i = 0 := by
    have h := minpoly.aeval ℚ a
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa [Algebra.smul_def] using h
  obtain ⟨i, hi, j, hj, hij, hfi, complex_sign_to_zmod2⟩ := valuation_coincidence_in_sum V hsum ⟨(minpoly ℚ a).natDegree,
    Finset.self_mem_range_succ _, by rw [(minpoly.monic hint).coeff_natDegree]; simp [ha0]⟩
  have hci : (minpoly ℚ a).coeff i ≠ 0 := fun h => hfi (by simp [h])
  have hcj : (minpoly ℚ a).coeff j ≠ 0 := by
    intro h
    apply hfi
    apply (Valuation.zero_iff V.valuation).1
    rw [complex_sign_to_zmod2, h]
    simp
  obtain ⟨inverse_right_mul_eq_one, hmi⟩ := rational_valuation_power V boolean_component_weight hp _ hci
  obtain ⟨three_p_pow_j_pos, h_m_le_j⟩ := rational_valuation_power V boolean_component_weight hp _ hcj
  have h_degree_bound_4 : j ≤ (minpoly ℚ a).natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have key : V.valuation a ^ (j - i) = V.valuation (p : ℂ) ^ (inverse_right_mul_eq_one - three_p_pow_j_pos) := by
    rw [map_mul, map_mul, map_pow, map_pow, hmi, h_m_le_j] at complex_sign_to_zmod2
    have hj' : j = i + (j - i) := by omega
    rw [hj', pow_add] at complex_sign_to_zmod2
    have e1 : V.valuation (p : ℂ) ^ three_p_pow_j_pos * V.valuation a ^ i * V.valuation a ^ (j - i) =
        V.valuation (p : ℂ) ^ inverse_right_mul_eq_one * V.valuation a ^ i := by
      rw [mul_assoc, ← complex_sign_to_zmod2]
    rw [zpow_sub₀ h_selector_def, eq_div_iff (zpow_ne_zero _ h_selector_def)]
    apply mul_right_cancel₀ (pow_ne_zero i hva)
    rw [← e1]
    ac_rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by omega : 0 < j - i) (by omega : j - i ≤ Module.finrank ℚ K)
  refine ⟨(inverse_right_mul_eq_one - three_p_pow_j_pos) * c, ?_⟩
  rw [hc, pow_mul, key, ← zpow_natCast, ← zpow_mul]

theorem uniformizer_exists_in_extension {p : ℕ} (boolean_component_weight : V.valuation (p : ℂ) < 1) (hp : p.Prime) (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] :
    ∃ π ∈ K, π ≠ 0 ∧ V.valuation π < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  classical
  have h_selector_def : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hD : 0 < (Module.finrank ℚ K).factorial := Nat.factorial_pos _
  have hp_w : (p : ℂ) ∈ K := by simpa using K.algebraMap_mem (p : ℚ)
  have ex : ∃ n : ℕ, 0 < n ∧ ∃ a ∈ K, a ≠ 0 ∧ V.valuation a < 1 ∧
      V.valuation a ^ (Module.finrank ℚ K).factorial = V.valuation (p : ℂ) ^ (n : ℤ) :=
    ⟨_, hD, p, hp_w, Nat.cast_ne_zero.2 hp.ne_zero, boolean_component_weight, by rw [zpow_natCast]⟩
  obtain ⟨-, π, h_level, pi_ne_zero_2, h_level_bound, h_pi_5⟩ := Nat.find_spec ex
  refine ⟨π, h_level, pi_ne_zero_2, h_level_bound, fun a haK imaginary_part_inequality => ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := valuation_power_in_finite_extension V boolean_component_weight hp K a haK ha0
  have hm0 : 0 < m := by
    by_contra hc
    push Not at hc
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ m :=
      one_le_zpow_of_nonpos₀ (zero_lt_iff.2 h_selector_def) boolean_component_weight.le hc
    have h2 : V.valuation a ^ (Module.finrank ℚ K).factorial < 1 := pow_lt_one₀ zero_le imaginary_part_inequality hD.ne'
    rw [hm] at h2
    exact absurd h1 (not_le.2 h2)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  have hn : 0 < n := by exact_mod_cast hm0
  have hle : Nat.find ex ≤ n := Nat.find_min' ex ⟨hn, a, haK, ha0, imaginary_part_inequality, hm⟩
  have hD' : V.valuation a ^ (Module.finrank ℚ K).factorial ≤ V.valuation π ^ (Module.finrank ℚ K).factorial := by
    rw [hm, h_pi_5]
    exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 h_selector_def) boolean_component_weight.le (by exact_mod_cast hle)
  exact (pow_le_pow_iff_left₀ zero_le zero_le hD.ne').1 hD'

theorem valuation_monotone_in_field_extension (T : structure_equiv_lift) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    morphism_data_spectral_diophantine_framework T K u ≤ morphism_data_spectral_diophantine_framework T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem valuation_finite_field_witness (T : structure_equiv_lift) (u : Set T.R) (y : T.Ω) (hy : y ∈ morphism_data_spectral_diophantine_framework T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ morphism_data_spectral_diophantine_framework T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => morphism_data_spectral_diophantine_framework T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, valuation_monotone_in_field_extension T le_sup_left u, valuation_monotone_in_field_extension T le_sup_right u⟩
  have hle : morphism_data_spectral_diophantine_framework T ⊤ u ≤ ⨆ K : ι', morphism_data_spectral_diophantine_framework T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => morphism_data_spectral_diophantine_framework T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap algebraic_closure_Q_in_C T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => morphism_data_spectral_diophantine_framework T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem exists_finite_extension_containing_points (T : structure_equiv_lift) (K₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K₀] (r : ℕ)
    (u : Fin r → Set T.R) (y : Fin r → T.Ω) (hy : ∀ i, y i ∈ morphism_data_spectral_diophantine_framework T ⊤ (u i)) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ K₀ ≤ K ∧ ∀ i, y i ∈ morphism_data_spectral_diophantine_framework T K (u i) := by
  choose has_unit_determinant_submatrix hKs hy' using fun i => valuation_finite_field_witness T (u i) (y i) (hy i)
  have : ∀ i, FiniteDimensional ℚ (has_unit_determinant_submatrix i) := hKs
  refine ⟨K₀ ⊔ ⨆ i, has_unit_determinant_submatrix i, inferInstance, le_sup_left, fun i => valuation_monotone_in_field_extension T ?_ _ (hy' i)⟩
  exact le_sup_of_le_right (le_iSup has_unit_determinant_submatrix i)

theorem exists_prime_extension_with_locus_points : ∀ (T : structure_equiv_lift) (V : ValuationSubring ℂ) (p : ℕ) P, p.Prime → V.valuation p < 1 → auxiliary_structure_hypotheses_transcendence_flatness_framework V P →
    ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ morphism_data_spectral_diophantine_framework T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ morphism_data_spectral_diophantine_framework T K (u i) := by
  intro T V p P hp boolean_component_weight hL r u y hy
  obtain ⟨K₀, hK₀, hP⟩ := hL
  have := hK₀
  obtain ⟨K, hK, h_finite_ext, y_hyp⟩ := exists_finite_extension_containing_points T K₀ r u y hy
  have := hK
  obtain ⟨π, h_level, pi_ne_zero_2, h_level_bound, hπ⟩ := uniformizer_exists_in_extension V boolean_component_weight hp K
  have h_pi_8 : π ∈ algebraic_closure_Q_in_C := by
    have hi : IsIntegral ℚ (⟨π, h_level⟩ : K) := Algebra.IsIntegral.isIntegral _
    exact mem_algebraicClosure_iff'.2 (hi.map (IsScalarTower.toAlgHom ℚ K ℂ))
  refine ⟨K, ⟨π, h_pi_8⟩, hP K h_finite_ext hK ⟨π, h_pi_8⟩ h_level ?_ h_level_bound ?_, y_hyp⟩
  · intro h
    apply pi_ne_zero_2
    simpa using congrArg Subtype.val h
  · intro a ha imaginary_part_inequality
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hπ a ha imaginary_part_inequality) zero_le

end section_name_94

section section_start_18
open structure_equiv_lift

theorem algebra_map_b_in_adic_algebra {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ} (b : algebraic_closure_Q_in_C)
    (hV : (b : ℂ) ∈ V) (hK : (b : ℂ) ∈ K) : algebraMap algebraic_closure_Q_in_C T.R b ∈ m.A V K :=
  Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨b, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hV, hK⟩), rfl⟩))

theorem adic_algebra_top_prime_membership_iff_valuation_lt_one {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (h_is_prime : (m.closure_transfer_across_spans V ⊤).IsPrime) (b : algebraic_closure_Q_in_C)
    (hV : (b : ℂ) ∈ V) :
    (⟨algebraMap algebraic_closure_Q_in_C T.R b, algebra_map_b_in_adic_algebra m V b hV IntermediateField.mem_top⟩ : m.A V ⊤) ∈ m.closure_transfer_across_spans V ⊤ ↔
      V.valuation (b : ℂ) < 1 := by
  constructor
  · intro h
    by_contra hc
    have h1 : V.valuation (b : ℂ) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 hV) (not_lt.1 hc)
    have corollary_Q : b ≠ 0 := by
      rintro rfl
      simp at h1
    have hinv : ((b⁻¹ : algebraic_closure_Q_in_C) : ℂ) ∈ V := by
      rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, h1, inv_one]
    apply h_is_prime.ne_top
    rw [Ideal.eq_top_iff_one]
    have h2 := (m.closure_transfer_across_spans V ⊤).mul_mem_left
      ⟨algebraMap algebraic_closure_Q_in_C T.R b⁻¹, algebra_map_b_in_adic_algebra m V _ hinv IntermediateField.mem_top⟩ h
    have e : (⟨algebraMap algebraic_closure_Q_in_C T.R b⁻¹, algebra_map_b_in_adic_algebra m V _ hinv IntermediateField.mem_top⟩ : m.A V ⊤) *
        ⟨algebraMap algebraic_closure_Q_in_C T.R b, algebra_map_b_in_adic_algebra m V b hV IntermediateField.mem_top⟩ = 1 := by
      apply Subtype.ext
      show algebraMap algebraic_closure_Q_in_C T.R b⁻¹ * algebraMap algebraic_closure_Q_in_C T.R b = 1
      rw [← map_mul, inv_mul_cancel₀ corollary_Q, map_one]
    rwa [e] at h2
  · intro h
    exact Ideal.subset_span ⟨b, h, rfl⟩

theorem valuation_of_algebra_map_le_one_derivations_valuations_frobenius {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (h_is_prime : (m.closure_transfer_across_spans V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.height_bound_system V w) (b : algebraic_closure_Q_in_C) (hV : (b : ℂ) ∈ V) :
    w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b)) ≤ 1 ∧
      (w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  obtain ⟨h1, h2⟩ := hw ⟨algebraMap algebraic_closure_Q_in_C T.R b, algebra_map_b_in_adic_algebra m V b hV IntermediateField.mem_top⟩
  exact ⟨(w.valuation_le_one_iff _).2 h1, h2.trans (adic_algebra_top_prime_membership_iff_valuation_lt_one m V h_is_prime b hV)⟩

theorem valuation_le_iff_valuation_le_one {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (h_is_prime : (m.closure_transfer_across_spans V ⊤).IsPrime)
    {w : ValuationSubring T.Ω} (hw : m.height_bound_system V w) (b : algebraic_closure_Q_in_C) (hb : b ≠ 0) :
    (w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b)) ≤ 1 ↔ V.valuation (b : ℂ) ≤ 1) ∧
      (w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b)) < 1 ↔ V.valuation (b : ℂ) < 1) := by
  by_cases hV : V.valuation (b : ℂ) ≤ 1
  · obtain ⟨h1, h2⟩ := valuation_of_algebra_map_le_one_derivations_valuations_frobenius m V h_is_prime hw b ((V.valuation_le_one_iff _).1 hV)
    exact ⟨⟨fun _ => hV, fun _ => h1⟩, h2⟩
  · push Not at hV
    have inv_mul_ne_zero : V.valuation ((b⁻¹ : algebraic_closure_Q_in_C) : ℂ) < 1 := by
      rw [IntermediateField.coe_inv, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hV
    obtain ⟨-, h2⟩ := valuation_of_algebra_map_le_one_derivations_valuations_frobenius m V h_is_prime hw b⁻¹ ((V.valuation_le_one_iff _).1 inv_mul_ne_zero.le)
    have hw1 := h2.2 inv_mul_ne_zero
    have H_product_rule : w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b⁻¹)) * w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ hb, map_one, map_one, map_one]
    have hgt : 1 < w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b)) := by
      by_contra hc
      push Not at hc
      have h3 : w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b⁻¹)) * w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b)) < 1 := by
        refine lt_of_le_of_lt ?_ hw1
        simpa using mul_le_mul_of_nonneg_left hc (zero_le : 0 ≤ w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R b⁻¹)))
      rw [H_product_rule] at h3
      exact lt_irrefl _ h3
    exact ⟨⟨fun h => absurd h (not_le.2 hgt), fun h => absurd h (not_le.2 hV)⟩,
      ⟨fun h => absurd h (not_lt.2 hgt.le), fun h => absurd h (not_lt.2 hV.le)⟩⟩

def small_valuation_span_condition {T : structure_equiv_lift} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn algebraic_closure_Q_in_C id S) (x : T.R) : Prop :=
  ∃ hx : x ∈ Submodule.span algebraic_closure_Q_in_C (Set.range (fun y : S => id (y : T.R))),
    ∀ s, V.valuation ((((Module.Basis.span hS.linearIndependent).repr ⟨x, hx⟩ s : algebraic_closure_Q_in_C)) : ℂ) < 1

theorem zero_has_small_valuation_span {T : structure_equiv_lift} (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn algebraic_closure_Q_in_C id S) :
    small_valuation_span_condition V hS 0 := by
  refine ⟨zero_mem _, fun s => ?_⟩
  have e : (⟨0, zero_mem _⟩ : Submodule.span algebraic_closure_Q_in_C (Set.range (fun y : S => id (y : T.R)))) = 0 := rfl
  simp [e]

theorem small_valuation_span_additive {T : structure_equiv_lift} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn algebraic_closure_Q_in_C id S) {x y : T.R}
    (hx : small_valuation_span_condition V hS x) (hy : small_valuation_span_condition V hS y) : small_valuation_span_condition V hS (x + y) := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  refine ⟨add_mem hx hy, fun s => ?_⟩
  have e : (⟨x + y, add_mem hx hy⟩ : Submodule.span algebraic_closure_Q_in_C (Set.range (fun y : S => id (y : T.R)))) =
      ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [e, map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact Valuation.map_add_lt _ (hx' s) (hy' s)

theorem scalar_mult_small_valuation_span {T : structure_equiv_lift} {V : ValuationSubring ℂ} {S : Set T.R} (hS : LinearIndepOn algebraic_closure_Q_in_C id S) {s : T.R}
    (hs : s ∈ S) (e : algebraic_closure_Q_in_C) (he : V.valuation (e : ℂ) < 1) : small_valuation_span_condition V hS (e • s) := by
  classical
  have hmem : s ∈ Submodule.span algebraic_closure_Q_in_C (Set.range (fun y : S => id (y : T.R))) :=
    Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
  refine ⟨Submodule.smul_mem _ e hmem, fun j => ?_⟩
  have e1 : (⟨e • s, Submodule.smul_mem _ e hmem⟩ : Submodule.span algebraic_closure_Q_in_C (Set.range (fun y : S => id (y : T.R)))) =
      e • (Module.Basis.span hS.linearIndependent) ⟨s, hs⟩ := by
    rw [Module.Basis.span_apply]
    rfl
  rw [e1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs with h
  · rw [mul_one]; exact he
  · rw [mul_zero]; simp

theorem scalar_mult_adic_element_small_valuation {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn algebraic_closure_Q_in_C id S)
    (h_span_equiv : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V ⊤) S) {y : T.R} (hy : y ∈ m.A V ⊤) (e : algebraic_closure_Q_in_C)
    (he : V.valuation (e : ℂ) < 1) : small_valuation_span_condition V hS (e • y) := by
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((h_span_equiv y).1 hy)
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_induction _ (small_valuation_span_condition V hS) (fun a b ha hb => small_valuation_span_additive hS ha hb) (zero_has_small_valuation_span V hS)
    (fun a ha => ?_)
  obtain ⟨d, hd, h_g_bound_2⟩ := Subring.mem_map.1 (F a).2
  have h_derivative : V.valuation (d : ℂ) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (Subring.mem_inf.1 (Subring.mem_comap.1 hd)).1
  have e2 : e • (F a • a) = (e * d) • a := by
    rw [Subring.smul_def, smul_eq_mul, ← h_g_bound_2, ← Algebra.smul_def, smul_smul]
  rw [e2]
  refine scalar_mult_small_valuation_span hS (htS ha) _ ?_
  rw [IntermediateField.coe_mul, map_mul]
  calc V.valuation (e : ℂ) * V.valuation (d : ℂ) ≤ V.valuation (e : ℂ) * 1 :=
        mul_le_mul_of_nonneg_left h_derivative zero_le
    _ < 1 := by rwa [mul_one]

theorem maximal_ideal_element_small_valuation {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) {S : Set T.R} (hS : LinearIndepOn algebraic_closure_Q_in_C id S)
    (h_span_equiv : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V ⊤) S) (x : m.A V ⊤) (hx : x ∈ m.closure_transfer_across_spans V ⊤) :
    small_valuation_span_condition V hS x.1 := by
  change x ∈ Submodule.span (m.A V ⊤) _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    rw [hxb]
    have h := scalar_mult_adic_element_small_valuation m V hS h_span_equiv (one_mem _) b hb
    rwa [Algebra.smul_def, mul_one] at h
  | zero => exact zero_has_small_valuation_span V hS
  | add x y _ _ hx hy => exact small_valuation_span_additive hS hx hy
  | smul r x _ hx =>
    obtain ⟨hxW, hx'⟩ := hx
    have hrep := congrArg Subtype.val ((Module.Basis.span hS.linearIndependent).linearCombination_repr ⟨x.1, hxW⟩)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hrep
    have hx1 : x.1 = ∑ i ∈ ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩).support,
        ((Module.Basis.span hS.linearIndependent).repr ⟨x.1, hxW⟩ i) • (i : T.R) := by
      refine hrep.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Submodule.coe_smul, Module.Basis.span_apply]
      rfl
    show small_valuation_span_condition V hS (r.1 * x.1)
    rw [hx1, Finset.mul_sum]
    refine Finset.sum_induction _ (small_valuation_span_condition V hS) (fun a b ha hb => small_valuation_span_additive hS ha hb) (zero_has_small_valuation_span V hS)
      (fun i _ => ?_)
    rw [mul_smul_comm]
    exact scalar_mult_adic_element_small_valuation m V hS h_span_equiv (mul_mem r.2 ((h_span_equiv _).2 (Submodule.subset_span i.2))) _ (hx' i)

theorem factor_through_maximal_ideal_derivations_valuations_frobenius {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (h_is_prime : (m.closure_transfer_across_spans V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn algebraic_closure_Q_in_C id S) (h_span_equiv : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V ⊤) S)
    {K : IntermediateField ℚ ℂ} (span_eq_membership : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V K) S)
    (f : T.R) (hf : f ∈ m.A V K) (rational_in_zmultiples_implies_zero : f ≠ 0) :
    ∃ c : algebraic_closure_Q_in_C, c ≠ 0 ∧ (c : ℂ) ∈ V ∧ (c : ℂ) ∈ K ∧ ∃ g ∈ m.A V K, ∃ hg : g ∈ m.A V ⊤,
      f = algebraMap algebraic_closure_Q_in_C T.R c * g ∧ (⟨g, hg⟩ : m.A V ⊤) ∉ m.closure_transfer_across_spans V ⊤ := by
  classical
  obtain ⟨F, t, htS, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.1 ((span_eq_membership f).1 hf)
  choose B hB effective_transfer_property_holds using fun a => Subring.mem_map.1 (F a).2
  have mem_inf_and_comap : ∀ a, (B a : ℂ) ∈ V ∧ (B a : ℂ) ∈ K := fun a => Subring.mem_inf.1 (Subring.mem_comap.1 (hB a))
  have hsum' : ∑ a ∈ t, algebraMap algebraic_closure_Q_in_C T.R (B a) * a = f := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subring.smul_def, smul_eq_mul, effective_transfer_property_holds]
  have ht : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact rational_in_zmultiples_implies_zero (by rw [← hsum']; simp)
  obtain ⟨a₀, ha₀, hmax⟩ := t.exists_max_image (fun a => V.valuation (B a : ℂ)) ht
  have h_log_product_bound : ∀ a ∈ t, V.valuation (B a : ℂ) ≤ V.valuation (B a₀ : ℂ) := hmax
  have hc0 : B a₀ ≠ 0 := by
    intro h0
    apply rational_in_zmultiples_implies_zero
    rw [← hsum']
    refine Finset.sum_eq_zero fun a ha => ?_
    have h1 := h_log_product_bound a ha
    rw [h0] at h1
    have h3 : B a = 0 := by simpa using h1
    rw [h3, map_zero, zero_mul]
  have hq : ∀ a ∈ t, ((B a / B a₀ : algebraic_closure_Q_in_C) : ℂ) ∈ V := by
    intro a ha
    rw [IntermediateField.coe_div, ← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (h_log_product_bound a ha) zero_le
  have h_field_contains_all : ∀ K' : IntermediateField ℚ ℂ, (∀ a ∈ t, ((B a / B a₀ : algebraic_closure_Q_in_C) : ℂ) ∈ K') →
      ∑ a ∈ t, algebraMap algebraic_closure_Q_in_C T.R (B a / B a₀) * a ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V K') S := by
    intro K' hK'
    refine Submodule.sum_mem _ fun a ha => ?_
    have hm : algebraMap algebraic_closure_Q_in_C T.R (B a / B a₀) ∈ T.ring_hom_agreement_on_vanishing_elements V K' :=
      Subring.mem_map.2 ⟨B a / B a₀, Subring.mem_comap.2 (Subring.mem_inf.2 ⟨hq a ha, hK' a ha⟩), rfl⟩
    have e : algebraMap algebraic_closure_Q_in_C T.R (B a / B a₀) * a = (⟨_, hm⟩ : T.ring_hom_agreement_on_vanishing_elements V K') • a := by
      rw [Subring.smul_def, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (htS ha))
  have h_le_add : ∑ a ∈ t, algebraMap algebraic_closure_Q_in_C T.R (B a / B a₀) * a ∈ m.A V K :=
    (span_eq_membership _).2 (h_field_contains_all K fun a _ => by
      rw [IntermediateField.coe_div]; exact div_mem (mem_inf_and_comap a).2 (mem_inf_and_comap a₀).2)
  have h_cutoff_estimate : ∑ a ∈ t, algebraMap algebraic_closure_Q_in_C T.R (B a / B a₀) * a ∈ m.A V ⊤ :=
    (h_span_equiv _).2 (h_field_contains_all ⊤ fun a _ => IntermediateField.mem_top)
  refine ⟨B a₀, hc0, (mem_inf_and_comap a₀).1, (mem_inf_and_comap a₀).2, _, h_le_add, h_cutoff_estimate, ?_, ?_⟩
  · rw [Finset.mul_sum, ← hsum']
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : B a₀ * (B a / B a₀) = B a := by field_simp
    rw [← mul_assoc, ← map_mul, e]
  · intro exists_integer_valued_element_sharing_kernel
    obtain ⟨hW, P_holds_for_algebra_map⟩ := maximal_ideal_element_small_valuation m V hS h_span_equiv _ exists_integer_valued_element_sharing_kernel
    have hlt := P_holds_for_algebra_map ⟨a₀, htS ha₀⟩
    have e1 : (⟨_, hW⟩ : Submodule.span algebraic_closure_Q_in_C (Set.range (fun y : S => id (y : T.R)))) =
        ∑ a ∈ t.attach, (B a.1 / B a₀) • (Module.Basis.span hS.linearIndependent) ⟨a.1, htS a.2⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Module.Basis.span_apply, id, Algebra.smul_def]
      exact (Finset.sum_attach t (fun a => algebraMap algebraic_closure_Q_in_C T.R (B a / B a₀) * a)).symm
    rw [e1, map_sum] at hlt
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul] at hlt
    rw [Finset.sum_eq_single ⟨a₀, ha₀⟩] at hlt
    · rw [Finsupp.single_eq_same, mul_one, div_self hc0] at hlt
      simp at hlt
    · intro b _ hb
      rw [Finsupp.single_eq_of_ne, mul_zero]
      intro h
      apply hb
      exact Subtype.ext (congrArg Subtype.val h).symm
    · intro h
      exact absurd (Finset.mem_attach _ _) h

theorem locus_element_is_ratio_of_adic_elements {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (y : T.Ω)
    (hy : y ∈ morphism_data_spectral_diophantine_framework T K (Set.range m.z)) :
    ∃ f ∈ m.A V K, ∃ g ∈ m.A V K, g ≠ 0 ∧ y = T.ι f / T.ι g := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have kernel_nonzero : ∀ g : T.R, g ≠ 0 → T.ι g ≠ 0 := fun g hg h => hg (hι (h.trans (map_zero _).symm))
  induction hy using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rcases hc with hc | ⟨i, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hc)
      have h_derivative_bound_2 : (b : ℂ) ∈ K := (Subring.mem_inf.1 (Subring.mem_comap.1 hb)).2
      by_cases le_valuation_subring : (b : ℂ) ∈ V
      · exact ⟨_, algebra_map_b_in_adic_algebra m V b le_valuation_subring h_derivative_bound_2, 1, one_mem _, one_ne_zero, by rw [map_one, div_one]⟩
      · have corollary_Q : b ≠ 0 := by
          rintro rfl
          exact le_valuation_subring (by simp)
        have hinv : ((b⁻¹ : algebraic_closure_Q_in_C) : ℂ) ∈ V := by
          rw [← V.valuation_le_one_iff, not_le] at le_valuation_subring
          rw [← V.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ le_valuation_subring).le
        have h_matrix_analytic : ((b⁻¹ : algebraic_closure_Q_in_C) : ℂ) ∈ K := by
          rw [IntermediateField.coe_inv]
          exact inv_mem h_derivative_bound_2
        have hR1 : algebraMap algebraic_closure_Q_in_C T.R b * algebraMap algebraic_closure_Q_in_C T.R b⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ corollary_Q, map_one]
        refine ⟨1, one_mem _, _, algebra_map_b_in_adic_algebra m V _ hinv h_matrix_analytic, right_ne_zero_of_mul_eq_one hR1, ?_⟩
        have h1 : T.ι (algebraMap algebraic_closure_Q_in_C T.R b) * T.ι (algebraMap algebraic_closure_Q_in_C T.R b⁻¹) = 1 := by
          rw [← map_mul, hR1, map_one]
        rw [map_one, eq_div_iff (right_ne_zero_of_mul_eq_one h1), h1]
    · exact ⟨m.z i, Subring.subset_closure (Or.inr ⟨i, rfl⟩), 1, one_mem _, one_ne_zero,
        by rw [map_one, div_one]⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, eventually_self, rfl⟩ := hy
    refine ⟨f1 * g2 + f2 * g1, add_mem (mul_mem hf1 hg2) (mul_mem hf2 hg1), g1 * g2, mul_mem hg1 hg2,
      mul_ne_zero hg10 eventually_self, ?_⟩
    have h1 := kernel_nonzero g1 hg10
    have h2 := kernel_nonzero g2 eventually_self
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  | neg x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    exact ⟨-f, neg_mem hf, g, hg, hg0, by rw [map_neg, neg_div]⟩
  | inv x _ hx =>
    obtain ⟨f, hf, g, hg, hg0, rfl⟩ := hx
    by_cases rational_in_zmultiples_implies_zero : f = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [rational_in_zmultiples_implies_zero]⟩
    · exact ⟨g, hg, f, hf, rational_in_zmultiples_implies_zero, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f1, hf1, g1, hg1, hg10, rfl⟩ := hx
    obtain ⟨f2, hf2, g2, hg2, eventually_self, rfl⟩ := hy
    exact ⟨f1 * f2, mul_mem hf1 hf2, g1 * g2, mul_mem hg1 hg2, mul_ne_zero hg10 eventually_self,
      by rw [map_mul, map_mul, div_mul_div_comm]⟩

theorem locus_element_normalized_representation {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (h_is_prime : (m.closure_transfer_across_spans V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn algebraic_closure_Q_in_C id S) (h_span_equiv : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V ⊤) S)
    {K : IntermediateField ℚ ℂ} (span_eq_membership : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V K) S)
    {w : ValuationSubring T.Ω} (hw : m.height_bound_system V w) (y : T.Ω) (hy : y ∈ morphism_data_spectral_diophantine_framework T K (Set.range m.z)) (hy0 : y ≠ 0) :
    ∃ c : algebraic_closure_Q_in_C, c ≠ 0 ∧ (c : ℂ) ∈ K ∧ ∃ f' g' : T.R, ∃ hf' : f' ∈ m.A V ⊤, ∃ hg' : g' ∈ m.A V ⊤,
      (⟨g', hg'⟩ : m.A V ⊤) ∉ m.closure_transfer_across_spans V ⊤ ∧ w.valuation (T.ι f') = 1 ∧ w.valuation (T.ι g') = 1 ∧
      y = T.ι (algebraMap algebraic_closure_Q_in_C T.R c) * T.ι f' / T.ι g' := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have house_one_le_one_house_function_and_theta_polynomials : ∀ g (hg : g ∈ m.A V ⊤), (⟨g, hg⟩ : m.A V ⊤) ∉ m.closure_transfer_across_spans V ⊤ → w.valuation (T.ι g) = 1 := by
    intro g hg exists_integer_valued_element_sharing_kernel
    obtain ⟨h1, h2⟩ := hw ⟨g, hg⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => exists_integer_valued_element_sharing_kernel (h2.1 h))
  obtain ⟨f, hf, g, hg, hg0, rfl⟩ := locus_element_is_ratio_of_adic_elements m V K y hy
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hy0
  obtain ⟨cf, h_prod_min_pos, -, h_replace_in_k, f', -, h_factor_prop, rfl, h_factor_through⟩ := factor_through_maximal_ideal_derivations_valuations_frobenius m V h_is_prime hS h_span_equiv span_eq_membership f hf rational_in_zmultiples_implies_zero
  obtain ⟨cg, h_cg_j_nonneg, -, g_prime_exists, g', -, h_extra_18, rfl, h_frobenius_result⟩ := factor_through_maximal_ideal_derivations_valuations_frobenius m V h_is_prime hS h_span_equiv span_eq_membership g hg hg0
  refine ⟨cf / cg, div_ne_zero h_prod_min_pos h_cg_j_nonneg, by rw [IntermediateField.coe_div]; exact div_mem h_replace_in_k g_prime_exists,
    f', g', h_factor_prop, h_extra_18, h_frobenius_result, house_one_le_one_house_function_and_theta_polynomials f' h_factor_prop h_factor_through, house_one_le_one_house_function_and_theta_polynomials g' h_extra_18 h_frobenius_result, ?_⟩
  have h_hg_at_zero : T.ι g' ≠ 0 := fun h => by
    have h2 := house_one_le_one_house_function_and_theta_polynomials g' h_extra_18 h_frobenius_result
    rw [h, map_zero] at h2
    exact zero_ne_one h2
  have hcg : T.ι (algebraMap algebraic_closure_Q_in_C T.R cg) ≠ 0 := fun h =>
    h_cg_j_nonneg ((algebraMap algebraic_closure_Q_in_C T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hc : T.ι (algebraMap algebraic_closure_Q_in_C T.R cf) = T.ι (algebraMap algebraic_closure_Q_in_C T.R (cf / cg)) * T.ι (algebraMap algebraic_closure_Q_in_C T.R cg) := by
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ h_cg_j_nonneg]
  rw [map_mul, map_mul, hc]
  field_simp

theorem locus_integral_closure_and_fraction_representation {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (h_is_prime : (m.closure_transfer_across_spans V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn algebraic_closure_Q_in_C id S) (h_span_equiv : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V ⊤) S)
    (K : IntermediateField ℚ ℂ) (span_eq_membership : ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V K) S)
    (π : algebraic_closure_Q_in_C) (h_level : π.1 ∈ K) (pi_ne_zero_2 : π ≠ 0) (h_level_bound : V.valuation π.1 < 1)
    (h_not_unit : ∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V)
    (w : ValuationSubring T.Ω) (hw : m.height_bound_system V w) (h_product_bound_2 : ∀ y : T.Ω, ∃ j : ℕ, small_nats_distinct_mod_p_private T π ^ j * y ∈ w) :
    valuation_subring (morphism_data_spectral_diophantine_framework T K (.range m.z)) w (small_nats_distinct_mod_p_private T π) ∧ ∀ y ∈ morphism_data_spectral_diophantine_framework T K (.range m.z), y ∈ w →
                      ∃ a b : m.A V ⊤, b ∉ m.closure_transfer_across_spans V ⊤ ∧ y * T.ι b.1 = T.ι a.1 := by
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have h_covering_structure : (π : ℂ) ∈ V := (V.valuation_le_one_iff _).1 h_level_bound.le
  have h_val_ext_3 : ∀ (c : algebraic_closure_Q_in_C) (f' g' : T.R), w.valuation (T.ι f') = 1 → w.valuation (T.ι g') = 1 →
      w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R c) * T.ι f' / T.ι g') = w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R c)) := by
    intro c f' g' h1 h2
    rw [map_div₀, map_mul, h1, h2, mul_one, div_one]
  refine ⟨⟨Subfield.subset_closure ⟨algebraMap algebraic_closure_Q_in_C T.R π, Or.inl (Subring.mem_map.2 ⟨π, Subring.mem_comap.2
      (Subring.mem_inf.2 ⟨ValuationSubring.mem_top _, h_level⟩), rfl⟩), rfl⟩, ?_, ?_, ?_, h_product_bound_2⟩, ?_⟩
  · intro h
    apply pi_ne_zero_2
    exact (algebraMap algebraic_closure_Q_in_C T.R).injective ((hι (h.trans (map_zero _).symm)).trans (map_zero _).symm)
  · exact (valuation_of_algebra_map_le_one_derivations_valuations_frobenius m V h_is_prime hw π h_covering_structure).2.2 h_level_bound
  · intro a ha imaginary_part_inequality
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]
      exact zero_le
    obtain ⟨c, hc0, h_alg_map_in_e, f', g', hf', hg', -, h1, h2, rfl⟩ := locus_element_normalized_representation m V h_is_prime hS h_span_equiv span_eq_membership hw a ha ha0
    rw [h_val_ext_3 c f' g' h1 h2] at imaginary_part_inequality ⊢
    have hVc : V.valuation (c : ℂ) < 1 := (valuation_le_iff_valuation_le_one m V h_is_prime hw c hc0).2.1 imaginary_part_inequality
    have hq : ((c / π : algebraic_closure_Q_in_C) : ℂ) ∈ V := by
      rw [IntermediateField.coe_div]
      exact h_not_unit _ h_alg_map_in_e hVc
    have hle := (valuation_of_algebra_map_le_one_derivations_valuations_frobenius m V h_is_prime hw (c / π) hq).1
    have e : T.ι (algebraMap algebraic_closure_Q_in_C T.R c) = T.ι (algebraMap algebraic_closure_Q_in_C T.R (c / π)) * T.ι (algebraMap algebraic_closure_Q_in_C T.R π) := by
      rw [← map_mul, ← map_mul, div_mul_cancel₀ _ pi_ne_zero_2]
    rw [e, map_mul]
    calc w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R (c / π))) * w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π))
        ≤ 1 * w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) := mul_le_mul_of_nonneg_right hle zero_le
      _ = w.valuation (small_nats_distinct_mod_p_private T π) := one_mul _
  · intro y hy hyw
    by_cases hy0 : y = 0
    · refine ⟨0, 1, fun h => h_is_prime.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
      rw [hy0, zero_mul]
      simp
    obtain ⟨c, hc0, h_alg_map_in_e, f', g', hf', hg', exists_integer_valued_element_sharing_kernel, h1, h2, rfl⟩ := locus_element_normalized_representation m V h_is_prime hS h_span_equiv span_eq_membership hw y hy hy0
    have hw1 : w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R c)) ≤ 1 := by
      rw [← h_val_ext_3 c f' g' h1 h2]
      exact (w.valuation_le_one_iff _).2 hyw
    have c_in_span : (c : ℂ) ∈ V := (V.valuation_le_one_iff _).1 ((valuation_le_iff_valuation_le_one m V h_is_prime hw c hc0).1.1 hw1)
    refine ⟨⟨algebraMap algebraic_closure_Q_in_C T.R c * f', mul_mem (algebra_map_b_in_adic_algebra m V c c_in_span IntermediateField.mem_top) hf'⟩,
      ⟨g', hg'⟩, exists_integer_valued_element_sharing_kernel, ?_⟩
    have h_hg_at_zero : T.ι g' ≠ 0 := fun h => by
      rw [h, map_zero] at h2
      exact zero_ne_one h2
    show T.ι (algebraMap algebraic_closure_Q_in_C T.R c) * T.ι f' / T.ι g' * T.ι g' = T.ι (algebraMap algebraic_closure_Q_in_C T.R c * f')
    rw [div_mul_cancel₀ _ h_hg_at_zero, map_mul]

def finite_dim_relative_bound : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (p : ℕ), hypothesis_structure_nonzero_weights m V p → ∀ A ∈ T.Op,
  ∀ u ⊆ T.span_implies A, u.Finite → ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → filtered_ring_structure_witt_verschiebung_filtration (morphism_data_spectral_diophantine_framework T K (.range m.z)) (morphism_data_spectral_diophantine_framework T K (.range m.z ∪ u)) (A.relIndex m.Γ)

def uniform_power_torsion : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (p : ℕ), hypothesis_structure_nonzero_weights m V p →
  ∀ w, m.height_bound_system V w → ∀ π : algebraic_closure_Q_in_C, π ≠ 0 → V.valuation (π : ℂ) < 1 → ∀ y : T.Ω, ∃ j : ℕ, small_nats_distinct_mod_p_private T π ^ j * y ∈ w

theorem main_result_from_hDC (hD : finite_dim_relative_bound) (hC : uniform_power_torsion) : subring_containment_property := by
  refine ⟨exists_prime_extension_with_locus_points, ?_⟩
  intro T m V p hG A hA u hu hfin
  obtain ⟨hp, decomposition_data_weight_decomposition_proximity, h_proximity_2, s, h_hypothesis, h_bounded⟩ := hG
  obtain ⟨K₁, hK₁, total_coeff_degree⟩ := hD T m V p ⟨hp, decomposition_data_weight_decomposition_proximity, h_proximity_2, s, h_hypothesis, h_bounded⟩ A hA u hu hfin
  obtain ⟨S, hS, h_span_equiv⟩ := h_bounded.fderiv_re_eq_mul_re
  have h_compact_covering : FiniteDimensional ℚ decomposition_data_weight_decomposition_proximity := h_hypothesis.1
  refine ⟨K₁ ⊔ decomposition_data_weight_decomposition_proximity, inferInstance, fun K hK hKf π h_level pi_ne_zero_2 h_level_bound h_not_unit =>
    ⟨total_coeff_degree K (le_sup_left.trans hK) hKf, fun w hw => ?_⟩⟩
  exact locus_integral_closure_and_fraction_representation m V h_bounded.p_prime_in_ring hS (h_span_equiv ⊤ le_top) K (h_span_equiv K (le_sup_right.trans hK)) π h_level pi_ne_zero_2 h_level_bound h_not_unit w hw
    (hC T m V p ⟨hp, decomposition_data_weight_decomposition_proximity, h_proximity_2, s, h_hypothesis, h_bounded⟩ w hw π pi_ne_zero_2 h_level_bound)

section section_ctx_6
open Polynomial

theorem orbit_range_finite {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.cocycle_ray_open f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem monic_polynomial_over_adjoin {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) := by
  classical
  have hO : ∀ h, h ∈ (orbit_range_finite m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (orbit_range_finite m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have dg_deg_bot_eq : (∏ h ∈ (orbit_range_finite m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (orbit_range_finite m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) dg_deg_bot_eq
    simpa [Polynomial.coeff_map] using h2
  · intro rational_in_zmultiples_implies_zero
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => rational_in_zmultiples_implies_zero ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))

end section_ctx_6

theorem valuation_power_eventually_bounded_derivations_valuations_frobenius {p : ℕ} (V : ValuationSubring ℂ) (boolean_component_weight : V.valuation (p : ℂ) < 1) (hp : p.Prime) (π r : algebraic_closure_Q_in_C)
    (pi_ne_zero_2 : π ≠ 0) (h_level_bound : V.valuation (π : ℂ) < 1) : ∃ J : ℕ, ∀ j ≥ J, V.valuation ((π : ℂ) ^ j * r) ≤ 1 := by
  by_cases hr : r = 0
  · exact ⟨0, fun j _ => by simp [hr]⟩
  have h_selector_def : V.valuation (p : ℂ) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hfin : ∀ x : algebraic_closure_Q_in_C, FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(x : ℂ)}) := fun x =>
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.1 x.2)
  have hr0 : (r : ℂ) ≠ 0 := fun h => hr (Subtype.ext h)
  have h_not_in_sq : (π : ℂ) ≠ 0 := fun h => pi_ne_zero_2 (Subtype.ext h)
  obtain ⟨d, hd⟩ := valuation_power_in_finite_extension V boolean_component_weight hp _ (r : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) hr0
  obtain ⟨e, he⟩ := valuation_power_in_finite_extension V boolean_component_weight hp _ (π : ℂ) (IntermediateField.mem_adjoin_simple_self ℚ _) h_not_in_sq
  set a := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(r : ℂ)})).factorial with a_norm_sq
  set c := (Module.finrank ℚ (IntermediateField.adjoin ℚ {(π : ℂ)})).factorial with h_c_def
  have ha : 0 < a := Nat.factorial_pos _
  have hc : 0 < c := Nat.factorial_pos _
  have he0 : 0 < e := by
    by_contra h
    push Not at h
    have h1 : 1 ≤ V.valuation (p : ℂ) ^ e := one_le_zpow_of_nonpos₀ (zero_lt_iff.2 h_selector_def) boolean_component_weight.le h
    have h2 : V.valuation (π : ℂ) ^ c < 1 := pow_lt_one₀ zero_le h_level_bound hc.ne'
    rw [he] at h2
    exact absurd h1 (not_le.2 h2)
  refine ⟨c * d.natAbs, fun j hj => ?_⟩
  have matrix_right_inverse : V.valuation (π : ℂ) ^ (j * (a * c)) = V.valuation (p : ℂ) ^ (e * ((j * a : ℕ) : ℤ)) := by
    rw [show j * (a * c) = c * (j * a) by ring, pow_mul, he, zpow_mul, zpow_natCast]
  have matrix_left_inverse : V.valuation (r : ℂ) ^ (a * c) = V.valuation (p : ℂ) ^ (d * (c : ℤ)) := by
    rw [pow_mul, hd, zpow_mul, zpow_natCast]
  have h1 : (c : ℤ) * |d| ≤ (j : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).2 hj
    push_cast at h
    exact h
  have exp_nilpotent_intertiner : 0 ≤ e * ((j * a : ℕ) : ℤ) + d * (c : ℤ) := by
    have h2 : -(d * (c : ℤ)) ≤ (c : ℤ) * |d| := by nlinarith [neg_abs_le d, abs_nonneg d]
    have imaginary_part_inequality : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have h4 : (j : ℤ) ≤ j * a := by nlinarith
    have h5 : (j : ℤ) * a ≤ e * (j * a) := le_mul_of_one_le_left (by positivity) (by omega)
    have h3 : (j : ℤ) ≤ e * ((j * a : ℕ) : ℤ) := by push_cast; linarith
    linarith
  have hX : V.valuation ((π : ℂ) ^ j * r) ^ (a * c) ≤ 1 ^ (a * c) := by
    rw [one_pow, map_mul, map_pow, mul_pow, ← pow_mul, matrix_right_inverse, matrix_left_inverse, ← zpow_add₀ h_selector_def]
    exact (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 h_selector_def) boolean_component_weight.le exp_nilpotent_intertiner).trans_eq (zpow_zero _)
  exact (pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_ne_zero ha.ne' hc.ne')).1 hX

theorem integral_element_in_valuation_ring_derivations_valuations_frobenius {Ω : Type} [Field Ω] (w : ValuationSubring Ω) (x : Ω) (n : ℕ) (b : ℕ → Ω)
    (hb : ∀ i < n, b i ∈ w) (h : x ^ n + ∑ i ∈ Finset.range n, b i * x ^ i = 0) : x ∈ w := by
  by_contra hx
  rw [← w.valuation_le_one_iff, not_le] at hx
  have hx0 : w.valuation x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hlt : ∀ i ∈ Finset.range n, w.valuation (b i * x ^ i) < w.valuation x ^ n := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc w.valuation (b i) * w.valuation x ^ i ≤ 1 * w.valuation x ^ i :=
          mul_le_mul_of_nonneg_right ((w.valuation_le_one_iff _).2 (hb i hi')) zero_le
      _ = w.valuation x ^ i := one_mul _
      _ < w.valuation x ^ n := pow_lt_pow_right₀ hx hi'
  have hs := Valuation.map_sum_lt w.valuation (pow_ne_zero n hx0) hlt
  have he : ∑ i ∈ Finset.range n, b i * x ^ i = - x ^ n := by linear_combination h
  rw [he, Valuation.map_neg, map_pow] at hs
  exact lt_irrefl _ hs

theorem uniformizer_power_in_valuation_ideal {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) {p : ℕ} (V : ValuationSubring ℂ) (boolean_component_weight : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : algebraic_closure_Q_in_C) (pi_ne_zero_2 : π ≠ 0) (h_level_bound : V.valuation (π : ℂ) < 1) (c : T.R)
    (hc : c ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)) :
    ∃ J : ℕ, ∀ j ≥ J, algebraMap algebraic_closure_Q_in_C T.R π ^ j * c ∈ m.A V ⊤ := by
  have h_img_in_a : algebraMap algebraic_closure_Q_in_C T.R π ∈ m.A V ⊤ :=
    algebra_map_b_in_adic_algebra m V π ((V.valuation_le_one_iff _).1 h_level_bound.le) IntermediateField.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨0, fun j _ => mul_mem (pow_mem h_img_in_a j) (Subring.subset_closure (Or.inr ⟨i, rfl⟩))⟩
  | algebraMap r =>
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := valuation_power_eventually_bounded_derivations_valuations_frobenius V boolean_component_weight hp π r pi_ne_zero_2 h_level_bound
    refine ⟨J, fun j hj => ?_⟩
    rw [← map_pow, ← map_mul]
    refine algebra_map_b_in_adic_algebra m V _ ?_ IntermediateField.mem_top
    rw [← V.valuation_le_one_iff]
    have h := left_kernel_of_one_minus_eps j hj
    push_cast
    exact h
  | add x y _ _ hx hy =>
    obtain ⟨galois_sum_bound, h1⟩ := hx
    obtain ⟨s_unit_equation_bound, h2⟩ := hy
    exact ⟨max galois_sum_bound s_unit_equation_bound, fun j hj => by
      rw [mul_add]
      exact add_mem (h1 j (le_of_max_le_left hj)) (h2 j (le_of_max_le_right hj))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨galois_sum_bound, h1⟩ := hx
    obtain ⟨s_unit_equation_bound, h2⟩ := hy
    refine ⟨galois_sum_bound + s_unit_equation_bound, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = galois_sum_bound + k := ⟨j - galois_sum_bound, by omega⟩
    have e : algebraMap algebraic_closure_Q_in_C T.R π ^ (galois_sum_bound + k) * (x * y) =
        (algebraMap algebraic_closure_Q_in_C T.R π ^ galois_sum_bound * x) * (algebraMap algebraic_closure_Q_in_C T.R π ^ k * y) := by
      rw [pow_add]
      ring
    rw [e]
    exact mul_mem (h1 galois_sum_bound le_rfl) (h2 k (by omega))

theorem uniformizer_power_maps_into_subring {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) {p : ℕ} (V : ValuationSubring ℂ) (boolean_component_weight : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : algebraic_closure_Q_in_C) (pi_ne_zero_2 : π ≠ 0) (h_level_bound : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.height_bound_system V w) (f : T.R) :
    ∃ J : ℕ, T.ι (algebraMap algebraic_closure_Q_in_C T.R π ^ J * f) ∈ w := by
  classical
  obtain ⟨P, p_eq_maximal_ideal, hPf, hPc, -⟩ := monic_polynomial_over_adjoin m f
  choose J left_kernel_of_one_minus_eps using fun i => uniformizer_power_in_valuation_ideal m V boolean_component_weight hp π pi_ne_zero_2 h_level_bound (P.coeff i) (hPc i)
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap algebraic_closure_Q_in_C T.R π ^ ((Finset.range P.natDegree).sup J) := ⟨_, rfl⟩
  refine ⟨(Finset.range P.natDegree).sup J, ?_⟩
  rw [← ht]
  apply integral_element_in_valuation_ring_derivations_valuations_frobenius w (T.ι (t * f)) P.natDegree (fun i => T.ι (P.coeff i * t ^ (P.natDegree - i)))
  · intro i hi
    have hle : J i ≤ (Finset.range P.natDegree).sup J * (P.natDegree - i) :=
      le_trans (Finset.le_sup (f := J) (Finset.mem_range.2 hi)) (Nat.le_mul_of_pos_right _ (by omega))
    have hmem := left_kernel_of_one_minus_eps i _ hle
    have e : P.coeff i * t ^ (P.natDegree - i) =
        algebraMap algebraic_closure_Q_in_C T.R π ^ ((Finset.range P.natDegree).sup J * (P.natDegree - i)) * P.coeff i := by
      rw [ht, ← pow_mul, mul_comm]
    show T.ι (P.coeff i * t ^ (P.natDegree - i)) ∈ w
    rw [e]
    exact (hw ⟨_, hmem⟩).1
  · have homogeneous_form_eval_diophantine_approximation_main_2 : P.eval f = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * f ^ i := Polynomial.eval_eq_sum_range f
    have key : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree =
        t ^ P.natDegree * P.eval f := by
      rw [homogeneous_form_eval_diophantine_approximation_main_2, Finset.sum_range_succ, p_eq_maximal_ideal.coeff_natDegree, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ P.natDegree := le_of_lt (Finset.mem_range.1 hi)
        have e2 : t ^ P.natDegree = t ^ (P.natDegree - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
        rw [e2]
        ring
      · ring
    have h0 : ∑ i ∈ Finset.range P.natDegree, P.coeff i * t ^ (P.natDegree - i) * (t * f) ^ i + (t * f) ^ P.natDegree = 0 := by
      rw [key, hPf, mul_zero]
    have h1 := congrArg T.ι h0
    rw [map_add, map_sum, map_zero] at h1
    rw [add_comm]
    simpa only [map_mul, map_pow] using h1

theorem valuation_inequality_from_independent_set {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) {p : ℕ} (V : ValuationSubring ℂ) (boolean_component_weight : V.valuation (p : ℂ) < 1)
    (hp : p.Prime) (π : algebraic_closure_Q_in_C) (pi_ne_zero_2 : π ≠ 0) (h_level_bound : V.valuation (π : ℂ) < 1)
    {w : ValuationSubring T.Ω} (hw : m.height_bound_system V w) (h_is_prime : (m.closure_transfer_across_spans V ⊤).IsPrime) {S : Set T.R}
    (hS : LinearIndepOn algebraic_closure_Q_in_C id S) (h_span_equiv : ∀ f, f ∈ m.A V ⊤ ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V ⊤) S)
    (b : T.R) (hb : b ≠ 0) :
    ∃ J : ℕ, w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ J ≤ w.valuation (T.ι b) := by
  obtain ⟨P, p_eq_maximal_ideal, hPb, hPc, hP0⟩ := monic_polynomial_over_adjoin m b
  have hc0 := hP0 hb
  have hQ : b * P.divX.eval b = - P.coeff 0 := by
    have h := congrArg (Polynomial.eval b) (Polynomial.X_mul_divX_add P)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hPb] at h
    linear_combination h
  obtain ⟨galois_sum_bound, hJ1⟩ := uniformizer_power_maps_into_subring m V boolean_component_weight hp π pi_ne_zero_2 h_level_bound hw (P.divX.eval b)
  obtain ⟨s_unit_equation_bound, hJ2⟩ := uniformizer_power_in_valuation_ideal m V boolean_component_weight hp π pi_ne_zero_2 h_level_bound _ (hPc 0)
  have hmem := hJ2 s_unit_equation_bound le_rfl
  have h_pi_in_sq : algebraMap algebraic_closure_Q_in_C T.R π ≠ 0 := (map_ne_zero_iff _ (algebraMap algebraic_closure_Q_in_C T.R).injective).2 pi_ne_zero_2
  have kernel_nonzero : algebraMap algebraic_closure_Q_in_C T.R π ^ s_unit_equation_bound * P.coeff 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_pi_in_sq) hc0
  obtain ⟨d, moller_character_formula, h_derivative, -, g', -, h_extra_18, eigenvalue_equation_for_P_e, exists_integer_valued_element_sharing_kernel⟩ := factor_through_maximal_ideal_derivations_valuations_frobenius m V h_is_prime hS h_span_equiv h_span_equiv _ hmem kernel_nonzero
  have h_g_prime_one : w.valuation (T.ι g') = 1 := by
    obtain ⟨h1, h2⟩ := hw ⟨g', h_extra_18⟩
    exact le_antisymm ((w.valuation_le_one_iff _).2 h1) (not_lt.1 fun h => exists_integer_valued_element_sharing_kernel (h2.1 h))
  obtain ⟨strip_domain_existence, modular_estimates_2⟩ := valuation_power_eventually_bounded_derivations_valuations_frobenius V boolean_component_weight hp π d⁻¹ pi_ne_zero_2 h_level_bound
  have hq : ((π ^ strip_domain_existence * d⁻¹ : algebraic_closure_Q_in_C) : ℂ) ∈ V := by
    rw [← V.valuation_le_one_iff]
    have h := modular_estimates_2 strip_domain_existence le_rfl
    push_cast
    exact h
  have h_trdeg_mono := (valuation_of_algebra_map_le_one_derivations_valuations_frobenius m V h_is_prime hw (π ^ strip_domain_existence * d⁻¹) hq).1
  have hx1 : w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ≤ 1 :=
    (valuation_of_algebra_map_le_one_derivations_valuations_frobenius m V h_is_prime hw π ((V.valuation_le_one_iff _).1 h_level_bound.le)).1
  have hA : w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ strip_domain_existence ≤ w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R d)) := by
    have e : T.ι (algebraMap algebraic_closure_Q_in_C T.R π) ^ strip_domain_existence = T.ι (algebraMap algebraic_closure_Q_in_C T.R (π ^ strip_domain_existence * d⁻¹)) * T.ι (algebraMap algebraic_closure_Q_in_C T.R d) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ moller_character_formula, mul_one]
    rw [← map_pow, e, map_mul]
    calc w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R (π ^ strip_domain_existence * d⁻¹))) * w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R d))
        ≤ 1 * w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R d)) := mul_le_mul_of_nonneg_right h_trdeg_mono zero_le
      _ = _ := one_mul _
  have hB : w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R d)) =
      w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ s_unit_equation_bound * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b))) := by
    have e1 := congrArg (fun x => w.valuation (T.ι x)) eigenvalue_equation_for_P_e
    simp only [map_mul, map_pow, h_g_prime_one, mul_one] at e1
    rw [← e1]
    have e2 : P.coeff 0 = -(b * P.divX.eval b) := by rw [hQ, neg_neg]
    rw [e2, map_neg, Valuation.map_neg, map_mul, map_mul]
  have h1 : w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ galois_sum_bound * w.valuation (T.ι (P.divX.eval b)) ≤ 1 := by
    have h := (w.valuation_le_one_iff _).2 hJ1
    simp only [map_mul, map_pow] at h
    exact h
  refine ⟨strip_domain_existence + galois_sum_bound, ?_⟩
  calc w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ (strip_domain_existence + galois_sum_bound)
      = w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ strip_domain_existence * w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ galois_sum_bound := pow_add _ _ _
    _ ≤ (w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ s_unit_equation_bound * (w.valuation (T.ι b) * w.valuation (T.ι (P.divX.eval b)))) *
        w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ galois_sum_bound := mul_le_mul_of_nonneg_right (hB ▸ hA) zero_le
    _ = (w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ s_unit_equation_bound * w.valuation (T.ι b)) *
        (w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ galois_sum_bound * w.valuation (T.ι (P.divX.eval b))) := by ac_rfl
    _ ≤ (w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ s_unit_equation_bound * w.valuation (T.ι b)) * 1 :=
        mul_le_mul_of_nonneg_left h1 zero_le
    _ = w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ s_unit_equation_bound * w.valuation (T.ι b) := mul_one _
    _ ≤ 1 * w.valuation (T.ι b) := mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hx1) zero_le
    _ = w.valuation (T.ι b) := one_mul _

theorem uniform_power_torsion_proved : uniform_power_torsion := by
  intro T m V p hG w hw π pi_ne_zero_2 h_level_bound y
  obtain ⟨hp, decomposition_data_weight_decomposition_proximity, h_proximity_2, s, h_hypothesis, h_bounded⟩ := hG
  obtain ⟨S, hS, h_span_equiv⟩ := h_bounded.fderiv_re_eq_mul_re
  have boolean_component_weight : V.valuation (p : ℂ) < 1 := h_bounded.div_p_in_V.1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
  have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have b_ne_zero_x : T.ι b ≠ 0 := fun h => corollary_Q (hι (h.trans (map_zero _).symm))
  obtain ⟨galois_sum_bound, hJ1⟩ := uniformizer_power_maps_into_subring m V boolean_component_weight hp π pi_ne_zero_2 h_level_bound hw a
  obtain ⟨s_unit_equation_bound, hJ2⟩ := valuation_inequality_from_independent_set m V boolean_component_weight hp π pi_ne_zero_2 h_level_bound hw h_bounded.p_prime_in_ring hS (h_span_equiv ⊤ le_top) b corollary_Q
  refine ⟨galois_sum_bound + s_unit_equation_bound, ?_⟩
  rw [← w.valuation_le_one_iff]
  have e : small_nats_distinct_mod_p_private T π ^ (galois_sum_bound + s_unit_equation_bound) * (T.ι a / T.ι b) =
      T.ι (algebraMap algebraic_closure_Q_in_C T.R π ^ galois_sum_bound * a) * (T.ι (algebraMap algebraic_closure_Q_in_C T.R π) ^ s_unit_equation_bound / T.ι b) := by
    rw [map_mul, map_pow, pow_add]
    ring
  rw [e, map_mul, map_div₀, map_pow]
  have h1 := (w.valuation_le_one_iff _).2 hJ1
  have h2 : w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ s_unit_equation_bound / w.valuation (T.ι b) ≤ 1 :=
    div_le_one_of_le₀ hJ2 zero_le
  calc w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π ^ galois_sum_bound * a)) *
        (w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ s_unit_equation_bound / w.valuation (T.ι b))
      ≤ 1 * (w.valuation (T.ι (algebraMap algebraic_closure_Q_in_C T.R π)) ^ s_unit_equation_bound / w.valuation (T.ι b)) :=
        mul_le_mul_of_nonneg_right h1 zero_le
    _ ≤ 1 := by rw [one_mul]; exact h2

theorem main_result_from_hD_only (hD : finite_dim_relative_bound) : subring_containment_property := main_result_from_hDC hD uniform_power_torsion_proved

end section_start_18

section section_ctx_9
open Polynomial

theorem monotone_in_field (T : structure_equiv_lift) {K K' : IntermediateField ℚ ℂ} (h : K ≤ K') (u : Set T.R) :
    morphism_data_spectral_diophantine_framework T K u ≤ morphism_data_spectral_diophantine_framework T K' u := by
  apply Subfield.closure_mono
  apply Set.image_mono
  apply Set.union_subset_union_left
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨b, ?_, rfl⟩
  simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf] at hb ⊢
  exact ⟨hb.1, h hb.2⟩

theorem element_in_finite_dim_subfield (T : structure_equiv_lift) (u : Set T.R) (y : T.Ω) (hy : y ∈ morphism_data_spectral_diophantine_framework T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ y ∈ morphism_data_spectral_diophantine_framework T K u := by
  let ι' := {K : IntermediateField ℚ ℂ // FiniteDimensional ℚ K}
  have hdir : Directed (· ≤ ·) (fun K : ι' => morphism_data_spectral_diophantine_framework T K.1 u) := by
    intro K1 K2
    have := K1.2
    have := K2.2
    exact ⟨⟨K1.1 ⊔ K2.1, inferInstance⟩, monotone_in_field T le_sup_left u, monotone_in_field T le_sup_right u⟩
  have hle : morphism_data_spectral_diophantine_framework T ⊤ u ≤ ⨆ K : ι', morphism_data_spectral_diophantine_framework T K.1 u := by
    apply Subfield.closure_le.2
    rintro _ ⟨c, hc, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨b, -, rfl⟩ := hc
      have hb : IsAlgebraic ℚ (b : ℂ) := mem_algebraicClosure_iff.1 b.2
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) :=
        IntermediateField.adjoin.finiteDimensional hb.isIntegral
      refine (le_iSup (fun K : ι' => morphism_data_spectral_diophantine_framework T K.1 u) ⟨IntermediateField.adjoin ℚ {(b : ℂ)}, inferInstance⟩)
        (Subfield.subset_closure ⟨algebraMap algebraic_closure_Q_in_C T.R b, Or.inl ⟨b, ?_, rfl⟩, rfl⟩)
      simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
      exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_adjoin_simple_self ℚ (b : ℂ)⟩
    · exact (le_iSup (fun K : ι' => morphism_data_spectral_diophantine_framework T K.1 u) ⟨⊥, inferInstance⟩)
        (Subfield.subset_closure ⟨c, Or.inr hc, rfl⟩)
  have : Nonempty ι' := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨K, hK⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hle hy)
  exact ⟨K.1, K.2, hK⟩

theorem finite_set_in_finite_dim_subfield (T : structure_equiv_lift) (u : Set T.R) (Y : Set T.Ω) (hY : Y.Finite) (h : Y ⊆ morphism_data_spectral_diophantine_framework T ⊤ u) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ y ∈ Y, y ∈ morphism_data_spectral_diophantine_framework T K u := by
  haveI : Finite Y := hY.to_subtype
  choose has_unit_determinant_submatrix hKs hy' using fun y : Y => element_in_finite_dim_subfield T u y.1 (h y.2)
  haveI : ∀ y, FiniteDimensional ℚ (has_unit_determinant_submatrix y) := hKs
  exact ⟨⨆ y, has_unit_determinant_submatrix y, inferInstance, fun y hy => monotone_in_field T (le_iSup has_unit_determinant_submatrix ⟨y, hy⟩) u (hy' ⟨y, hy⟩)⟩

theorem monotone_in_set_derivations_valuations_frobenius (T : structure_equiv_lift) (K : IntermediateField ℚ ℂ) (z u : Set T.R) : morphism_data_spectral_diophantine_framework T K z ≤ morphism_data_spectral_diophantine_framework T K (z ∪ u) :=
  Subfield.closure_mono (Set.image_mono (Set.union_subset_union_right _ Set.subset_union_left))

theorem orbit_finite_derivations_valuations_frobenius {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (f : T.R) : (Set.range (fun g : m.Γ => T.ρ g.1 f)).Finite := by
  obtain ⟨A', hA', hfix⟩ := T.cocycle_ray_open f
  have hidx : (A'.subgroupOf m.Γ).index ≠ 0 := m.op.2 A' hA'
  have : (A'.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  let φ : m.Γ ⧸ A'.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hfix _ hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : Set.range (fun g : m.Γ => T.ρ g.1 f) = Set.range φ := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  exact Set.finite_range φ

theorem orbit_card_le_relIndex {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (A : Subgroup T.G) (hA : A ∈ T.Op) (f : T.R)
    (hf : ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f) :
    (orbit_finite_derivations_valuations_frobenius m f).toFinset.card ≤ A.relIndex m.Γ := by
  classical
  have hidx : (A.subgroupOf m.Γ).index ≠ 0 := m.op.2 A hA
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨hidx⟩
  letI := (A.subgroupOf m.Γ).fintypeQuotientOfFiniteIndex
  let φ : m.Γ ⧸ A.subgroupOf m.Γ → T.R := Quotient.lift (fun g : m.Γ => T.ρ g.1 f) (by
    intro a b hab
    have hmem : ((a⁻¹ * b : m.Γ) : T.G) ∈ A := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
    have h1 : T.ρ ((a⁻¹ * b : m.Γ) : T.G) f = f := hf _ (a⁻¹ * b).2 hmem
    show T.ρ a.1 f = T.ρ b.1 f
    have hb : b.1 = a.1 * ((a⁻¹ * b : m.Γ) : T.G) := by simp
    rw [hb, map_mul, AlgEquiv.mul_apply, h1])
  have e : (orbit_finite_derivations_valuations_frobenius m f).toFinset = Finset.univ.image φ := by
    ext x
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk g, Finset.mem_univ _, rfl⟩
    · rintro ⟨q, -, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [e]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  exact le_rfl

theorem exists_monic_annihilating_polynomial {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (f : T.R) : ∃ P : Polynomial T.R, P.Monic ∧ P.eval f = 0 ∧
    (∀ i, P.coeff i ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)) ∧ (f ≠ 0 → P.coeff 0 ≠ 0) ∧
    P.natDegree = (orbit_finite_derivations_valuations_frobenius m f).toFinset.card := by
  classical
  have hO : ∀ h, h ∈ (orbit_finite_derivations_valuations_frobenius m f).toFinset ↔ ∃ g : m.Γ, T.ρ g.1 f = h := fun h => by
    rw [Set.Finite.mem_toFinset]
    rfl
  refine ⟨∏ h ∈ (orbit_finite_derivations_valuations_frobenius m f).toFinset, (Polynomial.X - Polynomial.C h), monic_prod_of_monic _ _ fun h _ => monic_X_sub_C h,
    ?_, ?_, ?_, ?_⟩
  · rw [eval_prod]
    apply Finset.prod_eq_zero ((hO f).2 ⟨1, by simp⟩)
    simp
  · intro i
    refine (m.full _).1 fun g hg => ?_
    have dg_deg_bot_eq : (∏ h ∈ (orbit_finite_derivations_valuations_frobenius m f).toFinset, (Polynomial.X - Polynomial.C h)).map (T.ρ g : T.R →+* T.R) =
        ∏ h ∈ (orbit_finite_derivations_valuations_frobenius m f).toFinset, (Polynomial.X - Polynomial.C h) := by
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun h => T.ρ g h) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine (hO _).2 ⟨⟨g, hg⟩ * g', ?_⟩
        simp [map_mul, AlgEquiv.mul_apply]
      · intro a _ b _ hab
        exact (T.ρ g).injective hab
      · intro a ha
        obtain ⟨g', rfl⟩ := (hO a).1 ha
        refine ⟨T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f, (hO _).2 ⟨_, rfl⟩, ?_⟩
        show T.ρ g (T.ρ ((⟨g, hg⟩⁻¹ * g' : m.Γ) : T.G) f) = T.ρ g'.1 f
        rw [← AlgEquiv.mul_apply, ← map_mul]
        simp
      · intro a _
        rfl
    have h2 := congrArg (fun P => P.coeff i) dg_deg_bot_eq
    simpa [Polynomial.coeff_map] using h2
  · intro rational_in_zmultiples_implies_zero
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun h hh => ?_
    obtain ⟨g', rfl⟩ := (hO h).1 hh
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    exact fun h0 => rational_in_zmultiples_implies_zero ((T.ρ g'.1).injective (h0.trans (map_zero _).symm))
  · rw [natDegree_prod_of_monic]
    · simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    · intro h _
      exact monic_X_sub_C h

def invariant_subalgebra_derivations_valuations_frobenius {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (A : Subgroup T.G) : Subalgebra algebraic_closure_Q_in_C T.R where
  carrier := {f | ∀ g ∈ m.Γ, g ∈ A → T.ρ g f = f}
  mul_mem' := by
    intro a b ha hb g hg hgA
    rw [map_mul, ha g hg hgA, hb g hg hgA]
  add_mem' := by
    intro a b ha hb g hg hgA
    rw [map_add, ha g hg hgA, hb g hg hgA]
  algebraMap_mem' := by
    intro c g _ _
    exact AlgEquiv.commutes _ c

theorem adjoin_le_invariant_subalgebra {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (A : Subgroup T.G) :
    Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) ≤ invariant_subalgebra_derivations_valuations_frobenius m A := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩ g hg _
  exact (m.full (m.z i)).2 (Algebra.subset_adjoin ⟨i, rfl⟩) g hg

theorem eval_mem_subalgebra {T : structure_equiv_lift} (S : Subalgebra algebraic_closure_Q_in_C T.R) (P : Polynomial T.R) (hP : ∀ i, P.coeff i ∈ S)
    (x : T.R) (hx : x ∈ S) : P.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx _)

theorem exists_nonzero_product_in_adjoin {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (A : Subgroup T.G) (b : T.R) (hb : b ∈ invariant_subalgebra_derivations_valuations_frobenius m A) (corollary_Q : b ≠ 0) :
    ∃ c ∈ invariant_subalgebra_derivations_valuations_frobenius m A, b * c ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) ∧ b * c ≠ 0 := by
  obtain ⟨P, -, hP, hc, h0, -⟩ := exists_monic_annihilating_polynomial m b
  have h2 := congrArg (eval b) (divX_mul_X_add P)
  rw [eval_add, eval_mul, eval_X, eval_C, hP] at h2
  have h3 : b * -(P.divX.eval b) = P.coeff 0 := by linear_combination -h2
  refine ⟨-(P.divX.eval b), neg_mem (eval_mem_subalgebra _ _ ?_ b hb), ?_, ?_⟩
  · intro i
    rw [coeff_divX]
    exact adjoin_le_invariant_subalgebra m A (hc _)
  · rw [h3]; exact hc 0
  · rw [h3]; exact h0 corollary_Q

theorem adjoin_element_in_integral_closure {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.R) (hx : x ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)) :
    T.ι x ∈ morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩
  | algebraMap r =>
    refine Subfield.subset_closure ⟨algebraMap algebraic_closure_Q_in_C T.R r, Or.inl ⟨r, ?_, rfl⟩, rfl⟩
    simp only [Subring.mem_carrier, Subring.mem_comap, Subring.mem_inf]
    exact ⟨ValuationSubring.mem_top _, IntermediateField.mem_top (F := ℚ) (E := ℂ)⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem monic_poly_degree_bound {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.span_implies A)
    (θ : T.Ω) (hθ : θ ∈ morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z ∪ u)) :
    ∃ p : Polynomial T.Ω, p.Monic ∧ p.natDegree ≤ A.relIndex m.Γ ∧ p.eval θ = 0 ∧
      ∀ i, p.coeff i ∈ morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z) := by
  have hN : 1 ≤ A.relIndex m.Γ := Nat.one_le_iff_ne_zero.2 (m.op.2 A hA)
  have hι : Function.Injective T.ι := IsFractionRing.injective T.R T.Ω
  have hX : (T.ring_hom_agreement_on_vanishing_elements ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u) ⊆ invariant_subalgebra_derivations_valuations_frobenius m A := by
    rintro x (hx | hx | hx)
    · obtain ⟨r, -, rfl⟩ := Subring.mem_map.1 (SetLike.mem_coe.1 hx)
      exact Subalgebra.algebraMap_mem _ r
    · exact adjoin_le_invariant_subalgebra m A (Algebra.subset_adjoin hx)
    · intro g _ hgA
      exact hu hx g hgA
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : Subring.closure (T.ι '' ((T.ring_hom_agreement_on_vanishing_elements ⊤ ⊤ : Set T.R) ∪ (Set.range m.z ∪ u))) ≤
      (invariant_subalgebra_derivations_valuations_frobenius m A).toSubring.map T.ι := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Subring.mem_map.2 ⟨x, hX hx, rfl⟩
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hθ
  obtain ⟨a, ha, rfl⟩ := Subring.mem_map.1 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hy)
  obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hw)
  by_cases corollary_Q : b = 0
  · subst corollary_Q
    refine ⟨X, monic_X, by rw [natDegree_X]; exact hN, by simp, fun i => ?_⟩
    rw [coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  obtain ⟨c, hc, hn, quadratic_form_real_part_nonnegativity⟩ := exists_nonzero_product_in_adjoin m A b hb corollary_Q
  have hc0 : c ≠ 0 := fun h => quadratic_form_real_part_nonnegativity (by rw [h, mul_zero])
  have hfx : a * c ∈ invariant_subalgebra_derivations_valuations_frobenius m A := mul_mem ha hc
  obtain ⟨P, p_eq_maximal_ideal, hP, hPc, -, h_divides_2⟩ := exists_monic_annihilating_polynomial m (a * c)
  have hcard := orbit_card_le_relIndex m A hA (a * c) hfx
  have h_ne_zero_14 : T.ι (b * c) ≠ 0 := fun h => quadratic_form_real_part_nonnegativity (hι (h.trans (map_zero _).symm))
  have h_extra_53 : T.ι c ≠ 0 := fun h => hc0 (hι (h.trans (map_zero _).symm))
  have theta_def : T.ι a / T.ι b = (T.ι (b * c))⁻¹ * T.ι (a * c) := by
    rw [inv_mul_eq_div, map_mul, map_mul, mul_div_mul_right _ _ h_extra_53]
  refine ⟨scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹, (monic_scaleRoots_iff _).2 (p_eq_maximal_ideal.map _), ?_, ?_, ?_⟩
  · rw [natDegree_scaleRoots, natDegree_map_eq_of_injective hι, h_divides_2]
    exact hcard
  · rw [theta_def]
    have h := scaleRoots_eval₂_mul (RingHom.id T.Ω) (T.ι (a * c)) (T.ι (b * c))⁻¹ (p := P.map T.ι)
    have h' : eval ((T.ι (b * c))⁻¹ * T.ι (a * c)) (scaleRoots (P.map T.ι) (T.ι (b * c))⁻¹) =
        (T.ι (b * c))⁻¹ ^ (P.map T.ι).natDegree * eval (T.ι (a * c)) (P.map T.ι) := h
    rw [h', eval_map, eval₂_hom, hP, map_zero, mul_zero]
  · intro i
    rw [coeff_scaleRoots, coeff_map]
    exact mul_mem (adjoin_element_in_integral_closure m _ (hPc i)) (pow_mem (inv_mem (adjoin_element_in_integral_closure m _ hn)) _)

theorem is_integral_minpoly_degree_bound {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.span_implies A)
    (θ : T.Ω) (hθ : θ ∈ morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z ∪ u)) :
    IsIntegral (morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z)) θ ∧ (minpoly (morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z)) θ).natDegree ≤ A.relIndex m.Γ := by
  obtain ⟨p, pm_intertwining, hpd, hp0, hpc⟩ := monic_poly_degree_bound m A hA u hu θ hθ
  have hl : p ∈ Polynomial.lifts (algebraMap (morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z)) T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hpc n⟩, rfl⟩
  obtain ⟨q, hqp, h_fourth_component, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl pm_intertwining
  have zero_character_bounded_denominator : Polynomial.aeval θ q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hqp, hp0]
  refine ⟨⟨q, hqm, by rw [← Polynomial.aeval_def]; exact zero_character_bounded_denominator⟩, ?_⟩
  refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hqm.ne_zero zero_character_bounded_denominator)) ?_
  rw [h_fourth_component]
  exact hpd


theorem exists_finite_dim_intermediate_field {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (A : Subgroup T.G) (hA : A ∈ T.Op) (u : Set T.R) (hu : u ⊆ T.span_implies A)
    (hfin : u.Finite) : ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
    FiniteDimensional ℚ K → filtered_ring_structure_witt_verschiebung_filtration (morphism_data_spectral_diophantine_framework T K (.range m.z)) (morphism_data_spectral_diophantine_framework T K (.range m.z ∪ u)) (A.relIndex m.Γ) := by
  classical
  haveI : CharZero T.Ω := charZero_of_injective_ringHom
    (f := ((algebraMap T.R T.Ω).comp (algebraMap algebraic_closure_Q_in_C T.R)).comp (algebraMap ℚ algebraic_closure_Q_in_C)) (RingHom.injective _)
  set F := morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z) with hF
  haveI : CharZero F := charZero_of_inj_zero fun n h => by
    have h' := congrArg F.subtype h
    rw [map_natCast, map_zero] at h'
    exact Nat.cast_eq_zero.1 h'
  have hmem : ∀ x ∈ u, T.ι x ∈ morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z ∪ u) := fun x hx =>
    Subfield.subset_closure ⟨x, Or.inr (Or.inr hx), rfl⟩
  let E : IntermediateField F T.Ω := IntermediateField.adjoin F (T.ι '' u)
  haveI : Finite (T.ι '' u) := (hfin.image _).to_subtype
  have hint : ∀ x ∈ T.ι '' u, IsIntegral F x := by
    rintro _ ⟨x, hx, rfl⟩
    exact (is_integral_minpoly_degree_bound m A hA u hu _ (hmem x hx)).1
  haveI : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  have h_delta_in_span : IntermediateField.adjoin F {(α : T.Ω)} = E := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg IntermediateField.lift hα
  have h_norm_bound_7 : ∀ x : F, algebraMap F T.Ω x ∈ morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z ∪ u) := fun x =>
    monotone_in_set_derivations_valuations_frobenius T ⊤ _ u x.2
  have h_etale_field : E ≤ (morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z ∪ u)).toIntermediateField h_norm_bound_7 := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx
  have top_val_lt_top : (α : T.Ω) ∈ morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z ∪ u) := h_etale_field α.2
  obtain ⟨alpha_eq_zero, h_alpha_snd_2⟩ := is_integral_minpoly_degree_bound m A hA u hu _ top_val_lt_top
  have hq : ∀ x ∈ u, ∃ q : Polynomial F, Polynomial.aeval (α : T.Ω) q = T.ι x := by
    intro x hx
    have h1 : T.ι x ∈ IntermediateField.adjoin F {(α : T.Ω)} := by
      rw [h_delta_in_span]
      exact IntermediateField.subset_adjoin F _ ⟨x, hx, rfl⟩
    have h2 : T.ι x ∈ (IntermediateField.adjoin F {(α : T.Ω)}).toSubalgebra := h1
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic alpha_eq_zero.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h2
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 h2
    exact ⟨q, hq⟩
  choose! q hq using hq
  set μ := minpoly F (α : T.Ω) with hμ
  let Y : Set T.Ω := Set.range (fun i : Fin (μ.natDegree + 1) => ((μ.coeff i : F) : T.Ω)) ∪
    ⋃ x ∈ u, Set.range (fun i : Fin ((q x).natDegree + 1) => (((q x).coeff i : F) : T.Ω))
  have finite_set_x : Y.Finite := (Set.finite_range _).union (hfin.biUnion fun x _ => Set.finite_range _)
  have shift_invariance_2 : Y ⊆ morphism_data_spectral_diophantine_framework T ⊤ (Set.range m.z) := by
    rintro y (⟨i, rfl⟩ | hy)
    · exact (μ.coeff i).2
    · obtain ⟨x, -, i, rfl⟩ := Set.mem_iUnion₂.1 hy
      exact ((q x).coeff i).2
  obtain ⟨K₀, h_finite_set_5, hK₀⟩ := finite_set_in_finite_dim_subfield T _ Y finite_set_x shift_invariance_2
  refine ⟨K₀, h_finite_set_5, fun K hK _ => ?_⟩
  set char_zero_reduction_valuation := morphism_data_spectral_diophantine_framework T K (Set.range m.z) with h_diophantine_result
  have reindexed_eq : ∀ y ∈ Y, y ∈ char_zero_reduction_valuation := fun y hy => monotone_in_field T hK _ (hK₀ y hy)
  have h_coeff_in_reduction : ∀ n, ((μ.coeff n : F) : T.Ω) ∈ char_zero_reduction_valuation := by
    intro n
    by_cases hn : n ≤ μ.natDegree
    · exact reindexed_eq _ (Or.inl ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have h_root_exists : ∀ x ∈ u, ∀ n, (((q x).coeff n : F) : T.Ω) ∈ char_zero_reduction_valuation := by
    intro x hx n
    by_cases hn : n ≤ (q x).natDegree
    · exact reindexed_eq _ (Or.inr (Set.mem_iUnion₂.2 ⟨x, hx, ⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have hl : μ.map (algebraMap F T.Ω) ∈ Polynomial.lifts (algebraMap char_zero_reduction_valuation T.Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h_coeff_in_reduction n⟩, by rw [coeff_map]; rfl⟩
  obtain ⟨closure_under_ops, lift_nat_degree_monic, nat_degree_eq_4, h_lift_result_2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((minpoly.monic alpha_eq_zero).map _)
  have h_aeval_zero_5 : Polynomial.aeval (α : T.Ω) closure_under_ops = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, lift_nat_degree_monic, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval F (α : T.Ω)
  have h_scaled_lifting_map : IsIntegral char_zero_reduction_valuation (α : T.Ω) := ⟨closure_under_ops, h_lift_result_2, by rw [← Polynomial.aeval_def]; exact h_aeval_zero_5⟩
  have hdk : closure_under_ops.natDegree = μ.natDegree := by
    rw [nat_degree_eq_4, natDegree_map]
  have finrank_pos_3 : 0 < μ.natDegree := minpoly.natDegree_pos alpha_eq_zero
  have hsub : morphism_data_spectral_diophantine_framework T K (Set.range m.z ∪ u) ≤ (IntermediateField.adjoin char_zero_reduction_valuation {(α : T.Ω)}).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | hx | hx
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inl hx, rfl⟩⟩ : char_zero_reduction_valuation)
    · exact IntermediateField.algebraMap_mem _ (⟨T.ι x, Subfield.subset_closure ⟨x, Or.inr hx, rfl⟩⟩ : char_zero_reduction_valuation)
    · show T.ι x ∈ IntermediateField.adjoin char_zero_reduction_valuation {(α : T.Ω)}
      rw [← hq x hx, Polynomial.aeval_eq_sum_range]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      refine mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self char_zero_reduction_valuation _) _)
      exact IntermediateField.algebraMap_mem _ (⟨_, h_root_exists x hx i⟩ : char_zero_reduction_valuation)
  refine ⟨monotone_in_set_derivations_valuations_frobenius T K _ u, fun i : Fin (A.relIndex m.Γ) => (α : T.Ω) ^ (i : ℕ), fun y hy => ?_⟩
  have h2 : y ∈ (IntermediateField.adjoin char_zero_reduction_valuation {(α : T.Ω)}).toSubalgebra := hsub hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_scaled_lifting_map.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨r, rfl⟩ := (AlgHom.mem_range _).1 h2
  have kernel_nonzero : closure_under_ops ≠ 1 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_one, hdk] at this
    omega
  have hlt := natDegree_modByMonic_lt r h_lift_result_2 kernel_nonzero
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root h_aeval_zero_5, Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  rw [Finset.mem_range] at hi
  omega

end section_ctx_9

theorem subvariety_lift_invariants_instance : subring_containment_property :=
  main_result_from_hD_only fun _ m _ _ _ A hA u hu hfin => exists_finite_dim_intermediate_field m A hA u hu hfin

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
