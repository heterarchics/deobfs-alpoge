module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

namespace counting_and_power_bounds

lemma card_Icc_le_real {X : ℝ} (hX : 0 ≤ X) :
    ((Finset.Icc (1 : ℤ) (⌊X⌋₊ : ℤ)).card : ℝ) ≤ X := by
  rw [Int.card_Icc]
  simpa using Nat.floor_le hX

lemma mem_Icc_of_le_floor {n : ℤ} {X : ℝ} (h1 : 1 ≤ n) (hX : (n : ℝ) ≤ X) :
    n ∈ Finset.Icc (1 : ℤ) (⌊X⌋₊ : ℤ) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ n)
  refine Finset.mem_Icc.2 ⟨h1, ?_⟩
  exact Nat.cast_le.2 (Nat.le_floor (by exact_mod_cast hX))

lemma card_T_bound_counting_and_power_bounds {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * Y ^ 3 ∧ (z.2 : ℝ) ≤ Y ^ 3 ∧
      ((z.1 : ℝ) ≤ Y ^ 2 ∨ (z.2 : ℝ) ≤ Y ^ 2)) :
    (T.card : ℝ) ≤ (1 + B) * Y ^ 5 := by
  have hsub : T ⊆ (Finset.Icc (1 : ℤ) (⌊Y ^ 2⌋₊ : ℤ) ×ˢ Finset.Icc (1 : ℤ) (⌊Y ^ 3⌋₊ : ℤ)) ∪
      (Finset.Icc (1 : ℤ) (⌊B * Y ^ 3⌋₊ : ℤ) ×ˢ Finset.Icc (1 : ℤ) (⌊Y ^ 2⌋₊ : ℤ)) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4, h5 | h5⟩ := hT z hz
    · exact Finset.mem_union_left _
        (Finset.mem_product.2 ⟨mem_Icc_of_le_floor h1 h5, mem_Icc_of_le_floor h2 h4⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.2 ⟨mem_Icc_of_le_floor h1 h3, mem_Icc_of_le_floor h2 h5⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_product] at hc
  have hc' := (Nat.cast_le (α := ℝ)).2 hc
  push_cast at hc'
  have h_bound_plus_kappa : 0 ≤ Y ^ 2 := by positivity
  have h_pow_le_pow_three : 0 ≤ Y ^ 3 := by positivity
  calc (T.card : ℝ) ≤ _ := hc'
    _ ≤ Y ^ 2 * Y ^ 3 + B * Y ^ 3 * Y ^ 2 :=
        add_le_add
          (mul_le_mul (card_Icc_le_real h_bound_plus_kappa) (card_Icc_le_real h_pow_le_pow_three) (Nat.cast_nonneg _) h_bound_plus_kappa)
          (mul_le_mul (card_Icc_le_real (by positivity)) (card_Icc_le_real h_bound_plus_kappa)
            (Nat.cast_nonneg _) (by positivity))
    _ = (1 + B) * Y ^ 5 := by ring

lemma support_element_high_degree {f : lie_adjoint_and_bilinear_forms} {i : Fin 2} (h : 2 ≤ f.degreeOf i) :
    ∃ m ∈ f.support, 2 ≤ m i := by
  rw [MvPolynomial.degreeOf_eq_sup] at h
  exact (Finset.le_sup_iff (by decide)).1 h

lemma support_element_high_total_degree {f : lie_adjoint_and_bilinear_forms} (h : 3 ≤ f.totalDegree) :
    ∃ m ∈ f.support, 3 ≤ m 0 + m 1 := by
  rw [MvPolynomial.totalDegree] at h
  obtain ⟨m, hm, h3⟩ := (Finset.le_sup_iff (by decide)).1 h
  refine ⟨m, hm, ?_⟩
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h3

lemma power_bound_lower {a b W : ℝ} {i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : 2 ≤ j)
    (h : a ^ i * b ^ j ≤ W) : b ^ 2 ≤ W :=
  calc b ^ 2 ≤ b ^ j := pow_le_pow_right₀ hb hj
    _ ≤ a ^ i * b ^ j := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    _ ≤ W := h

lemma min_power_bound {a b W : ℝ} {i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hij : 3 ≤ i + j)
    (h : a ^ i * b ^ j ≤ W) : min a b ^ 3 ≤ W := by
  have ht : 1 ≤ min a b := le_min ha hb
  have height_of_finite_family_nonneg : 0 ≤ min a b := zero_le_one.trans ht
  calc min a b ^ 3 ≤ min a b ^ (i + j) := pow_le_pow_right₀ ht hij
    _ = min a b ^ i * min a b ^ j := pow_add _ _ _
    _ ≤ a ^ i * b ^ j := mul_le_mul (pow_le_pow_left₀ height_of_finite_family_nonneg (min_le_left _ _) _)
        (pow_le_pow_left₀ height_of_finite_family_nonneg (min_le_right _ _) _) (by positivity) (by positivity)
    _ ≤ W := h

lemma le_of_pow_le_pow_mul {a Y : ℝ} {n k : ℕ} (ha : 0 ≤ a) (hY : 0 ≤ Y) (hn : n ≠ 0)
    (h : a ^ n ≤ Y ^ (k * n)) : a ≤ Y ^ k := by
  rw [pow_mul] at h
  exact (pow_le_pow_iff_left₀ ha (by positivity) hn).1 h

end counting_and_power_bounds

open counting_and_power_bounds in
theorem degree_bound_positive_set_holds : degree_bound_positive_set := by
  intro f S hdom hpos h_sum_bound_9 h_last_component_8 p_j_eq_two_false
  obtain ⟨c, hc, hdom⟩ := hdom
  obtain ⟨m₁, hm₁, high_degree_support⟩ := support_element_high_degree h_last_component_8
  obtain ⟨m₃, h_common_multiple, high_deg_eq⟩ := support_element_high_total_degree h_sum_bound_9
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : ℤ × ℤ) (Y : ℝ), 0 ≤ Y → ((z.1 : ℚ), (z.2 : ℚ)) ∈ S →
      (z.2 : ℝ) ≤ Y ^ 3 → (∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ Y ^ 6) →
      (z.1 : ℝ) ≤ B * Y ^ 3 := by
    rcases p_j_eq_two_false with h0 | ⟨A, hA⟩
    · obtain ⟨m₀, hm₀, m_factors_through⟩ := support_element_high_degree h0
      refine ⟨1, zero_le_one, fun z Y hY hz _ h_nat_degree_bound => ?_⟩
      obtain ⟨h1, h2⟩ := hpos _ hz
      dsimp only at h1 h2
      have h_coeff_eq_5 : (1 : ℝ) ≤ z.1 := by exact_mod_cast (show (0 : ℤ) < z.1 by exact_mod_cast h1)
      have h2' : (1 : ℝ) ≤ z.2 := by exact_mod_cast (show (0 : ℤ) < z.2 by exact_mod_cast h2)
      have hsq := power_bound_lower h2' h_coeff_eq_5 m_factors_through ((mul_comm _ _).le.trans (h_nat_degree_bound m₀ hm₀))
      rw [one_mul]
      exact le_of_pow_le_pow_mul (by linarith) hY two_ne_zero hsq
    · refine ⟨|(A : ℝ)|, abs_nonneg _, fun z Y hY hz hz2 _ => ?_⟩
      have h := (Rat.cast_le (K := ℝ)).2 (hA _ hz)
      push_cast at h
      have h2 : (0 : ℝ) < z.2 := by
        have := (hpos _ hz).2
        dsimp only at this
        exact_mod_cast this
      calc (z.1 : ℝ) ≤ A * z.2 := h
        _ ≤ |(A : ℝ)| * z.2 := mul_le_mul_of_nonneg_right (le_abs_self _) h2.le
        _ ≤ |(A : ℝ)| * Y ^ 3 := mul_le_mul_of_nonneg_left hz2 (abs_nonneg _)
  set K : ℝ := max 1 (1 / (c : ℝ))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨1, 1 / 6, (1 + B) * K ^ (5 / 6 : ℝ), one_ne_zero, by norm_num, fun N hN T hT => ?_⟩
  have valuation_bound_submodule_2 : 0 ≤ N := zero_le_one.trans hN
  have hKN : 0 ≤ K * N := by positivity
  set Y : ℝ := (K * N) ^ (1 / 6 : ℝ) with h_y_def_4
  have hY : 0 ≤ Y := Real.rpow_nonneg hKN _
  have one_le_pow_six : Y ^ 6 = K * N := by
    rw [h_y_def_4, ← Real.rpow_natCast, ← Real.rpow_mul hKN]
    norm_num
  have h_pow_lower_bound : Y ^ 5 = K ^ (5 / 6 : ℝ) * N ^ (5 / 6 : ℝ) := by
    rw [h_y_def_4, ← Real.rpow_natCast, ← Real.rpow_mul hKN, ← Real.mul_rpow (by positivity) valuation_bound_submodule_2]
    norm_num
  have existence_special_eigenvector : ∀ z ∈ T, 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * Y ^ 3 ∧ (z.2 : ℝ) ≤ Y ^ 3 ∧
      ((z.1 : ℝ) ≤ Y ^ 2 ∨ (z.2 : ℝ) ≤ Y ^ 2) := by
    intro z hz
    obtain ⟨h_witness_2, -, h_kappa_in_set⟩ := hT z hz
    obtain ⟨h1, h2⟩ := hpos _ h_witness_2
    dsimp only at h1 h2
    have const_integrable : 1 ≤ z.1 := by exact_mod_cast (show (0 : ℤ) < z.1 by exact_mod_cast h1)
    have h2i : 1 ≤ z.2 := by exact_mod_cast (show (0 : ℤ) < z.2 by exact_mod_cast h2)
    have h_coeff_eq_5 : (1 : ℝ) ≤ z.1 := by exact_mod_cast const_integrable
    have h2' : (1 : ℝ) ≤ z.2 := by exact_mod_cast h2i
    have h_nat_degree_bound : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ Y ^ 6 := by
      intro m hm
      have h := (Rat.cast_le (K := ℝ)).2 (hdom _ h_witness_2 m hm)
      change _ ≤ ((|val f z| : ℚ) : ℝ) at h
      push_cast at h
      rw [abs_of_pos (by linarith : (0 : ℝ) < z.1), abs_of_pos (by linarith : (0 : ℝ) < z.2)] at h
      rw [one_le_pow_six]
      have hle : (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ N / c := by
        rw [le_div_iff₀ hc']
        linarith
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ N / c := hle
        _ = (1 / c) * N := by ring
        _ ≤ K * N := mul_le_mul_of_nonneg_right (le_max_right _ _) valuation_bound_submodule_2
    have hz2 : (z.2 : ℝ) ≤ Y ^ 3 :=
      le_of_pow_le_pow_mul (by linarith) hY two_ne_zero
        (by simpa using power_bound_lower h_coeff_eq_5 h2' high_degree_support (h_nat_degree_bound m₁ hm₁))
    have exists_orthogonal_nilpotent_element : min (z.1 : ℝ) z.2 ≤ Y ^ 2 :=
      le_of_pow_le_pow_mul (by positivity) hY three_ne_zero
        (by simpa using min_power_bound h_coeff_eq_5 h2' high_deg_eq (h_nat_degree_bound m₃ h_common_multiple))
    exact ⟨const_integrable, h2i, hB z Y hY h_witness_2 hz2 h_nat_degree_bound, hz2, min_le_iff.1 exists_orthogonal_nilpotent_element⟩
  calc (T.card : ℝ) ≤ (1 + B) * Y ^ 5 := card_T_bound_counting_and_power_bounds hB0 hY T existence_special_eigenvector
    _ = (1 + B) * K ^ (5 / 6 : ℝ) * N ^ (1 - 1 / 6 : ℝ) := by
      rw [h_pow_lower_bound]
      norm_num
      ring

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
