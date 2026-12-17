module

public import Proofs.squarefree_counting_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset

private theorem root_count_in_arithmetic_progression_bound (f : ℤ[X]) (hf : f ≠ 0) (s : Finset ℤ) (l J : ℕ)
    [DecidablePred fun m : ℤ => ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0] :
    #{m ∈ s | ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0} ≤ f.natDegree * J := by
  classical
  calc _ ≤ #((f.roots.toFinset ×ˢ range J).image
          (fun x : ℤ × ℕ => x.1 - ((x.2 * l : ℕ) : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨-, i, hi, h0⟩ := mem_filter.mp hm
        rw [mem_image]
        refine ⟨(m + ((i * l : ℕ) : ℤ), i), ?_, by simp⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨by simpa using h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ f.natDegree * J :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))

private theorem nat_arithmetic_inequality_local_density_root_counting {s L J j l d b : ℕ}
    (left_kernel_of_one_minus_eps : J = 12 * (j + 1) * (b + 1)) (hL : 12 * (b + 1) * (j * l + d * J) ≤ L)
    (hs : J * s ≤ j * (L + J * l) + J * (d * J)) : 6 * (b + 1) * s ≤ L := by
  have j_squared_eq_neg_one : 0 < J := by rw [left_kernel_of_one_minus_eps]; positivity
  have h2 : J * (12 * (b + 1) * s) ≤ J * (2 * L) := by
    calc J * (12 * (b + 1) * s) = 12 * (b + 1) * (J * s) := by ring
      _ ≤ 12 * (b + 1) * (j * (L + J * l) + J * (d * J)) := Nat.mul_le_mul_left _ hs
      _ = 12 * (b + 1) * j * L + J * (12 * (b + 1) * (j * l + d * J)) := by ring
      _ ≤ 12 * (b + 1) * j * L + J * L := Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _
      _ ≤ J * (2 * L) := by
          have : 12 * (b + 1) * j * L ≤ J * L := by
            rw [left_kernel_of_one_minus_eps]
            exact Nat.mul_le_mul_right _ (by nlinarith)
          linarith
  have h3 := Nat.le_of_mul_le_mul_left h2 j_squared_eq_neg_one
  linarith

private theorem abs_plus_one_squared_bound {m : ℤ} {N L ideal_of_vanishing_below : ℕ} (param_ineq_result : ideal_of_vanishing_below ≤ N) (h_shift_integrality : L ≤ N)
    (hN : 1 ≤ N) (hm1 : (N : ℤ) - (ideal_of_vanishing_below : ℤ) < m) (exponential_inverse_for_level_two : m ≤ (N : ℤ) + L) :
    (|(m : ℝ)| + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
  have ideal_below_bound : (ideal_of_vanishing_below : ℤ) ≤ N := by exact_mod_cast param_ineq_result
  have h_locally_noetherian_4 : (L : ℤ) ≤ N := by exact_mod_cast h_shift_integrality
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
  have hm : (m : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : m ≤ 2 * (N : ℤ))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_of_nonneg hm0]
  nlinarith

private theorem power_inequality_contradiction {L N z C a : ℕ} (hz : 0 < z) (hL : 1 ≤ L)
    (h_intro_16 : N ≤ L ^ (a + 1)) (h_n_ne_zero_2 : 9 * C * z ^ (4 * a + 5) < N)
    (h : ((L : ℝ) / z) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2)) : False := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have h1 : (L : ℝ) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2) * (z : ℝ) ^ (4 * a + 5) := by
    have := mul_le_mul_of_nonneg_right h (pow_nonneg hzr.le (4 * a + 5))
    rwa [← mul_pow, div_mul_cancel₀ _ hzr.ne'] at this
  have h2 : L ^ (4 * a + 5) ≤ C * (9 * N ^ 2) * z ^ (4 * a + 5) := by exact_mod_cast h1
  have h3 : N ^ 4 ≤ L ^ (4 * a + 5) :=
    calc N ^ 4 ≤ (L ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left h_intro_16 4
      _ = L ^ (4 * a + 4) := by rw [← pow_mul]; ring_nf
      _ ≤ L ^ (4 * a + 5) := Nat.pow_le_pow_right hL (by omega)
  have hN1 : 1 ≤ N := by omega
  have h4 : 9 * C * z ^ (4 * a + 5) * N ^ 2 < N * N ^ 2 :=
    Nat.mul_lt_mul_of_pos_right h_n_ne_zero_2 (by positivity)
  have h5 : N * N ^ 2 ≤ N ^ 4 := by
    calc N * N ^ 2 = N ^ 3 := by ring
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have reduction_coordinate_height_dichotomy : C * (9 * N ^ 2) * z ^ (4 * a + 5) = 9 * C * z ^ (4 * a + 5) * N ^ 2 := by ring
  omega

open scoped Classical in
theorem main_implication_chain_three_local_density_root_counting_2 : main_implication_chain_three_local_density_root_counting_3 := by
  intro h_intro_var_21 h_card_bound_6 h_approximation_3 h_intro_vars K hK f hf H hH a b N L hN h_intro_16 h_shift_integrality
  obtain ⟨u, v, D, hD, h_obtain_mid, huv⟩ := h_intro_var_21 f hf H hH
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  have hT : aux_linear_combination_bound f.natDegree H a b ^ (a + 1) ≤ N :=
    le_trans (by unfold aux_power_sum_bound; omega) hN
  have abs_norm_pos_2 : ab_product_bound a b * H_shift H ≤ N :=
    le_trans (by unfold aux_power_sum_bound; omega) hN
  have h_n_ne_zero_2 : 9 * aux_bound_with_exponential K f.natDegree H (ab_product_bound a b) *
      bound_shifted_d_H_b f.natDegree H b ^ (4 * a + 5) < N :=
    lt_of_lt_of_le (by unfold aux_power_sum_bound; omega) hN
  have h_tl_upper_bound : aux_linear_combination_bound f.natDegree H a b ≤ L :=
    (Nat.pow_le_pow_iff_left (by omega)).mp (hT.trans h_intro_16)
  have ps_eq_z : bound_shifted_d_H_b f.natDegree H b ≤ L := le_trans (by unfold aux_linear_combination_bound; omega) h_tl_upper_bound
  have axiom_equivariance : 12 * (b + 1) * (a_shift a * H_shift H +
      f.natDegree * ab_product_bound a b) ≤ L := le_trans (by unfold aux_linear_combination_bound; omega) h_tl_upper_bound
  have degree_bound_shifted : 18 * (f.natDegree + 1) * (b + 1) ≤ bound_shifted_d_H_b f.natDegree H b := by
    unfold bound_shifted_d_H_b; omega
  have h_fixed_point : D.natAbs ≤ bound_shifted_d_H_b f.natDegree H b := by
    have h1 : ((D.natAbs : ℕ) : ℤ) ≤ bound_base_d_H f.natDegree H := by
      rw [Int.natCast_natAbs]; exact h_obtain_mid
    have h2 : D.natAbs ≤ bound_base_d_H f.natDegree H := by exact_mod_cast h1
    unfold bound_shifted_d_H_b; omega
  have hj1 : a_shift a + 1 = 4 * a + 5 := by unfold a_shift; ring
  set d := f.natDegree with hd
  set z := bound_shifted_d_H_b d H b with hz
  set l := H_shift H with hl
  set j := a_shift a with hj
  set J := ab_product_bound a b with left_kernel_of_one_minus_eps
  set C := aux_bound_with_exponential K d H J with hC
  have h_last_bound : 0 < l := by rw [hl]; unfold H_shift; omega
  have union_card_bound_2 : J = 12 * (j + 1) * (b + 1) := by rw [left_kernel_of_one_minus_eps, hj]; rfl
  have coordinate_satisfies_H : 1 ≤ z := le_trans (Nat.succ_le_of_lt (by positivity)) degree_bound_shifted
  have hN1 : 1 ≤ N := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast coordinate_satisfies_H
  set P : ℝ := (L : ℝ) / z with hP
  have hP1 : 1 ≤ P := by
    rw [hP, le_div_iff₀ hzpos, one_mul]
    exact_mod_cast ps_eq_z
  set sl2_triple_module_conversion := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ L ∧
      ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m}
    with hS
  have hsplit : #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ f.eval m} ≤ #sl2_triple_module_conversion + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, h_z_pow_eq, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ L
    · left
      refine mem_filter.mpr ⟨hm, p, hp, h_z_pow_eq, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [hP, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have h_card_bound_8 : (#sl2_triple_module_conversion : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    refine (h_card_bound_6 f u v D huv N L z coordinate_satisfies_H).trans ?_
    rw [div_le_div_iff₀ hzpos (by positivity)]
    have one_le_pow_eighteen : (18 * ((d : ℝ) + 1) * ((b : ℝ) + 1)) ≤ z := by exact_mod_cast degree_bound_shifted
    have l_pos : (0 : ℝ) ≤ L := by positivity
    have corollary_Q : (0 : ℝ) ≤ b := by positivity
    have moller_character_formula : (0 : ℝ) ≤ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_right one_le_pow_eighteen l_pos, mul_nonneg corollary_Q l_pos]
  have hE := h_approximation_3 S N L l J j h_last_bound (filter_subset _ _)
  have h_e_bounded : #{m ∈ Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ)) |
      j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ d * J := by
    refine le_trans (card_le_card fun m hm => ?_) (root_count_in_arithmetic_progression_bound f rational_in_zmultiples_implies_zero
      (Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ))) l J)
    obtain ⟨h_def_4, h_m_le_j⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨h_def_4, ?_⟩
    by_contra house_zero_eq_zero_house_function_and_theta_polynomials
    push Not at house_zero_eq_zero_house_function_and_theta_polynomials
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := mem_Ioc.mp h_def_4
    have hk := h_intro_vars K hK f hf H hH J m P hP1 house_zero_eq_zero_house_function_and_theta_polynomials
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have house_pow_le_pow_house : P ^ (4 * a + 5) ≤ P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} :=
      pow_le_pow_right₀ hP1 (by omega)
    have hsq := abs_plus_one_squared_bound abs_norm_pos_2 h_shift_integrality hN1 hm1 exponential_inverse_for_level_two
    have valuation_compat_3 : (0 : ℝ) ≤ C := by positivity
    exact power_inequality_contradiction (by omega) (by omega) h_intro_16 h_n_ne_zero_2
      (house_pow_le_pow_house.trans (hk.trans (mul_le_mul_of_nonneg_left hsq valuation_compat_3)))
  have h_s_le_bound : (#S : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    have h := nat_arithmetic_inequality_local_density_root_counting union_card_bound_2 axiom_equivariance
      (hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_e_bounded) _))
    rw [le_div_iff₀ (by positivity)]
    have h' : ((6 * (b + 1) * #S : ℕ) : ℝ) ≤ L := by exact_mod_cast h
    push_cast at h'
    linarith
  calc (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #sl2_triple_module_conversion + #S := by exact_mod_cast hsplit
    _ ≤ L / (6 * ((b : ℝ) + 1)) + L / (6 * ((b : ℝ) + 1)) := add_le_add h_card_bound_8 h_s_le_bound
    _ = L / (3 * ((b : ℝ) + 1)) := by field_simp; ring

end valuation_height_bounds_4.residue_field_derivations
