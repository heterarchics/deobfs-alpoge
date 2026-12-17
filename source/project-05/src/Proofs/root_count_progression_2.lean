module

public import Proofs.power_divisibility_squarefree

public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial Finset Real Filter Topology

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

private theorem exponent_bound_from_polynomial_inequality {C P X η t : ℝ} {k j : ℕ} (hP : X ^ (η / 2) ≤ P)
    (hX : 1 ≤ X) (hη : 0 ≤ η) (hj : 3 ≤ η / 2 * j) (hXC : 4 * |C| < X) (height_of_finite_family_nonneg : 0 ≤ t)
    (ht : t ≤ 2 * X) (hk : P ^ k ≤ C * t ^ 2) : k ≤ j := by
  by_contra h
  push Not at h
  have hP1 : 1 ≤ P := (Real.one_le_rpow hX (by positivity)).trans hP
  have h1 : X ^ 3 ≤ P ^ j := by
    calc X ^ 3 = X ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast X 3).symm
      _ ≤ X ^ (η / 2 * j) := Real.rpow_le_rpow_of_exponent_le hX (by exact_mod_cast hj)
      _ = (X ^ (η / 2)) ^ j := by
          rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ P ^ j := pow_le_pow_left₀ (by positivity) hP j
  have h2 : P ^ j ≤ P ^ k := pow_le_pow_right₀ hP1 h.le
  have h3 : C * t ^ 2 ≤ |C| * (2 * X) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ height_of_finite_family_nonneg ht 2) (abs_nonneg C))
  have hX2 : 0 < X ^ 2 := by positivity
  have h4 : |C| * (2 * X) ^ 2 < X ^ 3 := by nlinarith
  linarith

open scoped Classical in
theorem implication_chain_implies_separable : conjunction_implies_separable_polynomial_property := by
  intro h_intro_var_21 h_card_bound_6 h_approximation_3 h_intro_vars f hf η hη δ hδ
  have hf' : (f.map (algebraMap ℤ ℚ)).Separable := by
    have : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
    rwa [this]
  obtain ⟨u, v, D, hD, huv⟩ := h_intro_var_21 ℤ ℚ f hf'
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  obtain ⟨l, hl, left_kernel_of_one_minus_eps⟩ := h_intro_vars f hf
  set r := f.natDegree with hr
  set ring_int_embedding : ℕ := ⌈6 / η⌉₊ with hj0
  set J : ℕ := ⌈4 * ring_int_embedding / δ⌉₊ + 1 with def_j_eq
  obtain ⟨C, hC⟩ := left_kernel_of_one_minus_eps J
  set z : ℕ := D.natAbs + ⌈12 * r / δ⌉₊ + 1 with z_def
  have h_coe_eq_j : 3 ≤ η / 2 * ring_int_embedding := by
    have h := Nat.le_ceil (6 / η)
    rw [div_le_iff₀ hη] at h
    linarith
  have h_pos_2 : (0 : ℝ) < J := by positivity
  have h_embedding_bound : 4 * (ring_int_embedding : ℝ) ≤ δ * J := by
    have h := Nat.le_ceil (4 * (ring_int_embedding : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈4 * (ring_int_embedding : ℝ) / δ⌉₊ : ℝ) ≤ J := by
      exact_mod_cast (by omega : ⌈4 * (ring_int_embedding : ℝ) / δ⌉₊ ≤ J)
    nlinarith
  have coordinate_satisfies_H : 1 ≤ z := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast coordinate_satisfies_H
  have hzr : 12 * (r : ℝ) ≤ δ * z := by
    have h := Nat.le_ceil (12 * (r : ℝ) / δ)
    rw [div_le_iff₀ hδ] at h
    have : (⌈12 * (r : ℝ) / δ⌉₊ : ℝ) ≤ z := by
      exact_mod_cast (by omega : ⌈12 * (r : ℝ) / δ⌉₊ ≤ z)
    nlinarith
  have ev : ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ (J * l : ℝ) + 1 ≤ X ∧ 4 * |C| < X ∧
      (z : ℝ) ≤ X ^ (η / 2) ∧ 4 * (ring_int_embedding * l + r * J) / δ ≤ X ^ η :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop _).and ((eventually_gt_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop hη).eventually_ge_atTop _))))
  obtain ⟨X₀, h_x_nonneg⟩ := eventually_atTop.mp ev
  refine ⟨z, X₀, fun X hX a H ha hom_component_ne_zero hH => ?_⟩
  obtain ⟨hX1, term_paqerl, hXC, h_xc_apply, x_times_h_ne_zero⟩ := h_x_nonneg X hX
  set P : ℝ := H / z with h_p_def_3
  have h_x_lower_bound_2 : X ^ η = X ^ (η / 2) * X ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  have gauss_theta_witness : X ^ (η / 2) ≤ P := by
    rw [h_p_def_3, le_div_iff₀ hzpos]
    have h0 : 0 ≤ X ^ (η / 2) := by positivity
    nlinarith
  set sl2_triple_module_conversion := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
      (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hS
  have hsplit : #{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} ≤
      #sl2_triple_module_conversion + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, h_z_pow_eq, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      refine mem_filter.mpr ⟨hm, p, hp, h_z_pow_eq, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [h_p_def_3, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have h_card_bound_8 : (#sl2_triple_module_conversion : ℝ) ≤ δ * H / 4 := by
    refine (h_card_bound_6 f u v D huv a H z coordinate_satisfies_H).trans ?_
    rw [div_le_iff₀ hzpos]
    have h_alg_indep_apply : (0 : ℝ) ≤ H := by positivity
    nlinarith
  have hE := h_approximation_3 S a H l J ring_int_embedding hl (filter_subset _ _)
  have h_e_bounded : #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
      ring_int_embedding < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    refine le_trans (card_le_card fun m hm => ?_) (root_count_in_arithmetic_progression_bound f rational_in_zmultiples_implies_zero
      (Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ))) l J)
    obtain ⟨h_def_4, h_m_le_j⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨h_def_4, ?_⟩
    by_contra house_zero_eq_zero_house_function_and_theta_polynomials
    push Not at house_zero_eq_zero_house_function_and_theta_polynomials
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := mem_Ioc.mp h_def_4
    have h_mul_le_mul_4 : (a : ℝ) - J * l < m := by exact_mod_cast hm1
    have h_mul_le_mul_14 : (m : ℝ) ≤ a + H := by exact_mod_cast exponential_inverse_for_level_two
    have h_dvd_count : |(m : ℝ)| + 1 ≤ 2 * X := by
      have param_ineq_result : (0 : ℝ) ≤ J * l := by positivity
      have : |(m : ℝ)| ≤ X + J * l := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hP1 : 1 ≤ P := (Real.one_le_rpow hX1 (by positivity)).trans gauss_theta_witness
    have hk := hC m P hP1 house_zero_eq_zero_house_function_and_theta_polynomials
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have := exponent_bound_from_polynomial_inequality gauss_theta_witness hX1 hη.le h_coe_eq_j hXC (by positivity) h_dvd_count hk
    omega
  have h_s_le_bound : (#S : ℝ) ≤ δ * H / 2 := by
    have h : (J : ℝ) * #S ≤ ring_int_embedding * (H + J * l) + J * (r * J) := by
      have h' : J * #S ≤ ring_int_embedding * (H + J * l) + J * (r * J) :=
        hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_e_bounded) _)
      exact_mod_cast h'
    have h_continuous_on_3 : 4 * (ring_int_embedding * l + r * J) / δ ≤ H := x_times_h_ne_zero.trans hH
    rw [div_le_iff₀ hδ] at h_continuous_on_3
    have h_alg_indep_apply : (0 : ℝ) ≤ H := by positivity
    have v_le_bound_expr : (J : ℝ) * #S ≤ J * (δ * H / 2) := by nlinarith
    exact le_of_mul_le_mul_left v_le_bound_expr h_pos_2
  calc (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #sl2_triple_module_conversion + #S := by exact_mod_cast hsplit
    _ ≤ δ * H / 4 + δ * H / 2 := add_le_add h_card_bound_8 h_s_le_bound
    _ ≤ δ * H := by nlinarith [show (0 : ℝ) ≤ H by positivity]

end valuation_height_bounds_4
