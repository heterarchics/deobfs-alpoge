module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma exists_integer_in_mod_interval (M : ℕ) (hM : 0 < M) (r : ℤ) (a : ℝ) :
    ∃ n : ℤ, n ≡ r [ZMOD M] ∧ a ≤ n ∧ (n : ℝ) < a + M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : (M : ℝ) * ((a - r) / M) = a - r := by field_simp
  refine ⟨r + M * ⌈(a - r) / M⌉, ?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-⌈(a - r) / M⌉, by ring⟩
  · have h := mul_le_mul_of_nonneg_left (Int.le_ceil ((a - r) / M)) hM'.le
    push_cast
    linarith
  · have h := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((a - r) / M)) hM'
    push_cast
    linarith

theorem lattice_point_existence_holds : lattice_point_existence_valuation_height_bounds_5 := by
  intro M τ c₀ d₀ hM hy1 hy2
  set x := τ.re with hx
  set y := τ.im with hy
  have m_pos_x : 0 < M := hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hy0 : 0 < y := by linarith
  choose base hbase using exists_integer_in_mod_interval M m_pos_x
  set u := Real.sqrt (16 * M / y) with hu
  set v := Real.sqrt (16 * M * y) with boolean_component_weight
  set P := ⌊u⌋₊ with hP
  set Q := ⌊v⌋₊ with hQ
  have hu0 : 0 ≤ 16 * (M : ℝ) / y := by positivity
  have cons_le_sum_pairs : 0 ≤ 16 * (M : ℝ) * y := by positivity
  have h_u_le_pow13 : u ^ 2 = 16 * M / y := Real.sq_sqrt hu0
  have h_mul_self_sqrt : v ^ 2 = 16 * M * y := Real.sq_sqrt cons_le_sum_pairs
  have hu2 : 2 ≤ u := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hy0]; nlinarith)
  have global_presentation_existence_conjecture_trivial : 2 ≤ v := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have huv : u * v = 16 * M := by
    have h : (u * v) ^ 2 = (16 * M) ^ 2 := by
      rw [mul_pow, h_u_le_pow13, h_mul_self_sqrt]
      field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h
  have surj_witness : (P : ℝ) ≤ u := Nat.floor_le (Real.sqrt_nonneg _)
  have h_q_exists_3 : (Q : ℝ) ≤ v := Nat.floor_le (Real.sqrt_nonneg _)
  have two_pow_le_bound : (2 : ℝ) ≤ P := by exact_mod_cast Nat.le_floor (by exact_mod_cast hu2)
  have h_two_le_q : (2 : ℝ) ≤ Q := by exact_mod_cast Nat.le_floor (by exact_mod_cast global_presentation_existence_conjecture_trivial)
  have valuation_lift_exists : u < P + 1 := Nat.lt_floor_add_one u
  have eval_vanishes : v < Q + 1 := Nat.lt_floor_add_one v
  have z_pos : (P : ℝ) ^ 2 * y ≤ 16 * M := by
    have h : (P : ℝ) ^ 2 ≤ 16 * M / y := by rw [← h_u_le_pow13]; gcongr
    rwa [le_div_iff₀ hy0] at h
  have h_squarefree : (Q : ℝ) ^ 2 ≤ 16 * M * y := by rw [← h_mul_self_sqrt]; gcongr
  have hPQ : 2 * M + 1 ≤ P * Q := by
    have h_cubic_bound_3 : 2 * u ≤ 3 * P := by linarith
    have h_subspace_preserved : 2 * v ≤ 3 * Q := by linarith
    have h_sub_ne_zero : (2 * u) * (2 * v) ≤ (3 * P) * (3 * Q) :=
      mul_le_mul h_cubic_bound_3 h_subspace_preserved (by linarith) (by positivity)
    have : (2 * M + 1 : ℝ) ≤ P * Q := by nlinarith
    exact_mod_cast this
  set c : ℕ → ℤ := fun j => base c₀ (-((M : ℝ) * P) / 2) + M * j with hc
  set g : ℕ × ℕ → ℤ × ℤ := fun p =>
    (c p.1, base d₀ (-((c p.1 : ℝ) * x) - M * Q / 2) + M * p.2) with hg
  have h_m_le_z : (M : ℤ) ≠ 0 := by exact_mod_cast m_pos_x.ne'
  have hginj : Function.Injective g := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    simp only [hg, hc, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hj : (j : ℤ) = j' := mul_left_cancel₀ h_m_le_z (by linarith)
    have hj' : j = j' := by exact_mod_cast hj
    subst hj'
    have hk : (k : ℤ) = k' := mul_left_cancel₀ h_m_le_z (by linarith)
    have hk' : k = k' := by exact_mod_cast hk
    rw [hk']
  refine ⟨((Finset.range P ×ˢ Finset.range Q).image g).erase 0, ?_, ?_⟩
  · have h1 := Finset.pred_card_le_card_erase (s := (Finset.range P ×ˢ Finset.range Q).image g) (a := 0)
    rw [Finset.card_image_of_injective _ hginj, Finset.card_product, Finset.card_range,
      Finset.card_range] at h1
    omega
  intro w hw
  rw [Finset.mem_erase, Finset.mem_image] at hw
  obtain ⟨hw0, ⟨j, k⟩, hjk, rfl⟩ := hw
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjk
  obtain ⟨hj, hk⟩ := hjk
  refine ⟨hw0, Int.add_modulus_mul_modEq_iff.mpr (hbase _ _).1, Int.add_modulus_mul_modEq_iff.mpr (hbase _ _).1, ?_⟩
  obtain ⟨-, hc1, norm_inv_two_complex_le_one⟩ := hbase c₀ (-((M : ℝ) * P) / 2)
  obtain ⟨-, moller_column_decomposition, modular_difference_expression_derivative⟩ := hbase d₀ (-((c j : ℝ) * x) - M * Q / 2)
  have hj1 : (j : ℝ) + 1 ≤ P := by exact_mod_cast Nat.succ_le_of_lt hj
  have from_membership : (k : ℝ) + 1 ≤ Q := by exact_mod_cast Nat.succ_le_of_lt hk
  have h_m_sq_bound := mul_le_mul_of_nonneg_left hj1 (Nat.cast_nonneg M)
  have hMk := mul_le_mul_of_nonneg_left from_membership (Nat.cast_nonneg M)
  have h_nonneg_product_10 : (0 : ℝ) ≤ M * j := by positivity
  have h_pow_pos_5 : (0 : ℝ) ≤ M * k := by positivity
  have hcj : ((c j : ℤ) : ℝ) = base c₀ (-((M : ℝ) * P) / 2) + M * j := by simp [hc]
  set generator_difference : ℤ := base d₀ (-((c j : ℝ) * x) - M * Q / 2) + M * k with iterated_deriv_eq
  have generator_diff_eq : (generator_difference : ℝ) = base d₀ (-((c j : ℝ) * x) - M * Q / 2) + M * k := by simp [iterated_deriv_eq]
  have h_sqrt_sq_eq : ((c j : ℝ)) ^ 2 ≤ ((M : ℝ) * P / 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have h_sq_le_mq_bound : ((c j : ℝ) * x + generator_difference) ^ 2 ≤ ((M : ℝ) * Q / 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have hnorm : ‖((c j : ℤ) : ℂ) * (τ : ℂ) + ((generator_difference : ℤ) : ℂ)‖ ^ 2 =
      ((c j : ℝ) * y) ^ 2 + ((c j : ℝ) * x + generator_difference) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hx, hy]
    ring
  show ‖((c j : ℤ) : ℂ) * (τ : ℂ) + ((generator_difference : ℤ) : ℂ)‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * y
  rw [hnorm]
  have h1 : ((c j : ℝ) * y) ^ 2 ≤ 4 * (M : ℝ) ^ 3 * y :=
    calc ((c j : ℝ) * y) ^ 2 = (c j : ℝ) ^ 2 * y ^ 2 := by ring
      _ ≤ ((M : ℝ) * P / 2) ^ 2 * y ^ 2 := by gcongr
      _ = (M : ℝ) ^ 2 / 4 * ((P : ℝ) ^ 2 * y) * y := by ring
      _ ≤ (M : ℝ) ^ 2 / 4 * (16 * M) * y := by gcongr
      _ = 4 * (M : ℝ) ^ 3 * y := by ring
  have h2 : ((c j : ℝ) * x + generator_difference) ^ 2 ≤ 4 * (M : ℝ) ^ 3 * y :=
    calc ((c j : ℝ) * x + generator_difference) ^ 2 ≤ ((M : ℝ) * Q / 2) ^ 2 := h_sq_le_mq_bound
      _ = (M : ℝ) ^ 2 / 4 * (Q : ℝ) ^ 2 := by ring
      _ ≤ (M : ℝ) ^ 2 / 4 * (16 * M * y) := by gcongr
      _ = 4 * (M : ℝ) ^ 3 * y := by ring
  linarith

end valuation_height_bounds_4
