import Proofs.symm_matrix_units

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.matrix_entry_bounds_2
open Matrix theta_series_lie_algebra theta_series_lie_algebra.lie_algebra_height_and_submodule matrix_quadratic_form_bounds
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (automorphic_data_structure_automorphic_equivariance_bounds)

theorem hypothesis_implies_conclusion_matrix_entry_bounds (hA : theta_series_lie_algebra.lie_algebra_height_and_submodule.matrix_lattice_approximation_existence) : theta_series_lie_algebra.lie_algebra_height_and_submodule.main_rank_bound := by
  intro g r
  obtain ⟨combined_param, hermitian_matrix_eq⟩ := hA (Fin r) (Fin r)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (fin_g_coproduct g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * combined_param) * combined_param + k₁ * combined_param := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have h_x1_ge_one : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : theta_series_lie_algebra.is_product_function g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = commutator_form_matrix B B') ∨
      ∃ i j, a = sc_from_ack i j}
  have h_regulator_bound : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have left_kernel_of_one_minus_eps : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := all_ones_entry_bounded
      have h1 := matrix_product_entry_bound_matrix_entry_bounds (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (matrix_product_entry_bound_matrix_entry_bounds B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) left_kernel_of_one_minus_eps) hB i j
      have h2 := matrix_product_entry_bound_matrix_entry_bounds (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (matrix_product_entry_bound_matrix_entry_bounds Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) left_kernel_of_one_minus_eps) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, commutator_form_matrix, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact antisym_unit_entry_bounded i' j' i j (by exact_mod_cast h_x1_ge_one)
  obtain ⟨-, -, W, -, -, -, h_key_estimate, hW, -, -⟩ := hermitian_matrix_eq X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨h_regulator_bound a ha, 1, 0, one_pos, h_x1_ge_one, by simp⟩
  have h_vanishing_ext : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → is_orthogonal_family χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (sc_from_ack i j) (Or.inr ⟨i, j, rfl⟩)
      rw [antisym_unit_contraction_gives_difference] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : theta_series_lie_algebra.is_product_function g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : theta_series_lie_algebra.is_product_function g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * make_tuple w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← commutator_form_cast_compat, int_symm_trace_product_cast _ hsym]
      have h := hχ' (commutator_form_matrix B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => trace_orthogonality_span _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, h_deformation⟩ := height_bind_le W h_key_estimate
  have all_chars_symmetric : ∀ l, (χ l).IsSymm := fun l => (h_vanishing_ext _ (hχ l).1).1
  have x1_pow_le_x_pow : (X₁ + 2) ^ combined_param ≤ (X + 2) ^ (k₁ * combined_param) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ combined_param
    rw [hX₁, hk₁]; exact nat_plus_one_le_pow_of_two_le m₀ X
  refine ⟨χ, fun l => ⟨h_vanishing_ext _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ combined_param ≤ (X + 2) ^ c :=
      x1_pow_le_x_pow.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ combined_param : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn h_sep hs hXY hsY polynomial_evaluation_main_result
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ combined_param := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have h_x2_ge_one : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have h_leq_2 : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = sc_from_ack i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := bound_linear_combination_matrix_entry b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact antisym_unit_entry_bounded i' j' i j (by exact_mod_cast h_x2_ge_one)
  have h_house_bound_13 : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, ramification_idx_eq, h_remainder_9⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have h_e_le_y : e ≤ Y := by exact_mod_cast ramification_idx_eq
        calc e * n ≤ Y * Y := Nat.mul_le_mul h_e_le_y h_sep
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun h_remainder_9 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [inner_product_linear_combination_swap, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [int_symm_trace_product_cast _ (all_chars_symmetric l)]
        ring
    · exact ⟨1, 0, one_pos, h_x2_ge_one, by rw [antisym_unit_contraction_gives_difference, symm_matrix_entry_swap hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, h_q_bound_4, hL, log_height_upper_bound_height_bounds_and_monotonicity, hK⟩ := hermitian_matrix_eq X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast h_leq_2)) (fun A hA => ⟨hS A hA, h_house_bound_13 A hA⟩)
  have h_power_inequality : (X₂ + 2) ^ combined_param ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have h_card_bijection : N₁ ≤ (Y + 2) ^ (k₁ * combined_param) := by
      rw [hN₁]; exact x1_pow_le_x_pow.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * combined_param) := by
      rw [pow_add, hX₂]
      exact (pow_le_pow_bound (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl h_card_bijection)
    calc (X₂ + 2) ^ combined_param ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * combined_param)) ^ combined_param := Nat.pow_le_pow_left h1 combined_param
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * combined_param) * combined_param) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have zero_character_bounded_denominator : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h_symm_x : ∀ i j, z j i = z i j := by
    intro i j
    have h := log_height_upper_bound_height_bounds_and_monotonicity (sc_from_ack i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (antisym_unit_contraction_gives_difference (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [symm_matrix_entry_swap hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' zero_character_bounded_denominator] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans h_power_inequality, fun i j => (hzb i j).trans (by exact_mod_cast h_power_inequality),
    bound_matrix_monotone h_q_bound_4 h_power_inequality, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [scale_integer_matrix, Matrix.smul_apply, Matrix.map_apply, h_symm_x i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (sc_from_ack i j) (Or.inr ⟨i, j, rfl⟩)
      rw [antisym_unit_contraction_gives_difference] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [inner_product_linear_combination_swap]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← int_symm_trace_product_cast _ (all_chars_symmetric l), (h_vanishing_ext _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [antisym_unit_contraction_gives_difference, symm_matrix_entry_swap (bracket_is_symmetric w w') i j, sub_self]
  · have matrix_eq_entrywise : ∀ i j, (s + real_cast_bound_at_level (map_to_real_x (scale_integer_matrix q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [real_cast_bound_at_level, map_to_real_x, scale_integer_matrix, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [matrix_eq_entrywise]
    exact log_height_upper_bound_height_bounds_and_monotonicity a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← commutator_form_cast_compat, int_symm_trace_product_cast _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [antisym_unit_contraction_gives_difference]; simp only [Matrix.map_apply]; rw [symm_matrix_entry_swap hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h_deformation hW')
    obtain ⟨N, hN, m, hm⟩ := rational_finite_set_common_denominator t
    have chi_sum_eq : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have h_p_divides : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [chi_sum_eq i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => int_symm_trace_product_cast _ (all_chars_symmetric l) s
      simp only [e1]
      rw [← inner_product_linear_combination_swap m χ s, ← hβ, int_symm_trace_product_cast _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_p_divides ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := polynomial_evaluation_main_result m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, ramification_idx_eq, h_remainder_9⟩ := hx
          rw [← inner_product_linear_combination_swap x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, ramification_idx_eq, h_remainder_9⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← inner_product_linear_combination_swap m χ S'] at hz
    simp only [h_p_divides ℚ] at hz
    rw [int_symm_trace_product_cast _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
