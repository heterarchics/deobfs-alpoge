module

public import Proofs.sieve_weight_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma quadratic_form_zero_at_zero_valuation_height_bounds_5_2
    (embed_extended_into_augmented : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := embed_extended_into_augmented 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma quadratic_form_three_variable_identity
    (embed_extended_into_augmented : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := embed_extended_into_augmented (x + y) z
  have two_pow_le_ack_three := embed_extended_into_augmented (x + z) y
  have pow_four_le_two_pow := embed_extended_into_augmented x (y - z)
  have primrec2_const_second := embed_extended_into_augmented y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at two_pow_le_ack_three
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at pow_four_le_two_pow
  linarith

private lemma quadratic_form_linear_combination_shift
    (embed_extended_into_augmented : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := quadratic_form_three_variable_identity embed_extended_into_augmented x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma quadratic_form_bilinear_expansion
    (embed_extended_into_augmented : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := quadratic_form_zero_at_zero_valuation_height_bounds_5_2 embed_extended_into_augmented
  have main_implication_2 := embed_extended_into_augmented (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at main_implication_2
  have e1 := quadratic_form_linear_combination_shift embed_extended_into_augmented v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := quadratic_form_linear_combination_shift embed_extended_into_augmented v P (P i)
    rw [add_comm (P i)]
    linarith
  have vec_dot_prop : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have half_r_s_eq : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [half_r_s_eq]
  linarith

end Pairing

private lemma product_lower_bound_by_min_valuation_height_bounds_5 {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma nonzero_combination_not_torsion {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (boolean_component_weight : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have house_zero_eq_zero_house_function_and_theta_polynomials := Fintype.linearIndependent_iff.mp hP _ hsum
  refine boolean_component_weight (funext fun i => ?_)
  rcases mul_eq_zero.mp (house_zero_eq_zero_house_function_and_theta_polynomials i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma one_le_two_times_log_two : (1 : ℝ) ≤ 2 * log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem level_free_point_reduction_main : level_free_point_reduction_from_hypotheses := by
  intro d s height_bounds_all embed_extended_into_augmented h_bound_24 h_hermitian_conj_mul k
  obtain ⟨hc, hl⟩ := h_bound_24
  set c : ℝ := 1 / (d : ℝ) with h_c_def_3
  have hd : (0 : ℝ) < d := by
    rcases (d.cast_nonneg : (0 : ℝ) ≤ d).lt_or_eq with h | h
    · exact h
    · rw [h_c_def_3, ← h, div_zero] at hc
      exact absurd hc (lt_irrefl 0)
  have hcd : c * d = 1 := by rw [h_c_def_3]; field_simp
  have hμ₀ : 0 < c * log 2 := mul_pos hc (log_pos one_lt_two)
  intro W hΔ exists_orthogonal_nilpotent_element P hP
  obtain ⟨A₀, B₀, e, hdisc, h_main_bound_2, -, h_log_height_sum⟩ := height_bounds_all W hΔ exists_orthogonal_nilpotent_element
  have h_forall_xy : ∀ x y,
      naive_height_limit (W.baseChange ℚ) (x + y) + naive_height_limit (W.baseChange ℚ) (x - y) =
      2 * naive_height_limit (W.baseChange ℚ) x + 2 * naive_height_limit (W.baseChange ℚ) y := by
    intro x y
    simp only [h_log_height_sum, map_add, map_sub]
    exact embed_extended_into_augmented A₀ B₀ hdisc (e x) (e y)
  have hsize : log 2 ≤ log_height_bound_valuation_height_bounds_5_3 A₀ B₀ := by
    unfold log_height_bound_valuation_height_bounds_5_3
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c * log 2 ≤ c * log_height_bound_valuation_height_bounds_5_3 A₀ B₀ := mul_le_mul_of_nonneg_left hsize hc.le
  have nonzero_v_property : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * log_height_bound_valuation_height_bounds_5_3 A₀ B₀ ≤ naive_height_limit (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v boolean_component_weight
    rw [h_log_height_sum]
    refine hl A₀ B₀ hdisc h_main_bound_2 _ fun ht => nonzero_combination_not_torsion hP boolean_component_weight ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let homogeneous_approximation : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (naive_height_limit (W.baseChange ℚ) (P i + P j) - naive_height_limit (W.baseChange ℚ) (P i) -
      naive_height_limit (W.baseChange ℚ) (P j)) / 2
  have group_convolution_form : ∀ v : Fin k → ℤ, ∑ i, ∑ j, homogeneous_approximation i j * (v i : ℝ) * (v j : ℝ) =
      naive_height_limit (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [quadratic_form_bilinear_expansion h_forall_xy v P]
    rfl
  have hsymm : homogeneous_approximation.IsSymm := by
    ext i j
    simp only [homogeneous_approximation, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := h_hermitian_conj_mul k homogeneous_approximation (c * log_height_bound_valuation_height_bounds_5_3 A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v boolean_component_weight => (nonzero_v_property v boolean_component_weight).trans_eq (group_convolution_form v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have height_bound_bilinear : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c * log_height_bound_valuation_height_bounds_5_3 A₀ B₀ ≤ naive_height_limit (W.baseChange ℚ) (Q l) :=
    fun l => nonzero_v_property _ (height_bound_bilinear l)
  have H_product_rule : ∀ l, naive_height_limit (W.baseChange ℚ) (Q l) * (c * log_height_bound_valuation_height_bounds_5_3 A₀ B₀) ^ (k - 1) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * homogeneous_approximation.det := by
    intro l
    refine (product_lower_bound_by_min_valuation_height_bounds_5 (fun m => naive_height_limit (W.baseChange ℚ) (Q m))
      (hμ₀.trans_le hμ).le hQ l).trans ?_
    exact (Finset.prod_congr rfl fun m _ => (group_convolution_form _).symm).trans_le hU
  have h_rk_apply : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have hinv : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hinv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [h_rk_apply i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hreg : height_pairing_determinant (W.baseChange ℚ) P = homogeneous_approximation.det := rfl
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ naive_height_limit (W.baseChange ℚ) (Q l) := (hμ₀.trans_le hμ).le.trans (hQ l)
    have reduce_polynomial_identity_to_S : naive_height_limit (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * homogeneous_approximation.det :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ₀.le hμ _) height_bound_with_discriminant_height_and_lattice_definitions).trans (H_product_rule l)
    have det_bound_divisibility : 0 ≤ homogeneous_approximation.det := by
      have h_t_pow : (0 : ℝ) < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) := by positivity
      have := (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (pow_pos hμ₀ (k - 1)).le).trans reduce_polynomial_identity_to_S
      exact nonneg_of_mul_nonneg_right (by linarith) h_t_pow
    have house_pow_le_pow_house : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ 2 ^ (k * (k - 1) / 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have : c * log 2 * (2 * d) = 2 * log 2 := by
        calc c * log 2 * (2 * d) = (c * d) * (2 * log 2) := by ring
          _ = 2 * log 2 := by rw [hcd, one_mul]
      rw [this]
      exact one_le_two_times_log_two
    rw [hreg]
    simp only [power_factor]
    push_cast
    calc naive_height_limit (W.baseChange ℚ) (Q l)
        ≤ naive_height_limit (W.baseChange ℚ) (Q l) * ((c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1)) :=
          le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions house_one_le_one_house_function_and_theta_polynomials
      _ = naive_height_limit (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
          ring
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * homogeneous_approximation.det * (2 * d) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right reduce_polynomial_identity_to_S (by positivity)
      _ ≤ 2 ^ (k * (k - 1) / 2) * homogeneous_approximation.det * (2 * d) ^ (k - 1) := by
          gcongr
      _ = 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1) * homogeneous_approximation.det := by ring

end valuation_height_bounds_4
