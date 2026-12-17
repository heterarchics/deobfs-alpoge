module
public import Proofs.sl2z_modular_form_bounds
public import Proofs.bilinear_form_orthogonal
public import Proofs.eisenstein_theta_modular


@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p} {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → teichmuller_ring p}
  {m : subgroup_type p → Fin r → Fin r → teichmuller_ring p} {R : subgroup_type p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {U W : Sub p} {i y : ℕ}

theorem whittaker_function_sl2_equivariance (g h : SL(2, ZMod p)) (X : mat2_zmod_p p) (x : ℝ) : wt i y ((g⁻¹).1 * ψ * h.1 : subgroup_type p) X x = wt i y ψ (g.1 * X * (h⁻¹).1) x := by
  have e : X = (g⁻¹).1 * (g.1 * X * (h⁻¹).1) * h.1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc g.1.adjugate, adjugate_mul]
  have a := (g⁻¹).2.trans_ne one_ne_zero
  have b := h.2.trans_ne one_ne_zero
  conv_lhs => rw [e, subgroup_type.select_as_sum, wt, H.mem_image_iff_preimage_mem (U := ψ) a b, H.double_coset_invariant (U := ψ) a b]
  rfl

theorem singular_det_lines_bound (h : (#{A | A ∈ W ∧ A.det = 0} : ℝ) ≤ 2 * p) : #{l | ∃ u ≠ 0, transformed_vector_eisenstein_series_modular_forms 0 l u ∈ W} ≤ 4 := by
  choose! u h1 h2 using fun l (a : l ∈ ({l | ∃ u ≠ 0, transformed_vector_eisenstein_series_modular_forms 0 l u ∈ W} : Finset _)) => (mem_filter.1 a).2
  have := card_le_card_of_injOn (s := ({l | ∃ u ≠ 0, transformed_vector_eisenstein_series_modular_forms 0 l u ∈ W} : Finset _) ×ˢ (univ.erase (0 : ZMod p)))
    (t := {A | A ∈ W ∧ A.det = 0}) (fun z => z.2 • transformed_vector_eisenstein_series_modular_forms 0 z.1 (u z.1)) (fun z a => mem_filter.2 ⟨mem_univ _,
      W.smul_mem _ (h2 _ (mem_product.1 a).1), by simp [(rank_one_matrix_construction (h1 _ (mem_product.1 a).1) z.1).1.2]⟩) fun ⟨l, k⟩ a ⟨l', k'⟩ a' e => by
    have s := rank_one_matrix_construction (h1 _ (mem_product.1 a).1) l
    obtain rfl := s.2 l' (u l') fun v b => by
      simpa [smul_mulVec, b, show k ≠ 0 from (mem_erase.1 (mem_product.1 a).2).1] using congrArg (· *ᵥ v) e
    exact Prod.ext rfl (smul_left_injective _ s.1.1 e)
  rw [card_product, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
  have := this.trans (show _ ≤ 2 * p by exact_mod_cast h)
  have p2 := (Fact.out : p.Prime).two_le
  exact Nat.le_of_mul_le_mul_right (this.trans (by omega)) (show 0 < p - 1 by omega)

theorem norm_function_lower_bound (n : Option (ZMod p) → ℕ) : (n none * p ^ 2 - p * ∑ l, (n l : ℝ) : ℝ) ≤ weighted_level_sum n := by
  simp only [weighted_level_sum, mul_sub, sum_sub_distrib, ← sum_mul]
  push_cast
  rw [mul_comm (p : ℝ)]
  gcongr
  exact le_of_eq_of_le (by simp [level_factor, level_matrix]) (single_le_sum (fun _ _ => by positivity) (mem_univ none))

set_option maxHeartbeats 800000 in
theorem whittaker_sum_bound (E : ∀ g : SL(2, ZMod p), exponent_b 0 c (g.1 * ψ) m₀ N₀ = exponent_b 0 c ψ m₀ N₀)
    (H : good_coefficient_system (i, y) N₀ m₀ c F) (parameter_y_at_least_one : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.submodule_predicate_via_naturals (i, y)) :
    exponent_b 0 c ψ m₀ N₀ ≤ (10 ^ 8 * p * N₀ : ℕ) := by
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e1 : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by simp
  have one : ∀ g : SL(2, ZMod p), (exponent_b 0 c ψ m₀ N₀ : ℝ) ≤ 48 * N₀ * ∑ a ∈ Icc 1 m₀, ∑ d ∈ Icc 1 m₀, ∑ b,
      (a : ℝ) * wt i y ψ (g.1 * matrix_entry_valuation_height_bounds_5 a b d) (a * d) + p * N₀ * ∑ l, wt i y ψ (g.1 * transformed_vector_eisenstein_series_modular_forms 0 l ![1, 0]) 0 +
      (p * ∑ l, (ext 0 ψ N₀ l : ℝ) - ext 0 ψ N₀ none * p ^ 2) := fun g => by
    have a := (g⁻¹).2.trans_ne one_ne_zero
    have w : ∀ X x, wt i y ((g⁻¹).1 * ψ : subgroup_type p) X x = wt i y ψ (g.1 * X) x := fun X x => by simpa using whittaker_function_sl2_equivariance (ψ := ψ) g 1 X x
    have h1 := norm_function_lower_bound (card_le_pow_self 0 c ((g⁻¹).1 * ψ))
    have h2 := norm_function_lower_bound (ext 0 ψ N₀)
    have h3 : (0 : ℝ) ≤ p * quadratic_exponent_sum c ((g⁻¹).1 * ψ) m₀ := mul_nonneg (by positivity) (Int.cast_nonneg (mul_nonneg (by norm_num)
      (sum_nonneg fun k hk => (H.coefficient_neg_k_bounds (hψ.left a) (k := (p * k) ^ 2) (pow_pos (Nat.mul_pos (Fact.out : p.Prime).pos
        (mem_Icc.1 hk).1) 2) 0).1)))
    have h4 : ∑ l, (card_le_pow_self 0 c ((g⁻¹).1 * ψ) l : ℝ) = N₀ * ∑ l, wt i y ψ (g.1 * transformed_vector_eisenstein_series_modular_forms 0 l ![1, 0]) 0 := by
      refine (sum_congr rfl fun l _ => ?_).trans (mul_sum _ _ _).symm
      have := (H.2.2 _ (hψ.left a)).2.2.2.2.2.1 _ (rank_one_matrix_construction e1 l).1.2 (rank_one_matrix_construction e1 l).1.1
      rw [← w, ← this, card_le_pow_self, ← Int.cast_natCast, Int.toNat_of_nonneg ((Int.cast_nonneg_iff (R := ℝ)).1
        (this ▸ mul_nonneg (Nat.cast_nonneg _) (wt_nonneg_algebraic_number_theory_minkowski _ _ _ _ _)))]
    have h5 : (weighted_cocycle_sum 0 c ((g⁻¹).1 * ψ) m₀ : ℝ) ≤ 2 * N₀ * ∑ a ∈ Icc 1 m₀, ∑ d ∈ Icc 1 m₀, ∑ b,
        (a : ℝ) * wt i y ψ (g.1 * matrix_entry_valuation_height_bounds_5 a b d) (a * d) := by
      simp only [weighted_cocycle_sum, if_true, mul_sum, mul_left_comm (2 * N₀ : ℝ), ← w]
      push_cast
      gcongr with a' ha d hd b
      exact_mod_cast (H.coefficient_neg_k_bounds (hψ.left a) (Nat.mul_pos (mem_Icc.1 ha).1 (mem_Icc.1 hd).1) (matrix_entry_valuation_height_bounds_5 a' b d)).2
    rw [← E g⁻¹, exponent_b, ext0_invariant_under_left_mult a, weight_additive_eisenstein_series_modular_forms]
    push_cast
    rw [h4] at h1
    linarith [show (0 : ℝ) ≤ card_le_pow_self 0 c ((g⁻¹).1 * ψ) none * p ^ 2 by positivity]
  have all := card_nsmul_le_sum _ _ _ fun g (_ : g ∈ univ) => one g
  simp only [sum_add_distrib, ← mul_sum _ _ (_ * N₀ : ℝ), sum_comm (s := (univ : Finset SL(2, ZMod p)))] at all
  simp only [sum_add_distrib, ← mul_sum (univ : Finset
    SL(2, ZMod p)), sum_ite_singleton_eq_value (U := ψ), mul_add, mul_left_comm _ (y / p ^ (4 - i) : ℝ), ← mul_sum _ _ (y / p ^ (4 - i) : ℝ), mul_zero, neg_zero,
    exp_zero, one_mul, sum_const, card_univ, nsmul_eq_mul] at all
  obtain ⟨β, h_beta, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ : ∃ β : ℝ, 0 ≤ β ∧ ext 0 ψ N₀ none = 10 ^ 6 * N₀ * β ∧ (∀ u ≠ 0, sl2_stabilizer_count ψ (transformed_vector_eisenstein_series_modular_forms 0 none u) ≤
      Fintype.card SL(2, ZMod p) * if i = 2 then β else 1) ∧ ∀ u ≠ 0, sl2_stabilizer_count (matroid_structure_entropy_decomposition_determinant_2 ψ) (transformed_vector_eisenstein_series_modular_forms 0 none u) ≤
      Fintype.card SL(2, ZMod p) * (2 * p ^ (4 - i) / p ^ 2 * β) := by
    rw [ext]
    by_cases k : ∃ u ≠ 0, subgroup_type.submodule_bound_def ψ (transformed_vector_eisenstein_series_modular_forms 0 none u)
    · refine ⟨1, zero_le_one, by rw [if_pos k]; push_cast; ring, fun u _ => by simpa using stabilizer_count_upper_bound _ _, fun u a => le_trans (by simp)
        ((flat_case_split (W := matroid_structure_entropy_decomposition_determinant_2 ψ) (fun _ : Unit => transformed_vector_eisenstein_series_modular_forms 0 none u) (fun _ => (rank_one_matrix_construction a _).1) fun _ _ _ => rfl).trans
        ((mul_le_mul_of_nonneg_right (det_fiber_upper_bound _ _) (by positivity)).trans_eq (by rw [orthogonal_complement_dim ψ, hψ.1]; ring)))⟩
    · have z : ∀ W : Sub p, (∀ X ∈ W, subgroup_type.submodule_bound_def ψ X) → ∀ u ≠ 0, sl2_stabilizer_count W (transformed_vector_eisenstein_series_modular_forms 0 none u) = 0 := fun W a u b => by
        rw [sl2_stabilizer_count, filter_false_of_mem, card_empty, Nat.cast_zero]
        exact fun g _ e => k ⟨_, mt (eq_zero_of_mulVec_eq_zero (g.2.trans_ne one_ne_zero)) b,
          a _ (by simpa only [transformed_vector_eisenstein_series_modular_forms, if_true, mul_vecMulVec] using e)⟩
      refine ⟨0, le_rfl, by simp [if_neg k], fun u a => ?_, fun u a => by simp [z (matroid_structure_entropy_decomposition_determinant_2 ψ) (fun _ => .inl) u a]⟩
      split_ifs with e
      exacts [by simp [z ψ (fun _ b => .inr ⟨hψ.1.trans e, b⟩) u a], by simpa using stabilizer_count_upper_bound _ _]
  have parameter_y_at_least_one : (1 : ℝ) ≤ y := Nat.one_le_cast.2 parameter_y_at_least_one
  have hy : (y : ℝ) ≤ p ^ (4 - i) := by exact_mod_cast hy
  have a1 := triple_sum_bound_sl2_zmod (v := 2 * π / √y) (by positivity) (by positivity) m₀ product_le_exponential
  have a2 := triple_sum_bound_sl2_zmod (v := 2 * π * √y / p ^ 2) (by positivity) (by positivity) m₀ card_le_two_pow_threshold
  have d1 := det_fiber_cardinality_bound 0 (.inr (inverse_unit_in_M hψ).1)
  have d2 := det_fiber_upper_bound (matroid_structure_entropy_decomposition_determinant_2 ψ) 0
  have d3 := fun e => det_fiber_cardinality_bound 0 (.inr ((inverse_unit_in_M hψ).2 e))
  have f := fun W : Sub p => flat_case_split (W := W) _ (fun l => (rank_one_matrix_construction e1 l).1) fun l l' => (rank_one_matrix_construction e1 l').2 l _
  have f1 := (f ψ).trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 d1) (by positivity))
  have f2 := (f (matroid_structure_entropy_decomposition_determinant_2 ψ)).trans (mul_le_mul_of_nonneg_right d2 (by positivity))
  simp only [orthogonal_complement_dim ψ, hψ.1, sl2_stabilizer_count, div_pow, mul_pow _ (√y), sq_sqrt (zero_le_one.trans parameter_y_at_least_one)] at a1 a2 d1 d2 d3 f1 f2
  have hi : i = 3 ∨ i = 2 := hψ.2.imp And.left And.left
  have x : ∑ l, (ext 0 ψ N₀ l : ℝ) ≤ 8 * (10 ^ 6 * N₀) := by
    have : #{l | ∃ u ≠ 0, subgroup_type.submodule_bound_def ψ (transformed_vector_eisenstein_series_modular_forms 0 l u)} ≤ 8 := by
      rcases hi with rfl | rfl
      · exact ((card_le_card (monotone_filter_right _ fun l _ ⟨u, a, b⟩ => ⟨u, a, b.resolve_right fun e =>
          absurd (hψ.1.symm.trans e.1) (by simp)⟩)).trans (singular_det_lines_bound (W := matroid_structure_entropy_decomposition_determinant_2 ψ) (d2.trans (by norm_num; linarith)))).trans (by omega)
      · exact (card_le_card fun l a => let ⟨u, a, b⟩ := (mem_filter.1 a).2; mem_union.2 (b.imp
          (fun b => mem_filter.2 ⟨mem_univ _, u, a, b⟩) fun b => mem_filter.2 ⟨mem_univ _, u, a, b.2⟩)).trans
          ((card_union_le _ _).trans (add_le_add (singular_det_lines_bound (W := matroid_structure_entropy_decomposition_determinant_2 ψ) (le_of_mul_le_mul_right ((d3 rfl).trans_eq (by ring)) (by positivity)))
            (singular_det_lines_bound (W := ψ) (le_of_mul_le_mul_right (d1.trans_eq (by ring)) (by positivity)))))
    simp only [ext, ← Nat.cast_sum, ← sum_filter, sum_const, smul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (by convert this)
  have quaternion_complex_linear_matrix : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  have h_valuation_lt_one : 1 ≤ (2 * π) ^ 2 := one_le_pow₀ (by linarith [pi_gt_three])
  have q := fun n => one_le_pow₀ (n := n) (one_le_two.trans p2)
  replace a1 := a1.trans (show _ ≤ G * (16 * p + 2 * p ^ 2 * β) from (mul_le_mul_of_nonneg_right (show _ ≤ G * p ^ (4 - i) by
    rw [div_div_eq_mul_div]; exact (div_le_self (by positivity) h_valuation_lt_one).trans (by gcongr)) (by positivity)).trans (by
      rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> nlinarith [q 2, q 3, mul_nonneg h_beta ((q 4).trans' zero_le_one)]))
  replace a2 := (mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ y / p ^ (4 - i) by positivity)).trans
    (show _ ≤ G * (14 * p + 4 * p ^ 2 * β) from (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show _ ≤ G * p ^ 4 / y by
      rw [div_div_eq_mul_div, ← pow_mul]; gcongr; exact le_mul_of_one_le_left (by positivity) h_valuation_lt_one) (by positivity)) (by positivity)).trans
      (by rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> nlinarith [q 2]))
  replace f1 := f1.trans (show _ ≤ G * 4 by rcases hi with rfl | rfl <;> field_simp <;> linarith)
  replace f2 := (mul_le_of_le_one_left (sum_nonneg fun _ _ => Nat.cast_nonneg _) (div_le_one_of_le₀ hy (by positivity))).trans
    (f2.trans (show _ ≤ G * 2 by rcases hi with rfl | rfl <;> norm_num <;> field_simp <;> linarith))
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  refine le_of_mul_le_mul_left (all.trans ?_) quaternion_complex_linear_matrix
  have valuation_bound_submodule : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have height_bound_implications : (0 : ℝ) ≤ p * N₀ := by positivity
  rw [exponential_size_bound]
  linarith [mul_le_mul_of_nonneg_left a1 valuation_bound_submodule, mul_le_mul_of_nonneg_left a2 valuation_bound_submodule, mul_le_mul_of_nonneg_left f1 height_bound_implications,
    mul_le_mul_of_nonneg_left f2 height_bound_implications, mul_le_mul_of_nonneg_left x (show 0 ≤ G * p by positivity), mul_nonneg quaternion_complex_linear_matrix.le height_bound_implications,
    show 0 ≤ G * N₀ * β * p ^ 2 by positivity]

end modular_forms_core.E
