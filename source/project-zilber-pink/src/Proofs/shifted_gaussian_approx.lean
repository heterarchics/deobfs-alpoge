import Proofs.gaussian_approximation_symmetry
import Proofs.exponential_series_analytic

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.E
open matrix_quadratic_form_bounds Matrix Complex Filter Topology approximation_growth_bounds.P Finset
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g : ℕ} {v : upper_triangle_function g}

def ceil_t_pow (L : ℝ) (a : Fin g → ℝ) (n : Fin g → ℤ) (i j : Fin g) : ℝ := (a i + L * n i) * (a j + L * n j) - a i * a j

theorem mem_open_map_mul (boolean_component_weight : v ∈ divisibility_structure g) {L : ℝ} (hL : (q_nonneg g : ℝ) ^ 4 ≤ L) {a : Fin g → ℝ} (ha : ∀ j, |a j| ≤ 3) (n : Fin g → ℤ) :
    ∃ Z : ℝ, (n ≠ 0 → L ≤ Z) ∧ ∑ i, |(n i : ℝ)| ≤ Z ∧ (∀ j, L * |(n j : ℝ)| * tail_2 v j j ^ 2 ≤ Z ^ 3) ∧
      13 * Z ≤ ∑ i, ∑ j, ceil_t_pow L a n i j * tail_2 v i j ∧ ∀ i j, q_nonneg g ^ 2 * |ceil_t_pow L a n i j| ≤ L ^ 2 * Z ∧
        q_nonneg g ^ 2 * (|ceil_t_pow L a n i j| * min (tail_2 v i i) (tail_2 v j j) ^ 2) ≤ Z ^ 5 := by
  obtain ⟨nu_nonzero_parabolic, h_intro_assumption_4⟩ := o_real_lower_bounds g
  have yp := diagonal_entry_positive boolean_component_weight
  have Y_sum_component : ∀ i j, tail_2 v i j = tail_2 v j i := fun i j => congrArg im (sym_symm_analysis_matrix_tools v i j)
  have hq : ∑ i, tail_2 v i i * (n i : ℝ) ^ 2 ≤ q_nonneg g * ∑ i, (n i : ℝ) * ∑ j, tail_2 v i j * n j := by
    by_cases h : (fun i => (n i : ℝ)) = 0
    · simp [show ∀ i, (n i : ℝ) = 0 from congrFun h]
    · exact (boolean_component_weight.2.2.1 _ h).le
  obtain ⟨h1, h2, -⟩ := boolean_component_weight
  generalize (q_nonneg g : ℝ) = ν at *
  generalize tail_2 v = y at *
  have h_sq_bound_4 : 65536 * ν ≤ ν ^ 2 := by nlinarith
  have seven_nu_sq_le_l : 7 * ν ^ 2 ≤ L := le_trans (by nlinarith) hL
  have L1 : 1 ≤ L := by linarith
  have n1 : ∀ i, |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := fun i => by
    have := Int.le_self_sq |n i|
    rw [sq_abs] at this
    exact_mod_cast this
  have shift_two : ∀ i, (n i : ℝ) ^ 2 ≤ ν * y i i * (n i : ℝ) ^ 2 := fun i => le_mul_of_one_le_left (sq_nonneg _) (h1 i).le
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ν * y i i * (n i : ℝ) ^ 2 := ⟨_, rfl⟩
  have degree_triple : ∀ i, ν * y i i * (n i : ℝ) ^ 2 ≤ S := fun i =>
    hS ▸ single_le_sum (fun i _ => (sq_nonneg _).trans (shift_two i)) (mem_univ i)
  have square_cubic_bound : ∑ i, |(n i : ℝ)| ≤ S := hS ▸ sum_le_sum fun i _ => (n1 i).trans (shift_two i)
  have S0 : 0 ≤ S := (sum_nonneg fun _ _ => abs_nonneg _).trans square_cubic_bound
  have degree_bound_from_log_prime : S ≤ L * S := le_mul_of_one_le_left S0 L1
  have triple_product_cubic_bound : ∀ i, n i ≠ 0 → L ≤ L * S ∧ y i i ≤ L * S := fun i h => by
    have : (1 : ℝ) ≤ (n i : ℝ) ^ 2 := le_trans (by exact_mod_cast Int.one_le_abs h) (n1 i)
    have b := (le_mul_of_one_le_right (by linarith [h1 i]) this).trans (degree_triple i)
    exact ⟨le_mul_of_one_le_right (by linarith) ((h1 i).le.trans b), by nlinarith [yp i]⟩
  have product_bound_cubic_analytic_iteration_bounds : ∀ i, |(n i : ℝ)| ≤ S := fun i => ((n1 i).trans (shift_two i)).trans (degree_triple i)
  have c1 : ∀ i j, |a i * n j| ≤ 3 * (n j : ℝ) ^ 2 := fun i j =>
    (abs_mul _ _).le.trans (mul_le_mul (ha i) (n1 j) (abs_nonneg _) (by norm_num))
  have matrix_right_inverse : ∀ i j, ν ^ 2 * |ceil_t_pow L a n i j| ≤ L ^ 2 * (L * S) := fun i j => by
    have bound_iterated := (shift_two i).trans (degree_triple i)
    have k_leq_R_bound := (shift_two j).trans (degree_triple j)
    have card_le_two_pow_T : |(n i : ℝ) * n j| ≤ S := abs_le.2 ⟨by nlinarith [sq_nonneg ((n i : ℝ) + n j)],
      by nlinarith [sq_nonneg ((n i : ℝ) - n j)]⟩
    have block_matrix_assembly : |L * ((n i : ℝ) * n j) + a i * n j + a j * n i| ≤ 7 * (L * S) := (abs_add_three _ _ _).trans (by
      rw [abs_mul L, abs_of_nonneg (by linarith : 0 ≤ L)]
      linarith [c1 i j, c1 j i, mul_le_mul_of_nonneg_left card_le_two_pow_T (by linarith : 0 ≤ L)])
    rw [show ceil_t_pow L a n i j = L * (L * ((n i : ℝ) * n j) + a i * n j + a j * n i) by unfold ceil_t_pow; ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ L)]
    calc _ ≤ ν ^ 2 * (L * (7 * (L * S))) := by gcongr
      _ = 7 * ν ^ 2 * (L * (L * S)) := by ring
      _ ≤ L * (L * (L * S)) := by gcongr
      _ = _ := by ring
  refine ⟨L * S, fun h => (Function.ne_iff.1 h).elim fun i h => (triple_product_cubic_bound i h).1, square_cubic_bound.trans degree_bound_from_log_prime, fun j => ?_, ?_,
    fun i j => ⟨matrix_right_inverse i j, ?_⟩⟩
  · by_cases h : n j = 0
    · simp only [h, Int.cast_zero, abs_zero, mul_zero, zero_mul]; positivity
    · rw [pow_succ' _ 2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (product_bound_cubic_analytic_iteration_bounds j) (by linarith)) (pow_le_pow_left₀ (yp j).le (triple_product_cubic_bound j h).2 2)
        (sq_nonneg _) (by positivity)
  · have c2 : ∀ i j, -(3 * (ν * y j j * (n j : ℝ) ^ 2)) ≤ a i * n j * y j i := fun i j => neg_le_of_abs_le
      ((abs_mul _ _).le.trans ((mul_le_mul (c1 i j) (h2 j i).le (abs_nonneg _) (by positivity)).trans_eq (by ring)))
    obtain ⟨s, c2, hs⟩ : ∃ s : Fin g → ℝ, (∀ i j, -(3 * s j) ≤ a i * n j * y j i) ∧ ∑ i, s i = S := ⟨_, c2, hS.symm⟩
    refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum (f := fun j => L * (L * (n i * (y i j * n j)) -
      3 * s j - 3 * s i)) fun j _ => ?_)
    · simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
      simp only [mul_assoc, ← mul_sum] at hS
      generalize ∑ i, (n i : ℝ) * ∑ j, y i j * n j = Q at *
      have q_bracket_bound : S ≤ ν ^ 2 * Q := hS ▸ (mul_le_mul_of_nonneg_left hq (by linarith)).trans_eq (by ring)
      have pm_identity : 0 ≤ Q := nonneg_of_mul_nonneg_right (S0.trans q_bracket_bound) (by positivity)
      have ev_negation_identity : ν ^ 2 * S ≤ L * Q := (mul_le_mul_of_nonneg_left q_bracket_bound (sq_nonneg ν)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hL pm_identity))
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right h_sq_bound_4 S0, mul_le_mul_of_nonneg_right h_intro_assumption_4 S0, mul_le_mul_of_nonneg_right nu_nonzero_parabolic S0]
    · rw [show ceil_t_pow L a n i j * y i j = L * (L * (n i * (y i j * n j)) + a i * n j * y i j + a j * n i * y i j) by
        unfold ceil_t_pow; ring]
      exact mul_le_mul_of_nonneg_left (by linarith [Y_sum_component i j ▸ c2 i j, c2 j i]) (by linarith)
  · by_cases h : n i = 0 ∧ n j = 0
    · simp only [ceil_t_pow, h.1, h.2, Int.cast_zero, mul_zero, add_zero, sub_self, abs_zero, zero_mul]; positivity
    obtain ⟨bound_iterated, k_leq_R_bound⟩ : L ≤ L * S ∧ min (y i i) (y j j) ≤ L * S := (not_and_or.1 h).elim
      (fun h => (triple_product_cubic_bound i h).imp_right (min_le_left _ _).trans) fun h => (triple_product_cubic_bound j h).imp_right (min_le_right _ _).trans
    have card_le_two_pow_T := (lt_min (yp i) (yp j)).le
    calc _ = ν ^ 2 * |ceil_t_pow L a n i j| * min (y i i) (y j j) ^ 2 := by ring
      _ ≤ L ^ 2 * (L * S) * (L * S) ^ 2 := mul_le_mul (matrix_right_inverse i j) (pow_le_pow_left₀ card_le_two_pow_T k_leq_R_bound 2) (sq_nonneg _) (by positivity)
      _ ≤ (L * S) ^ 2 * (L * S) * (L * S) ^ 2 := by gcongr
      _ = _ := by ring

theorem to_transfer_data (g : ℕ) : ∃ (Φ : (Fin g → ℤ) → ℝ) (s : ℝ), HasSum Φ s ∧ s ≤ 4 ^ g ∧
    ∀ n, (Real.exp (∑ i, |(n i : ℝ)|))⁻¹ ≤ Φ n := by
  classical
  have h : HasSum (fun k : ℤ => (1 / 2 : ℝ) ^ k.natAbs) (2 + 2 * (1 / 2)) :=
    HasSum.of_nat_of_neg_add_one hasSum_geometric_two (hasSum_geometric_two.mul_right (1 / 2))
  have p : ∀ n : Fin g → ℤ, 0 ≤ ∏ i, (1 / 2 : ℝ) ^ (n i).natAbs := fun n => by positivity
  have b : ∀ s : Finset (Fin g → ℤ), ∑ n ∈ s, ∏ i, (1 / 2 : ℝ) ^ (n i).natAbs ≤ 4 ^ g := fun s =>
    (sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
      (fun n hn => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hn) fun n _ _ => p n).trans
      ((prod_univ_sum _ fun _ (k : ℤ) => (1 / 2 : ℝ) ^ k.natAbs).ge.trans ((Finset.prod_le_prod₀ (g := fun _ => 4)
        (fun _ _ => by positivity) fun _ _ => (sum_le_hasSum _ (fun _ _ => by positivity) h).trans (by norm_num)).trans_eq
          (by simp)))
  refine ⟨_, _, (summable_of_sum_le p b).hasSum, Real.tsum_le_of_sum_le p b, fun n => ?_⟩
  rw [Real.exp_sum, ← prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Real.exp_one_pow, ← inv_pow, one_div]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])) _

theorem prod_norm_bound_gaussian_approximation {f : Fin g → ℂ} {w : Fin g → ℝ} {E : ℝ} (h : ∀ j, ‖f j‖ ≤ w j * E) (l : List (Fin g)) :
    ‖(l.map f).prod‖ ≤ (l.map w).prod * E ^ l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact (norm_mul_le_of_le (h j) ih).trans_eq (by ring)

theorem shifted_gaussian_approximation_result_gaussian_approximation : p_henselian_ring_conditions := by
  intro g Λ a b l hΛ ha hl v boolean_component_weight
  classical
  obtain ⟨nu_nonzero_parabolic, h_intro_assumption_4⟩ := o_real_lower_bounds g
  have hL : (q_nonneg g : ℝ) ^ 4 ≤ Λ := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans
    (show (q_nonneg g : ℝ) ^ 16 ≤ Λ by exact_mod_cast (o_lower_and_upper_bounds g).2.2.2.trans hΛ)
  have L2 : 2 * (q_nonneg g : ℝ) ≤ Λ := le_trans (by nlinarith) ((pow_le_pow_right₀ (by linarith) (show 2 ≤ 4 by norm_num)).trans hL)
  have h_zero_smul : (0 : ℝ) < Λ := by linarith
  choose p hp _ using sym_pair_exists_with_min_property (g := g)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin g → ℤ) → upper_triangle_function g →L[ℂ] ℂ, ∀ n u, ℓ n u = Real.pi * I * ∑ i, ∑ j, ceil_t_pow Λ a n i j * sym u i j :=
    ⟨fun n => (Real.pi * I : ℂ) • ∑ i, ∑ j, (ceil_t_pow Λ a n i j : ℂ) • ContinuousLinearMap.proj (p i j),
      fun n u => by simp [fun i j => (hp i j u).1]⟩
  obtain ⟨c, hc⟩ : ∃ c : (Fin g → ℤ) → ℂ, ∀ n, c n = (l.map fun j => (Λ * n j : ℂ)).prod *
    exp ((2 * Real.pi * ∑ j, Λ * n j * b j : ℝ) * I) := ⟨_, fun _ => rfl⟩
  have e : ∀ u, submatrix_2 Λ a b (fun u => (l.map fun j => u j - a j).prod) u / ex ((fun j => (a j : ℂ)) ⬝ᵥ sym u *ᵥ
      (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) = ∑' n, c n * exp (ℓ n u) := fun u => by
    rw [submatrix_2, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    have e1 : (fun j => (a j + Λ * n j : ℂ)) ⬝ᵥ sym u *ᵥ (fun j => (a j + Λ * n j : ℂ)) -
        (fun j => (a j : ℂ)) ⬝ᵥ sym u *ᵥ (fun j => (a j : ℂ)) = ∑ i, ∑ j, ceil_t_pow Λ a n i j * sym u i j := by
      simp only [dotProduct, mulVec, mul_sum, ← sum_sub_distrib, ceil_t_pow]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by push_cast; ring
    have e2 : (fun j => (a j + Λ * n j : ℂ)) ⬝ᵥ (fun j => (b j : ℂ)) = ∑ j, (a j : ℂ) * b j + ∑ j, (Λ * n j * b j : ℂ) := by
      simp only [dotProduct, add_mul, sum_add_distrib]
    simp only [add_sub_cancel_left, ex, hc, hℓ]
    rw [mul_div_assoc, ← Complex.exp_sub, mul_assoc (List.prod _), ← Complex.exp_add, ← e1, e2]
    congr 2
    push_cast
    ring
  simp only [e]
  have vanishing_propagation : 0 ≤ (l.map fun j => (tail_2 v j j ^ 2)⁻¹).prod := List.prod_nonneg (by
    simp only [List.forall_mem_map]; intros; positivity)
  obtain ⟨Φ, s, hΦ, hs, hn⟩ := to_transfer_data g
  have coordinate_cell : ∀ n u (t : ℝ), 0 ≤ t → (∀ i j, q_nonneg g ^ 2 * (|ceil_t_pow Λ a n i j| * ‖sym u i j‖) ≤ t) → ‖ℓ n u‖ ≤ t := fun n u t t0 h => by
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine (mul_le_mul Real.pi_le_four (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le (n := fun _ => t / q_nonneg g ^ 2) _
      fun j _ => (le_div_iff₀' (by positivity)).2 (by rw [norm_mul, norm_real]; exact h i j)) (norm_nonneg _)
      (by norm_num)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_div_assoc, div_le_iff₀' (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by positivity) h_intro_assumption_4 2]) t0
  have T : ∀ n, ∃ E, 1 ≤ E ∧ Real.exp ((Λ ^ 2 : ℝ)⁻¹ * ‖ℓ n‖) ≤ E ∧ (∀ Δ, ‖ℓ n Δ‖ ≤ E * perturbation_weight v Δ) ∧ ∀ t : ℝ, 0 ≤ t → (n = 0 → t = 0) →
      t ≤ Λ → ‖c n‖ * Real.exp (ℓ n v).re * E ≤ (l.map fun j => (tail_2 v j j ^ 2)⁻¹).prod * (Real.exp t)⁻¹ * Φ n := fun n => by
    obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound⟩ := mem_open_map_mul boolean_component_weight hL ha n
    have edge_valuation_dichotomy : 0 ≤ Z := (sum_nonneg fun _ _ => abs_nonneg _).trans total_scale
    have A_succ2_E1 := Real.one_le_exp edge_valuation_dichotomy
    have E2 : Z ≤ Real.exp Z := by linarith [Real.add_one_le_exp Z]
    refine ⟨Real.exp Z ^ 5, one_le_pow₀ A_succ2_E1, (Real.exp_le_exp.2 ((inv_mul_le_iff₀ (by positivity)).2
      ((ℓ n).opNorm_le_bound (by positivity) fun u => coordinate_cell n u _ (by positivity) fun i j => (mul_assoc _ _ _).ge.trans
        (mul_le_mul (convexity_bound i j).1 ((hp i j u).1.symm ▸ norm_le_pi_norm u _) (norm_nonneg _) (by positivity))))).trans
      (le_self_pow₀ A_succ2_E1 (by norm_num)), fun Δ => coordinate_cell n Δ _ (mul_nonneg (by positivity) (delta_nonneg_gaussian_approximation v Δ)) fun i j => ?_,
      fun t t0 t1 t2 => ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ((convexity_bound i j).2.trans (pow_le_pow_left₀ edge_valuation_dichotomy E2 5)) (delta_nonneg_gaussian_approximation v Δ))
      rw [mul_assoc, mul_assoc]
      gcongr
      exact sym_eq_v_of_le boolean_component_weight Δ i j
    have u1 : ‖c n‖ ≤ (l.map fun j => (tail_2 v j j ^ 2)⁻¹).prod * (Real.exp Z ^ 3) ^ 2 := by
      rw [hc, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      refine (prod_norm_bound_gaussian_approximation (fun j => (le_inv_mul_iff₀' (pow_pos (diagonal_entry_positive boolean_component_weight j) 2)).2 ?_) l).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ A_succ2_E1) hl) vanishing_propagation)
      rw [norm_mul, norm_natCast, norm_intCast]
      exact (power_p_minus_one_in_closure j).trans (pow_le_pow_left₀ edge_valuation_dichotomy E2 3)
    have double_submodule_via_product : Real.exp (ℓ n v).re ≤ (Real.exp Z ^ 13)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp, hℓ, mul_assoc, re_ofReal_mul, I_mul_re]
      simp only [im_sum, im_ofReal_mul]
      change Real.pi * -∑ i, ∑ j, ceil_t_pow Λ a n i j * tail_2 v i j ≤ -(13 * Z)
      nlinarith [Real.pi_gt_three]
    have triple_product_of_t_minus_one_is_zero : (Real.exp Z)⁻¹ ≤ (Real.exp t)⁻¹ := inv_anti₀ (Real.exp_pos t) (Real.exp_le_exp.2
      (if h : n = 0 then (t1 h).le.trans edge_valuation_dichotomy else t2.trans (integer_matrix_one h)))
    calc _ ≤ (l.map fun j => (tail_2 v j j ^ 2)⁻¹).prod * (Real.exp Z ^ 3) ^ 2 * (Real.exp Z ^ 13)⁻¹ * Real.exp Z ^ 5 := by gcongr
      _ = (l.map fun j => (tail_2 v j j ^ 2)⁻¹).prod * (Real.exp Z)⁻¹ * (Real.exp Z)⁻¹ := by field_simp
      _ ≤ _ := by
        gcongr
        exact (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 total_scale)).trans (hn n)
  choose E t1 t2 sum_bounded_by_next_growth opaque_implication_3 using T
  generalize (l.map fun j => (tail_2 v j j ^ 2)⁻¹).prod = W at *
  have p_adic_prime_nonzero : ∀ u, ℓ 0 u = 0 := fun u => by simp [hℓ, ceil_t_pow]
  have fin : W * (Real.exp Λ)⁻¹ * s ≤ W / Λ := by
    rw [mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (Real.exp_pos _)).2 ((le_mul_inv_iff₀ h_zero_smul).2 ?_)) vanishing_propagation
    have : (4 : ℝ) ^ g ≤ q_nonneg g := by exact_mod_cast (o_lower_and_upper_bounds g).2.1
    nlinarith [Real.quadratic_le_exp_of_nonneg h_zero_smul.le, mul_le_mul_of_nonneg_right (hs.trans this) h_zero_smul.le,
      mul_le_mul_of_nonneg_right L2 h_zero_smul.le]
  have P0 : ∀ n, 0 ≤ W * (Real.exp Λ)⁻¹ * Φ n := fun n => mul_nonneg (by positivity) (le_trans (by positivity) (hn n))
  have twisted_coeval_term : ∀ n, ‖c n * exp (ℓ n v)‖ ≤ ‖c n‖ * Real.exp (ℓ n v).re * E n := fun n => by
    rw [norm_mul, norm_exp]; exact le_mul_of_one_le_right (by positivity) (t1 n)
  have implies_four_properties := fun n => opaque_implication_3 n 0 le_rfl (fun _ => rfl) h_zero_smul.le
  obtain ⟨m1, double_poly_map⟩ := matrix_quadratic_form_bounds.good_uniformization_hypotheses.analytic_sum_exp_series_placeholder _ _ c ℓ v ((Λ ^ 2 : ℝ)⁻¹) (by positivity) (.of_nonneg_of_le (fun _ => by positivity)
    (fun n => le_trans (by rw [Real.exp_add, ← mul_assoc]; gcongr; exact t2 n) (implies_four_properties n)) (hΦ.summable.mul_left _))
  refine ⟨m1.sub analyticAt_const, ?_, fun Δ => ?_⟩
  · rw [(Summable.of_norm_bounded (hΦ.summable.mul_left _) fun n => (twisted_coeval_term n).trans (implies_four_properties n)).tsum_eq_add_tsum_ite 0,
      show c 0 * exp (ℓ 0 v) = if l = [] then 1 else 0 by rw [hc, p_adic_prime_nonzero]; cases l <;> simp, add_sub_cancel_left]
    refine (tsum_of_norm_bounded (hΦ.mul_left _) fun n => ?_).trans fin
    split_ifs with h
    exacts [norm_zero.le.trans (P0 n), (twisted_coeval_term n).trans (opaque_implication_3 n Λ h_zero_smul.le (fun e => absurd e h) le_rfl)]
  · rw [fderiv_sub_const]
    refine ((double_poly_map Δ).norm_le_of_bounded ((hΦ.mul_left _).mul_right (perturbation_weight v Δ)) fun n => ?_).trans
      (mul_le_mul_of_nonneg_right fin (delta_nonneg_gaussian_approximation v Δ))
    by_cases h : n = 0
    · rw [h, p_adic_prime_nonzero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (P0 0) (delta_nonneg_gaussian_approximation v Δ)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (opaque_implication_3 n Λ h_zero_smul.le (fun e => absurd e h) le_rfl) (delta_nonneg_gaussian_approximation v Δ))
      rw [mul_right_comm, norm_mul, norm_mul, norm_exp, mul_assoc _ (E n)]
      exact mul_le_mul_of_nonneg_left (sum_bounded_by_next_growth n Δ) (by positivity)

end approximation_growth_bounds.E
