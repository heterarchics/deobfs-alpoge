module
public import Proofs.dual_basis_filtration_transfer
import Proofs.approximation_height_bounds_2
import Proofs.valuation_height_table

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField diophantine_approximation_height_bounds Finset
open height_bounds_and_valuations_2

section Main
variable {F : Type} [Field F] [NumberField F]

private theorem height_polynomial_upper_bound {g : ℕ} (hg : 1 ≤ g) {H : ℝ} (hH : 0 ≤ H) :
    height_bound_polynomial g H ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := by
  unfold height_bound_polynomial
  have linear_le_tower := log_two_upper_bound
  rcases Nat.lt_or_ge g 3 with h | h
  · interval_cases g
    · have h4 : Real.log (2 * ((1 : ℕ) : ℝ) + 2) = 2 * Real.log 2 := by
        rw [show (2 * ((1 : ℕ) : ℝ) + 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      norm_num
      nlinarith
    · have reduction_coordinate_height_dichotomy : Real.log (2 * ((2 : ℕ) : ℝ) + 2) ≤ 3 * Real.log 2 := by
        rw [← Real.log_rpow (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      norm_num at reduction_coordinate_height_dichotomy ⊢
      nlinarith
  · have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast h
    have hL : Real.log (2 * (g : ℝ) + 2) ≤ 2 * g + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 2 by linarith)
      linarith
    have l_pos : 0 ≤ Real.log (2 * (g : ℝ) + 2) := Real.log_nonneg (by linarith)
    have house_pow_le_pow_house : ((g : ℝ) + 2) ^ 5 ≤ ((g : ℝ) + 2) ^ (g + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hA : (2 * (g : ℝ) ^ 3 + 2 * g ^ 2 + 2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hB : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hC : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2) ≤
        (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) := by gcongr
    have hpos : (0 : ℝ) ≤ ((g : ℝ) + 2) ^ 5 := by positivity
    nlinarith

private theorem ht_const_poly_coeff_le (c : F) (j : ℕ) : ht ((C c : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C]
  split_ifs
  · exact le_rfl
  · simp [height_nonneg_height_reduction_main_theorem]

private theorem ht_const_mul_Xpow_coeff_le (c : F) (k j : ℕ) :
    ht ((C c * X ^ k : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact le_rfl
  · simp [height_nonneg_height_reduction_main_theorem]

private theorem ht_Xpow_coeff_le_zero (k j : ℕ) : ht ((X ^ k : F[X]).coeff j) ≤ 0 := by
  rw [coeff_X_pow]
  split_ifs <;> simp

private theorem ht_X_sub_C_coeff_le (v : F) (j : ℕ) : ht ((X - C v : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [height_nonneg_height_reduction_main_theorem]

private theorem ht_C_sub_X_coeff_le (v : F) (j : ℕ) : ht ((C v - X : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [height_nonneg_height_reduction_main_theorem]

private theorem ht_le_log_bound {e g : ℕ} (he : e ≤ g) : ht (e : F) ≤ Real.log (g + 1) := by
  have h := ht_int_eq_log_max (F := F) (e : ℤ)
  push_cast at h
  rw [h]
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by positivity)]
  have : (e : ℝ) ≤ g := by exact_mod_cast he
  apply max_le <;> linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

end Main

section Cases
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem auxiliary_measure_estimate {G : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {ι : Type} [Fintype ι]
    {t y : K} (pred_trace : Transcendental F t) {g : ℕ} (hg2 : 2 ≤ g) (hc : Fintype.card ι ≤ g)
    {H Hc : ℝ} (hH : 0 ≤ H) (h_hc_nonneg : 0 ≤ Hc)
    (h_height_bound_6 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1))
    (f : ι → K) (hf : ∀ l, homogeneous_eval_membership_relation F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (h_nonvanishing_4 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (h_e_eq_zero : E ≠ 0) (hE : E.natDegree ≤ 1)
    (span_eps_eq_span_h : ∀ j, ht (E.coeff j) ≤ Hc) :
    homogeneous_eval_membership_relation F t y (G g) (G g * (1 + H)) ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  have h_thousand_le : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have g_pow_bound_2 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast h_thousand_le
  refine condition_monotone_in_parameters (approximation_linear_combination pred_trace (by omega) hH h_hc_nonneg f hf P hP h_nonvanishing_4 E h_e_eq_zero hE span_eps_eq_span_h) ?_ ?_
  · calc (Fintype.card ι + 2) * g + 1 ≤ (g + 2) * g + 1 := by gcongr
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h_thousand_le
  · calc _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := height_bound_inequality_height_bounds_and_valuations_2 hg2 hc hH h_hc_nonneg h_height_bound_6
      _ ≤ G g * (1 + H) := by gcongr

variable {G : ℕ → ℕ} {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
  {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K}

private theorem H_le_cubic_bound (hg : 1 ≤ g) (hH : 0 ≤ H) :
    H ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have l_pos : 0 ≤ Real.log ((g : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) this 3]

private theorem basis_element_measure (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (hS : basis_structure 𝓑 P₀ y g H) (hg2 : 2 ≤ g)
    (a : 𝓑.witt_polynomial_data_index_type) :
    homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.s a) := by
  have hH : 0 ≤ H := height_nonneg_height_bounds_and_valuations_2 hS
  have hk : (a.2 : ℕ) ≤ g := by
    have := a.2.isLt
    have := hS.degree_index_bound a.1
    omega
  have key := auxiliary_measure_estimate hG (ι := Unit) 𝓑.transcendental hg2 (by simp; omega) hH le_rfl
    (le_trans hH (H_le_cubic_bound (by omega) hH)) (fun _ => 𝓑.dual a.1)
    (fun _ => (hS.basis a.1).2)
    (fun _ => X ^ (a.2 : ℕ)) (fun _ => (natDegree_X_pow_le _).trans hk)
    (fun _ j => ht_Xpow_coeff_le_zero _ j) 1 one_ne_zero (by simp)
    (fun j => by rw [coeff_one]; split_ifs <;> simp)
  simpa [witt_polynomial_data.s] using key

private theorem ratio_measure_g1 (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (hS : basis_structure 𝓑 P₀ y 1 H) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type) (a b : Fin (𝓑.m + 1)) :
    homogeneous_eval_membership_relation F 𝓑.t y (G 1) (G 1 * (1 + H)) (dual_basis_coefficient 𝓑 e a b) := by
  have hH : 0 ≤ H := height_nonneg_height_bounds_and_valuations_2 hS
  have hm0 : 𝓑.m = 0 := by have := basis_degree_bound hS; omega
  have quadratic_form_real_part_nonnegativity : Fintype.card 𝓑.witt_polynomial_data_index_type = 0 := basis_empty_when_degree_one hS
  have he0 : e = 0 := by omega
  subst he0
  have h_e_eq_zero : (C ((0 : ℕ) : F) - X : F[X]) ≠ 0 := by
    rw [Nat.cast_zero, map_zero, zero_sub, neg_ne_zero]
    exact X_ne_zero
  have fourier_parity : (C ((0 : ℕ) : F) - X : F[X]).natDegree ≤ 1 := by
    rw [Nat.cast_zero, map_zero, zero_sub, natDegree_neg, natDegree_X]
  have key := approximation_scalar_multiple_quotient 𝓑.transcendental hH le_rfl (hS.basis 0).2
    ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) (C ((0 : ℕ) : F) - X) h_e_eq_zero fourier_parity
    (fun j => (ht_C_sub_X_coeff_le _ j).trans (by simp))
  have hsum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval ((0 : ℕ) : F))) =
      𝓑.dual 0 * algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) :=
    Finset.sum_eq_single 0
      (fun l _ hl => absurd (Fin.ext (by rw [Fin.val_zero]; have := l.isLt; omega)) hl)
      (by simp)
  have heq : dual_basis_coefficient 𝓑 0 a b =
      algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) * 𝓑.dual 0 /
        aeval 𝓑.t (C ((0 : ℕ) : F) - X) := by
    simp only [dual_basis_coefficient]
    rw [hsum, mul_comm]
    simp
  rw [heq]
  have wronskian_valuation_bounds_2 : (1 + 2) ^ (1 + 2) ≤ G 1 := hG.2 1
  refine condition_monotone_in_parameters key (by omega) ?_
  have h_witness_24 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h_log_height_2 : ht ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) ≤ 3 * H + 2 := by
    have := table_entry_height_bound hS 0 b a 0
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, add_zero, Nat.cast_one] at this ⊢
    norm_num at this
    linarith
  have linear_le_tower := log_two_upper_bound
  have h_g_one : (27 : ℝ) ≤ G 1 := by exact_mod_cast wronskian_valuation_bounds_2
  nlinarith

private theorem ratio_measure_general_g (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (hS : basis_structure 𝓑 P₀ y g H) (hg2 : 2 ≤ g) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type) (a b : Fin (𝓑.m + 1)) :
    homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) (dual_basis_coefficient 𝓑 e a b) := by
  have hH : 0 ≤ H := height_nonneg_height_bounds_and_valuations_2 hS
  have hm : 𝓑.m + 1 ≤ g := basis_degree_bound hS
  have hn : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  set L := Real.log ((g : ℝ) + 1) with hL
  have l_pos : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have log_e_le_l : Real.log e ≤ L := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · rw [he0, Nat.cast_zero, Real.log_zero]
      exact l_pos
    · exact Real.log_le_log (by exact_mod_cast he0)
        (by have : (e : ℝ) ≤ g := by exact_mod_cast he.trans hn
            linarith)
  have h_log_two_nonneg : Real.log (2 * g + 1) ≤ 2 * L := by
    have hp : Real.log (((g : ℝ) + 1) ^ 2) = 2 * Real.log ((g : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [hL, ← hp]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h_log_bound_16 : L ≤ Real.log (2 * g + 1) :=
    Real.log_le_log (by positivity) (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have log_nonneg_6 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  set Hc : ℝ := (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) with h_continuous_on
  have t1 : 0 ≤ (2 * (g : ℝ) + 1) * H := mul_nonneg (by positivity) hH
  have t2 : 0 ≤ (g : ℝ) * (2 * g + 1) * Real.log e := mul_nonneg (by positivity) log_nonneg_6
  have h_hc_nonneg : 0 ≤ Hc := by rw [h_continuous_on]; linarith
  have h_height_bound_6 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L := by
    have h_g_ge_two : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    have h1 : (2 * (g : ℝ) + 1) * H ≤ 2 * g ^ 3 * H := by
      apply mul_le_mul_of_nonneg_right _ hH
      have h4 : (0 : ℝ) ≤ (g : ℝ) ^ 2 - 4 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g) h4]
    have h2 : (g : ℝ) * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
      gcongr
    nlinarith
  have span_eps_eq_span_h : ∀ j, ht ((C (e : F) - X : F[X]).coeff j) ≤ Hc := fun j =>
    (ht_C_sub_X_coeff_le _ j).trans ((ht_le_log_bound (he.trans hn)).trans (by rw [h_continuous_on]; linarith))
  have h_e_eq_zero : (C (e : F) - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : F[X] => p.coeff 1) h
    simp at this
  have fourier_parity : (C (e : F) - X : F[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have key := auxiliary_measure_estimate hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega)
    hH h_hc_nonneg h_height_bound_6 (fun l => 𝓑.dual l) (fun l => (hS.basis l).2)
    (fun l => C ((𝓑.table l b a).eval (e : F))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l j => (ht_const_poly_coeff_le _ j).trans (table_entry_height_bound hS l b a e)) (C (e : F) - X) h_e_eq_zero fourier_parity span_eps_eq_span_h
  have heq : dual_basis_coefficient 𝓑 e a b =
      (∑ l, aeval 𝓑.t (C ((𝓑.table l b a).eval (e : F))) * 𝓑.dual l) /
        aeval 𝓑.t (C (e : F) - X) := by
    simp [dual_basis_coefficient, aeval_C, mul_comm]
  rw [heq]
  exact key

private theorem measure_heights_valuations_kahler_2 (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (hS : basis_structure 𝓑 P₀ y g H)
    (hq : ∀ j, witt_vector_construction 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.witt_polynomial_data_index_type) : homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) (basis_sum_coefficient 𝓑 q j) := by
  have hH : 0 ≤ H := height_nonneg_height_bounds_and_valuations_2 hS
  have hn : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  have l_pos : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_hc_nonneg : 0 ≤ 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) := by positivity
  have hX : 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) ≤
      2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
    have : (2 * (g : ℝ)) * Real.log (g + 1) ≤ (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
      apply mul_le_mul_of_nonneg_right _ l_pos
      nlinarith
    nlinarith
  have key := auxiliary_measure_estimate hG (ι := 𝓑.witt_polynomial_data_index_type) 𝓑.transcendental hg2 hn hH h_hc_nonneg hX
    (fun a => 𝓑.dual a.1) (fun a => (hS.basis a.1).2)
    (fun a => C (inverse_basis_transition_matrix 𝓑 q a j) * X ^ (a.2 : ℕ))
    (fun a => (natDegree_C_mul_X_pow_le _ _).trans (by
      have := a.2.isLt
      have := hS.degree_index_bound a.1
      omega))
    (fun a i => (ht_const_mul_Xpow_coeff_le _ _ _).trans (transition_matrix_height_bound hS hq a j))
    1 one_ne_zero (by simp)
    (fun i => by rw [coeff_one]; split_ifs <;> simpa using h_hc_nonneg)
  have heq : basis_sum_coefficient 𝓑 q j = (∑ a, aeval 𝓑.t (C (inverse_basis_transition_matrix 𝓑 q a j) *
      X ^ (a.2 : ℕ)) * 𝓑.dual a.1) / aeval 𝓑.t (1 : F[X]) := by
    simp [basis_sum_coefficient, witt_polynomial_data.s, aeval_C, mul_assoc]
  rw [heq]
  exact key

private theorem measure_heights_valuations_kahler_3 (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (hS : basis_structure 𝓑 P₀ y g H)
    (hq : ∀ j, witt_vector_construction 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.witt_polynomial_data_index_type) : homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) (dual_basis_ratio 𝓑 q j) := by
  have hH : 0 ≤ H := height_nonneg_height_bounds_and_valuations_2 hS
  have hm : 𝓑.m + 1 ≤ g := basis_degree_bound hS
  have boolean_component_weight : ∀ f, (f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual) →
      ht (valuation_apply_x (q j) f) ≤ H := fun f hf => ((hq j).2.2 f hf).2
  have key := auxiliary_measure_estimate hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega) hH
    hH (H_le_cubic_bound (by omega) hH) (fun l => 𝓑.ω l) (fun l => (hS.basis l).1)
    (fun l => C (valuation_apply_x (q j) (𝓑.dual l))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l i => (ht_const_poly_coeff_le _ i).trans (boolean_component_weight _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))))
    (X - C (valuation_apply_x (q j) 𝓑.t)) (X_sub_C_ne_zero _) (natDegree_X_sub_C _).le
    (fun i => (ht_X_sub_C_coeff_le _ i).trans (boolean_component_weight _ (Or.inl rfl)))
  have heq : dual_basis_ratio 𝓑 q j = (∑ l, aeval 𝓑.t (C (valuation_apply_x (q j) (𝓑.dual l))) * 𝓑.ω l) /
      aeval 𝓑.t (X - C (valuation_apply_x (q j) 𝓑.t)) := by
    simp [dual_basis_ratio, aeval_C]
  rw [heq]
  exact key

private theorem polynomial_le_g_plus_2_pow {n M g : ℕ} (hn : n ≤ g) (hM : M ≤ g) (hg : 1 ≤ g) :
    (1 + 2 * M + n + (n + 1) * (M * M)) + n * (1 + 2 * M + n + (n + 1) * (M * M)) + 2 * n +
      n * n + (n + 1) * n + 2 * (n + 1) ≤ (g + 2) ^ (g + 2) :=
  calc _ ≤ (1 + 2 * g + g + (g + 1) * (g * g)) + g * (1 + 2 * g + g + (g + 1) * (g * g)) + 2 * g +
        g * g + (g + 1) * g + 2 * (g + 1) := by gcongr
    _ = g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 := by ring
    _ ≤ (g + 2) ^ (g + 2) := polynomial_le_factorial_bound hg

end Cases

theorem bounded_finset_existence_heights_valuations_kahler_3 : bounded_finset_existence_heights_valuations_kahler_2 := by
  classical
  intro G hG F K _ _ _ _ 𝓑 P₀ y g H q hS hq hN
  have hm : 𝓑.m + 1 ≤ g := basis_degree_bound hS
  have hH : 0 ≤ H := height_nonneg_height_bounds_and_valuations_2 hS
  have hg1 : 1 ≤ g := by omega
  have hn : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := hS.card_le
  have h_thousand_le : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have g_pow_bound_2 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast h_thousand_le
  have h_g_dominates : g + 1 ≤ G g := by
    calc g + 1 ≤ (g + 2) ^ 1 := by rw [pow_one]; omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h_thousand_le
  have identity_in_h : (0 : ℝ) ≤ 1 + H := by linarith
  set n := Fintype.card 𝓑.witt_polynomial_data_index_type with n_def
  set L := Real.log ((g : ℝ) + 1) with hL
  have l_pos : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  let singleton_finset : Finset K := {𝓑.t}
  let finset_image_x : Finset K := univ.image 𝓑.ω
  let dual_basis_set : Finset K := univ.image 𝓑.dual
  let image_finset : Finset K := univ.image 𝓑.s
  let finset_image_2 : Finset K := ((range (n + 1)) ×ˢ (univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1)))).image
      (fun p => dual_basis_coefficient 𝓑 p.1 p.2.1 p.2.2)
  let fs : Finset K := singleton_finset ∪ finset_image_x ∪ dual_basis_set ∪ image_finset ∪ finset_image_2
  let exponential_weight_set : Finset F := ((univ : Finset 𝓑.witt_polynomial_data_index_type) ×ˢ fs).image (fun p => valuation_apply_x (q p.1) p.2)
  let involution_conjugation_near_identity : Finset F :=
    (univ : Finset (𝓑.witt_polynomial_data_index_type × 𝓑.witt_polynomial_data_index_type)).image (fun p => inverse_basis_transition_matrix 𝓑 q p.1 p.2)
  let diffs : Finset F := (range (n + 1) ×ˢ (univ : Finset 𝓑.witt_polynomial_data_index_type)).image
    (fun p : ℕ × 𝓑.witt_polynomial_data_index_type => ((p.1 : F) - valuation_apply_x (q p.2) 𝓑.t)⁻¹)
  let prods : Finset F := (range (n + 1)).image (fun e : ℕ => ∏ j, ((e : F) - valuation_apply_x (q j) 𝓑.t))
  let finset_f : Finset F :=
    (range (n + 1)).image (fun e : ℕ => (∏ j, ((e : F) - valuation_apply_x (q j) 𝓑.t))⁻¹)
  let cs : Finset F := exponential_weight_set ∪ involution_conjugation_near_identity ∪ diffs ∪ prods ∪ finset_f
  let coeff_finset : Finset K := univ.image (basis_sum_coefficient 𝓑 q)
  let dual_basis_ratio_set : Finset K := univ.image (dual_basis_ratio 𝓑 q)
  let Γ : Finset K := fs ∪ coeff_finset ∪ dual_basis_ratio_set ∪ cs.image (algebraMap F K)
  have basis_classification : ∀ f ∈ fs, f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = dual_basis_coefficient 𝓑 e a b := by
    intro f hf
    rcases mem_union.1 hf with hf | hF
    · rcases mem_union.1 hf with hf | hS'
      · rcases mem_union.1 hf with hf | hD
        · rcases mem_union.1 hf with hT | hW
          · exact Or.inl (mem_singleton.1 hT)
          · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
            exact Or.inr (Or.inl ⟨l, Or.inl rfl⟩)
        · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
          exact Or.inr (Or.inl ⟨l, Or.inr rfl⟩)
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
        exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
      have he := mem_range.1 (mem_product.1 hp).1
      exact Or.inr (Or.inr (Or.inr ⟨e, by omega, a, b, rfl⟩))
  have hcs : ∀ c ∈ cs, critical_value_set 𝓑 q c := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · rcases mem_union.1 hc with hc | hc
      · rcases mem_union.1 hc with hc | hc
        · rcases mem_union.1 hc with hc | hc
          · obtain ⟨⟨j, f⟩, hp, rfl⟩ := mem_image.1 hc
            exact Or.inl ⟨j, f, basis_classification f (mem_product.1 hp).2, rfl⟩
          · obtain ⟨⟨a, j⟩, -, rfl⟩ := mem_image.1 hc
            exact Or.inr (Or.inl ⟨a, j, rfl⟩)
        · obtain ⟨⟨e, j⟩, hp, rfl⟩ := mem_image.1 hc
          have he := mem_range.1 (mem_product.1 hp).1
          exact Or.inr (Or.inr ⟨e, by omega, Or.inl ⟨j, rfl⟩⟩)
      · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
        have he := mem_range.1 he
        exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inl rfl)⟩)
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      have he := mem_range.1 he
      exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inr rfl)⟩)
  have hconst : ∀ c ∈ cs, homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) (algebraMap F K c) := by
    intro c hc
    refine condition_monotone_in_parameters (approximation_trivial_base_case 𝓑.t y c) (Nat.zero_le _) ?_
    calc ht c ≤ height_bound_polynomial g H := height_bound_for_specialized_coefficient hS hq hN (hcs c hc)
      _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := height_polynomial_upper_bound hg1 hH
      _ ≤ G g * (1 + H) := by gcongr
  have hbasis : ∀ f, homogeneous_eval_membership_relation F 𝓑.t y g H f → homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) f := by
    intro f hf
    refine condition_monotone_in_parameters hf (by omega) ?_
    have : (g : ℝ) + 1 ≤ G g := by exact_mod_cast h_g_dominates
    nlinarith
  have hempty : g = 1 → IsEmpty 𝓑.witt_polynomial_data_index_type := by
    intro h1
    subst h1
    exact Fintype.card_eq_zero_iff.1 (basis_empty_when_degree_one hS)
  have basis_cases : ∀ f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = dual_basis_coefficient 𝓑 e a b) → f ∈ fs := by
    rintro f (rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_singleton_self _))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ a)))
    · exact mem_union_right _ (mem_image.2 ⟨(e, a, b), mem_product.2 ⟨mem_range.2 (by omega),
        mem_univ _⟩, rfl⟩)
  have hcs' : ∀ c, critical_value_set 𝓑 q c → c ∈ cs := by
    rintro c (⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, ⟨j, rfl⟩ | rfl | rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.2 ⟨(j, f), mem_product.2 ⟨mem_univ _, basis_cases f hf⟩, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(a, j), mem_univ _, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(e, j), mem_product.2 ⟨mem_range.2 (by omega), mem_univ _⟩, rfl⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩))
    · exact mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩)
  refine ⟨Γ, ?_, ?_, ?_, by omega⟩
  ·
    have c1 : Γ.card ≤ (fs ∪ coeff_finset ∪ dual_basis_ratio_set).card + (cs.image (algebraMap F K)).card := card_union_le _ _
    have c2 : (fs ∪ coeff_finset ∪ dual_basis_ratio_set).card ≤ (fs ∪ coeff_finset).card + dual_basis_ratio_set.card := card_union_le _ _
    have matrix_divisibility_implies_subspace_preservation : (fs ∪ coeff_finset).card ≤ fs.card + coeff_finset.card := card_union_le _ _
    have four_element_fin_vector : fs.card ≤ (singleton_finset ∪ finset_image_x ∪ dual_basis_set ∪ image_finset).card + finset_image_2.card := card_union_le _ _
    have shifted_cl_index : (singleton_finset ∪ finset_image_x ∪ dual_basis_set ∪ image_finset).card ≤ (singleton_finset ∪ finset_image_x ∪ dual_basis_set).card + image_finset.card := card_union_le _ _
    have main_result_65 : (singleton_finset ∪ finset_image_x ∪ dual_basis_set).card ≤ (singleton_finset ∪ finset_image_x).card + dual_basis_set.card := card_union_le _ _
    have main_classification_result : (singleton_finset ∪ finset_image_x).card ≤ singleton_finset.card + finset_image_x.card := card_union_le _ _
    have secondary_classification_result : singleton_finset.card = 1 := card_singleton _
    have combined_symplectic_specialization_result : finset_image_x.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have weight_bound_via_dp_holds : dual_basis_set.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have parameter_growth_conditions_hold : image_finset.card ≤ n := card_image_le.trans (by simp [n_def])
    have h_pow_le_11 : finset_image_2.card ≤ (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) :=
      card_image_le.trans (by simp [card_product])
    have h_lattice_component : coeff_finset.card ≤ n := card_image_le.trans (by simp [n_def])
    have h_level5_prop : dual_basis_ratio_set.card ≤ n := card_image_le.trans (by simp [n_def])
    have level6_struct : (cs.image (algebraMap F K)).card ≤ cs.card := card_image_le
    have h_level7 : cs.card ≤ (exponential_weight_set ∪ involution_conjugation_near_identity ∪ diffs ∪ prods).card + finset_f.card := card_union_le _ _
    have level_18_membership : (exponential_weight_set ∪ involution_conjugation_near_identity ∪ diffs ∪ prods).card ≤ (exponential_weight_set ∪ involution_conjugation_near_identity ∪ diffs).card + prods.card :=
      card_union_le _ _
    have level9_prop_instance : (exponential_weight_set ∪ involution_conjugation_near_identity ∪ diffs).card ≤ (exponential_weight_set ∪ involution_conjugation_near_identity).card + diffs.card := card_union_le _ _
    have h_level10_structure : (exponential_weight_set ∪ involution_conjugation_near_identity).card ≤ exponential_weight_set.card + involution_conjugation_near_identity.card := card_union_le _ _
    have h_level11_struct : exponential_weight_set.card ≤ n * fs.card := card_image_le.trans (by simp [card_product, n_def])
    have level12_prop : involution_conjugation_near_identity.card ≤ n * n := card_image_le.trans (by simp [n_def])
    have h_card_bound_36 : diffs.card ≤ (n + 1) * n := card_image_le.trans (by simp [card_product, n_def])
    have h_binom_double_le : prods.card ≤ n + 1 := card_image_le.trans (by simp)
    have h_cast_pow_eq : finset_f.card ≤ n + 1 := card_image_le.trans (by simp)
    have h_nu_eval : exponential_weight_set.card ≤ n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) :=
      h_level11_struct.trans (Nat.mul_le_mul_left _ (by omega))
    calc Γ.card ≤ (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) +
          n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) + 2 * n + n * n +
          (n + 1) * n + 2 * (n + 1) := by omega
      _ ≤ (g + 2) ^ (g + 2) := polynomial_le_g_plus_2_pow hn hm hg1
      _ ≤ G g := h_thousand_le
  ·
    intro f hf
    have h_iterate_monotone_2 : G g ≤ G (G g) := hG.1 (by omega)
    suffices h : homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) f from
      condition_monotone_in_parameters h h_iterate_monotone_2 (by gcongr)
    have hGH : (0 : ℝ) ≤ G g * (1 + H) := mul_nonneg (Nat.cast_nonneg _) identity_in_h
    rcases mem_union.1 hf with hf | hc
    · rcases mem_union.1 hf with hf | hk
      · rcases mem_union.1 hf with hf | hp
        · rcases mem_union.1 hf with hf | hF
          · rcases mem_union.1 hf with hf | hS'
            · rcases mem_union.1 hf with hf | hD
              · rcases mem_union.1 hf with hT | hW
                · rw [mem_singleton.1 hT]
                  exact condition_monotone_in_parameters (identity_height_bound 𝓑.t y) (by omega) hGH
                · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
                  exact hbasis _ (hS.basis l).1
              · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
                exact hbasis _ (hS.basis l).2
            · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
              rcases Nat.lt_or_ge g 2 with hg2 | hg2
              · exact ((hempty (by omega)).false a).elim
              · exact basis_element_measure hG hS hg2 a
          · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
            have he : e ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hp).1)
            rcases Nat.lt_or_ge g 2 with hg2 | hg2
            · have inv_g_succ_le_one : g = 1 := by omega
              subst inv_g_succ_le_one
              exact ratio_measure_g1 hG hS         he a b
            · exact ratio_measure_general_g hG hS hg2 he a b
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
          rcases Nat.lt_or_ge g 2 with hg2 | hg2
          · exact ((hempty (by omega)).false j).elim
          · exact measure_heights_valuations_kahler_2 hG hS hq hg2 j
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hk
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · exact ((hempty (by omega)).false j).elim
        · exact measure_heights_valuations_kahler_3 hG hS hq hg2 j
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
      exact hconst c hc'
  ·
    have h_all_in_gamma : ∀ f ∈ fs, f ∈ Γ := fun f h =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    refine ⟨h_all_in_gamma _ (basis_cases _ (Or.inl rfl)),
      fun l => ⟨h_all_in_gamma _ (basis_cases _ (Or.inr (Or.inl ⟨l, Or.inl rfl⟩))),
      h_all_in_gamma _ (basis_cases _ (Or.inr (Or.inl ⟨l, Or.inr rfl⟩)))⟩,
      fun a => h_all_in_gamma _ (basis_cases _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))), fun j => ⟨?_, ?_⟩,
      fun e he a b => h_all_in_gamma _ (basis_cases _ (Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)))),
      fun c hc => mem_union_right _ (mem_image_of_mem _ (hcs' c hc))⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ j))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))

end valuation_height_bounds_4.heights_valuations_kahler
