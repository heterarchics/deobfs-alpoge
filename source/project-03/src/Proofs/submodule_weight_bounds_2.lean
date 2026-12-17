import Proofs.geometric_decay_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.submodule_weight_bounds

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

theorem sup_pow_le_sup_pow_mul (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))

theorem finprod_mem_set_pow {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)

theorem set_pow_le_of_finprod_mem {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) : S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow

section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem pos_submodule_weight_bounds_2 : 0 < k_sq_plus_k_hilbert_nullstellensatz_core k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold k_sq_plus_k_hilbert_nullstellensatz_core; positivity

theorem boltzmann_factor : 0 < inverse_twelve_k_sq k / (k : ℝ) ^ 2 ∧ inverse_twelve_k_sq k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold inverse_twelve_k_sq
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem geometric_decay_term_positivity (j : ℕ) : 0 < geometric_decay_term_power_sum_bounds k s (j + 1) := by
  have := pos_submodule_weight_bounds_2 hk
  have := (boltzmann_factor hk).1
  rw [geometric_decay_term_power_sum_bounds, if_neg (Nat.succ_ne_zero j)]
  positivity

theorem growth_submodule_weight_bounds {j : ℕ} (hj : j < s) : 12 * geometric_decay_term_power_sum_bounds k s j ≤ geometric_decay_term_power_sum_bounds k s (j + 1) := by
  cases j with
  | zero => rw [geometric_decay_term_power_sum_bounds, if_pos rfl, mul_zero]; exact (geometric_decay_term_positivity hk 0).le
  | succ j =>
    have e : geometric_decay_term_power_sum_bounds k s (j + 1) = geometric_decay_term_power_sum_bounds k s (j + 1 + 1) * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) := by
      rw [geometric_decay_term_power_sum_bounds, geometric_decay_term_power_sum_bounds, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (boltzmann_factor hk).2 (geometric_decay_term_positivity (s := s) hk (j + 1)).le
    linarith

theorem sum_bound_submodule_weight_bounds {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, geometric_decay_term_power_sum_bounds k s (i + 1) ≤ 2 * geometric_decay_term_power_sum_bounds k s j := by
  induction j with
  | zero => simp [geometric_decay_term_power_sum_bounds]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := growth_submodule_weight_bounds hk (show j < s by omega)
    have h3 := geometric_decay_term_positivity (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith

theorem bound_submodule_weight_bounds (j : ℕ) : k_sq_plus_k_hilbert_nullstellensatz_core k * geometric_decay_term_power_sum_bounds k s j ≤ 1 / 4 := by
  have hq := pos_submodule_weight_bounds_2 hk
  rw [geometric_decay_term_power_sum_bounds]
  split_ifs
  · norm_num
  · have h1 : (inverse_twelve_k_sq k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ (boltzmann_factor hk).1.le (by linarith [(boltzmann_factor hk).2])
    have e : k_sq_plus_k_hilbert_nullstellensatz_core k * (1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) ^ (s - j)) = 1 / 4 * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith

theorem formula_submodule_weight_bounds : base_scale_factor k s = geometric_decay_term_power_sum_bounds k s 1 * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) / 20 := by
  rw [base_scale_factor]; ring

theorem pos_submodule_weight_bounds_3 : 0 < base_scale_factor k s := by
  have := geometric_decay_term_positivity (s := s) hk 0
  have := (boltzmann_factor hk).1
  rw [formula_submodule_weight_bounds hk]; positivity

theorem epsilon_bound_le_two_lambda {j : ℕ} (hj : j < s) : 240 * base_scale_factor k s ≤ geometric_decay_term_power_sum_bounds k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (boltzmann_factor hk).2 (geometric_decay_term_positivity (s := s) hk 0).le
    rw [formula_submodule_weight_bounds hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := growth_submodule_weight_bounds hk hj
    have h3 := geometric_decay_term_positivity (s := s) hk j
    linarith

omit hk in
theorem recurrence_submodule_weight_bounds {j : ℕ} (hj : j < s) : accumulated_bound k s j = accumulated_bound k s (j + 1) + k_sq_plus_k_hilbert_nullstellensatz_core k * geometric_decay_term_power_sum_bounds k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [accumulated_bound, accumulated_bound, e, Finset.sum_insert (by simp)]
  ring

theorem antitone_submodule_weight_bounds {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : accumulated_bound k s j ≤ accumulated_bound k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := recurrence_submodule_weight_bounds (k := k) (show j < s by omega)
    have := mul_pos (pos_submodule_weight_bounds_2 hk) (geometric_decay_term_positivity (s := s) hk j)
    linarith [ih (by omega)]

theorem upper_bound_submodule_weight_bounds_3 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : accumulated_bound k s j ≤ 2 / 3 := by
  refine (antitone_submodule_weight_bounds hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, geometric_decay_term_power_sum_bounds k s i = ∑ i ∈ Finset.range s, geometric_decay_term_power_sum_bounds k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (geometric_decay_term_power_sum_bounds k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (sum_bound_submodule_weight_bounds hk (le_refl s)) (pos_submodule_weight_bounds_2 hk).le
  have h2 := bound_submodule_weight_bounds (s := s) hk s
  have h3 := epsilon_bound_le_two_lambda hk hs
  have h4 := bound_submodule_weight_bounds (s := s) hk (0 + 1)
  have h5 : 1 ≤ k_sq_plus_k_hilbert_nullstellensatz_core k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold k_sq_plus_k_hilbert_nullstellensatz_core; nlinarith
  have reduction_coordinate_height_dichotomy := le_mul_of_one_le_left (geometric_decay_term_positivity (s := s) hk 0).le h5
  rw [accumulated_bound, e]
  linarith

theorem gap_bound {i j : ℕ} (h : i < j) (hj : j ≤ s) : linear_weighted_base k s j + 2 * base_scale_factor k s ≤ linear_weighted_base k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (pos_submodule_weight_bounds_3 (s := s) hk).le
  unfold linear_weighted_base
  linarith

theorem tower_height_product_lower_bound (hs : s ≤ k) : 3 ≤ base_scale_factor k s * tower_height k := by
  have transition_matrix_existence : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e : base_scale_factor k s = 1 / ((960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have e1 : inverse_twelve_k_sq k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by rw [inverse_twelve_k_sq]; field_simp
    rw [formula_submodule_weight_bounds hk, geometric_decay_term_power_sum_bounds, if_neg one_ne_zero, e1, k_sq_plus_k_hilbert_nullstellensatz_core, one_div_pow]
    push_cast
    field_simp
    ring
  have ha : k < 2 ^ k := Nat.lt_two_pow_self
  have key : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ tower_height k := by
    obtain ⟨a, hb⟩ : ∃ a, a = 2 ^ k := ⟨_, rfl⟩
    have h4 : k ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (hb ▸ ha.le) 4
    have h2 : k ^ 2 + k ≤ 2 * a ^ 2 := by rw [← hb] at ha; nlinarith
    have h5 : (12 * k ^ 4) ^ (s - 1) ≤ (16 * a ^ 4) ^ k :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by rw [hb]; positivity) (by omega))
    have reduction_coordinate_height_dichotomy : 3 * (960 * (k ^ 2 + k) * k ^ 4 * (12 * k ^ 4) ^ (s - 1)) ≤ 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h2) h4) h5
    have h7 : 4096 * (2 * a ^ 2) * a ^ 4 * (16 * a ^ 4) ^ k = 2 ^ (13 + k * 2 + k * 4 + (4 + k * 4) * k) := by
      rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_add, pow_mul, ← hb]
      ring
    refine reduction_coordinate_height_dichotomy.trans (h7.le.trans (Nat.pow_le_pow_right two_pos ?_))
    have z_sub_x_ne_zero : 2 ^ (k * 2 + 5) ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right two_pos (by rw [pow_add]; omega)
    refine le_trans ?_ z_sub_x_ne_zero
    rw [pow_add, pow_mul, ← hb]
    rw [← hb] at ha
    nlinarith
  rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast key
end Num

end bounded_height_framework.hilbert_nullstellensatz_core.submodule_weight_bounds
