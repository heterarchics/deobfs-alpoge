module
public import Proofs.parity_map_radical_nonvanishing
public import Proofs.gaussian_theta_bounds_5

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

def derivation_rank_kernel_structure.erase {g' M : ℕ} (j : Fin (g' + 1)) (a : derivation_rank_kernel_structure (g' + 1) M) : derivation_rank_kernel_structure g' M :=
  (a.1 ∘ j.succAbove, a.2 ∘ j.succAbove)

def matrix_minor_at_index {g' : ℕ} (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) :
    Matrix (Fin g') (Fin g') ℂ :=
  τ.submatrix j.succAbove j.succAbove

def partial_sum_with_zero_check {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ)
    (a : derivation_rank_kernel_structure (g' + 1) M) : ℂ :=
  if (a.1 j : ℕ) = 0 then theta_series_zero_linear_term M (matrix_minor_at_index j τ) (a.erase j) else 0

private theorem insert_zero_quadratic_form {g' : ℕ} (j : Fin (g' + 1))
    (Y : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℝ) (x : Fin g' → ℝ) :
    (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) =
      x ⬝ᵥ Y.submatrix j.succAbove j.succAbove *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_succAbove _ j]

theorem positive_definite_imaginary_bound.matrix_minor_at_index {g' : ℕ} {c : ℝ} {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : positive_definite_imaginary_bound c τ) (j : Fin (g' + 1)) : positive_definite_imaginary_bound c (matrix_minor_at_index j τ) := by
  obtain ⟨⟨hsym, hpos⟩, hq, hd, ho⟩ := hτ
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (bounded_height_framework_2.gaussian_theta_transformations.matrix_minor_at_index j τ).map Complex.im =
      (τ.map Complex.im).submatrix j.succAbove j.succAbove := rfl
  refine ⟨⟨hsym.submatrix _, ?_⟩, fun x => ?_, fun i => hd _, fun i k => ho _ _⟩
  · rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    exact hpos.submatrix Fin.succAbove_right_injective
  · have h := hq (Fin.insertNth j 0 x)
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ← insert_zero_quadratic_form]
    refine le_of_eq_of_le ?_ h
    simp [Fin.sum_univ_succAbove _ j, bounded_height_framework_2.gaussian_theta_transformations.matrix_minor_at_index]

private theorem gaussian_sum_series_identity {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a : derivation_rank_kernel_structure g M) :
    theta_series_zero_linear_term M τ a = ∑' n : Fin g → ℤ, theta_function_kernel τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) := by
  rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, rational_point_lattice_term, shifted_lattice_sum]
  refine tsum_congr fun n => ?_
  simp [multiset_product_of_reals]

private theorem summable_under_property {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (a : derivation_rank_kernel_structure g M) :
    Summable fun n : Fin g → ℤ => ‖theta_function_kernel τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M)‖ := by
  refine (summable_product_norm_unit_shift 0 hτ (fun k => ((a.1 k : ℕ) : ℝ) / M)
    (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))).congr fun n => ?_
  simp [multiset_product_of_reals]

private theorem norm_invariant_under_shift {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (b u : Fin g → ℝ) :
    ‖theta_function_kernel τ (fun k => (b k : ℂ)) u‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u)) := by
  rw [norm_of_theta_term]
  simp [Complex.ofReal_im]

private theorem vanishing_at_zero_index {g' : ℕ} (j : Fin (g' + 1))
    (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) (z : Fin (g' + 1) → ℂ) {u : Fin (g' + 1) → ℝ}
    (hu : u j = 0) : theta_function_kernel τ z u = theta_function_kernel (matrix_minor_at_index j τ) (z ∘ j.succAbove) (u ∘ j.succAbove) := by
  simp [theta_function_kernel, dotProduct, mulVec, Fin.sum_univ_succAbove _ j, hu, matrix_minor_at_index]

private theorem multidimensional_gaussian_summable {g : ℕ} {δ : ℝ} (hδ : 0 < δ) (A : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ => Real.exp (-δ * ∑ k, ((n k : ℝ) + A k) ^ 2) := by
  refine (summable_shifted_gaussian_product 0 hδ one_ne_zero 0 A).congr fun n => ?_
  have h : ∑ k, (A k + 1 * (n k : ℝ)) ^ 2 = ∑ k, ((n k : ℝ) + A k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  simp

private theorem decay_bound_with_large_coordinate {g M : ℕ} {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : positive_definite_imaginary_bound c τ) (b u : Fin g → ℝ) (j : Fin g) (hj : 1 / (M : ℝ) ≤ |u j|) :
    ‖theta_function_kernel τ (fun k => (b k : ℂ)) u‖ ≤
      Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) *
        Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, u k ^ 2) := by
  rw [norm_invariant_under_shift, ← Real.exp_add, Real.exp_le_exp]
  have hY := hτ.2.1 u
  have hd := hτ.2.2.1
  have hpi := Real.pi_pos
  have h_diag_nonneg_2 : 0 ≤ (τ j j).im := hc.le.trans (hd j)
  have h1 : (τ j j).im * u j ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 :=
    Finset.single_le_sum (f := fun k => (τ k k).im * u k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (hd k)) (sq_nonneg _)) (Finset.mem_univ j)
  have h2 : c * ∑ k, u k ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hd k) (sq_nonneg _)
  have h3 : 1 / (M : ℝ) ^ 2 ≤ u j ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hj 2
    simpa [div_pow, sq_abs] using this
  have h4 : (τ j j).im / M ^ 2 ≤ (τ j j).im * u j ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h3 h_diag_nonneg_2
  have hpc : 0 ≤ Real.pi * c / 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hY hpi.le
  have e2 := mul_le_mul_of_nonneg_left (h4.trans h1) hpc
  have phi_preserves_sum_condition := mul_le_mul_of_nonneg_left h2 hpc
  have hrw : -(Real.pi * c / 2) * (τ j j).im / (M : ℝ) ^ 2 =
      -((Real.pi * c / 2) * ((τ j j).im / M ^ 2)) := by ring
  rw [hrw]
  nlinarith

private theorem norm_of_sum_bound {ι : Type*} {F : ι → ℂ} {G : ι → ℝ} (hG : Summable G) (E : ℝ)
    (hF : ∀ n, ‖F n‖ ≤ E * G n) : ‖∑' n, F n‖ ≤ E * ∑' n, G n := by
  have hs : Summable fun n => ‖F n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hF (hG.mul_left E)
  calc ‖∑' n, F n‖ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, E * G n := hs.tsum_le_tsum hF (hG.mul_left E)
    _ = E * ∑' n, G n := tsum_mul_left

private theorem fractional_part_lower_bound_gaussian_theta_transformations_3 {M a : ℕ} (ha0 : a ≠ 0) (haM : a < M) (m : ℤ) :
    1 / (M : ℝ) ≤ |(m : ℝ) + (a : ℝ) / M| := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le a) haM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have kernel_nonzero : (M : ℤ) * m + (a : ℤ) ≠ 0 := by
    intro h
    have hlt : (a : ℤ) < M := by exact_mod_cast haM
    have hpos : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · nlinarith
  have h1 : (1 : ℝ) ≤ |(((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs kernel_nonzero
  have h2 : (m : ℝ) + (a : ℝ) / M = (((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ) / M := by
    push_cast
    field_simp
  rw [h2, abs_div, abs_of_pos hMr]
  exact div_le_div_of_nonneg_right h1 hMr.le

theorem approximation_error_bound_gaussian_theta_transformations_3 (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∃ C : ℝ, ∀ τ, positive_definite_imaginary_bound c τ → ∀ (j : Fin (g' + 1))
      (a : derivation_rank_kernel_structure (g' + 1) M),
        ‖theta_series_zero_linear_term M τ a - partial_sum_with_zero_check M j τ a‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  classical
  refine ⟨Real.pi * c / 2, by positivity, fun M hM => ?_⟩
  have hδ : 0 < Real.pi * c ^ 2 / 2 := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set S : derivation_rank_kernel_structure (g' + 1) M → ℝ := fun a => ∑' n : Fin (g' + 1) → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2) with h_s_def_3
  refine ⟨∑ a, S a, fun τ hτ j a => ?_⟩
  set E := Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) with hE
  have hG := multidimensional_gaussian_summable hδ fun k => ((a.1 k : ℕ) : ℝ) / M
  have hS : S a ≤ ∑ a, S a :=
    Finset.single_le_sum (f := S) (fun a _ => tsum_nonneg fun n => (Real.exp_pos _).le) (Finset.mem_univ a)
  have hfin : ∀ F : (Fin (g' + 1) → ℤ) → ℂ, (∀ n, ‖F n‖ ≤ E *
      Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2)) →
      ‖∑' n, F n‖ ≤ (∑ a, S a) * E := fun F hF =>
    (norm_of_sum_bound hG E hF).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le)
  have hf := summable_under_property hτ.1 a
  rw [gaussian_sum_series_identity]
  by_cases ha : (a.1 j : ℕ) = 0
  ·
    set f : (Fin (g' + 1) → ℤ) → ℂ := fun n => theta_function_kernel τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) with hf_def
    have total_coeff_degree : partial_sum_with_zero_check M j τ a = ∑' n, if n j = 0 then f n else 0 := by
      simp only [partial_sum_with_zero_check, ha, ↓reduceIte]
      rw [gaussian_sum_series_identity]
      have hinj : Function.Injective fun m : Fin g' → ℤ => (Fin.insertNth j 0 m : Fin (g' + 1) → ℤ) := by
        intro m m' h
        funext i
        simpa using congrFun h (j.succAbove i)
      rw [← hinj.tsum_eq]
      · refine tsum_congr fun m => ?_
        simp only [Fin.insertNth_apply_same, ↓reduceIte, hf_def]
        rw [vanishing_at_zero_index j τ _ (by simp [ha])]
        congr 1
        funext i
        simp [derivation_rank_kernel_structure.erase]
      · intro n hn
        have h0 : n j = 0 := by
          by_contra h
          exact hn (by simp [h])
        refine ⟨Fin.removeNth j n, ?_⟩
        simp only [Fin.insertNth_removeNth, ← h0, Function.update_eq_self]
    have hs1 : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then f n else 0 :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [hf_def])
    have pfaffian_as_determinant_of_submatrix : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then 0 else f n :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [hf_def])
    have hsplit : ∑' n, f n = (∑' n, if n j = 0 then f n else 0) + ∑' n, if n j = 0 then 0 else f n := by
      rw [← hs1.tsum_add pfaffian_as_determinant_of_submatrix]
      exact tsum_congr fun n => by split_ifs <;> simp
    rw [total_coeff_degree, hsplit, add_sub_cancel_left]
    refine hfin _ fun n => ?_
    split_ifs with hn
    · simp only [norm_zero]
      positivity
    · refine decay_bound_with_large_coordinate hc hτ _ _ j ?_
      have h1 : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h2 : 1 / (M : ℝ) ≤ 1 := (div_le_one hMr).mpr (by exact_mod_cast hM)
      simpa [ha] using h2.trans h1
  ·
    simp only [partial_sum_with_zero_check, ha, ↓reduceIte, sub_zero]
    exact hfin _ fun n => decay_bound_with_large_coordinate hc hτ _ _ j
      (fractional_part_lower_bound_gaussian_theta_transformations_3 ha (a.1 j).isLt (n j))

theorem existence_large_norm_under_condition {g M : ℕ} {c : ℝ} (hM : 2 ≤ M) (hA : combined_approximation_property_gaussian_theta_transformations g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → ∃ a : derivation_rank_kernel_structure g M, 1 / 2 ≤ ‖theta_series_zero_linear_term M τ a‖ := by
  intro τ hτ
  have hδ : 1 / (factorial_bound_gaussian_theta_transformations g : ℝ) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ factorial_bound_gaussian_theta_transformations g := by exact_mod_cast factorial_bound_at_least_two g
    rw [div_le_one (by linarith)]
    linarith
  have h_span_insert : approximation_error_bound_gaussian_theta_transformations_4 g c 1 M := (hA g le_rfl).1.mono hδ
  have omega1_relation : 0 < M := by omega
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨l, hl, hL⟩ := existence_bounded_coefficient_decomposition_gaussian_theta_transformations omega1_relation (0 : Fin g → ℤ)
  have hd := h_span_insert τ hτ 0 (by simp) 0 (by simp)
  have hθ : (multiset_product_of_reals 0 fun j => ((0 : Fin g → ℤ) j : ℝ) / M) *
      theta_function_kernel τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [multiset_product_of_reals, theta_function_kernel]
  have h_theta_5 : theta_function_kernel τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [theta_function_kernel]
  rw [hθ, h_theta_5, norm_one, mul_one, hL 0 τ hτ.1 0] at hd
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  have hsum : ‖∑ a, l a * rational_point_lattice_term 0 M τ 0 a‖ ≤ 1 / 2 := by
    calc ‖∑ a, l a * rational_point_lattice_term 0 M τ 0 a‖ ≤ ∑ a, ‖l a‖ * ‖rational_point_lattice_term 0 M τ 0 a‖ :=
          (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ ∑ a, ‖l a‖ * (1 / 2) := Finset.sum_le_sum fun a _ => by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← eq_zero_gaussian_theta_transformations]
          exact (hneg a).le
      _ = (∑ a, ‖l a‖) * (1 / 2) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 / 2) := by gcongr
      _ = 1 / 2 := one_mul _
  have h_j_bound_4 : 1 / (M : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have distance_triangle_ineq := norm_sub_norm_le (1 : ℂ) (∑ a, l a * rational_point_lattice_term 0 M τ 0 a)
  rw [norm_sub_rev, norm_one] at distance_triangle_ineq
  linarith

theorem theta_norm_lower_bound (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ →
      ∃ a : derivation_rank_kernel_structure g M, 1 / 2 ≤ ‖theta_series_zero_linear_term M τ a‖ := by
  obtain ⟨M₀, h_continuous_bound⟩ := prop_eventually_holds g hc
  exact ⟨max M₀ 2, fun M hM =>
    existence_large_norm_under_condition ((le_max_right M₀ 2).trans hM) (h_continuous_bound M ((le_max_left M₀ 2).trans hM))⟩

end bounded_height_framework_2.gaussian_theta_transformations
