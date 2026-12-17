module
public import Proofs.height_lattice_reduction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {A : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem ring_hom_maps_integer_sum {F : Type} [Field F] (σ : F →+* ℂ) {n : ℕ} (α : Fin n → F) (x : Fin n → ℤ) :
    σ (∑ i, α i * (x i : F)) = ∑ i, σ (α i) * (x i : ℂ) := by
  simp [map_sum, map_mul, map_intCast]

theorem diophantine_lower_bound_instance (hL : number_field_embedding_lower_bound_height_and_lattice_definitions) (hB : height_basic_inequalities) (d t : ℕ) : lower_bound_existence 1 d t d := by
  intro F _ _ hd σ α x kernel_nonzero
  have hsum : ∑ i, σ (α i) * (x i : ℂ) = σ (α 0) * (x 0 : ℂ) := Fin.sum_univ_one _
  rw [hsum] at kernel_nonzero ⊢
  have hα : α 0 ≠ 0 := by intro h; apply kernel_nonzero; simp [h]
  have hx0 : x 0 ≠ 0 := by intro h; apply kernel_nonzero; simp [h]
  have hx : x ≠ 0 := fun h => hx0 (by simp [h])
  have hs1 : 1 ≤ sup_norm_integer_vector x := hB.2 1 x hx
  obtain ⟨_, log_height_bound⟩ := hB.1 F 1 α
  have h_fderiv_dot := hL F σ (α 0) hα
  rw [hd] at h_fderiv_dot
  have discrete_gaussian_lattice : (![α 0] : Fin 1 → F) = α := by ext i; fin_cases i; rfl
  rw [discrete_gaussian_lattice] at h_fderiv_dot
  have h_norm_x_zero_ge_one : (1 : ℝ) ≤ ‖((x 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hx0
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have house_pow_le_pow_house : sup_norm_integer_vector x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by push_cast; linarith)
  have hD : 0 ≤ height_with_unity_prepended α := (hB.1 F 1 α).1
  have hdm : (d : ℝ) * height_with_unity_prepended α ≤ (d : ℝ) * height_bound_alpha α :=
    mul_le_mul_of_nonneg_left (show height_with_unity_prepended α ≤ height_bound_alpha α by linarith) (Nat.cast_nonneg d)
  have exp_nilpotent_intertiner : Real.exp (-((d : ℝ) * height_bound_alpha α)) ≤ Real.exp (-((d : ℝ) * height_with_unity_prepended α)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [norm_mul]
  calc Real.exp (-((d : ℝ) * height_bound_alpha α)) * sup_norm_integer_vector x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1)))
      ≤ Real.exp (-((d : ℝ) * height_bound_alpha α)) * 1 := by gcongr
    _ ≤ Real.exp (-((d : ℝ) * height_with_unity_prepended α)) := by rw [mul_one]; exact exp_nilpotent_intertiner
    _ ≤ ‖σ (α 0)‖ := h_fderiv_dot
    _ ≤ ‖σ (α 0)‖ * ‖((x 0 : ℤ) : ℂ)‖ := le_mul_of_one_le_right (norm_nonneg _) h_norm_x_zero_ge_one

theorem inductive_step_height_bound_height_and_lattice_definitions (hQ : integer_orthogonal_constant_function A) (hL : number_field_embedding_lower_bound_height_and_lattice_definitions) (hC : height_sum_upper_bound) (hE : height_reduction_orthogonal)
    (hF : linear_independence_and_product_bound) (hB : height_basic_inequalities) (m d t : ℕ) (ih : lower_bound_existence (m + 1) d t (recursive_degree_bound_height_and_lattice_definitions_2 A (m + 1) d t)) :
    lower_bound_existence (m + 2) d t (recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t) := by
  intro F _ _ hd σ α x kernel_nonzero
  have h_degree_bound_45 : recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t =
      max (d * (m + 3 + A (m + 2) (m + 3) d t)) (recursive_degree_bound_height_and_lattice_definitions_2 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t)) := rfl
  set Q : ℕ := A (m + 2) (m + 3) d t with q_zero_eq
  set a' : ℕ := recursive_degree_bound_height_and_lattice_definitions_2 A (m + 1) d t with ha'
  set e : ℝ := 1 / ((t : ℝ) + 1) with he
  have he0 : 0 ≤ e := by positivity
  have hx : x ≠ 0 := by rintro rfl; simp at kernel_nonzero
  have hs1 : 1 ≤ sup_norm_integer_vector x := hB.2 _ x hx
  obtain ⟨hα0, log_height_bound⟩ := hB.1 F _ α
  set hh := height_bound_alpha α with h_shifted_eval
  have norm_le_one_2 : 1 ≤ hh := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra h; push_neg at h; apply kernel_nonzero; simp [h]
  obtain ⟨hind, h_next_step, H_product_rule⟩ := hF F (m + 2) α i₀ hi₀
  set filtration_conjugation_approximation := ‖∑ i, σ (α i) * (x i : ℂ)‖ with l_x_prime_eq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_e_eq_zero : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 + e := by push_cast; linarith
  have hpowle : sup_norm_integer_vector x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have h_nonneg_product_15 : (0 : ℝ) ≤ (recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t : ℝ) * hh := by positivity
  by_cases h_j_bound_2 : sup_norm_integer_vector x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ filtration_conjugation_approximation
  · have h_poly_ineq_3 : Real.exp (-((recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t : ℝ) * hh)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-((recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t : ℝ) * hh)) * sup_norm_integer_vector x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ 1 * sup_norm_integer_vector x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) := by gcongr
      _ ≤ filtration_conjugation_approximation := by rw [one_mul]; exact h_j_bound_2
  push_neg at h_j_bound_2
  have h_tower_growth_2 : ∏ i : Fin (m + 2), ‖∑ j : Fin (m + 2), σ (cons_single_extension α (index_skip_reindex i₀ i) j) * (x j : ℂ)‖ ≤
      sup_norm_integer_vector x ^ (-e) := by
    calc _ ≤ filtration_conjugation_approximation * sup_norm_integer_vector x ^ (m + 2 - 1) := H_product_rule σ x
      _ ≤ sup_norm_integer_vector x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) * sup_norm_integer_vector x ^ (m + 2 - 1) :=
          mul_le_mul_of_nonneg_right h_j_bound_2.le (by positivity)
      _ = sup_norm_integer_vector x ^ (-e) := by
          rw [show m + 2 - 1 = m + 1 from rfl, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
          congr 1; push_cast; ring
  by_cases h_det_norm_lower_bound : (Q : ℝ) * simplified_place_product_bound (cons_single_extension α) < Real.log (sup_norm_integer_vector x)
  · obtain ⟨y, hy0, hyx, h_remaining_22⟩ :=
      hQ (m + 2) (m + 3) d t (by omega) F hd σ (cons_single_extension α) (index_skip_reindex i₀) hind x hx h_tower_growth_2 h_det_norm_lower_bound
    rw [h_next_step] at h_remaining_22
    obtain ⟨α', x', hsum', h_sum_decompose, hα'⟩ := hE F (m + 1) α y x hy0 hyx
    have complex_sign_to_zmod2 : ∑ i, σ (α' i) * (x' i : ℂ) = ∑ i, σ (α i) * (x i : ℂ) := by
      rw [← ring_hom_maps_integer_sum, ← ring_hom_maps_integer_sum, hsum']
    have hne' : ∑ i, σ (α' i) * (x' i : ℂ) ≠ 0 := complex_sign_to_zmod2 ▸ kernel_nonzero
    have hx' : x' ≠ 0 := by rintro rfl; simp at hne'
    have h_s1_ne_zero : 1 ≤ sup_norm_integer_vector x' := hB.2 _ x' hx'
    have key := ih F hd σ α' x' hne'
    rw [complex_sign_to_zmod2] at key
    refine le_trans ?_ key
    obtain ⟨_, h_bound_96⟩ := hB.1 F _ α'
    have hy1 : 1 ≤ sup_norm_integer_vector y := hB.2 _ y hy0
    have h_log_two_nonneg : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h_two_y_is_unit : Real.log (2 * sup_norm_integer_vector y) = Real.log 2 + Real.log (sup_norm_integer_vector y) :=
      Real.log_mul (by norm_num) (by linarith)
    have hhh' : height_bound_alpha α' ≤ (2 + (Q : ℝ)) * hh := by
      have hdiff : height_bound_alpha α' = hh + (height_with_unity_prepended α' - height_with_unity_prepended α) := by simp only [h_shifted_eval, height_bound_alpha]; ring
      rw [hdiff]
      have log_height_bound_3 : (0 : ℝ) ≤ Q * hh := by positivity
      nlinarith
    have hmax : (a' : ℝ) * (2 + Q) ≤ recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t := by
      rw [h_degree_bound_45]; exact_mod_cast le_max_right _ _
    have exp_nilpotent_intertiner : Real.exp (-((recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t : ℝ) * hh)) ≤ Real.exp (-((a' : ℝ) * height_bound_alpha α')) := by
      apply Real.exp_le_exp.mpr
      have h1 : (a' : ℝ) * height_bound_alpha α' ≤ (a' : ℝ) * ((2 + Q) * hh) :=
        mul_le_mul_of_nonneg_left hhh' (by positivity)
      have h2 : (a' : ℝ) * (2 + Q) * hh ≤ (recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t : ℝ) * hh :=
        mul_le_mul_of_nonneg_right hmax (by linarith)
      nlinarith
    have house_pow_le_pow_house : sup_norm_integer_vector x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ sup_norm_integer_vector x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) := by
      calc sup_norm_integer_vector x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ sup_norm_integer_vector x ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
        _ ≤ sup_norm_integer_vector x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) h_sum_decompose (by push_cast; linarith)
    exact mul_le_mul exp_nilpotent_intertiner house_pow_le_pow_house (by positivity) (by positivity)
  · push_neg at h_det_norm_lower_bound
    rw [h_next_step] at h_det_norm_lower_bound
    have hβ : (∑ i, α i * (x i : F)) ≠ 0 := by
      intro h; apply kernel_nonzero; rw [← ring_hom_maps_integer_sum, h, map_zero]
    have h_fderiv_dot := hL F σ _ hβ
    rw [ring_hom_maps_integer_sum, hd] at h_fderiv_dot
    have h_proportionality := hC F (m + 2) α x hx
    have log_le_log_height : Real.log (((m + 2 : ℕ) : ℝ) * sup_norm_integer_vector x) =
        Real.log ((m + 2 : ℕ) : ℝ) + Real.log (sup_norm_integer_vector x) := Real.log_mul (by positivity) (by linarith)
    rw [log_le_log_height] at h_proportionality
    have h_log_decomposition : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h_house_bound_m : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * hh := le_mul_of_one_le_right (by positivity) norm_le_one_2
    have hmax : ((d * (m + 3 + Q) : ℕ) : ℝ) ≤ recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t := by
      rw [h_degree_bound_45]; exact_mod_cast le_max_left _ _
    push_cast at hmax h_log_decomposition h_house_bound_m h_proportionality
    have h1 : height_with_unity_prepended ![∑ i, α i * (x i : F)] ≤ ((m : ℝ) + 3 + Q) * hh := by nlinarith
    have hb : (d : ℝ) * height_with_unity_prepended ![∑ i, α i * (x i : F)] ≤ (recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t : ℝ) * hh := by
      calc (d : ℝ) * height_with_unity_prepended ![∑ i, α i * (x i : F)] ≤ d * (((m : ℝ) + 3 + Q) * hh) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (d * ((m : ℝ) + 3 + Q)) * hh := by ring
        _ ≤ (recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t : ℝ) * hh := mul_le_mul_of_nonneg_right hmax (by linarith)
    calc Real.exp (-((recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t : ℝ) * hh)) * sup_norm_integer_vector x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ Real.exp (-((recursive_degree_bound_height_and_lattice_definitions_2 A (m + 2) d t : ℝ) * hh)) * 1 := by gcongr
      _ ≤ Real.exp (-((d : ℝ) * height_with_unity_prepended ![∑ i, α i * (x i : F)])) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ filtration_conjugation_approximation := h_fderiv_dot

theorem height_bound_main_height_and_lattice_definitions (hQ : integer_orthogonal_constant_function A) (hL : number_field_embedding_lower_bound_height_and_lattice_definitions) (hC : height_sum_upper_bound) (hE : height_reduction_orthogonal)
    (hF : linear_independence_and_product_bound) (hB : height_basic_inequalities) : lower_bound_explicit_function (recursive_degree_bound_height_and_lattice_definitions_2 A) := by
  intro n d t
  cases n with
  | zero => intro F _ _ _ σ α x kernel_nonzero; simp at kernel_nonzero
  | succ m =>
    induction m with
    | zero => exact diophantine_lower_bound_instance hL hB d t
    | succ m ih => exact inductive_step_height_bound_height_and_lattice_definitions hQ hL hC hE hF hB m d t ih

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
