module
public import Proofs.height_bound_predicates
public import Proofs.valuation_height_bounds_3

@[expose] public section

namespace computable_height_bounds_2

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

def scaled_linear_bound_computable_height_bounds_2 (c : ℕ → ℕ) (d : ℕ) : ℕ := 28 * c d + 20

theorem scaled_linear_bound_monotone {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    scaled_linear_bound_computable_height_bounds_2 c d ≤ scaled_linear_bound_computable_height_bounds_2 c' d := by
  unfold scaled_linear_bound_computable_height_bounds_2
  have := h d
  omega

theorem computable_scaled_linear_bound {c : ℕ → ℕ} (hc : Computable c) :
    Computable (scaled_linear_bound_computable_height_bounds_2 c) := by
  have h : Primrec fun n : ℕ => 28 * n + 20 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 28) Primrec.id) (Primrec.const 20)
  exact h.to_comp.comp hc

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_of_diff_under_square_identity {v : HeightOneSpectrum (𝓞 F)} {a b e : F}
    (ha : v.valuation F a ≤ 1) (hb : v.valuation F b ≤ 1) (he : v.valuation F e = 1)
    (h : a ^ 2 - b ^ 2 = e) : v.valuation F (a - b) = 1 := by
  have h1 : v.valuation F (a - b) ≤ 1 := Valuation.map_sub_le _ ha hb
  have h2 : v.valuation F (a + b) ≤ 1 := Valuation.map_add_le _ ha hb
  have h3 : v.valuation F (a - b) * v.valuation F (a + b) = 1 := by
    rw [← map_mul, ← he, ← h]; congr 1; ring
  refine le_antisymm h1 ?_
  calc (1 : _) = v.valuation F (a - b) * v.valuation F (a + b) := h3.symm
    _ ≤ v.valuation F (a - b) * 1 := by gcongr
    _ = v.valuation F (a - b) := mul_one _

private theorem valuation_eq_one_outside_support_valuation_height_bounds_5_2 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (boolean_component_weight : v ∉ support_finset x) : v.valuation F x = 1 := by
  by_contra h
  exact boolean_component_weight ((mem_support_iff_valuation_ne_one hx).mpr h)

theorem scaled_bound_satisfies_property_instance {c : ℕ → ℕ} (hc : uniform_bound_predicate c) :
    uniform_bound_predicate_alt (scaled_linear_bound_computable_height_bounds_2 c) := by
  classical
  intro d F _ _ hd S e₁ e₂ e₃ x α₁ α₂ α₃ _ _ _ h12 h13 h23 hα₁ hα₂ hα₃ hx₁ hx₂ hx₃
  simp only [scaled_linear_bound_computable_height_bounds_2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  set c₀ : ℝ := (c d : ℝ) with c_zero
  have hc₀ : 0 ≤ c₀ := Nat.cast_nonneg _
  have kernel_nonzero : ∀ {a b e e' : F}, a ^ 2 = x - e → b ^ 2 = x - e' → e ≠ e' → a - b ≠ 0 := by
    intro a b e e' ha hb hee h
    apply hee
    have : a = b := sub_eq_zero.mp h
    have : x - e = x - e' := by rw [← ha, ← hb, this]
    linear_combination -this
  have measurable_pair_projections : α₁ - α₂ ≠ 0 := kernel_nonzero hx₁ hx₂ h12
  have h_measurable_proj : α₁ - α₃ ≠ 0 := kernel_nonzero hx₁ hx₃ h13
  have not_in_lattice : α₂ - α₃ ≠ 0 := kernel_nonzero hx₂ hx₃ h23
  have t_symm_ij : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
  have h_iterate_bound_product : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h13
  have t_symmetric : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h23
  set T := S ∪ support_finset (e₁ - e₂) ∪ support_finset (e₁ - e₃) ∪ support_finset (e₂ - e₃) with ht_def
  have hunit : ∀ v ∉ T, v.valuation F (α₁ - α₂) = 1 ∧ v.valuation F (α₁ - α₃) = 1 ∧
      v.valuation F (α₂ - α₃) = 1 := by
    intro v boolean_component_weight
    simp only [ht_def, Finset.mem_union, not_or] at boolean_component_weight
    obtain ⟨⟨⟨h_mem_set_4, h_val_eq_one_2⟩, h_bool_component⟩, component_weight⟩ := boolean_component_weight
    refine ⟨?_, ?_, ?_⟩
    · refine valuation_of_diff_under_square_identity (hα₁ v h_mem_set_4) (hα₂ v h_mem_set_4)
        (e := -(e₁ - e₂)) ?_ (by rw [hx₁, hx₂]; ring)
      rw [Valuation.map_neg, valuation_eq_one_outside_support_valuation_height_bounds_5_2 t_symm_ij h_val_eq_one_2]
    · refine valuation_of_diff_under_square_identity (hα₁ v h_mem_set_4) (hα₃ v h_mem_set_4)
        (e := -(e₁ - e₃)) ?_ (by rw [hx₁, hx₃]; ring)
      rw [Valuation.map_neg, valuation_eq_one_outside_support_valuation_height_bounds_5_2 h_iterate_bound_product h_bool_component]
    · refine valuation_of_diff_under_square_identity (hα₂ v h_mem_set_4) (hα₃ v h_mem_set_4)
        (e := -(e₂ - e₃)) ?_ (by rw [hx₂, hx₃]; ring)
      rw [Valuation.map_neg, valuation_eq_one_outside_support_valuation_height_bounds_5_2 t_symmetric component_weight]
  have full_sum_bounds_and_degree_inequality : (α₁ - α₂) * (α₁ + α₂) = e₂ - e₁ := by linear_combination hx₁ - hx₂
  have index_type_sum_torus_fourier_theta_series : (α₁ - α₃) * (α₁ + α₃) = e₃ - e₁ := by linear_combination hx₁ - hx₃
  set u := (α₁ - α₂) / (α₁ - α₃) with h_u_exists_2
  set w := (α₂ - α₃) / (α₁ - α₃) with h_w_def
  have hu : unit_outside_set T u := by
    refine ⟨div_ne_zero measurable_pair_projections h_measurable_proj, fun v boolean_component_weight => ?_⟩
    obtain ⟨h1, h2, -⟩ := hunit v boolean_component_weight
    rw [h_u_exists_2, map_div₀, h1, h2, div_one]
  have hw : unit_outside_set T w := by
    refine ⟨div_ne_zero not_in_lattice h_measurable_proj, fun v boolean_component_weight => ?_⟩
    obtain ⟨-, h2, h3⟩ := hunit v boolean_component_weight
    rw [h_w_def, map_div₀, h3, h2, div_one]
  have huw : 1 * u + 1 * w = 1 := by
    rw [h_u_exists_2, h_w_def, one_mul, one_mul, ← add_div, div_eq_one_iff_eq h_measurable_proj]; ring
  have h_hc_apply := hc d F hd T 1 1 u w one_ne_zero one_ne_zero hu hw huw
  simp only [height_one_height_bound_algebraic_independence, add_zero] at h_hc_apply
  have hw' : 1 - u = w := by linear_combination -huw
  have hu0 : u ≠ 0 := hu.1
  have hw0 : w ≠ 0 := hw.1
  have integral_valued_implies_bounded_denominator : (e₂ - e₁) / u = (α₁ + α₂) * (α₁ - α₃) := by
    rw [← full_sum_bounds_and_degree_inequality, h_u_exists_2]; field_simp
  have h_const_apply : (α₁ - α₃) ^ 2 * w = (α₁ - α₃) * (α₂ - α₃) := by
    rw [h_w_def]; field_simp
  have h_alpha_diff_sq : (α₁ - α₃) ^ 2 = ((e₂ - e₁) / u - (e₃ - e₁)) / (1 - u) := by
    rw [hw', eq_div_iff hw0, h_const_apply, integral_valued_implies_bounded_denominator, ← index_type_sum_torus_fourier_theta_series]; ring
  have h_alpha1_identity : α₁ = ((α₁ - α₃) + (e₃ - e₁) / (α₁ - α₃)) / 2 := by
    rw [← index_type_sum_torus_fourier_theta_series]; field_simp; ring
  have h_x_exists_2 : x = α₁ ^ 2 + e₁ := by linear_combination -hx₁
  set t := α₁ - α₃ with h_t_def
  have L2 : ht (2 : F) = Real.log 2 := by
    have := height_int_le_natAbs_mul_log2 (F := F) 2
    simp only [Int.cast_ofNat] at this
    rw [this]; norm_num
  have l_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have complexification_tensor_lift : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h21 := ht_sub_le e₂ e₁
  have h31 := ht_sub_le e₃ e₁
  have hq : ht ((e₂ - e₁) / u - (e₃ - e₁)) ≤ ht (e₂ - e₁) + ht u + ht (e₃ - e₁) + Real.log 2 :=
    (ht_sub_le _ _).trans (by linarith [ht_div_le (e₂ - e₁) u])
  have h_first_component_7 : ht (1 - u) ≤ ht u + Real.log 2 := by
    have := ht_sub_le (1 : F) u; rw [height_one_height_bound_algebraic_independence] at this; linarith
  have height_one_spectrum_of_maximal : 2 * ht t ≤ ht (e₂ - e₁) + ht (e₃ - e₁) + 2 * ht u + 2 * Real.log 2 := by
    have h := ht_pow t 2
    rw [h_alpha_diff_sq] at h
    have := ht_div_le ((e₂ - e₁) / u - (e₃ - e₁)) (1 - u)
    push_cast at h
    linarith
  have hα : ht α₁ ≤ 2 * ht t + ht (e₃ - e₁) + 2 * Real.log 2 := by
    rw [h_alpha1_identity]
    have a1 := ht_div_le (t + (e₃ - e₁) / t) 2
    have a2 := height_add_le_log2_add_height_bound_algebraic_independence t ((e₃ - e₁) / t)
    have a3 := ht_div_le (e₃ - e₁) t
    linarith
  have valuation_ring_hom_prop : ht x ≤ 2 * ht α₁ + ht e₁ + Real.log 2 := by
    rw [h_x_exists_2]
    have exponential_size_bound := height_add_le_log2_add_height_bound_algebraic_independence (α₁ ^ 2) e₁
    have product_le_exponential := ht_pow α₁ 2
    push_cast at product_le_exponential
    linarith
  have hT : sum_log_abs_norm_valuation_height_bounds_5 T ≤ sum_log_abs_norm_valuation_height_bounds_5 S + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have ceiling_quotient_formula := union_le_x (S ∪ support_finset (e₁ - e₂) ∪ support_finset (e₁ - e₃))
      (support_finset (e₂ - e₃))
    have degree_formula_local_embedding_approximation := union_le_x (S ∪ support_finset (e₁ - e₂)) (support_finset (e₁ - e₃))
    have unit_shift_lemma := union_le_x S (support_finset (e₁ - e₂))
    have p1 := support_sum_le_two_height (e₁ - e₂)
    have p2 := support_sum_le_two_height (e₁ - e₃)
    have two_pow_le_ack_three := support_sum_le_two_height (e₂ - e₃)
    rw [ht_def]
    linarith
  have comp_eq_2 := ht_sub_le e₁ e₂
  have term_koqovi := ht_sub_le e₁ e₃
  have sub_le_2 := ht_sub_le e₂ e₃
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have n1 := height_elem_nonneg e₁
  have shift_two := height_elem_nonneg e₂
  have degree_triple := height_elem_nonneg e₃
  have sc_J_pow_floor := nonneg_valuation_height_bounds_5_2 S
  set X := 1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 S with hX
  have valuation_subring_integral_2 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 T :=
    by linarith [nonneg_valuation_height_bounds_5_2 T]
  have mul_support_subset : 1 + Real.log |(discr F : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 T ≤ 7 * X := by linarith
  have hu_le : ht u ≤ c₀ * (7 * X) := h_hc_apply.trans (mul_le_mul_of_nonneg_left mul_support_subset hc₀)
  have hX1 : 1 ≤ X := by linarith
  nlinarith

end computable_height_bounds_2
