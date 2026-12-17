module
public import Proofs.matrix_alg_equiv_quadratic
public import Proofs.sum_bijection_quadratic

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial
namespace bivariate_quadratic_form_transform

theorem quadratic_form_val_eq (A B C' D E G : ℚ) (x y : ℤ) :
    val (product_upper_set A B C' D E G) (x, y) =
      A * (x : ℚ) ^ 2 + B * x * y + C' * (y : ℚ) ^ 2 + D * x + E * y + G := by
  simp [val, ev, product_upper_set]
  ring

end bivariate_quadratic_form_transform

open bivariate_quadratic_form_transform in
theorem trivial_modular_form_implication_chain : main_implication_chain_c_hilbert_irreducibility_main := by
  intro bounded_degree h_height_bound_lin h_intro_50 f h_intro_23 total_coeff_degree
  obtain ⟨A, B, C', D, E, G, rfl⟩ := total_degree_le2_decomposition f total_coeff_degree
  obtain ⟨e, he⟩ := h_intro_23
  have hn : ∀ x y : ℕ,
      A * (x : ℚ) ^ 2 + B * x * y + C' * (y : ℚ) ^ 2 + D * x + E * y + G = (e (x, y) : ℚ) := by
    intro x y
    have := he x y
    rw [quadratic_form_val_eq] at this
    simpa using this
  have not_good_family : ¬ asymptotic_ray_in_set (product_upper_set A B C' D E G) gowers_sphere_energy_bounds := by
    intro hL
    refine bounded_degree _ _ hL fun z hz w hw hzw => ?_
    obtain ⟨z₁, z₂⟩ := z
    obtain ⟨w₁, w₂⟩ := w
    simp only [gowers_sphere_energy_bounds, Set.mem_ofPred_eq] at hz hw
    lift z₁ to ℕ using by exact_mod_cast hz.1
    lift z₂ to ℕ using by exact_mod_cast hz.2
    lift w₁ to ℕ using by exact_mod_cast hw.1
    lift w₂ to ℕ using by exact_mod_cast hw.2
    rw [he, he] at hzw
    have := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]
  have is_noetherian : ¬ degenerate_or_pell_form (product_upper_set A B C' D E G) := by
    intro hT
    obtain ⟨n, hn'⟩ := h_intro_50 _ (h_height_bound_lin _ hT)
    exact hn' ⟨((e.symm n).1, (e.symm n).2), by rw [he, Prod.mk.eta, Equiv.apply_symm_apply]⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * A = a :=
    ⟨(e (2, 0) : ℤ) - 2 * e (1, 0) + e (0, 0), by
      push_cast
      rw [← hn, ← hn, ← hn]
      push_cast
      ring⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, B = b :=
    ⟨(e (1, 1) : ℤ) - e (1, 0) - e (0, 1) + e (0, 0), by
      push_cast
      rw [← hn, ← hn, ← hn, ← hn]
      push_cast
      ring⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, 2 * C' = c :=
    ⟨(e (0, 2) : ℤ) - 2 * e (0, 1) + e (0, 0), by
      push_cast
      rw [← hn, ← hn, ← hn]
      push_cast
      ring⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (max (max |2 * D| |2 * E|) |2 * G|)
  have h_finrank_le : |2 * D| ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have cone_height_bound : |2 * E| ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hKG : |2 * G| ≤ K := le_trans (le_max_right _ _) hK
  have h_abs_le_3 := abs_le.1 h_finrank_le
  have abs_le_split := abs_le.1 cone_height_bound
  have h_abs_le_4 := abs_le.1 hKG
  have hK0 : (0 : ℚ) ≤ K := by positivity
  have imaginary_part_inequality : 1 ≤ a := by
    rcases lt_trichotomy a 0 with h | h | h
    · exfalso
      have h' : (a : ℚ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
      have boolean_component_weight := hn (K + 1) 0
      have hpos : (0 : ℚ) ≤ e ((K + 1 : ℕ), 0) := by positivity
      push_cast at boolean_component_weight
      have h1 : 2 * D * ((K : ℚ) + 1) ≤ K * ((K : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right h_abs_le_3.2 (by positivity)
      have h2 : 2 * A * ((K : ℚ) + 1) ^ 2 ≤ -1 * ((K : ℚ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [ha]; exact h') (by positivity)
      nlinarith
    · exfalso
      subst h
      refine not_good_family (nonneg_matrix_preserves_property A B C' D E G 1 0 0 1 (by norm_num) (by norm_num) le_rfl le_rfl
        (by norm_num) ?_)
      push_cast at ha
      linarith
    · omega
  have hc1 : 1 ≤ c := by
    rcases lt_trichotomy c 0 with h | h | h
    · exfalso
      have h' : (c : ℚ) ≤ -1 := by exact_mod_cast (by omega : c ≤ -1)
      have boolean_component_weight := hn 0 (K + 1)
      have hpos : (0 : ℚ) ≤ e (0, (K + 1 : ℕ)) := by positivity
      push_cast at boolean_component_weight
      have h1 : 2 * E * ((K : ℚ) + 1) ≤ K * ((K : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right abs_le_split.2 (by positivity)
      have h2 : 2 * C' * ((K : ℚ) + 1) ^ 2 ≤ -1 * ((K : ℚ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [hc]; exact h') (by positivity)
      nlinarith
    · exfalso
      subst h
      refine not_good_family (nonneg_matrix_preserves_property A B C' D E G 0 1 1 0 (by norm_num) le_rfl (by norm_num)
        (by norm_num) le_rfl ?_)
      push_cast at hc
      linarith
    · omega
  have h_submodule_base_ge_one : (1 : ℚ) ≤ a := by exact_mod_cast imaginary_part_inequality
  have h_geom_decay_ne_zero : (1 : ℚ) ≤ c := by exact_mod_cast hc1
  have ha0 : (a : ℚ) ≠ 0 := by positivity
  by_cases hsq : IsSquare (b ^ 2 - a * c)
  swap
  · exfalso
    apply is_noetherian
    have hΔ : ((b ^ 2 - a * c : ℤ) : ℚ) ≠ 0 := by
      intro h0
      exact hsq ⟨0, by exact_mod_cast (by simpa using h0 : ((b ^ 2 - a * c : ℤ) : ℚ) = 0)⟩
    right
    refine ⟨C (a : ℚ) * X 0 + C (b : ℚ) * X 1 + C D,
      X 1 - C ((a * E - b * D) / ((b ^ 2 - a * c : ℤ) : ℚ)), b ^ 2 - a * c, 1 / (2 * a),
      ((a * E - b * D) ^ 2 / ((b ^ 2 - a * c : ℤ) : ℚ) + 2 * a * G - D ^ 2) / (2 * a), hsq, ?_⟩
    refine MvPolynomial.funext fun x => ?_
    simp only [product_upper_set, map_add, map_mul, map_pow, map_sub, eval_C, eval_X]
    push_cast at hΔ ⊢
    rw [hb, show A = a / 2 by linarith, show C' = c / 2 by linarith]
    field_simp
    ring
  obtain ⟨s, hs⟩ := hsq
  have hs' : ((|s| : ℤ) : ℚ) ^ 2 = (b : ℚ) ^ 2 - a * c := by
    have : (|s| : ℤ) ^ 2 = b ^ 2 - a * c := by rw [sq_abs, hs]; ring
    exact_mod_cast this
  rcases lt_trichotomy b 0 with corollary_Q | corollary_Q | corollary_Q
  · exfalso
    have quadratic_form_bound_by_rank : |s| < -b := by nlinarith [abs_nonneg s, abs_mul_abs_self s]
    have height_ineq_bound : ((|s| : ℤ) : ℚ) < -b := by exact_mod_cast quadratic_form_bound_by_rank
    set r : ℚ := (-b - ((|s| : ℤ) : ℚ)) / a with hr
    have ball_image_subset : (a : ℚ) * r = -b - ((|s| : ℤ) : ℚ) := by rw [hr]; field_simp
    have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by linarith)
    refine not_good_family (nonneg_matrix_preserves_property A B C' D E G r 1 1 0 (by norm_num) hr0 (by norm_num) (by norm_num)
      le_rfl ?_)
    have hz : (a : ℚ) * (A * r ^ 2 + B * r * 1 + C' * 1 ^ 2) = 0 := by
      rw [hb, show A = a / 2 by linarith, show C' = c / 2 by linarith]
      linear_combination ((a * r + b - ((|s| : ℤ) : ℚ)) / 2) * ball_image_subset + (1 / 2 : ℚ) * hs'
    exact (mul_eq_zero.1 hz).resolve_left ha0
  · exfalso
    subst corollary_Q
    nlinarith [mul_self_nonneg s]
  rcases (show b = 1 ∨ 2 ≤ b by omega) with hb1 | hb2
  · subst hb1
    have hac : a * c ≤ 1 := by nlinarith [mul_self_nonneg s]
    have ha' : a = 1 := by nlinarith
    have hc' : c = 1 := by nlinarith
    subst ha' hc'
    refine ⟨2 * D, 2 * E, 2 * G, MvPolynomial.funext fun x => ?_⟩
    simp only [product_upper_set, map_add, map_mul, map_pow, eval_C, eval_X, map_ofNat]
    push_cast at ha hb hc
    linear_combination x 0 ^ 2 * ha + 2 * x 0 * x 1 * hb + x 1 ^ 2 * hc
  · exfalso
    have hb2' : (2 : ℚ) ≤ b := by exact_mod_cast hb2
    refine no_bijection_satisfies_quadratic_inequality (fun x y =>
      A * (x : ℚ) ^ 2 + B * x * y + C' * (y : ℚ) ^ 2 + D * x + E * y + G) e hn K fun x y => ?_
    have hx : (0 : ℚ) ≤ x := by positivity
    have hy : (0 : ℚ) ≤ y := by positivity
    nlinarith [mul_nonneg (mul_nonneg hx hx) (by linarith : (0 : ℚ) ≤ a - 1),
      mul_nonneg (mul_nonneg hx hy) (by linarith : (0 : ℚ) ≤ b - 2),
      mul_nonneg (mul_nonneg hy hy) (by linarith : (0 : ℚ) ≤ c - 1),
      mul_nonneg hx (by linarith : (0 : ℚ) ≤ 2 * D + K),
      mul_nonneg hy (by linarith : (0 : ℚ) ≤ 2 * E + K), h_abs_le_4.1]

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
