import Proofs.diophantine_height_ratio

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace matrix_step_function_data_structure

variable {ι κ μ ν F : Type} [Field F] (D : matrix_step_function_data_structure ι κ μ ν F)

def prod_mk_2 (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.T := ⟨.inl (a, b), by simp [color_count, den, ha, hb]⟩

def submodule_2 (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) : D.T :=
  ⟨.inr (.inl ((j, k), b)), by simp [color_count, den, hk, hb]⟩

theorem x_of_pair_ratio (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) : D.x (D.prod_mk_2 a b ha hb) = D.y a / D.y b := by
  simp [x, prod_mk_2, color_count, den]

theorem x_of_poly_ratio (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    D.x (D.submodule_2 j k b hk hb) = aeval D.y (D.p j k) / D.y b ^ D.e j := by
  simp [x, submodule_2, color_count, den]

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  (hom : ∀ c, (D.color_count c).IsHomogeneous (D.degree_2 c) ∧ (D.den c).IsHomogeneous (D.degree_2 c)) {g : ℕ}
  (V : D.T → F) (hV : tangent_direction_condition g D.x V) (hrel : ∀ l, bounded_height_number_field_structure g (D.rel l))
include hom hV hrel

theorem v_of_pair_ratio_formula (a b : ι) (ha : D.y a ≠ 0) (hb : D.y b ≠ 0) :
    V (D.prod_mk_2 a b ha hb) = (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 := by
  have h := D.matrix_extension hom V hV hrel (D.prod_mk_2 a b ha hb)
  rw [show (D.prod_mk_2 a b ha hb).1 = .inl (a, b) from rfl, show D.color_count (.inl (a, b)) = X a from rfl,
    show D.den (.inl (a, b)) = X b from rfl, formal_derivative_eval_X, formal_derivative_eval_X, aeval_X, aeval_X] at h
  exact h

theorem v_over_x_of_poly_ratio (j : κ) (k : μ) (b : ι) (hk : aeval D.y (D.p j k) ≠ 0) (hb : D.y b ≠ 0) :
    V (D.submodule_2 j k b hk hb) / D.x (D.submodule_2 j k b hk hb) =
      one_point_from_gamma D.y (D.v V) (D.p j k) / aeval D.y (D.p j k) - D.e j * D.v V b / D.y b := by
  have h := D.matrix_extension hom V hV hrel (D.submodule_2 j k b hk hb)
  rw [show (D.submodule_2 j k b hk hb).1 = .inr (.inl ((j, k), b)) from rfl,
    show D.color_count (.inr (.inl ((j, k), b))) = D.p j k from rfl,
    show D.den (.inr (.inl ((j, k), b))) = X b ^ D.e j from rfl, map_pow, aeval_X] at h
  have hd := derivative_eval_at_power D.y (D.v V) b (D.e j)
  rw [eq_div_of_mul_eq hb hd] at h
  rw [D.x_of_poly_ratio, h]
  field_simp

theorem v_of_base_element_zero : D.v_aux V D.b₀ = 0 := by
  have h := D.v_of_pair_ratio_formula hom V hV hrel D.b₀ D.b₀ D.hb₀ D.hb₀
  rw [D.derivative_nonzero_index_eq_substitution V _ D.hb₀]
  have e : D.ratio_def D.b₀ D.hb₀ = D.prod_mk_2 D.b₀ D.b₀ D.hb₀ D.hb₀ := rfl
  rw [e, h]
  ring

theorem indicator_one (kernel_nonzero : ∃ a, D.v_aux V a ≠ 0) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (w : AbsoluteValue F ℝ)
    (b : ι) (k : κ → μ) (hb : ∀ a, w (D.y a) ≤ w (D.y b))
    (hk : ∀ j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k j)))) :
    ∃ l : D.T, 0 < w (V l / D.x l) ∧
      ((log_height_one w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l) * w (D.x l) ∧ w (D.x l) ≤ 1) ∨
        (∃ j, l.1 = .inr (.inl ((j, k j), b)) ∧
          log_height_one w D.y (D.v V) b (fun j => D.p j (k j)) D.e = w (V l / D.x l))) := by
  have hyb : D.y b ≠ 0 := fun h => by
    have h1 := hb D.b₀
    rw [h, map_zero] at h1
    exact absurd (w.pos D.hb₀) (not_lt.mpr h1)
  haveI : Nonempty ι := ⟨b⟩
  set S1 : ι → F := fun a => (D.v V a * D.y b - D.y a * D.v V b) / D.y b ^ 2 with hS1
  set kth_power_subalgebra_galois_action : κ → F := fun j => one_point_from_gamma D.y (D.v V) (D.p j (k j)) / aeval D.y (D.p j (k j)) - D.e j * D.v V b / D.y b
    with hS2
  have hsize : log_height_one w D.y (D.v V) b (fun j => D.p j (k j)) D.e = max (⨆ a, w (S1 a)) (⨆ j, w (kth_power_subalgebra_galois_action j)) := rfl
  have cons_le_sum_pairs : D.v V D.b₀ = 0 := by
    show D.y D.b₀ * D.v_aux V D.b₀ = 0
    rw [D.v_of_base_element_zero hom V hV hrel, mul_zero]
  have h_val_bound_6 : ∀ a, D.y a = 0 → D.v V a = 0 := fun a h => by
    show D.y D.b₀ * D.v_aux V a = 0
    rw [D.derivative_nonzero_index_zero_case V a h, mul_zero]
  obtain ⟨a₁, ha₁⟩ : ∃ a, S1 a ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push_neg at cubic_diophantine_bound_for_helper_fn
    obtain ⟨a, ha⟩ := kernel_nonzero
    have key : ∀ a, D.v V a * D.y b - D.y a * D.v V b = 0 := fun a => by
      have h := cubic_diophantine_bound_for_helper_fn a
      simp only [hS1] at h
      exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hyb)
    have index_degree := key D.b₀
    have hvb : D.y D.b₀ * D.v V b = 0 := by linear_combination -index_degree + D.y b * cons_le_sum_pairs
    have h_padic_bound : D.v V b = 0 := (mul_eq_zero.mp hvb).resolve_left D.hb₀
    have scaled_la_minus_delta := key a
    have hva : D.v V a * D.y b = 0 := by linear_combination scaled_la_minus_delta + D.y a * h_padic_bound
    have h_padic_val_bound : D.y D.b₀ * D.v_aux V a = 0 := (mul_eq_zero.mp hva).resolve_right hyb
    exact ha ((mul_eq_zero.mp h_padic_val_bound).resolve_left D.hb₀)
  have hA : 0 < ⨆ a, w (S1 a) :=
    (w.pos ha₁).trans_le (le_ciSup (f := fun a => w (S1 a)) (Finite.bddAbove_range _) a₁)
  rcases le_total (⨆ j, w (kth_power_subalgebra_galois_action j)) (⨆ a, w (S1 a)) with hle | hle
  · obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => w (S1 a))
    have h_pair_5 : S1 a ≠ 0 := fun h => by
      simp only [h, map_zero] at ha
      exact absurd hA (not_lt.mpr ha.ge)
    have hya : D.y a ≠ 0 := fun h => h_pair_5 (by simp only [hS1, h, h_val_bound_6 a h]; ring)
    have hVl : V (D.prod_mk_2 a b hya hyb) = S1 a := D.v_of_pair_ratio_formula hom V hV hrel a b hya hyb
    have hVx : V (D.prod_mk_2 a b hya hyb) = V (D.prod_mk_2 a b hya hyb) / D.x (D.prod_mk_2 a b hya hyb) *
        D.x (D.prod_mk_2 a b hya hyb) := (div_mul_cancel₀ _ (D.eval_ratio_nonzero _)).symm
    have hV0 : V (D.prod_mk_2 a b hya hyb) ≠ 0 := by rw [hVl]; exact h_pair_5
    refine ⟨D.prod_mk_2 a b hya hyb, w.pos (div_ne_zero hV0 (D.eval_ratio_nonzero _)), Or.inl ⟨?_, ?_⟩⟩
    · rw [hsize, max_eq_left hle, ← ha, ← map_mul, ← hVx, hVl]
    · rw [D.x_of_pair_ratio, map_div₀]
      exact (div_le_one (w.pos hyb)).mpr (hb a)
  · rcases isEmpty_or_nonempty κ with hκ | hκ
    · rw [Real.iSup_of_isEmpty (fun j => w (kth_power_subalgebra_galois_action j))] at hle
      exact absurd hA (not_lt.mpr hle)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => w (kth_power_subalgebra_galois_action j))
    have hpj : aeval D.y (D.p j (k j)) ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := hD j
      intro h
      have h1 := hk j k₀
      rw [h, map_zero] at h1
      exact absurd (w.pos hk₀) (not_lt.mpr h1)
    have hr : V (D.submodule_2 j (k j) b hpj hyb) / D.x (D.submodule_2 j (k j) b hpj hyb) = kth_power_subalgebra_galois_action j :=
      D.v_over_x_of_poly_ratio hom V hV hrel j (k j) b hpj hyb
    have hB : 0 < ⨆ j, w (kth_power_subalgebra_galois_action j) := hA.trans_le hle
    refine ⟨D.submodule_2 j (k j) b hpj hyb, ?_, Or.inr ⟨j, rfl, ?_⟩⟩
    · rw [hr, hj]
      exact hB
    · rw [hsize, max_eq_right hle, ← hj, hr]

end Fin

end matrix_step_function_data_structure

end bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds
