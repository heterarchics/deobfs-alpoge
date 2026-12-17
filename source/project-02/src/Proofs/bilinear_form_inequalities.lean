import Proofs.height_defect_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame

open Module

namespace index

variable {N : Type} [AddCommGroup N] [Module ℚ N]

lemma B_smul_left (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B (r • x) y = (r : ℝ) * B x y := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

lemma B_smul_right (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B x (r • y) = (r : ℝ) * B x y := by
  rw [map_smul, Rat.smul_def]

lemma valuation_add_decomposition (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (z x y : N) :
    B z (x + r • y) = B z x + (r : ℝ) * B z y := by
  rw [map_add, B_smul_right]

lemma bilinear_form_symmetric_expansion (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ D D', B D D' = B D' D) (r : ℚ) (x y : N) :
    B (x + r • y) (x + r • y) = B x x + 2 * (r : ℝ) * B x y + (r : ℝ) ^ 2 * B y y := by
  simp only [map_add, LinearMap.add_apply, B_smul_left, B_smul_right]
  rw [hs y x]
  ring

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] (Z : height_data_structure_scheme_height_bounds K W N)

lemma e_positive (morphism_evaluation_at_points : Z.entropy_admissibility) : 0 < Z.B Z.f Z.H := by
  rcases morphism_evaluation_at_points.q_cross_term.2.lt_or_eq with h | h
  · exact h
  · have := morphism_evaluation_at_points.commutant_commutation Z.H h.symm
    linarith [morphism_evaluation_at_points.q_cross_term.1]

lemma cauchy_schwarz_inequality_bilinear_form_inequalities (morphism_evaluation_at_points : Z.entropy_admissibility) (s : ℝ) (hs : 0 ≤ s) (D : N) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2 := by
  have he := e_positive Z morphism_evaluation_at_points
  obtain ⟨t, ht⟩ := morphism_evaluation_at_points.rat D
  obtain ⟨p, hp⟩ := morphism_evaluation_at_points.rat Z.H
  have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact he.ne'
  set r : ℚ := t / p with hr
  have pred_trace : (t : ℝ) = (r : ℝ) * p := by
    rw [hr, Rat.cast_div]; field_simp
  have hf : Z.B Z.f (D + (-r) • Z.H) = 0 := by
    rw [valuation_add_decomposition, ht, hp, pred_trace]; push_cast; ring
  have ha := morphism_evaluation_at_points.commutant_commutation _ hf
  rw [bilinear_form_symmetric_expansion Z.B morphism_evaluation_at_points.symm] at ha
  have hb := valuation_add_decomposition Z.B (-r) Z.H D Z.H
  rw [morphism_evaluation_at_points.symm D Z.H] at ha
  rw [ht, pred_trace, ← hp]
  push_cast at ha
  have hh : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [morphism_evaluation_at_points.q_cross_term.1]
  nlinarith [sq_nonneg (Z.B Z.H D - r * Z.B Z.H Z.H - r * s * Z.B Z.f Z.H),
    mul_nonneg hh (by linarith : 0 ≤ -(Z.B D D + 2 * (-(r : ℝ)) * Z.B Z.H D
      + (-(r : ℝ)) ^ 2 * Z.B Z.H Z.H))]

lemma span_set (morphism_evaluation_at_points : Z.entropy_admissibility) (P D : N) (hP : 0 < Z.B P P) (hfP : 0 < Z.B Z.f P)
    (hD : 0 < Z.B D D) (h_product_bound_6 : 0 ≤ Z.B P D) : 0 < Z.B Z.f D := by
  obtain ⟨t, ht⟩ := morphism_evaluation_at_points.rat D
  obtain ⟨p, hp⟩ := morphism_evaluation_at_points.rat P
  rcases lt_trichotomy (Z.B Z.f D) 0 with h | h | h
  · have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact hfP.ne'
    set r : ℚ := -t / p with hr
    have hrp : (r : ℝ) * p = -t := by rw [hr, Rat.cast_div]; field_simp; push_cast; ring
    have hr0 : 0 < (r : ℝ) := by
      rw [hr, Rat.cast_div]; push_cast
      exact div_pos (by rw [← ht]; linarith) (by rw [← hp]; exact hfP)
    have hf : Z.B Z.f (D + r • P) = 0 := by
      rw [valuation_add_decomposition, ht, hp]; linarith
    have hE := morphism_evaluation_at_points.commutant_commutation _ hf
    rw [bilinear_form_symmetric_expansion Z.B morphism_evaluation_at_points.symm, morphism_evaluation_at_points.symm D P] at hE
    nlinarith [mul_pos hr0 hr0, mul_nonneg hr0.le h_product_bound_6]
  · have := morphism_evaluation_at_points.commutant_commutation D h
    linarith
  · exact h

lemma q_nonneg_bilinear_form_inequalities (morphism_evaluation_at_points : Z.entropy_admissibility) (D : N) : 0 ≤ q Z D := by
  have := cauchy_schwarz_inequality_bilinear_form_inequalities Z morphism_evaluation_at_points 0 le_rfl D
  unfold q
  simp only [mul_zero, zero_mul, add_zero] at this
  linarith

def q_cross_term (x y : N) : ℝ := Z.B Z.H x * Z.B Z.H y - Z.B Z.H Z.H * Z.B x y

lemma q_quadratic_expansion (morphism_evaluation_at_points : Z.entropy_admissibility) (r : ℚ) (x y : N) :
    q Z (x + r • y) = q Z y * ((r : ℝ) * r) + 2 * q_cross_term Z x y * r + q Z x := by
  unfold q q_cross_term
  rw [bilinear_form_symmetric_expansion Z.B morphism_evaluation_at_points.symm, valuation_add_decomposition]
  ring

lemma cons_bit (morphism_evaluation_at_points : Z.entropy_admissibility) (x y : N) : q_cross_term Z x y ^ 2 ≤ q Z x * q Z y := by
  have key : ∀ r : ℝ, 0 ≤ q Z y * (r * r) + 2 * q_cross_term Z x y * r + q Z x := by
    intro r
    refine Rat.denseRange_cast.induction_on r ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro a
      rw [← q_quadratic_expansion Z morphism_evaluation_at_points]
      exact q_nonneg_bilinear_form_inequalities Z morphism_evaluation_at_points _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma q_triangle_inequality (morphism_evaluation_at_points : Z.entropy_admissibility) (x y : N) (u v : ℝ) (hu : 0 ≤ u) (frame_derivative_formula : 0 ≤ v)
    (hx : q Z x ≤ u ^ 2) (hy : q Z y ≤ v ^ 2) : q Z (x + y) ≤ (u + v) ^ 2 := by
  have e := q_quadratic_expansion Z morphism_evaluation_at_points 1 x y
  simp only [one_smul, Rat.cast_one, mul_one] at e
  have hc := cons_bit Z morphism_evaluation_at_points x y
  have hxy : q Z x * q Z y ≤ u ^ 2 * v ^ 2 :=
    mul_le_mul hx hy (q_nonneg_bilinear_form_inequalities Z morphism_evaluation_at_points y) (sq_nonneg u)
  have huv : 0 ≤ u * v := mul_nonneg hu frame_derivative_formula
  have hb : q_cross_term Z x y ≤ u * v := by
    rcases le_or_gt (q_cross_term Z x y) (u * v) with h | h
    · exact h
    · nlinarith
  rw [e]
  nlinarith

lemma growth_bound_finset_sum (morphism_evaluation_at_points : Z.entropy_admissibility) : ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ),
    (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2 := by
  intro m
  induction m with
  | zero => intro D b _; simp [q]
  | succ m ih =>
    intro D b hb
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact q_triangle_inequality Z morphism_evaluation_at_points _ _ _ _ (hb 0).1
      (Finset.sum_nonneg fun i _ => (hb i.succ).1) (hb 0).2
      (ih (fun i => D i.succ) (fun i => b i.succ) fun i => hb i.succ)

end index

theorem index : alias_basic_axioms_prop := by
  intro K W N _ _ _ _ _ Z morphism_evaluation_at_points
  exact ⟨index.e_positive Z morphism_evaluation_at_points, index.cauchy_schwarz_inequality_bilinear_form_inequalities Z morphism_evaluation_at_points, index.span_set Z morphism_evaluation_at_points, index.growth_bound_finset_sum Z morphism_evaluation_at_points⟩

end bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame
