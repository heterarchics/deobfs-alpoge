import Mathlib
import Proofs.analytic_matrix_cocycle

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

variable {g : ℕ}

private lemma sym_indexed_by_element (i j : Fin g) : ∃ p : finset_inr_univ g, ∀ y : upper_triangle_function g, sym y i j = y p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun y => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun y => by simp [sym, h]⟩

private def real_part_matrix_construction (y : upper_triangle_function g) : Matrix (topologically_generates g) (Fin g) ℝ :=
  fromRows ((sym y).map re) (1 : Matrix (Fin g) (Fin g) ℝ)

private def imag_part_matrix_construction (y : upper_triangle_function g) : Matrix (topologically_generates g) (Fin g) ℝ :=
  fromRows ((sym y).map im) (0 : Matrix (Fin g) (Fin g) ℝ)

private lemma fderiv_re_component (p : finset_inr_univ g) (v u : upper_triangle_function g) :
    fderiv ℝ (fun y : upper_triangle_function g => (y p).re) v u = (u p).re := by
  have h : (fun y : upper_triangle_function g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma fderiv_im_component (p : finset_inr_univ g) (v u : upper_triangle_function g) :
    fderiv ℝ (fun y : upper_triangle_function g => (y p).im) v u = (u p).im := by
  have h : (fun y : upper_triangle_function g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h, ContinuousLinearMap.fderiv]; simp

private lemma analyticOn_re_component (p : finset_inr_univ g) (s : Set (upper_triangle_function g)) :
    AnalyticOnNhd ℝ (fun y : upper_triangle_function g => (y p).re) s := by
  have h : (fun y : upper_triangle_function g => (y p).re) = ⇑(reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma analyticOn_im_component (p : finset_inr_univ g) (s : Set (upper_triangle_function g)) :
    AnalyticOnNhd ℝ (fun y : upper_triangle_function g => (y p).im) s := by
  have h : (fun y : upper_triangle_function g => (y p).im) = ⇑(imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)) := by
    ext y; simp
  rw [h]; exact ContinuousLinearMap.analyticOnNhd _ s

private lemma real_part_matrix_analytic (s : Set (upper_triangle_function g)) : matrix_analytic_on ℝ (real_part_matrix_construction (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_indexed_by_element i j
    simpa [real_part_matrix_construction, hp] using analyticOn_re_component p s
  · simpa [real_part_matrix_construction] using analyticOnNhd_const

private lemma imag_part_matrix_analytic (s : Set (upper_triangle_function g)) : matrix_analytic_on ℝ (imag_part_matrix_construction (g := g)) s := by
  intro i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_indexed_by_element i j
    simpa [imag_part_matrix_construction, hp] using analyticOn_im_component p s
  · simpa [imag_part_matrix_construction] using analyticOnNhd_const

private lemma fderiv_real_part_matrix (v u : upper_triangle_function g) :
    matrix_fderiv ℝ real_part_matrix_construction v u = fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_indexed_by_element i j
    simp [matrix_fderiv, real_part_matrix_construction, hp, fderiv_re_component]
  · simp [matrix_fderiv, real_part_matrix_construction]

private lemma fderiv_imag_part_matrix (v u : upper_triangle_function g) :
    matrix_fderiv ℝ imag_part_matrix_construction v u = fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_indexed_by_element i j
    simp [matrix_fderiv, imag_part_matrix_construction, hp, fderiv_im_component]
  · simp [matrix_fderiv, imag_part_matrix_construction]

private lemma fderiv_congr_eventuallyEq {m n : Type} {F G : upper_triangle_function g → Matrix m n ℝ} {v : upper_triangle_function g} (h : F =ᶠ[𝓝 v] G)
    (u : upper_triangle_function g) : matrix_fderiv ℝ F v u = matrix_fderiv ℝ G v u := by
  ext i j
  simp only [matrix_fderiv, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrFun (congrFun hy i) j)]

private lemma fderiv_neg_2 {m n : Type} (F : upper_triangle_function g → Matrix m n ℝ) (v u : upper_triangle_function g) :
    matrix_fderiv ℝ (fun y => -F y) v u = -matrix_fderiv ℝ F v u := by
  ext i j
  simp only [matrix_fderiv, of_apply, Matrix.neg_apply]
  rw [fderiv_fun_neg]
  rfl

private lemma fderiv_const_x {m n : Type} (c : Matrix m n ℝ) (v u : upper_triangle_function g) :
    matrix_fderiv ℝ (fun _ : upper_triangle_function g => c) v u = 0 := by
  ext i j
  simp [matrix_fderiv]

private lemma map_re_eq_real_part_matrix (y : upper_triangle_function g) : (fromRows (sym y) (1 : triplet_structure g)).map re = real_part_matrix_construction y := by
  ext i j
  rcases i with i | i <;> simp [real_part_matrix_construction, one_apply, apply_ite]

private lemma map_im_eq_imag_part_matrix (y : upper_triangle_function g) : (fromRows (sym y) (1 : triplet_structure g)).map im = imag_part_matrix_construction y := by
  ext i j
  rcases i with i | i <;> simp [imag_part_matrix_construction, one_apply, apply_ite]

private lemma map_re_mul_commute {m n : Type} [Fintype m] (J : Matrix (topologically_generates g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map re = J * M.map re := by
  ext i j
  simp [mul_apply, re_sum]

private lemma map_im_mul_real_matrix {m n : Type} [Fintype m] (J : Matrix (topologically_generates g) m ℝ) (M : Matrix m n ℂ) :
    (J.map ofReal * M).map im = J * M.map im := by
  ext i j
  simp [mul_apply, im_sum]

private lemma sym_mul_rotation_pair (y : upper_triangle_function g) (J : matrix_over g ℝ) (h : is_eigenvalue_condition (sym y) J) :
    J * real_part_matrix_construction y = -imag_part_matrix_construction y ∧ J * imag_part_matrix_construction y = real_part_matrix_construction y := by
  have hasFDeriv_re_of_hasDerivAt := congrArg (fun M => M.map re) h
  have hasFDeriv_im_of_hasDerivAt := congrArg (fun M => M.map im) h
  simp only [map_re_mul_commute, map_im_mul_real_matrix, map_re_eq_real_part_matrix, map_im_eq_imag_part_matrix] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  constructor
  · rw [hasFDeriv_re_of_hasDerivAt]; ext i j; simp [← map_im_eq_imag_part_matrix]
  · rw [hasFDeriv_im_of_hasDerivAt]; ext i j; simp [← map_re_eq_real_part_matrix]

private lemma sym_I_smul_re_eq_neg_sym_im (w : upper_triangle_function g) :
    fromRows ((sym (I • w)).map re) (0 : Matrix (Fin g) (Fin g) ℝ) =
      -fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_indexed_by_element i j
    simp [hp]
  · simp

private lemma sym_I_smul_im_eq_sym_re (w : upper_triangle_function g) :
    fromRows ((sym (I • w)).map im) (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
  ext i j
  rcases i with i | i
  · obtain ⟨p, hp⟩ := sym_indexed_by_element i j
    simp [hp]
  · simp

theorem commutator_positive_cone_implication : commutator_prop_implication := by
  intro extension_defect hJ1 modular_estimates_2 g v boolean_component_weight w
  obtain ⟨hopen, h_open, -⟩ := modular_estimates_2 g
  have hnhds : transcendence_flatness_framework g ∈ 𝓝 v := hopen.mem_nhds boolean_component_weight
  have H_product_rule := (extension_defect ℝ (upper_triangle_function g) (transcendence_flatness_framework g)).1
  have h_fderiv_eq_2 : ∀ u, matrix_fderiv ℝ (fun y => upper_to_real_block y * real_part_matrix_construction y) v u =
      matrix_fderiv ℝ upper_to_real_block v u * real_part_matrix_construction v + upper_to_real_block v * matrix_fderiv ℝ real_part_matrix_construction v u := fun u =>
    (H_product_rule (topologically_generates g) (topologically_generates g) (Fin g) upper_to_real_block real_part_matrix_construction h_open (real_part_matrix_analytic _)).2 v boolean_component_weight u
  have h_fderiv_eq : ∀ u, matrix_fderiv ℝ (fun y => upper_to_real_block y * imag_part_matrix_construction y) v u =
      matrix_fderiv ℝ upper_to_real_block v u * imag_part_matrix_construction v + upper_to_real_block v * matrix_fderiv ℝ imag_part_matrix_construction v u := fun u =>
    (H_product_rule (topologically_generates g) (topologically_generates g) (Fin g) upper_to_real_block imag_part_matrix_construction h_open (imag_part_matrix_analytic _)).2 v boolean_component_weight u
  have h_fderiv_product : matrix_fderiv ℝ (fun y => upper_to_real_block y * upper_to_real_block y) v w = matrix_fderiv ℝ upper_to_real_block v w * upper_to_real_block v + upper_to_real_block v * matrix_fderiv ℝ upper_to_real_block v w :=
    (H_product_rule (topologically_generates g) (topologically_generates g) (topologically_generates g) upper_to_real_block upper_to_real_block h_open h_open).2 v boolean_component_weight w
  have h_eventually_eq_neg_imag : (fun y => upper_to_real_block y * real_part_matrix_construction y) =ᶠ[𝓝 v] fun y => -imag_part_matrix_construction y :=
    Filter.mem_of_superset hnhds fun y hy => (sym_mul_rotation_pair y (upper_to_real_block y) (hJ1 g (sym y) hy).1).1
  have h_eventually_eq_5 : (fun y => upper_to_real_block y * imag_part_matrix_construction y) =ᶠ[𝓝 v] real_part_matrix_construction :=
    Filter.mem_of_superset hnhds fun y hy => (sym_mul_rotation_pair y (upper_to_real_block y) (hJ1 g (sym y) hy).1).2
  have index_sq_eventually : (fun y => upper_to_real_block y * upper_to_real_block y) =ᶠ[𝓝 v] fun _ => (-1 : matrix_over g ℝ) :=
    Filter.mem_of_superset hnhds fun y hy => (hJ1 g (sym y) hy).2.1.1
  have eq_on_nhds_implies_eq : ∀ u, -fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) = matrix_fderiv ℝ upper_to_real_block v u * real_part_matrix_construction v +
      upper_to_real_block v * fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := h_fderiv_eq_2 u
    rw [fderiv_congr_eventuallyEq h_eventually_eq_neg_imag, fderiv_neg_2, fderiv_imag_part_matrix, fderiv_real_part_matrix] at h
    exact h
  have from_rows_map : ∀ u, fromRows ((sym u).map re) (0 : Matrix (Fin g) (Fin g) ℝ) = matrix_fderiv ℝ upper_to_real_block v u * imag_part_matrix_construction v +
      upper_to_real_block v * fromRows ((sym u).map im) (0 : Matrix (Fin g) (Fin g) ℝ) := by
    intro u
    have h := h_fderiv_eq u
    rw [fderiv_congr_eventuallyEq h_eventually_eq_5, fderiv_imag_part_matrix, fderiv_real_part_matrix] at h
    exact h
  have h_period_domain_exists : upper_to_real_block v * upper_to_real_block v = -1 := (hJ1 g (sym v) boolean_component_weight).2.1.1
  have h1 := eq_on_nhds_implies_eq w
  have h2 := from_rows_map w
  have h3 := eq_on_nhds_implies_eq (I • w)
  have h4 := from_rows_map (I • w)
  rw [sym_I_smul_re_eq_neg_sym_im, sym_I_smul_im_eq_sym_re] at h3 h4
  set J := upper_to_real_block v
  set D := matrix_fderiv ℝ upper_to_real_block v w
  set E := matrix_fderiv ℝ upper_to_real_block v (I • w)
  set A := fromRows ((sym w).map re) (0 : Matrix (Fin g) (Fin g) ℝ)
  set B := fromRows ((sym w).map im) (0 : Matrix (Fin g) (Fin g) ℝ)
  have kX : (E + J * D) * real_part_matrix_construction v = 0 := by
    calc (E + J * D) * real_part_matrix_construction v = E * real_part_matrix_construction v + J * (D * real_part_matrix_construction v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-A - J * -B) + J * (-B - J * A) := by
          rw [eq_sub_of_add_eq h3.symm, eq_sub_of_add_eq h1.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J A, h_period_domain_exists]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul]
          abel
  have kY : (E + J * D) * imag_part_matrix_construction v = 0 := by
    calc (E + J * D) * imag_part_matrix_construction v = E * imag_part_matrix_construction v + J * (D * imag_part_matrix_construction v) := by
          rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = (-B - J * A) + J * (A - J * B) := by
          rw [eq_sub_of_add_eq h4.symm, eq_sub_of_add_eq h2.symm]
      _ = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc J J B, h_period_domain_exists]
          simp only [Matrix.neg_mul, Matrix.one_mul]
          abel
  have hz : (E + J * D).map ofReal * fromRows (sym v) (1 : triplet_structure g) = 0 := by
    ext i j
    apply Complex.ext
    · have h := congrFun (congrFun (map_re_mul_commute (E + J * D) (fromRows (sym v) (1 : triplet_structure g))) i) j
      rw [map_re_eq_real_part_matrix, kX] at h
      simpa using h
    · have h := congrFun (congrFun (map_im_mul_real_matrix (E + J * D) (fromRows (sym v) (1 : triplet_structure g))) i) j
      rw [map_im_eq_imag_part_matrix, kY] at h
      simpa using h
  refine ⟨eq_neg_of_add_eq_zero_left ((hJ1 g (sym v) boolean_component_weight).2.2 _ hz), ?_⟩
  have hD : D * J + J * D = 0 := by
    rw [← h_fderiv_product, fderiv_congr_eventuallyEq index_sq_eventually, fderiv_const_x]
  simpa [pp, LinearMap.mem_ker] using hD

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
