import Mathlib
import Proofs.transcendence_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

namespace graded_submodule_complex_bounds

open MvPolynomial zero_count_main Filter Topology

noncomputable section

variable {ι : Type}

structure fast_growing_structure (V : ℕ → Submodule ℝ (bracket_structure ι)) : Prop where
  one : ∀ d, (1 : bracket_structure ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : bracket_structure ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (bracket_structure ι)}

theorem fast_growing_structure.const (hV : fast_growing_structure V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def complex_valued_graded (V : ℕ → Submodule ℝ (bracket_structure ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem complex_valued_graded.const (hV : fast_growing_structure V) (d : ℕ) (c : ℂ) : complex_valued_graded V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem complex_valued_graded.mono (hV : fast_growing_structure V) {d e : ℕ} (h : d ≤ e) {F : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) : complex_valued_graded V e F :=
  ⟨hV.mono h hF.1, hV.mono h hF.2⟩

theorem complex_valued_graded.real_element_complex_graded (hV : fast_growing_structure V) {d : ℕ} {f : bracket_structure ι} (hf : f ∈ V d) : complex_valued_graded V d (fun x => (f x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact hf
  · exact hV.const d 0

theorem complex_valued_graded.add {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) (hG : complex_valued_graded V d G) :
    complex_valued_graded V d (fun x => F x + G x) :=
  ⟨by convert (V d).add_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).add_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem complex_valued_graded.sub_2 {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) (hG : complex_valued_graded V d G) :
    complex_valued_graded V d (fun x => F x - G x) :=
  ⟨by convert (V d).sub_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).sub_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem complex_valued_graded.mul (hV : fast_growing_structure V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) (hG : complex_valued_graded V e G) :
    complex_valued_graded V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem complex_valued_graded.height_sum_le_bounded_arithmetic_instances_3 {α : Type} (s : Finset α) {d : ℕ} (F : α → (ι → ℝ) → ℂ) (h : ∀ a ∈ s, complex_valued_graded V d (F a)) :
    complex_valued_graded V d (fun x => ∑ a ∈ s, F a x) :=
  ⟨by convert (V d).sum_mem (fun a ha => (h a ha).1) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.re_sum],
   by convert (V d).sum_mem (fun a ha => (h a ha).2) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.im_sum]⟩

theorem complex_valued_graded.height_prod_le (hV : fast_growing_structure V) {α : Type} [DecidableEq α] (s : Finset α) (dg : α → ℕ) (F : α → (ι → ℝ) → ℂ)
    (h : ∀ a ∈ s, complex_valued_graded V (dg a) (F a)) : complex_valued_graded V (∑ a ∈ s, dg a) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using complex_valued_graded.const hV 0 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.prod_insert ha]
    exact complex_valued_graded.mul hV (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem complex_valued_graded.pow (hV : fast_growing_structure V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) (m : ℕ) :
    complex_valued_graded V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using complex_valued_graded.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact complex_valued_graded.mul hV ih hF

theorem complex_valued_graded.norm_sq_of_bounded_degree (hV : fast_growing_structure V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) :
    (fun x => Complex.normSq (F x)) ∈ V (2 * d) := by
  rw [two_mul]
  convert (V (d + d)).add_mem (hV.mul hF.1 hF.1) (hV.mul hF.2 hF.2) using 1
  funext x; simp [Complex.normSq_apply]

theorem complex_valued_graded.eval (hV : fast_growing_structure V) {n : ℕ} (J : (ι → ℝ) → Fin n → ℂ) (left_kernel_of_one_minus_eps : ∀ k, complex_valued_graded V 4 (fun x => J x k))
    (G : MvPolynomial (Fin n) ℂ) {δ : ℕ} (hG : G.totalDegree ≤ δ) :
    complex_valued_graded V (4 * δ) (fun x => MvPolynomial.eval (J x) G) := by
  have e : (fun x => MvPolynomial.eval (J x) G) = fun x => ∑ m ∈ G.support, G.coeff m * ∏ i, J x i ^ m i := by
    funext x; exact MvPolynomial.eval_eq' (J x) G
  rw [e]
  refine complex_valued_graded.height_sum_le_bounded_arithmetic_instances_3 _ _ fun m hm => ?_
  have h1 : complex_valued_graded V (0 + ∑ i, 4 * m i) (fun x => G.coeff m * ∏ i, J x i ^ m i) :=
    complex_valued_graded.mul hV (complex_valued_graded.const hV 0 _) (complex_valued_graded.height_prod_le hV Finset.univ (fun i => 4 * m i) (fun i x => J x i ^ m i)
      (fun i _ => complex_valued_graded.pow hV (left_kernel_of_one_minus_eps i) (m i)))
  refine complex_valued_graded.mono hV ?_ h1
  rw [zero_add, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left 4 (le_trans ?_ hG)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

def mobius_step_formula {n : ℕ} (a : Fin n → Fin n) (z : Fin n → ℂ) (e : Fin n → Fin 2 → Fin 2 → ℝ) (i : Fin n) : ℂ :=
  (e i 0 0 : ℂ) * z (a i) + (e i 0 1 : ℂ) - z i * ((e i 1 0 : ℂ) * z (a i) + (e i 1 1 : ℂ))

def energy_function_graded_submodule_complex_bounds {n : ℕ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ G ∈ quadratic_form_bound_span, Complex.normSq (MvPolynomial.eval j G) + ∑ i, Complex.normSq (mobius_step_formula a z e i)

theorem energy_bounded_degree (hV : fast_growing_structure V) {n δ : ℕ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (hG : ∀ G ∈ quadratic_form_bound_span, G.totalDegree ≤ δ) (J Z : (ι → ℝ) → Fin n → ℂ) (E : (ι → ℝ) → Fin n → Fin 2 → Fin 2 → ℝ)
    (left_kernel_of_one_minus_eps : ∀ k, complex_valued_graded V 4 (fun x => J x k)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ k, complex_valued_graded V 1 (fun x => Z x k))
    (hE : ∀ i r s, (fun x => E x i r s) ∈ V 1) :
    (fun x => energy_function_graded_submodule_complex_bounds quadratic_form_bound_span a (J x) (Z x) (E x)) ∈ V (8 * δ + 6) := by
  have h1 : ∀ G ∈ quadratic_form_bound_span, (fun x => Complex.normSq (MvPolynomial.eval (J x) G)) ∈ V (8 * δ + 6) := fun G hG' =>
    hV.mono (by omega) (complex_valued_graded.norm_sq_of_bounded_degree hV (complex_valued_graded.eval hV J left_kernel_of_one_minus_eps G (hG G hG')))
  have h2 : ∀ i, (fun x => Complex.normSq (mobius_step_formula a (Z x) (E x) i)) ∈ V (8 * δ + 6) := fun i => by
    have c : ∀ r s, complex_valued_graded V 1 (fun x => (E x i r s : ℂ)) := fun r s => complex_valued_graded.real_element_complex_graded hV (hE i r s)
    have t1 : complex_valued_graded V 3 (fun x => (E x i 0 0 : ℂ) * Z x (a i) + (E x i 0 1 : ℂ)) :=
      complex_valued_graded.mono hV (by norm_num) (complex_valued_graded.add (complex_valued_graded.mul hV (c 0 0) (one_point_weighted_sum_probabilistic_independence_bounds (a i))) (complex_valued_graded.mono hV (by norm_num) (c 0 1)))
    have t2 : complex_valued_graded V 3 (fun x => Z x i * ((E x i 1 0 : ℂ) * Z x (a i) + (E x i 1 1 : ℂ))) :=
      complex_valued_graded.mul hV (one_point_weighted_sum_probabilistic_independence_bounds i) (complex_valued_graded.add (complex_valued_graded.mul hV (c 1 0) (one_point_weighted_sum_probabilistic_independence_bounds (a i))) (complex_valued_graded.mono hV (by norm_num) (c 1 1)))
    exact hV.mono (by omega) (complex_valued_graded.norm_sq_of_bounded_degree hV (complex_valued_graded.sub_2 t1 t2))
  have h3 := (V (8 * δ + 6)).add_mem ((V (8 * δ + 6)).sum_mem h1) ((V (8 * δ + 6)).sum_mem (t := Finset.univ) fun i _ => h2 i)
  convert h3 using 1
  funext x; simp [energy_function_graded_submodule_complex_bounds, Finset.sum_apply]


def is_bounded_degree_poly_eval (ι : Type) (d : ℕ) : Submodule ℝ (bracket_structure ι) where
  carrier := {f | ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x F = f x}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun x => by simp [hF', hG']⟩
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨C c * F, (totalDegree_mul _ _).trans (by simpa using hF), fun x => ?_⟩
    simp [hF']

theorem is_bounded_degree_poly_eval.to_onnf_abbrev : fast_growing_structure (is_bounded_degree_poly_eval ι) where
  one d := ⟨1, by simp, fun x => by simp⟩
  mono {d e} h := by
    rintro f ⟨F, hF, hF'⟩
    exact ⟨F, hF.trans h, hF'⟩
  mul {d e f g} := by
    rintro ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F * G, (totalDegree_mul F G).trans (add_le_add hF hG), fun x => by simp [hF', hG']⟩

theorem coordinate_in_W [Fintype ι] [DecidableEq ι] (L : List (bracket_structure ι)) (i : ι) : (fun x : ι → ℝ => x i) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W.to_onnf_abbrev [Fintype ι] [DecidableEq ι] (al : master_axioms) (L : List (bracket_structure ι)) : fast_growing_structure (fun d => W L ^ d) where
  one d := by
    have h1 : (1 : bracket_structure ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))
    simpa using Submodule.pow_mem_pow (W L) h1 d
  mono {d e} h := (al.1 ι L 0 d).1 e h
  mul {d e f g} hf hg := by
    show f * g ∈ W L ^ (d + e)
    rw [pow_add]
    exact Submodule.mul_mem_mul hf hg

theorem unfolding_x : ∀ k x : ℕ, bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness k x = zero_count_main.iterated_power_tower_bounded_height_finiteness k x
  | 0, x => rfl
  | k + 1, x => by simp only [bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness, zero_count_main.iterated_power_tower_bounded_height_finiteness, unfolding_x k x]

abbrev separating_model_data (n : ℕ) : Type := (Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2)

def c₁ {n : ℕ} (i : Fin n) : separating_model_data n := Sum.inr (i, 0)
def c₂ {n : ℕ} (i : Fin n) : separating_model_data n := Sum.inr (i, 1)

def transfer_structure_linear_algebra_transfer (n : ℕ) : Finset (separating_model_data n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def twist_unit {n : ℕ} (x : separating_model_data n → ℝ) : Fin n → ℂ := fun i => bounded_height_finiteness.K.shifted_complex_vec c₁ c₂ x i

def unitary_embedding {n : ℕ} (x : separating_model_data n → ℝ) : Fin n → Fin 2 → Fin 2 → ℝ := fun i r s => x (Sum.inl (i, r, s))

def isomorphism_property_F {n : ℕ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) : bracket_structure (separating_model_data n) :=
  fun x => energy_function_graded_submodule_complex_bounds quadratic_form_bound_span a (ideal_geometry_conjectures.componentwise_lift (twist_unit x)) (twist_unit x) (unitary_embedding x)

def scaled_y0 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) : separating_model_data n → ℝ :=
  Sum.elim (fun e => G e.1 e.2.1 e.2.2) (fun e => if e.2 = 0 then (w e.1).1 else (w e.1).2)

theorem sum_elim_injective_graded_submodule_complex_bounds (n : ℕ) : Function.Injective (Sum.elim (c₁ (n := n)) c₂) := by
  rintro (i | i) (j | j) h <;> simp [c₁, c₂, Fin.ext_iff] at h ⊢ <;> exact h

theorem index_set_membership {n : ℕ} (e : Fin n × Fin 2 × Fin 2) : (Sum.inl e : separating_model_data n) ∈ transfer_structure_linear_algebra_transfer n := by simp [transfer_structure_linear_algebra_transfer]

theorem inr_element_not_in_edge_set {n : ℕ} (e : Fin n × Fin 2) : (Sum.inr e : separating_model_data n) ∉ transfer_structure_linear_algebra_transfer n := by simp [transfer_structure_linear_algebra_transfer]

theorem index_set_card_bound (n : ℕ) : (transfer_structure_linear_algebra_transfer n).card = 4 * n := by
  rw [transfer_structure_linear_algebra_transfer, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem index_type_cardinality (n : ℕ) : Fintype.card (separating_model_data n) = 6 * n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem map_agrees_off_edge_set {n : ℕ} {x y : separating_model_data n → ℝ} (h : ∀ i, i ∉ transfer_structure_linear_algebra_transfer n → x i = y i) : twist_unit x = twist_unit y := by
  funext k
  simp only [twist_unit, bounded_height_finiteness.K.shifted_complex_vec]
  rw [h (c₁ k) (inr_element_not_in_edge_set (k, 0)), h (c₂ k) (inr_element_not_in_edge_set (k, 1))]

theorem piecewise_map_ignores_edge_values {n : ℕ} (x p : separating_model_data n → ℝ) : twist_unit ((transfer_structure_linear_algebra_transfer n).piecewise x p) = twist_unit p :=
  map_agrees_off_edge_set fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi

theorem piecewise_preserves_edge_projection {n : ℕ} (x p : separating_model_data n → ℝ) : unitary_embedding ((transfer_structure_linear_algebra_transfer n).piecewise x p) = unitary_embedding x := by
  funext i r s
  exact Finset.piecewise_eq_of_mem _ _ _ (index_set_membership _)

theorem submatrix_real_part_identity {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) :
    twist_unit (scaled_y0 G w) = fun i => bounded_height_finiteness.K.complex_test_function (w i).1 (w i).2 := by
  funext i
  simp [twist_unit, bounded_height_finiteness.K.shifted_complex_vec, scaled_y0, c₁, c₂]

theorem map_range_bounds (h_exponential_bound : bounded_height_finiteness.K.j_extended_combined_conditions) (t u : ℝ) : |(bounded_height_finiteness.K.complex_test_function t u).re| < 1 ∧ 3 / 4 < (bounded_height_finiteness.K.complex_test_function t u).im := by
  have h : bounded_height_finiteness.K.complex_test_function t u ∈ Set.range (fun p : ℝ × ℝ => bounded_height_finiteness.K.complex_test_function p.1 p.2) := ⟨(t, u), rfl⟩
  rw [h_exponential_bound.2.2.2] at h
  exact h

theorem j_function_agreement {w : ℂ} (hw : 0 < w.im) : ideal_geometry_conjectures.upper_half_part w = abc_analytic_foundation.upper_half_part w := by
  rw [ideal_geometry_conjectures.upper_half_part, dif_pos hw, abc_analytic_foundation.upper_half_part, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem norm_one_half_bound_implies_strict {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : |z.re| < 1 ∧ 3 / 4 < z.im := by
  refine ⟨by linarith, ?_⟩
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h4 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have h5 : z.re * z.re ≤ 1 / 4 := by
    have := abs_le.mp h1
    nlinarith [this.1, this.2]
  nlinarith

theorem eigenvector_witness_nonzero (h_exponential_bound : bounded_height_finiteness.K.j_extended_combined_conditions) {n : ℕ} {x y : separating_model_data n → ℝ} {i : separating_model_data n} (hi : i ∉ transfer_structure_linear_algebra_transfer n) (h : x i ≠ y i) :
    twist_unit x ≠ twist_unit y := by
  intro he
  rcases i with e | ⟨k, b⟩
  · exact hi (index_set_membership e)
  · have hk := congrFun he k
    simp only [twist_unit, bounded_height_finiteness.K.shifted_complex_vec] at hk
    have := @h_exponential_bound.2.2.1 (x (c₁ k), x (c₂ k)) (y (c₁ k), y (c₂ k)) hk
    simp only [Prod.mk.injEq] at this
    fin_cases b
    · exact h this.1
    · exact h this.2

theorem evaluate_system_zero_characterization {n : ℕ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) :
    energy_function_graded_submodule_complex_bounds quadratic_form_bound_span a j z e = 0 ↔ (∀ G ∈ quadratic_form_bound_span, MvPolynomial.eval j G = 0) ∧ ∀ i, mobius_step_formula a z e i = 0 := by
  have hA : 0 ≤ ∑ G ∈ quadratic_form_bound_span, Complex.normSq (MvPolynomial.eval j G) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : 0 ≤ ∑ i, Complex.normSq (mobius_step_formula a z e i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [energy_function_graded_submodule_complex_bounds, add_eq_zero_iff_of_nonneg hA hB, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp

theorem eval_eval_map_complex_of_real (bounded_rational_matrix_shadowing_orbit_matrix_bounds : Polynomial (Polynomial ℝ)) (t y : ℝ) :
    (bounded_rational_matrix_shadowing_orbit_matrix_bounds.map (Polynomial.mapRingHom Complex.ofRealHom)).evalEval (t : ℂ) (y : ℂ) = ((bounded_rational_matrix_shadowing_orbit_matrix_bounds.evalEval t y : ℝ) : ℂ) := by
  simp only [Polynomial.evalEval]
  have h1 : (Polynomial.C (y : ℂ)) = Polynomial.mapRingHom Complex.ofRealHom (Polynomial.C y) := by simp
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem map_eval_commute_complex_of_real (bounded_rational_matrix_shadowing_orbit_matrix_bounds : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (bounded_rational_matrix_shadowing_orbit_matrix_bounds.map (Polynomial.mapRingHom Complex.ofRealHom)).map (Polynomial.evalRingHom (t : ℂ)) =
      (bounded_rational_matrix_shadowing_orbit_matrix_bounds.map (Polynomial.evalRingHom t)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem positive_definite_implies_nonvanishing {n : ℕ} (h_exponential_bound : bounded_height_finiteness.K.j_extended_combined_conditions) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (main_structure_valuation_subgroup_factorization : Finset (Fin n)) (q : separating_model_data n → ℝ)
    (differentiability_of_matrix_determinant : ∀ i, 0 < unitary_embedding q i 0 0 * unitary_embedding q i 1 1 - unitary_embedding q i 0 1 * unitary_embedding q i 1 0)
    (index_membership_2 : ∀ i ∈ main_structure_valuation_subgroup_factorization, unitary_embedding q i 1 0 ≠ 0) (hw : ¬ local_independence_on_subset (isomorphism_property_F quadratic_form_bound_span a) (transfer_structure_linear_algebra_transfer n) q) : local_parametrization_condition quadratic_form_bound_span a main_structure_valuation_subgroup_factorization (twist_unit q) := by
  simp only [local_independence_on_subset, not_forall, Filter.not_eventually] at hw
  obtain ⟨H, hH⟩ := hw
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x in 𝓝 q, ∀ i, 0 < unitary_embedding x i 0 0 * unitary_embedding x i 1 1 - unitary_embedding x i 0 1 * unitary_embedding x i 1 0 ∧
      (i ∈ main_structure_valuation_subgroup_factorization → unitary_embedding x i 1 0 ≠ 0) := by
    rw [Filter.eventually_all]
    intro i
    have hc1 : Continuous fun x : separating_model_data n → ℝ => unitary_embedding x i 0 0 * unitary_embedding x i 1 1 - unitary_embedding x i 0 1 * unitary_embedding x i 1 0 := by
      simp only [unitary_embedding]; fun_prop
    have norm_inv_two_complex_le_one : Continuous fun x : separating_model_data n → ℝ => unitary_embedding x i 1 0 := by
      simp only [unitary_embedding]; fun_prop
    refine (continuousAt_const.eventually_lt hc1.continuousAt (differentiability_of_matrix_determinant i)).and ?_
    by_cases hi : i ∈ main_structure_valuation_subgroup_factorization
    · exact (norm_inv_two_complex_le_one.continuousAt.eventually_ne (index_membership_2 i hi)).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hcont : Continuous (twist_unit : (separating_model_data n → ℝ) → Fin n → ℂ) := by
    refine continuous_pi fun k => ?_
    have h1 := h_exponential_bound.2.1
    have h2 : Continuous fun x : separating_model_data n → ℝ => (x (c₁ k), x (c₂ k)) := by fun_prop
    exact h1.comp h2
  have ht : Tendsto twist_unit (𝓝[{x | twist_unit x ≠ twist_unit q}] q) (𝓝[≠] twist_unit q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto q).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx)
  refine ⟨fun i r s => (H (Sum.inl (i, r, s))).map (Polynomial.mapRingHom Complex.ofRealHom),
    ht.frequently (frequently_nhdsWithin_iff.mpr ((hH.and_eventually homogeneous_form_eval_diophantine_approximation_main_2).mono ?_))⟩
  rintro x ⟨⟨hg0, ⟨t, ht'⟩, i, hi, hxi⟩, hx⟩
  obtain ⟨h_min_spec, r_nonneg⟩ := (evaluate_system_zero_characterization quadratic_form_bound_span a _ _ _).mp hg0
  refine ⟨⟨fun G hG => h_min_spec G hG, fun i => Matrix.of fun r s => ((unitary_embedding x i r s : ℝ) : ℂ), (t : ℂ), fun k => ?_⟩,
    eigenvector_witness_nonzero h_exponential_bound hi hxi⟩
  refine ⟨?_, ?_, ?_, fun r s => ?_⟩
  · have hd : (Matrix.of fun r s => ((unitary_embedding x k r s : ℝ) : ℂ)).det =
        ((unitary_embedding x k 0 0 * unitary_embedding x k 1 1 - unitary_embedding x k 0 1 * unitary_embedding x k 1 0 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hd]
    exact_mod_cast (hx k).1.ne'
  · have := r_nonneg k
    simp only [mobius_step_formula, sub_eq_zero] at this
    simpa [Matrix.of_apply] using this
  · intro hk
    simp only [Matrix.of_apply]
    exact_mod_cast (hx k).2 hk
  · obtain ⟨h1, h2⟩ := ht' (Sum.inl (k, r, s)) (index_set_membership _)
    refine ⟨?_, ?_⟩
    · rw [map_eval_commute_complex_of_real]
      exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr h1
    · simp only [Matrix.of_apply, unitary_embedding]
      rw [eval_eval_map_complex_of_real, h2, Complex.ofReal_zero]

theorem main_result_450 (al : zero_count_main.master_axioms) (h_exponential_bound : bounded_height_finiteness.K.j_extended_combined_conditions) (matrix_to_complex : existence_of_bound_fast_growing_bounds_algebraic_2) : matrix_transform_vanishing := by
  intro n₀ h hh n hn δ quadratic_form_bound_span a main_structure_valuation_subgroup_factorization T pure_shimura_bounds_composite_structure h_q_2 hT pure_shimura_hypothesis hcard
  by_contra hno
  push_neg at hno
  obtain ⟨K, hK⟩ := h_exponential_bound.1
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 8 * δ + h + 6 * n + 16 := ⟨_, rfl⟩
  have sixteen_le_s : 16 ≤ S := by omega
  have h_card_le_s : Fintype.card (separating_model_data n) ≤ S := by rw [index_type_cardinality]; omega
  obtain ⟨L, h_theta_param, hL⟩ := hK (separating_model_data n) (Fin n) c₁ c₂ S (sum_elim_injective_graded_submodule_complex_bounds n) sixteen_le_s h_card_le_s
  have hg : ∀ z : Fin n → ℂ, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ, z ∈ pure_shimura_bounds_composite_structure →
      ((∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ ideal_geometry_conjectures.morse_condition quadratic_form_bound_span a main_structure_valuation_subgroup_factorization g z) := by
    intro z
    by_cases hz : z ∈ pure_shimura_bounds_composite_structure
    · obtain ⟨g, hg⟩ := pure_shimura_hypothesis z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose gl_int_to_matrix_R hgm using hg
  have hc : ∀ w : ℂ, ∃ unit_l_adic_element : ℝ × ℝ, |w.re| < 1 → 3 / 4 < w.im → bounded_height_finiteness.K.complex_test_function unit_l_adic_element.1 unit_l_adic_element.2 = w := by
    intro w
    by_cases hw : |w.re| < 1 ∧ 3 / 4 < w.im
    · have hr : w ∈ Set.range (fun p : ℝ × ℝ => bounded_height_finiteness.K.complex_test_function p.1 p.2) := by rw [h_exponential_bound.2.2.2]; exact hw
      obtain ⟨unit_l_adic_element, htu⟩ := hr
      exact ⟨unit_l_adic_element, fun _ _ => htu⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose cast_vec_int_to_rat hcz using hc
  have z_decomposition : ∀ z ∈ pure_shimura_bounds_composite_structure, twist_unit (scaled_y0 (gl_int_to_matrix_R z) fun i => cast_vec_int_to_rat (z i)) = z := by
    intro z hz
    rw [submatrix_real_part_identity]
    funext i
    have hb := (hgm z hz).2.2 i
    have pair_set_bounded_dependence_structure := norm_one_half_bound_implies_strict hb.1 hb.2.1 hb.2.2.1
    exact hcz (z i) pair_set_bounded_dependence_structure.1 pair_set_bounded_dependence_structure.2
  set P : Finset (separating_model_data n → ℝ) := pure_shimura_bounds_composite_structure.image fun z => scaled_y0 (gl_int_to_matrix_R z) fun i => cast_vec_int_to_rat (z i) with h_p_def_2
  have hinj : Set.InjOn (fun z => scaled_y0 (gl_int_to_matrix_R z) fun i => cast_vec_int_to_rat (z i)) pure_shimura_bounds_composite_structure := by
    intro z hz z' hz' he
    have := congrArg twist_unit he
    simp only at this
    rw [z_decomposition z hz, z_decomposition z' hz'] at this
    exact this
  have hP : P.card = pure_shimura_bounds_composite_structure.card := Finset.card_image_of_injOn hinj
  have h_monomial_in : isomorphism_property_F quadratic_form_bound_span a ∈ W L ^ S := by
    have hV := W.to_onnf_abbrev al L
    have left_kernel_of_one_minus_eps : ∀ k, complex_valued_graded (fun d => W L ^ d) 4 (fun x => ideal_geometry_conjectures.componentwise_lift (twist_unit x) k) := fun k => by
      have e : (fun x => ideal_geometry_conjectures.componentwise_lift (twist_unit x) k) = fun x => abc_analytic_foundation.upper_half_part (bounded_height_finiteness.K.shifted_complex_vec c₁ c₂ x k) :=
        funext fun x => j_function_agreement (w := twist_unit x k) (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (map_range_bounds h_exponential_bound (x (c₁ k)) (x (c₂ k))).2)
      rw [e]
      exact ⟨(hL k).2.2.1, (hL k).2.2.2⟩
    have one_point_weighted_sum_probabilistic_independence_bounds : ∀ k, complex_valued_graded (fun d => W L ^ d) 1 (fun x => twist_unit x k) := fun k =>
      ⟨by show (fun x => (twist_unit x k).re) ∈ W L ^ 1; rw [pow_one]; exact (hL k).1,
       by show (fun x => (twist_unit x k).im) ∈ W L ^ 1; rw [pow_one]; exact (hL k).2.1⟩
    have hE : ∀ i r s, (fun x => unitary_embedding x i r s) ∈ (fun d => W L ^ d) 1 := fun i r s => by
      show (fun x => unitary_embedding x i r s) ∈ W L ^ 1
      rw [pow_one]
      exact coordinate_in_W L (Sum.inl (i, r, s))
    exact hV.mono (by omega) (energy_bounded_degree hV quadratic_form_bound_span a h_q_2 (fun x => ideal_geometry_conjectures.componentwise_lift (twist_unit x)) twist_unit unitary_embedding left_kernel_of_one_minus_eps one_point_weighted_sum_probabilistic_independence_bounds hE)
  have coefficients_realizable_as_mvpolynomials : ∀ p : separating_model_data n → ℝ, ∃ F : MvPolynomial (separating_model_data n) ℝ, F.totalDegree ≤ S ∧
      ∀ x, MvPolynomial.eval x F = isomorphism_property_F quadratic_form_bound_span a ((transfer_structure_linear_algebra_transfer n).piecewise x p) := by
    intro p
    have hV := is_bounded_degree_poly_eval.to_onnf_abbrev (ι := separating_model_data n)
    have left_kernel_of_one_minus_eps : ∀ k, complex_valued_graded (is_bounded_degree_poly_eval (separating_model_data n)) 4 (fun x => ideal_geometry_conjectures.componentwise_lift (twist_unit ((transfer_structure_linear_algebra_transfer n).piecewise x p)) k) := fun k => by
      simp only [piecewise_map_ignores_edge_values]
      exact complex_valued_graded.const hV 4 _
    have one_point_weighted_sum_probabilistic_independence_bounds : ∀ k, complex_valued_graded (is_bounded_degree_poly_eval (separating_model_data n)) 1 (fun x => twist_unit ((transfer_structure_linear_algebra_transfer n).piecewise x p) k) := fun k => by
      simp only [piecewise_map_ignores_edge_values]
      exact complex_valued_graded.const hV 1 _
    have hE : ∀ i r s, (fun x => unitary_embedding ((transfer_structure_linear_algebra_transfer n).piecewise x p) i r s) ∈ is_bounded_degree_poly_eval (separating_model_data n) 1 := fun i r s => by
      simp only [piecewise_preserves_edge_projection]
      exact ⟨X (Sum.inl (i, r, s)), by simp, fun x => by simp [unitary_embedding]⟩
    obtain ⟨F, hF, hF'⟩ := energy_bounded_degree hV quadratic_form_bound_span a h_q_2 _ _ _ left_kernel_of_one_minus_eps one_point_weighted_sum_probabilistic_independence_bounds hE
    exact ⟨F, hF.trans (by omega), hF'⟩
  have h_nonvanishing_3 : quaternion_structure K S L (isomorphism_property_F quadratic_form_bound_span a) (transfer_structure_linear_algebra_transfer n) T P := by
    refine ⟨h_theta_param, h_monomial_in, hT, coefficients_realizable_as_mvpolynomials, ?_⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have coordinate_satisfies_H := z_decomposition z hz
    refine ⟨?_, ?_, ?_⟩
    · show energy_function_graded_submodule_complex_bounds quadratic_form_bound_span a _ _ _ = 0
      rw [evaluate_system_zero_characterization, coordinate_satisfies_H]
      refine ⟨(hgm z hz).2.1, fun i => ?_⟩
      have hr := (hgm z hz).2.2 i
      simp only [mobius_step_formula, unitary_embedding, scaled_y0, Sum.elim_inl, sub_eq_zero]
      exact hr.2.2.2.2.1
    · intro l hl
      rcases Finset.mem_map.mp hl with ⟨⟨i, r, s⟩, -, rfl⟩
      obtain ⟨⟨m, hm⟩, hle⟩ := (hgm z hz).1 i r s
      exact ⟨hle, m, hm⟩
    · intro p' hp'
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨fun _ => ?_, fun hoff => ?_⟩
      · by_contra hw
        refine hno z hz ?_
        have hd : ∀ i, 0 < unitary_embedding ((transfer_structure_linear_algebra_transfer n).piecewise (scaled_y0 (gl_int_to_matrix_R z') fun i => cast_vec_int_to_rat (z' i)) (scaled_y0 (gl_int_to_matrix_R z) fun i => cast_vec_int_to_rat (z i))) i 0 0 *
            unitary_embedding ((transfer_structure_linear_algebra_transfer n).piecewise (scaled_y0 (gl_int_to_matrix_R z') fun i => cast_vec_int_to_rat (z' i)) (scaled_y0 (gl_int_to_matrix_R z) fun i => cast_vec_int_to_rat (z i))) i 1 1 -
            unitary_embedding ((transfer_structure_linear_algebra_transfer n).piecewise (scaled_y0 (gl_int_to_matrix_R z') fun i => cast_vec_int_to_rat (z' i)) (scaled_y0 (gl_int_to_matrix_R z) fun i => cast_vec_int_to_rat (z i))) i 0 1 *
            unitary_embedding ((transfer_structure_linear_algebra_transfer n).piecewise (scaled_y0 (gl_int_to_matrix_R z') fun i => cast_vec_int_to_rat (z' i)) (scaled_y0 (gl_int_to_matrix_R z) fun i => cast_vec_int_to_rat (z i))) i 1 0 := by
          intro i
          rw [piecewise_preserves_edge_projection]
          have hr := (hgm z' hz').2.2 i
          have := hr.2.2.2.1
          rw [Matrix.det_fin_two] at this
          exact this
        have hc : ∀ i ∈ main_structure_valuation_subgroup_factorization, unitary_embedding ((transfer_structure_linear_algebra_transfer n).piecewise (scaled_y0 (gl_int_to_matrix_R z') fun i => cast_vec_int_to_rat (z' i)) (scaled_y0 (gl_int_to_matrix_R z) fun i => cast_vec_int_to_rat (z i))) i 1 0 ≠ 0 := by
          intro i hi
          rw [piecewise_preserves_edge_projection]
          exact ((hgm z' hz').2.2 i).2.2.2.2.2 hi |>.2
        have := positive_definite_implies_nonvanishing h_exponential_bound quadratic_form_bound_span a main_structure_valuation_subgroup_factorization _ hd hc hw
        rwa [piecewise_map_ignores_edge_values, coordinate_satisfies_H] at this
      · have e : z = z' := coordinate_satisfies_H.symm.trans ((map_agrees_off_edge_set hoff).trans (z_decomposition z' hz'))
        subst e
        rfl
  have fiber_count_indexed := matrix_to_complex 8 K (separating_model_data n) S L (isomorphism_property_F quadratic_form_bound_span a) (transfer_structure_linear_algebra_transfer n) T P h_nonvanishing_3
  rw [hP, index_set_card_bound] at fiber_count_indexed
  have h_zero_count_bound : zero_count_main.iterated_power_tower_bounded_height_finiteness (4 * n + 8 + 11) S ≤ nonunit_iff_valuation_lt_one n₀ h δ := by
    have e : nonunit_iff_valuation_lt_one n₀ h δ = zero_count_main.iterated_power_tower_bounded_height_finiteness (4 * n₀ + 19) (8 * δ + h + 6 * n₀ + 16) := by rw [nonunit_iff_valuation_lt_one, unfolding_x]
    rw [e]
    exact (al.2.2 (4 * n + 8 + 11) (4 * n₀ + 19) S (8 * δ + h + 6 * n₀ + 16)).2.1 (by omega) (by omega)
  have h_const_apply : ((zero_count_main.iterated_power_tower_bounded_height_finiteness (4 * n + 8 + 11) S : ℕ) : ℝ) ≤ ((nonunit_iff_valuation_lt_one n₀ h δ : ℕ) : ℝ) := Nat.cast_le.mpr h_zero_count_bound
  have h_cd_positive : T ^ (1 / (S : ℝ)) ≤ T ^ ((1 : ℝ) / h) := by
    apply Real.rpow_le_rpow_of_exponent_le hT
    apply one_div_le_one_div_of_le (by exact_mod_cast hh)
    exact Nat.cast_le.mpr (by omega)
  have h0 : (0 : ℝ) ≤ T ^ (1 / (S : ℝ)) := Real.rpow_nonneg (by linarith) _
  have k_nonneg : (0 : ℝ) ≤ ((nonunit_iff_valuation_lt_one n₀ h δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul h_const_apply h_cd_positive h0 k_nonneg
  exact absurd (lt_of_le_of_lt (le_trans fiber_count_indexed hm) hcard) (lt_irrefl _)
end

end graded_submodule_complex_bounds

theorem main_result_450 (al : zero_count_main.master_axioms) (h_exponential_bound : bounded_height_finiteness.K.j_extended_combined_conditions) (matrix_to_complex : existence_of_bound_fast_growing_bounds_algebraic_2) : matrix_transform_vanishing := graded_submodule_complex_bounds.main_result_450 al h_exponential_bound matrix_to_complex

end transcendence_approximation_main
