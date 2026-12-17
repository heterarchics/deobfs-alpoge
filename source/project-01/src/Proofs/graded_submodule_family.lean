import Mathlib
import Proofs.transcendence_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

namespace graded_submodule_complex_bounds

open MvPolynomial zero_count_main Filter Topology

noncomputable section

variable {ι : Type}

structure graded_submodule_family (V : ℕ → Submodule ℝ (expressible_with_equality_constraint ι)) : Prop where
  one : ∀ d, (1 : expressible_with_equality_constraint ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : expressible_with_equality_constraint ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (expressible_with_equality_constraint ι)}

theorem graded_submodule_family.const (hV : graded_submodule_family V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def complex_valued_graded (V : ℕ → Submodule ℝ (expressible_with_equality_constraint ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem complex_valued_graded.const (hV : graded_submodule_family V) (d : ℕ) (c : ℂ) : complex_valued_graded V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem complex_valued_graded.mono (hV : graded_submodule_family V) {d e : ℕ} (h : d ≤ e) {F : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) : complex_valued_graded V e F :=
  ⟨hV.mono h hF.1, hV.mono h hF.2⟩

theorem complex_valued_graded.real_element_complex_graded (hV : graded_submodule_family V) {d : ℕ} {f : expressible_with_equality_constraint ι} (hf : f ∈ V d) : complex_valued_graded V d (fun x => (f x : ℂ)) := by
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

theorem complex_valued_graded.mul (hV : graded_submodule_family V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) (hG : complex_valued_graded V e G) :
    complex_valued_graded V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem complex_valued_graded.G_sum {α : Type} (s : Finset α) {d : ℕ} (F : α → (ι → ℝ) → ℂ) (h : ∀ a ∈ s, complex_valued_graded V d (F a)) :
    complex_valued_graded V d (fun x => ∑ a ∈ s, F a x) :=
  ⟨by convert (V d).sum_mem (fun a ha => (h a ha).1) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.re_sum],
   by convert (V d).sum_mem (fun a ha => (h a ha).2) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.im_sum]⟩

theorem complex_valued_graded.prod_2 (hV : graded_submodule_family V) {α : Type} [DecidableEq α] (s : Finset α) (dg : α → ℕ) (F : α → (ι → ℝ) → ℂ)
    (h : ∀ a ∈ s, complex_valued_graded V (dg a) (F a)) : complex_valued_graded V (∑ a ∈ s, dg a) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using complex_valued_graded.const hV 0 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.prod_insert ha]
    exact complex_valued_graded.mul hV (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem complex_valued_graded.pow (hV : graded_submodule_family V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) (m : ℕ) :
    complex_valued_graded V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using complex_valued_graded.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact complex_valued_graded.mul hV ih hF

theorem complex_valued_graded.squared_norm_vector (hV : graded_submodule_family V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : complex_valued_graded V d F) :
    (fun x => Complex.normSq (F x)) ∈ V (2 * d) := by
  rw [two_mul]
  convert (V (d + d)).add_mem (hV.mul hF.1 hF.1) (hV.mul hF.2 hF.2) using 1
  funext x; simp [Complex.normSq_apply]

theorem complex_valued_graded.eval (hV : graded_submodule_family V) {n : ℕ} (J : (ι → ℝ) → Fin n → ℂ) (left_kernel_of_one_minus_eps : ∀ k, complex_valued_graded V 4 (fun x => J x k))
    (G : MvPolynomial (Fin n) ℂ) {δ : ℕ} (hG : G.totalDegree ≤ δ) :
    complex_valued_graded V (4 * δ) (fun x => MvPolynomial.eval (J x) G) := by
  have e : (fun x => MvPolynomial.eval (J x) G) = fun x => ∑ m ∈ G.support, G.coeff m * ∏ i, J x i ^ m i := by
    funext x; exact MvPolynomial.eval_eq' (J x) G
  rw [e]
  refine complex_valued_graded.G_sum _ _ fun m hm => ?_
  have h1 : complex_valued_graded V (0 + ∑ i, 4 * m i) (fun x => G.coeff m * ∏ i, J x i ^ m i) :=
    complex_valued_graded.mul hV (complex_valued_graded.const hV 0 _) (complex_valued_graded.prod_2 hV Finset.univ (fun i => 4 * m i) (fun i x => J x i ^ m i)
      (fun i _ => complex_valued_graded.pow hV (left_kernel_of_one_minus_eps i) (m i)))
  refine complex_valued_graded.mono hV ?_ h1
  rw [zero_add, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left 4 (le_trans ?_ hG)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

def mobius_step_formula {n : ℕ} (a : Fin n → Fin n) (z : Fin n → ℂ) (e : Fin n → Fin 2 → Fin 2 → ℝ) (i : Fin n) : ℂ :=
  (e i 0 0 : ℂ) * z (a i) + (e i 0 1 : ℂ) - z i * ((e i 1 0 : ℂ) * z (a i) + (e i 1 1 : ℂ))

def energy_function_graded_submodule_complex_bounds {n : ℕ} (ValuationDivisibilityCondition : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ G ∈ ValuationDivisibilityCondition, Complex.normSq (MvPolynomial.eval j G) + ∑ i, Complex.normSq (mobius_step_formula a z e i)

theorem energy_bounded_degree (hV : graded_submodule_family V) {n δ : ℕ} (ValuationDivisibilityCondition : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (hG : ∀ G ∈ ValuationDivisibilityCondition, G.totalDegree ≤ δ) (J Z : (ι → ℝ) → Fin n → ℂ) (E : (ι → ℝ) → Fin n → Fin 2 → Fin 2 → ℝ)
    (left_kernel_of_one_minus_eps : ∀ k, complex_valued_graded V 4 (fun x => J x k)) (morphism_evaluation_at_points : ∀ k, complex_valued_graded V 1 (fun x => Z x k))
    (hE : ∀ i r s, (fun x => E x i r s) ∈ V 1) :
    (fun x => energy_function_graded_submodule_complex_bounds ValuationDivisibilityCondition a (J x) (Z x) (E x)) ∈ V (8 * δ + 6) := by
  have h1 : ∀ G ∈ ValuationDivisibilityCondition, (fun x => Complex.normSq (MvPolynomial.eval (J x) G)) ∈ V (8 * δ + 6) := fun G hG' =>
    hV.mono (by omega) (complex_valued_graded.squared_norm_vector hV (complex_valued_graded.eval hV J left_kernel_of_one_minus_eps G (hG G hG')))
  have h2 : ∀ i, (fun x => Complex.normSq (mobius_step_formula a (Z x) (E x) i)) ∈ V (8 * δ + 6) := fun i => by
    have c : ∀ r s, complex_valued_graded V 1 (fun x => (E x i r s : ℂ)) := fun r s => complex_valued_graded.real_element_complex_graded hV (hE i r s)
    have t1 : complex_valued_graded V 3 (fun x => (E x i 0 0 : ℂ) * Z x (a i) + (E x i 0 1 : ℂ)) :=
      complex_valued_graded.mono hV (by norm_num) (complex_valued_graded.add (complex_valued_graded.mul hV (c 0 0) (morphism_evaluation_at_points (a i))) (complex_valued_graded.mono hV (by norm_num) (c 0 1)))
    have t2 : complex_valued_graded V 3 (fun x => Z x i * ((E x i 1 0 : ℂ) * Z x (a i) + (E x i 1 1 : ℂ))) :=
      complex_valued_graded.mul hV (morphism_evaluation_at_points i) (complex_valued_graded.add (complex_valued_graded.mul hV (c 1 0) (morphism_evaluation_at_points (a i))) (complex_valued_graded.mono hV (by norm_num) (c 1 1)))
    exact hV.mono (by omega) (complex_valued_graded.squared_norm_vector hV (complex_valued_graded.sub_2 t1 t2))
  have h3 := (V (8 * δ + 6)).add_mem ((V (8 * δ + 6)).sum_mem h1) ((V (8 * δ + 6)).sum_mem (t := Finset.univ) fun i _ => h2 i)
  convert h3 using 1
  funext x; simp [energy_function_graded_submodule_complex_bounds, Finset.sum_apply]


def bounded_degree_submodule_graded_submodule_complex_bounds (ι : Type) (d : ℕ) : Submodule ℝ (expressible_with_equality_constraint ι) where
  carrier := {f | ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x F = f x}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun x => by simp [hF', hG']⟩
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨C c * F, (totalDegree_mul _ _).trans (by simpa using hF), fun x => ?_⟩
    simp [hF']

theorem bounded_degree_submodule_graded_submodule_complex_bounds.subring_of_pairs : graded_submodule_family (bounded_degree_submodule_graded_submodule_complex_bounds ι) where
  one d := ⟨1, by simp, fun x => by simp⟩
  mono {d e} h := by
    rintro f ⟨F, hF, hF'⟩
    exact ⟨F, hF.trans h, hF'⟩
  mul {d e f g} := by
    rintro ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F * G, (totalDegree_mul F G).trans (add_le_add hF hG), fun x => by simp [hF', hG']⟩

theorem coordinate_in_W [Fintype ι] [DecidableEq ι] (L : List (expressible_with_equality_constraint ι)) (i : ι) : (fun x : ι → ℝ => x i) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W.subring_of_pairs [Fintype ι] [DecidableEq ι] (al : master_axioms) (L : List (expressible_with_equality_constraint ι)) : graded_submodule_family (fun d => W L ^ d) where
  one d := by
    have h1 : (1 : expressible_with_equality_constraint ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))
    simpa using Submodule.pow_mem_pow (W L) h1 d
  mono {d e} h := (al.1 ι L 0 d).1 e h
  mul {d e f g} hf hg := by
    show f * g ∈ W L ^ (d + e)
    rw [pow_add]
    exact Submodule.mul_mem_mul hf hg

theorem eval_split_head_tail : ∀ k x : ℕ, bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness k x = zero_count_main.iterated_power_tower_bounded_height_finiteness k x
  | 0, x => rfl
  | k + 1, x => by simp only [bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness, zero_count_main.iterated_power_tower_bounded_height_finiteness, eval_split_head_tail k x]

abbrev extended_index_type_sieve_bilinear_intersection_axioms (n : ℕ) : Type := (Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2)

def c₁ {n : ℕ} (i : Fin n) : extended_index_type_sieve_bilinear_intersection_axioms n := Sum.inr (i, 0)
def c₂ {n : ℕ} (i : Fin n) : extended_index_type_sieve_bilinear_intersection_axioms n := Sum.inr (i, 1)

def relation_module (n : ℕ) : Finset (extended_index_type_sieve_bilinear_intersection_axioms n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def off_diagonal_block {n : ℕ} (x : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ) : Fin n → ℂ := fun i => bounded_height_finiteness.K.eval_at_fin_sum_equiv c₁ c₂ x i

def embed_lower_right {n : ℕ} (x : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ) : Fin n → Fin 2 → Fin 2 → ℝ := fun i r s => x (Sum.inl (i, r, s))

def monomial_basis_function {n : ℕ} (ValuationDivisibilityCondition : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) : expressible_with_equality_constraint (extended_index_type_sieve_bilinear_intersection_axioms n) :=
  fun x => energy_function_graded_submodule_complex_bounds ValuationDivisibilityCondition a (ideal_geometry_conjectures.componentwise_lift (off_diagonal_block x)) (off_diagonal_block x) (embed_lower_right x)

def scaled_y0 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ :=
  Sum.elim (fun e => G e.1 e.2.1 e.2.2) (fun e => if e.2 = 0 then (w e.1).1 else (w e.1).2)

theorem sum_elim_injective_graded_submodule_complex_bounds (n : ℕ) : Function.Injective (Sum.elim (c₁ (n := n)) c₂) := by
  rintro (i | i) (j | j) h <;> simp [c₁, c₂, Fin.ext_iff] at h ⊢ <;> exact h

theorem index_set_membership {n : ℕ} (e : Fin n × Fin 2 × Fin 2) : (Sum.inl e : extended_index_type_sieve_bilinear_intersection_axioms n) ∈ relation_module n := by simp [relation_module]

theorem inr_element_not_in_edge_set {n : ℕ} (e : Fin n × Fin 2) : (Sum.inr e : extended_index_type_sieve_bilinear_intersection_axioms n) ∉ relation_module n := by simp [relation_module]

theorem index_set_card_bound (n : ℕ) : (relation_module n).card = 4 * n := by
  rw [relation_module, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem index_type_cardinality (n : ℕ) : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms n) = 6 * n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem map_agrees_off_edge_set {n : ℕ} {x y : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ} (h : ∀ i, i ∉ relation_module n → x i = y i) : off_diagonal_block x = off_diagonal_block y := by
  funext k
  simp only [off_diagonal_block, bounded_height_finiteness.K.eval_at_fin_sum_equiv]
  rw [h (c₁ k) (inr_element_not_in_edge_set (k, 0)), h (c₂ k) (inr_element_not_in_edge_set (k, 1))]

theorem piecewise_map_ignores_edge_values {n : ℕ} (x p : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ) : off_diagonal_block ((relation_module n).piecewise x p) = off_diagonal_block p :=
  map_agrees_off_edge_set fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi

theorem piecewise_preserves_edge_projection {n : ℕ} (x p : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ) : embed_lower_right ((relation_module n).piecewise x p) = embed_lower_right x := by
  funext i r s
  exact Finset.piecewise_eq_of_mem _ _ _ (index_set_membership _)

theorem map_of_built_vector_equals_complex_function {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) :
    off_diagonal_block (scaled_y0 G w) = fun i => bounded_height_finiteness.K.complex_test_function (w i).1 (w i).2 := by
  funext i
  simp [off_diagonal_block, bounded_height_finiteness.K.eval_at_fin_sum_equiv, scaled_y0, c₁, c₂]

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

theorem map_separates_points_off_edge_set (h_exponential_bound : bounded_height_finiteness.K.j_extended_combined_conditions) {n : ℕ} {x y : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ} {i : extended_index_type_sieve_bilinear_intersection_axioms n} (hi : i ∉ relation_module n) (h : x i ≠ y i) :
    off_diagonal_block x ≠ off_diagonal_block y := by
  intro he
  rcases i with e | ⟨k, b⟩
  · exact hi (index_set_membership e)
  · have hk := congrFun he k
    simp only [off_diagonal_block, bounded_height_finiteness.K.eval_at_fin_sum_equiv] at hk
    have := @h_exponential_bound.2.2.1 (x (c₁ k), x (c₂ k)) (y (c₁ k), y (c₂ k)) hk
    simp only [Prod.mk.injEq] at this
    fin_cases b
    · exact h this.1
    · exact h this.2

theorem evaluate_system_zero_characterization {n : ℕ} (ValuationDivisibilityCondition : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) :
    energy_function_graded_submodule_complex_bounds ValuationDivisibilityCondition a j z e = 0 ↔ (∀ G ∈ ValuationDivisibilityCondition, MvPolynomial.eval j G = 0) ∧ ∀ i, mobius_step_formula a z e i = 0 := by
  have hA : 0 ≤ ∑ G ∈ ValuationDivisibilityCondition, Complex.normSq (MvPolynomial.eval j G) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : 0 ≤ ∑ i, Complex.normSq (mobius_step_formula a z e i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [energy_function_graded_submodule_complex_bounds, add_eq_zero_iff_of_nonneg hA hB, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp

theorem eval_eval_map_complex_of_real (gauge_maps_and_lattice_decompositions : Polynomial (Polynomial ℝ)) (t y : ℝ) :
    (gauge_maps_and_lattice_decompositions.map (Polynomial.mapRingHom Complex.ofRealHom)).evalEval (t : ℂ) (y : ℂ) = ((gauge_maps_and_lattice_decompositions.evalEval t y : ℝ) : ℂ) := by
  simp only [Polynomial.evalEval]
  have h1 : (Polynomial.C (y : ℂ)) = Polynomial.mapRingHom Complex.ofRealHom (Polynomial.C y) := by simp
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem map_eval_commute_complex_of_real (gauge_maps_and_lattice_decompositions : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (gauge_maps_and_lattice_decompositions.map (Polynomial.mapRingHom Complex.ofRealHom)).map (Polynomial.evalRingHom (t : ℂ)) =
      (gauge_maps_and_lattice_decompositions.map (Polynomial.evalRingHom t)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem positive_definite_implies_nonvanishing {n : ℕ} (h_exponential_bound : bounded_height_finiteness.K.j_extended_combined_conditions) (ValuationDivisibilityCondition : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (computable_and_monotone : Finset (Fin n)) (q : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ)
    (det_bound_divisibility : ∀ i, 0 < embed_lower_right q i 0 0 * embed_lower_right q i 1 1 - embed_lower_right q i 0 1 * embed_lower_right q i 1 0)
    (index_membership : ∀ i ∈ computable_and_monotone, embed_lower_right q i 1 0 ≠ 0) (hw : ¬ local_independence_on_subset (monomial_basis_function ValuationDivisibilityCondition a) (relation_module n) q) : local_parametrization_condition ValuationDivisibilityCondition a computable_and_monotone (off_diagonal_block q) := by
  simp only [local_independence_on_subset, not_forall, Filter.not_eventually] at hw
  obtain ⟨H, hH⟩ := hw
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ x in 𝓝 q, ∀ i, 0 < embed_lower_right x i 0 0 * embed_lower_right x i 1 1 - embed_lower_right x i 0 1 * embed_lower_right x i 1 0 ∧
      (i ∈ computable_and_monotone → embed_lower_right x i 1 0 ≠ 0) := by
    rw [Filter.eventually_all]
    intro i
    have hc1 : Continuous fun x : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ => embed_lower_right x i 0 0 * embed_lower_right x i 1 1 - embed_lower_right x i 0 1 * embed_lower_right x i 1 0 := by
      simp only [embed_lower_right]; fun_prop
    have norm_inv_two_complex_le_one : Continuous fun x : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ => embed_lower_right x i 1 0 := by
      simp only [embed_lower_right]; fun_prop
    refine (continuousAt_const.eventually_lt hc1.continuousAt (det_bound_divisibility i)).and ?_
    by_cases hi : i ∈ computable_and_monotone
    · exact (norm_inv_two_complex_le_one.continuousAt.eventually_ne (index_membership i hi)).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hcont : Continuous (off_diagonal_block : (extended_index_type_sieve_bilinear_intersection_axioms n → ℝ) → Fin n → ℂ) := by
    refine continuous_pi fun k => ?_
    have h1 := h_exponential_bound.2.1
    have h2 : Continuous fun x : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ => (x (c₁ k), x (c₂ k)) := by fun_prop
    exact h1.comp h2
  have ht : Tendsto off_diagonal_block (𝓝[{x | off_diagonal_block x ≠ off_diagonal_block q}] q) (𝓝[≠] off_diagonal_block q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto q).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx)
  refine ⟨fun i r s => (H (Sum.inl (i, r, s))).map (Polynomial.mapRingHom Complex.ofRealHom),
    ht.frequently (frequently_nhdsWithin_iff.mpr ((hH.and_eventually aeval_homogeneous_scaling_independence_valuation).mono ?_))⟩
  rintro x ⟨⟨hg0, ⟨t, ht'⟩, i, hi, hxi⟩, hx⟩
  obtain ⟨h_min_spec, r_nonneg⟩ := (evaluate_system_zero_characterization ValuationDivisibilityCondition a _ _ _).mp hg0
  refine ⟨⟨fun G hG => h_min_spec G hG, fun i => Matrix.of fun r s => ((embed_lower_right x i r s : ℝ) : ℂ), (t : ℂ), fun k => ?_⟩,
    map_separates_points_off_edge_set h_exponential_bound hi hxi⟩
  refine ⟨?_, ?_, ?_, fun r s => ?_⟩
  · have hd : (Matrix.of fun r s => ((embed_lower_right x k r s : ℝ) : ℂ)).det =
        ((embed_lower_right x k 0 0 * embed_lower_right x k 1 1 - embed_lower_right x k 0 1 * embed_lower_right x k 1 0 : ℝ) : ℂ) := by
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
    · simp only [Matrix.of_apply, embed_lower_right]
      rw [eval_eval_map_complex_of_real, h2, Complex.ofReal_zero]

theorem main_result_450 (al : zero_count_main.master_axioms) (h_exponential_bound : bounded_height_finiteness.K.j_extended_combined_conditions) (card_fin_func_bound : existence_of_bound_fast_growing_bounds_algebraic_2) : bidegree_submodule := by
  intro n₀ h hh n hn δ ValuationDivisibilityCondition a computable_and_monotone T symmetric_positive_definite_imaginary h_q_6 hT pure_shimura_hypothesis hcard
  by_contra hno
  push_neg at hno
  obtain ⟨K, hK⟩ := h_exponential_bound.1
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 8 * δ + h + 6 * n + 16 := ⟨_, rfl⟩
  have sixteen_le_s : 16 ≤ S := by omega
  have h_card_le_s : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms n) ≤ S := by rw [index_type_cardinality]; omega
  obtain ⟨L, h_theta_param, hL⟩ := hK (extended_index_type_sieve_bilinear_intersection_axioms n) (Fin n) c₁ c₂ S (sum_elim_injective_graded_submodule_complex_bounds n) sixteen_le_s h_card_le_s
  have hg : ∀ z : Fin n → ℂ, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ, z ∈ symmetric_positive_definite_imaginary →
      ((∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ ideal_geometry_conjectures.morse_condition ValuationDivisibilityCondition a computable_and_monotone g z) := by
    intro z
    by_cases hz : z ∈ symmetric_positive_definite_imaginary
    · obtain ⟨g, hg⟩ := pure_shimura_hypothesis z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose block_map hgm using hg
  have hc : ∀ w : ℂ, ∃ unit_type_decidable : ℝ × ℝ, |w.re| < 1 → 3 / 4 < w.im → bounded_height_finiteness.K.complex_test_function unit_type_decidable.1 unit_type_decidable.2 = w := by
    intro w
    by_cases hw : |w.re| < 1 ∧ 3 / 4 < w.im
    · have hr : w ∈ Set.range (fun p : ℝ × ℝ => bounded_height_finiteness.K.complex_test_function p.1 p.2) := by rw [h_exponential_bound.2.2.2]; exact hw
      obtain ⟨unit_type_decidable, htu⟩ := hr
      exact ⟨unit_type_decidable, fun _ _ => htu⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose mv_poly_zero_coeff hcz using hc
  have z_decomposition : ∀ z ∈ symmetric_positive_definite_imaginary, off_diagonal_block (scaled_y0 (block_map z) fun i => mv_poly_zero_coeff (z i)) = z := by
    intro z hz
    rw [map_of_built_vector_equals_complex_function]
    funext i
    have hb := (hgm z hz).2.2 i
    have bounded_function_finset := norm_one_half_bound_implies_strict hb.1 hb.2.1 hb.2.2.1
    exact hcz (z i) bounded_function_finset.1 bounded_function_finset.2
  set P : Finset (extended_index_type_sieve_bilinear_intersection_axioms n → ℝ) := symmetric_positive_definite_imaginary.image fun z => scaled_y0 (block_map z) fun i => mv_poly_zero_coeff (z i) with h_p_def_4
  have hinj : Set.InjOn (fun z => scaled_y0 (block_map z) fun i => mv_poly_zero_coeff (z i)) symmetric_positive_definite_imaginary := by
    intro z hz z' hz' he
    have := congrArg off_diagonal_block he
    simp only at this
    rw [z_decomposition z hz, z_decomposition z' hz'] at this
    exact this
  have hP : P.card = symmetric_positive_definite_imaginary.card := Finset.card_image_of_injOn hinj
  have h_monomial_in : monomial_basis_function ValuationDivisibilityCondition a ∈ W L ^ S := by
    have hV := W.subring_of_pairs al L
    have left_kernel_of_one_minus_eps : ∀ k, complex_valued_graded (fun d => W L ^ d) 4 (fun x => ideal_geometry_conjectures.componentwise_lift (off_diagonal_block x) k) := fun k => by
      have e : (fun x => ideal_geometry_conjectures.componentwise_lift (off_diagonal_block x) k) = fun x => abc_analytic_foundation.upper_half_part (bounded_height_finiteness.K.eval_at_fin_sum_equiv c₁ c₂ x k) :=
        funext fun x => j_function_agreement (w := off_diagonal_block x k) (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (map_range_bounds h_exponential_bound (x (c₁ k)) (x (c₂ k))).2)
      rw [e]
      exact ⟨(hL k).2.2.1, (hL k).2.2.2⟩
    have morphism_evaluation_at_points : ∀ k, complex_valued_graded (fun d => W L ^ d) 1 (fun x => off_diagonal_block x k) := fun k =>
      ⟨by show (fun x => (off_diagonal_block x k).re) ∈ W L ^ 1; rw [pow_one]; exact (hL k).1,
       by show (fun x => (off_diagonal_block x k).im) ∈ W L ^ 1; rw [pow_one]; exact (hL k).2.1⟩
    have hE : ∀ i r s, (fun x => embed_lower_right x i r s) ∈ (fun d => W L ^ d) 1 := fun i r s => by
      show (fun x => embed_lower_right x i r s) ∈ W L ^ 1
      rw [pow_one]
      exact coordinate_in_W L (Sum.inl (i, r, s))
    exact hV.mono (by omega) (energy_bounded_degree hV ValuationDivisibilityCondition a h_q_6 (fun x => ideal_geometry_conjectures.componentwise_lift (off_diagonal_block x)) off_diagonal_block embed_lower_right left_kernel_of_one_minus_eps morphism_evaluation_at_points hE)
  have coefficients_realizable_as_mvpolynomials : ∀ p : extended_index_type_sieve_bilinear_intersection_axioms n → ℝ, ∃ F : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms n) ℝ, F.totalDegree ≤ S ∧
      ∀ x, MvPolynomial.eval x F = monomial_basis_function ValuationDivisibilityCondition a ((relation_module n).piecewise x p) := by
    intro p
    have hV := bounded_degree_submodule_graded_submodule_complex_bounds.subring_of_pairs (ι := extended_index_type_sieve_bilinear_intersection_axioms n)
    have left_kernel_of_one_minus_eps : ∀ k, complex_valued_graded (bounded_degree_submodule_graded_submodule_complex_bounds (extended_index_type_sieve_bilinear_intersection_axioms n)) 4 (fun x => ideal_geometry_conjectures.componentwise_lift (off_diagonal_block ((relation_module n).piecewise x p)) k) := fun k => by
      simp only [piecewise_map_ignores_edge_values]
      exact complex_valued_graded.const hV 4 _
    have morphism_evaluation_at_points : ∀ k, complex_valued_graded (bounded_degree_submodule_graded_submodule_complex_bounds (extended_index_type_sieve_bilinear_intersection_axioms n)) 1 (fun x => off_diagonal_block ((relation_module n).piecewise x p) k) := fun k => by
      simp only [piecewise_map_ignores_edge_values]
      exact complex_valued_graded.const hV 1 _
    have hE : ∀ i r s, (fun x => embed_lower_right ((relation_module n).piecewise x p) i r s) ∈ bounded_degree_submodule_graded_submodule_complex_bounds (extended_index_type_sieve_bilinear_intersection_axioms n) 1 := fun i r s => by
      simp only [piecewise_preserves_edge_projection]
      exact ⟨X (Sum.inl (i, r, s)), by simp, fun x => by simp [embed_lower_right]⟩
    obtain ⟨F, hF, hF'⟩ := energy_bounded_degree hV ValuationDivisibilityCondition a h_q_6 _ _ _ left_kernel_of_one_minus_eps morphism_evaluation_at_points hE
    exact ⟨F, hF.trans (by omega), hF'⟩
  have h_nonvanishing_4 : enriched_data K S L (monomial_basis_function ValuationDivisibilityCondition a) (relation_module n) T P := by
    refine ⟨h_theta_param, h_monomial_in, hT, coefficients_realizable_as_mvpolynomials, ?_⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have coordinate_satisfies_H := z_decomposition z hz
    refine ⟨?_, ?_, ?_⟩
    · show energy_function_graded_submodule_complex_bounds ValuationDivisibilityCondition a _ _ _ = 0
      rw [evaluate_system_zero_characterization, coordinate_satisfies_H]
      refine ⟨(hgm z hz).2.1, fun i => ?_⟩
      have hr := (hgm z hz).2.2 i
      simp only [mobius_step_formula, embed_lower_right, scaled_y0, Sum.elim_inl, sub_eq_zero]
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
        have hd : ∀ i, 0 < embed_lower_right ((relation_module n).piecewise (scaled_y0 (block_map z') fun i => mv_poly_zero_coeff (z' i)) (scaled_y0 (block_map z) fun i => mv_poly_zero_coeff (z i))) i 0 0 *
            embed_lower_right ((relation_module n).piecewise (scaled_y0 (block_map z') fun i => mv_poly_zero_coeff (z' i)) (scaled_y0 (block_map z) fun i => mv_poly_zero_coeff (z i))) i 1 1 -
            embed_lower_right ((relation_module n).piecewise (scaled_y0 (block_map z') fun i => mv_poly_zero_coeff (z' i)) (scaled_y0 (block_map z) fun i => mv_poly_zero_coeff (z i))) i 0 1 *
            embed_lower_right ((relation_module n).piecewise (scaled_y0 (block_map z') fun i => mv_poly_zero_coeff (z' i)) (scaled_y0 (block_map z) fun i => mv_poly_zero_coeff (z i))) i 1 0 := by
          intro i
          rw [piecewise_preserves_edge_projection]
          have hr := (hgm z' hz').2.2 i
          have := hr.2.2.2.1
          rw [Matrix.det_fin_two] at this
          exact this
        have hc : ∀ i ∈ computable_and_monotone, embed_lower_right ((relation_module n).piecewise (scaled_y0 (block_map z') fun i => mv_poly_zero_coeff (z' i)) (scaled_y0 (block_map z) fun i => mv_poly_zero_coeff (z i))) i 1 0 ≠ 0 := by
          intro i hi
          rw [piecewise_preserves_edge_projection]
          exact ((hgm z' hz').2.2 i).2.2.2.2.2 hi |>.2
        have := positive_definite_implies_nonvanishing h_exponential_bound ValuationDivisibilityCondition a computable_and_monotone _ hd hc hw
        rwa [piecewise_map_ignores_edge_values, coordinate_satisfies_H] at this
      · have e : z = z' := coordinate_satisfies_H.symm.trans ((map_agrees_off_edge_set hoff).trans (z_decomposition z' hz'))
        subst e
        rfl
  have fiber_count_indexed := card_fin_func_bound 8 K (extended_index_type_sieve_bilinear_intersection_axioms n) S L (monomial_basis_function ValuationDivisibilityCondition a) (relation_module n) T P h_nonvanishing_4
  rw [hP, index_set_card_bound] at fiber_count_indexed
  have h_zero_count_bound : zero_count_main.iterated_power_tower_bounded_height_finiteness (4 * n + 8 + 11) S ≤ nonunit_iff_has_zero n₀ h δ := by
    have e : nonunit_iff_has_zero n₀ h δ = zero_count_main.iterated_power_tower_bounded_height_finiteness (4 * n₀ + 19) (8 * δ + h + 6 * n₀ + 16) := by rw [nonunit_iff_has_zero, eval_split_head_tail]
    rw [e]
    exact (al.2.2 (4 * n + 8 + 11) (4 * n₀ + 19) S (8 * δ + h + 6 * n₀ + 16)).2.1 (by omega) (by omega)
  have h_const_apply : ((zero_count_main.iterated_power_tower_bounded_height_finiteness (4 * n + 8 + 11) S : ℕ) : ℝ) ≤ ((nonunit_iff_has_zero n₀ h δ : ℕ) : ℝ) := Nat.cast_le.mpr h_zero_count_bound
  have h_cd_positive : T ^ (1 / (S : ℝ)) ≤ T ^ ((1 : ℝ) / h) := by
    apply Real.rpow_le_rpow_of_exponent_le hT
    apply one_div_le_one_div_of_le (by exact_mod_cast hh)
    exact Nat.cast_le.mpr (by omega)
  have h0 : (0 : ℝ) ≤ T ^ (1 / (S : ℝ)) := Real.rpow_nonneg (by linarith) _
  have k_nonneg_2 : (0 : ℝ) ≤ ((nonunit_iff_has_zero n₀ h δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul h_const_apply h_cd_positive h0 k_nonneg_2
  exact absurd (lt_of_le_of_lt (le_trans fiber_count_indexed hm) hcard) (lt_irrefl _)
end

end graded_submodule_complex_bounds

theorem main_result_450 (al : zero_count_main.master_axioms) (h_exponential_bound : bounded_height_finiteness.K.j_extended_combined_conditions) (card_fin_func_bound : existence_of_bound_fast_growing_bounds_algebraic_2) : bidegree_submodule := graded_submodule_complex_bounds.main_result_450 al h_exponential_bound card_fin_func_bound

end transcendence_approximation_main
