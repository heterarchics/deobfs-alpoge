module

public import Proofs.integer_representable_equivalence
public import Auxiliary.growth_bound_symmetric_distance
import Proofs.pushforward_evaluation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v,
    Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace valuation_class_entropy_decomposition_determinant_3
variable {P Q : Type} (F : valuation_class_entropy_decomposition_determinant_3 P)

@[ext] theorem ext {F G : valuation_class_entropy_decomposition_determinant_3 P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem val_phi_one (y : V → P) : F.val (approx_of_leq_R (valuation_data_diophantine_approximation_framework_2.one_2 V) y) = 0 := by
  have h1 : approximation_data_structure_inner_product_convergence (proj_second_component (valuation_data_diophantine_approximation_framework_2.one_2 V) (valuation_data_diophantine_approximation_framework_2.one_2 V)) (valuation_data_diophantine_approximation_framework_2.one_2 V) := approximation_data_structure_inner_product_convergence.sub' (fun _ _ => ()) fun _ =>
      mul_one 1
  have h2 : approximation_data_structure_inner_product_convergence (valuation_data_diophantine_approximation_framework_2.one_2 V) (proj_second_component (valuation_data_diophantine_approximation_framework_2.one_2 V) (valuation_data_diophantine_approximation_framework_2.one_2 V)) := approximation_data_structure_inner_product_convergence.sub' (fun _ _ => ((), ())) fun
      _ =>
    (mul_one 1).symm
  have := F.mul _ _ y valuation_data_diophantine_approximation_framework_2.one_ne_zero' valuation_data_diophantine_approximation_framework_2.one_ne_zero'
  linarith [F.mono _ _ y h1 (mul_ne_zero_2 valuation_data_diophantine_approximation_framework_2.one_ne_zero' valuation_data_diophantine_approximation_framework_2.one_ne_zero'), F.mono _ _ y h2
      valuation_data_diophantine_approximation_framework_2.one_ne_zero']

private theorem entropy_zero_when_domain_empty [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (approx_of_leq_R T y) = 0 :=
  F.main_conclusion_from_eleven_hypotheses_integral_section_main T y fun u => isEmptyElim u

theorem s_nonneg (x : valuation_data_entropy_decomposition_determinant_3 P) : 0 ≤ F.val x := by
  obtain ⟨V, X, T, y⟩ := x
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).ge
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (entropy_zero_when_domain_empty F T y).ge
  have h := approximation_data_structure_inner_product_convergence.product_equiv_nonzero (fun (_ : V) (_ : Unit) => (1 : ℚ)) hT
  simp only [prod_const_one] at h
  exact (val_phi_one F y).ge.trans (F.mono _ _ y h valuation_data_diophantine_approximation_framework_2.one_ne_zero')

theorem lift_zmod_equidistribution_approximation {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : approximation_data_structure_inner_product_convergence S T) (y : V → P) :
    F.val (approx_of_leq_R S y) ≤ F.val (approx_of_leq_R T y) := by
  by_cases hS : S = 0
  · subst hS; rw [F.zero]; exact F.s_nonneg _
  exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : equiv_relation_entropy_decomposition_determinant S T) (y : V → P) :
    F.val (approx_of_leq_R S y) = F.val (approx_of_leq_R T y) :=
  le_antisymm (F.lift_zmod_equidistribution_approximation h.1.lift_zmod_equidistribution_approximation y) (F.lift_zmod_equidistribution_approximation h.2.lift_zmod_equidistribution_approximation y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (approx_of_leq_R (c • T) y) = F.val (approx_of_leq_R T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [entropy_zero_when_domain_empty, entropy_zero_when_domain_empty]
  exact le_antisymm (F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.smul c T) y)
    (by simpa [smul_smul, hc] using F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.smul c⁻¹ (c • T)) y)

theorem matrix_mul_span_mem (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (approx_of_leq_R (proj_second_component S T) y) ≤ F.val (approx_of_leq_R S y) + F.val (approx_of_leq_R T y) := by
  by_cases hST : S = 0 ∨ T = 0
  · have : proj_second_component S T = 0 := by rcases hST with rfl | rfl <;> funext z <;> simp [proj_second_component]
    rw [this, F.zero]; exact      add_nonneg (F.s_nonneg _) (F.s_nonneg _)
  push_neg at hST
  exact (F.mul S T y hST.1 hST.2).le

private theorem flow_val_unit_supply_zero {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (approx_of_leq_R S
    y) = 0 :=
  le_antisymm ((F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (T := valuation_data_diophantine_approximation_framework_2.one_2 V) (fun _ _ => ()) fun x => by simp [h, valuation_data_diophantine_approximation_framework_2.one_2])
      y).trans
    (val_phi_one F y).le) (F.s_nonneg _)

private theorem flow_val_product_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype
    (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (approx_of_leq_R (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (approx_of_leq_R (T
        i) y) := by
  choose w hw using fun i => Function.ne_iff.1 (h i)
  have kernel_nonzero (s : Finset ι) : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 := fun
      hs => by
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 (congrFun hs fun v i => w i v)
    exact hw i hi
  induction s using Finset.induction_on with
  | empty => simpa using flow_val_unit_supply_zero F (fun z => by simp) y
  | insert j s hj ih =>
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) (kernel_nonzero s)]
    refine le_antisymm (F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun v x => (x j, x)) fun x => ?_) y)
      (F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun v x => Function.update x.2 j x.1) fun x => ?_) y)
    · simp [proj_second_component, prod_insert hj]
    · simp only [proj_second_component, prod_insert hj, Function.update_self]
      exact congrArg _ (prod_congr rfl fun i hi => by simp [Function.update_of_ne
          (ne_of_mem_of_not_mem hi hj)])

protected theorem indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X
    i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (approx_of_leq_R (indexed_mul T) y) = ∑ i, F.val (approx_of_leq_R (T i) y) :=
  flow_val_product_decomposition F T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (approx_of_leq_R (nat_poly_bound_growth_bound_predicates n T) y) = n * F.val
    (approx_of_leq_R T y) := by
  by_cases hT : T = 0
  · subst hT
    rw [F.zero, mul_zero]
    rcases n with _ | n
    · exact flow_val_unit_supply_zero F (fun z => by simp [nat_poly_bound_growth_bound_predicates]) y
    · have : nat_poly_bound_growth_bound_predicates (n + 1) (0 : (∀ v, X v) → ℚ) = 0 := funext fun z => by simp [nat_poly_bound_growth_bound_predicates]
      rw [this, F.zero]
  rw [as_product, F.indexed_mul _ fun _ => hT]
  simp

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (approx_of_leq_R (entropy_decomposition_determinant.push h T) y) = F.val (approx_of_leq_R T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT
    rw [show entropy_decomposition_determinant.push h (0 : (∀ v, X v) → ℚ) = 0 from rfl, F.zero, F.zero]
  exact F.push h T y hT

theorem factor_bound_entropy [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V →
    V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (approx_of_leq_R S y) ≤ F.val (approx_of_leq_R T (y ∘ h)) := by
  by_cases hT : T = 0
  · have : S = 0 := funext fun z => by simp [hS, hT]
    rw [this, F.zero]; exact F.s_nonneg _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push']
  refine F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub_2 a (fun v' x v => if boolean_component_weight : h v = v' then r v (boolean_component_weight ▸ x) else t v) fun z => ?_) y
  rw [hS z]; simp [entropy_decomposition_determinant.push]

theorem coproduct_entropy_additivity [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' →
    Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (approx_of_leq_R (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v)))
        y) =
      F.val (approx_of_leq_R S (y ∘ .inl)) + F.val (approx_of_leq_R T (y ∘ .inr)) := by
  apply le_antisymm
  · set S₁ : (∀ w, W w) → ℚ := fun z => S fun v => l v (z (.inl v))
    set T₁ : (∀ w, W w) → ℚ := fun z => T fun v => r v (z (.inr v))
    refine (F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (T := proj_second_component S₁ T₁) (fun _ x => (x, x)) fun z => rfl) y).trans
      ((F.matrix_mul_span_mem _ _ y).trans (add_le_add ?_ ?_))
    · exact F.factor_bound_entropy Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun z => by simp [S₁]) y
    · exact F.factor_bound_entropy Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun z => by simp [T₁]) y
  · rw [← F.push', ← F.push', ← F.mul _ _ _ (push_nonzero_2 hS _) (push_nonzero_2 hT _)]
    refine F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun w p => match w with
      | .inl v => (l v).symm (p.1 v)
      | .inr v => (r v).symm (p.2 v)) fun z => ?_) y
    simp [proj_second_component, entropy_decomposition_determinant.push]

private theorem empty_type_entropy {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c :
    ℝ) (y : V → P) :
    F.val (approx_of_leq_R (of_finset_x (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact entropy_zero_when_domain_empty F _ y
  · have : of_finset_x (A := A) S = 0 := funext fun z => isEmptyElim (z v)
    rw [this, F.zero]

private theorem entropy_bool_univ (y : V → P) :
    F.val (approx_of_leq_R (of_finset_x (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem pi_type_entropy_scaling {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (approx_of_leq_R (of_finset_x (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (approx_of_leq_R (of_finset_x (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (fin_arrow_eq _ n) y, F.pow]

protected theorem lift_mul_invariance {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (approx_of_leq_R (of_finset_x (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact empty_type_entropy F _ _ y
  have hg : 0 ≤ F.g y := div_nonneg (F.s_nonneg _) (Real.log_nonneg one_le_two)
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (valuation_data_diophantine_approximation_framework_2.le_of_mul_le_all (c := F.g y * Real.log 2) fun
      n => ?_))
  obtain ⟨k, h1, h2⟩ : ∃ k, 2 ^ k ≤ Fintype.card A ^ n ∧ Fintype.card A ^ n < 2 ^ (k + 1) :=
    ⟨_, Nat.pow_log_le_self 2 (pow_ne_zero _ Fintype.card_ne_zero), Nat.lt_pow_succ_log_self
        one_lt_two _⟩
  have e1 := F.lift_zmod_equidistribution_approximation (card_mono_eq (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).lift_zmod_equidistribution_approximation y
  have e2 := F.lift_zmod_equidistribution_approximation (card_mono_eq (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using
      h2.le)).lift_zmod_equidistribution_approximation y
  have r1 := Real.log_le_log (by positivity) (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ (Fintype.card A :
      ℝ) ^ n)
  have r2 := Real.log_le_log (by positivity) (by exact_mod_cast h2.le : (Fintype.card A : ℝ) ^ n ≤
      2 ^ (k + 1))
  rw [pi_type_entropy_scaling, pi_type_entropy_scaling, entropy_bool_univ] at e1 e2
  rw [Real.log_pow, Real.log_pow] at r1 r2
  push_cast at e2 r2
  rw [← Nat.abs_cast n, ← abs_mul, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left r2 hg, mul_le_mul_of_nonneg_left r1 hg]

theorem subset_uniform_entropy {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (approx_of_leq_R (of_finset_x (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact empty_type_entropy F S _ y
  rw [← F.lift_mul_invariance]
  refine le_antisymm (F.factor_bound_entropy Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_)
      y) ?_
  · simp [of_finset_x]
  · refine (F.push' Subtype.val _ y).symm.trans_le (F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun v x => if boolean_component_weight : v ∈ S then x
      ⟨v, boolean_component_weight⟩ else a₀) fun z => ?_) y)
    simp +contextual [of_finset_x, entropy_decomposition_determinant.push]

theorem g_is_nonneg (y : V → P) : 0 ≤ F.g y :=
  div_nonneg (F.s_nonneg _) (Real.log_nonneg one_le_two)

theorem monotone_of_G [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range
    y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [valuation_class_entropy_decomposition_determinant_3.g, entropy_zero_when_domain_empty, zero_div]; exact F.g_is_nonneg y'
  choose f hf using fun v => h ⟨v, rfl⟩
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  unfold valuation_class_entropy_decomposition_determinant_3.g
  gcongr
  rw [← F.push']
  exact F.lift_zmod_equidistribution_approximation (valuation_data_diophantine_approximation_framework_2.push_preserves_multilinear_multilinear_evaluation_3 f) y'

theorem entropy_range_equal [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range
    y') :
    F.g y = F.g y' :=
  le_antisymm (F.monotone_of_G h.le) (F.monotone_of_G h.ge)
theorem pair_evaluation {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (approx_of_leq_R (of_finset_x (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.subset_uniform_entropy, valuation_class_entropy_decomposition_determinant_3.d, F.entropy_range_equal (y' := ![y u, y v])]
  ext p
  simp [Fin.exists_fin_two, eq_comm]
  exact or_comm

protected theorem edge_indicator {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (approx_of_leq_R
        (edge_indicator en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [valuation_data_diophantine_approximation_framework_2.edge_product_decomposition, F.indexed_mul _ fun e => basis_element_nonzero_entropy_decomposition_determinant _]
  simp only [F.pair_evaluation]

theorem d_is_nonneg (p q : P) : 0 ≤ F.d p q :=
  F.g_is_nonneg _
theorem distance_self_zero_cone_color_count (p : P) : F.d p p = 0 := by
  rw [valuation_class_entropy_decomposition_determinant_3.d, valuation_class_entropy_decomposition_determinant_3.g, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun i j => by fin_cases i <;> fin_cases j <;> rfl, zero_div]

theorem distance_symmetric_cone_color_count (p q : P) : F.d p q = F.d q p :=
  F.entropy_range_equal (by ext r; simp [Fin.exists_fin_two, or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠
    0 → x v ∈ A) :
    F.val (approx_of_leq_R T (Function.update y v q)) ≤ F.val (approx_of_leq_R T y) + Real.log A.card * F.d (y v) q := by
  have e1 : Function.update y v q = (fun w : Option V => w.elim q y) ∘ Function.update some v
      none := by
    rw [Function.comp_update]; rfl
  rw [e1, ← F.push']
  refine (F.lift_zmod_equidistribution_approximation (integer_factorizable.le_push_update T some v none A hA).lift_zmod_equidistribution_approximation _).trans ((F.matrix_mul_span_mem _ _ _).trans ?_)
  rw [F.push', F.pair_evaluation, Fintype.card_fin, mul_comm (F.d _ _)]
  rfl

theorem multi_vertex_update_bound (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀
    v, x v ∈ A v) :
    F.val (approx_of_leq_R T y') ≤ F.val (approx_of_leq_R T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (approx_of_leq_R T (s.piecewise y' y)) ≤
      F.val (approx_of_leq_R T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.piecewise_insert, sum_insert ha]
      refine (F.move T _ a (y' a) (A a) fun x hx => hA x hx a).trans ?_
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha]
      linarith
  simpa using key univ

theorem distance_triangle_inequality_entropy_valuation_growth (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (of_finset_x (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ
      _
  rw [show Function.update ![p, q] 1 r = ![p, r] by ext i; fin_cases i <;> simp, entropy_bool_univ F,
      entropy_bool_univ F] at h
  simp at h
  change F.d p r * _ ≤ F.d p q * _ + _ * F.d q r at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

theorem pairwise_distance_bounded_by_g (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y :=
  F.monotone_of_G (by rintro _ ⟨i, rfl⟩; fin_cases i; exacts [⟨u, rfl⟩, ⟨v, rfl⟩])

theorem g_bounded_by_sum_of_distances (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.multi_vertex_update_bound (of_finset_x (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ)
    fun _ _ _ => mem_univ _
  rw [entropy_bool_univ F y, F.main_conclusion_from_eleven_hypotheses_integral_section_main (of_finset_x (A := Bool) (univ : Finset V)) (fun _ => p) fun _ _ => rfl,
    zero_add] at h
  simp [← mul_sum] at h
  exact le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)

private theorem l_function_monotone_under_subsets (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (approx_of_leq_R S y) ≤ b)
    (hT : F.val (approx_of_leq_R T y) ≤ b) : F.val (approx_of_leq_R (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.g_is_nonneg y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · subst h1; rw [zero_add]; linarith
  by_cases h2 : T = 0
  · subst h2; rw [add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.s_nonneg (approx_of_leq_R S y)]
  refine (F.add S T y h1 h2 h3).trans ?_
  rw [entropy_bool_univ]; linarith [max_le hS hT]

private theorem sum_finitely_many_valuations_bound {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b)
    (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (approx_of_leq_R (T i) y) ≤ b) :
    F.val (approx_of_leq_R (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | kernel_nonzero
    · rw [sum_empty, F.zero]; simpa using hb
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm (by simpa using hs) kernel_nonzero.card_pos)
      simpa using h i (mem_singleton_self i)
  | succ m ih =>
    obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    rw [pow_succ] at hs
    have h1 : #(s \ t) ≤ 2 ^ m := by rw [card_sdiff_of_subset height_one_spectrum_of_maximal]; omega
    have h2 : #t ≤ 2 ^ m := by omega
    rw [← sum_sdiff height_one_spectrum_of_maximal]
    refine (l_function_monotone_under_subsets F _ _ y (ih _ h1 fun i hi => h i (sdiff_subset hi))
      (ih _ h2 fun i hi => h i (height_one_spectrum_of_maximal hi))).trans_eq ?_
    push_cast; ring

theorem exp_sum_valuation_subadditivity (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS :
    S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (approx_of_leq_R (S + T) y) / G) ≤
      Real.exp (F.val (approx_of_leq_R S y) / G) + Real.exp (F.val (approx_of_leq_R T y) / G) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [entropy_zero_when_domain_empty, zero_div, Real.exp_zero]; norm_num
  obtain ⟨a, ha⟩ : ∃ a, F.val (approx_of_leq_R S y) = G * a := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b, F.val (approx_of_leq_R T y) = G * b := ⟨_, (mul_div_cancel₀ _ h0.ne').symm⟩
  have ha0 : 0 ≤ a := by nlinarith [F.s_nonneg (approx_of_leq_R S y)]
  rw [ha, hb, mul_div_cancel_left₀ _ h0.ne', mul_div_cancel_left₀ _ h0.ne']
  set L := Real.log (Real.exp a + Real.exp b)
  have hL : a ≤ L := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) (by linarith [Real.exp_pos b])
  refine cone_color_count.growth_bound_implies_base_inequality (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, monic_mapped⟩ := valuation_data_diophantine_approximation_framework_2.sum_multilinear_decomposition S T n
  have key : ∀ k ∈ range (n + 1), F.val (approx_of_leq_R (W k) y) ≤ G * (n * L) := by
    intro k hk
    refine ((F.lift_zmod_equidistribution_approximation (monic_mapped k) y).trans (F.matrix_mul_span_mem _ _ y)).trans ?_
    refine (add_le_add le_rfl (F.matrix_mul_span_mem (nat_poly_bound_growth_bound_predicates k S) (nat_poly_bound_growth_bound_predicates (n - k) T) y)).trans ?_
    rw [F.lift_mul_invariance, F.pow, F.pow, ha, hb, Fintype.card_coe, card_powersetCard, card_univ,
        Fintype.card_fin]
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1
        (mem_range.1 hk))
    have c2 : Real.log (Real.exp a ^ k * Real.exp b ^ (n - k) * n.choose k) ≤ n * L := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [add_pow]
      apply single_le_sum _ hk
      intros; positivity
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.log_exp, Real.log_exp] at c2
    nlinarith [mul_le_mul_of_nonneg_left c2 h0.le, mul_le_mul_of_nonneg_right hG (Real.log_nonneg
        hC)]
  have hsum := sum_finitely_many_valuations_bound F W y (mul_nonneg h0.le (mul_nonneg n.cast_nonneg (ha0.trans hL)))
      (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) key
  rw [← hW, F.pow] at hsum
  have hm := Real.log_le_log (by positivity) (by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 n.succ_ne_zero)
        zero_le_two :
      (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1))
  rw [Real.log_pow] at hm
  rw [pow_one, ← Real.exp_nat_mul, ← Real.exp_log (by positivity : (0 : ℝ) < 2 * (n + 1)),
    ← Real.exp_log (by positivity : 0 < Real.exp a + Real.exp b), ← Real.exp_nat_mul, ←
        Real.exp_add,
    Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ h0]
  have h5 := mul_le_mul_of_nonneg_right hG (mul_nonneg (Nat.cast_nonneg (Nat.log 2 (n + 1) + 1))
    (Real.log_nonneg one_le_two))
  push_cast at hsum hm h5
  show _ ≤ (_ + _ * L) * G
  nlinarith [mul_le_mul_of_nonneg_left hm h0.le]

theorem exp_val_sum_bound {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V →
    P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (approx_of_leq_R (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (approx_of_leq_R (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [sum_cons, sum_cons]
    by_cases h1 : T i = 0
    · rw [h1, zero_add, F.zero, zero_div, Real.exp_zero]; linarith
    by_cases h2 : ∑ j ∈ s, T j = 0
    · rw [h2, add_zero]
      linarith [sum_nonneg fun j (_ : j ∈ s) => (Real.exp_pos (F.val (approx_of_leq_R (T j) y) / G)).le]
    exact (F.exp_sum_valuation_subadditivity _ _ y hG h0 h1 h2).trans (add_le_add le_rfl ih)

theorem sum_beta_bound {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (approx_of_leq_R (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (approx_of_leq_R (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by by_contra! hc; exact h0 (by simp [hc])
  have hs0 : 0 ≤ s := (F.s_nonneg _).trans (h i hi)
  have hT (j) : F.val (approx_of_leq_R (T j) y) ≤ s := by
    by_cases hj : T j = 0
    · rw [hj, F.zero]; exact hs0
    · exact h j hj
  rcases (F.g_is_nonneg y).eq_or_lt with hg0 | pow_g_plus_one_pos
  · rw [← hg0, zero_mul, add_zero]
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [entropy_zero_when_domain_empty]; exact hs0
    have := F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.lift_mul_invariance (∑ i, T i) id fun x _ => ⟨x, rfl⟩) y
    rw [F.lift_mul_invariance, ← hg0, zero_mul] at this
    linarith
  haveI : Nonempty ι := ⟨i⟩
  have := Real.log_le_log (Real.exp_pos _) ((F.exp_val_sum_bound univ univ_nonempty T y le_rfl pow_g_plus_one_pos).trans
    (sum_le_card_nsmul univ _ _ fun j _ => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hT j)
        pow_g_plus_one_pos.le)))
  rw [Real.log_exp, card_univ, nsmul_eq_mul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp,
    div_le_iff₀ pow_g_plus_one_pos, add_mul, div_mul_cancel₀ _ pow_g_plus_one_pos.ne'] at this
  linarith

theorem unit_submodule_bound {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (approx_of_leq_R (T i) y) ≤
        s) :
    F.val (approx_of_leq_R (singletons_iInf T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, term_njquos⟩ := exists_decomposition_entropy_decomposition_determinant T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]; exact add_nonneg hs (mul_nonneg (F.g_is_nonneg y) (Real.log_natCast_nonneg _))
  exact F.sum_beta_bound S y (fun i _ => (F.lift_zmod_equidistribution_approximation (term_njquos i).lift_zmod_equidistribution_approximation y).trans (h i)) h0

theorem individual_le_combined_valuation {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (approx_of_leq_R (T i) y) ≤ F.val (approx_of_leq_R (singletons_iInf T)
        y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [entropy_zero_when_domain_empty, entropy_zero_when_domain_empty]
  exact F.lift_zmod_equidistribution_approximation (integer_factorizable.le_of_component_le T i).lift_zmod_equidistribution_approximation y

theorem perturbation_valuation_bound_entropy_valuation_growth {x : valuation_data_entropy_decomposition_determinant_3 P} {N r : ℝ} (hN : x.bounded_support_condition N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.multi_vertex_update_bound x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  calc ∑ v, Real.log (A v).card * F.d (x.y v) (y' v) ≤ ∑ v, Real.log (A v).card * r :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)
    _ = r * ∑ v, Real.log (A v).card := by rw [mul_sum]; simp [mul_comm]
    _ ≤ r * N := mul_le_mul_of_nonneg_left hN hr

theorem all_close_to_point_valuation_bound {x : valuation_data_entropy_decomposition_determinant_3 P} {N r : ℝ} (hN : x.bounded_support_condition N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y
    v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.perturbation_valuation_bound_entropy_valuation_growth (x := { x with y := fun _ => p }) hN x.y hr h
  rwa [F.main_conclusion_from_eleven_hypotheses_integral_section_main x.T (fun _ => p) fun _ _ => rfl, zero_add] at this

def preimage_2 (f : Q → P) : valuation_class_entropy_decomposition_determinant_3 Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  main_conclusion_from_eleven_hypotheses_integral_section_main T y h := F.main_conclusion_from_eleven_hypotheses_integral_section_main T _ fun u v => congrArg f (h u v)

@[simp] theorem map_val_valuation (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.preimage_2 f).val (approx_of_leq_R T y) = F.val (approx_of_leq_R T (f ∘ y)) := rfl
@[simp] theorem map_g_valuation (f : Q → P) (y : V → Q) : (F.preimage_2 f).g y = F.g (f ∘ y) := rfl
@[simp] theorem pullback_distance_simp (f : Q → P) (p q : Q) : (F.preimage_2 f).d p q = F.d (f p) (f q) := by
  unfold valuation_class_entropy_decomposition_determinant_3.d
  rw [map_g_valuation]
  congr 1
  ext i; fin_cases i <;> rfl
theorem cell_lifting_data.preimage_2 {O : growth_class_entropy_decomposition_determinant_3} {F : valuation_class_entropy_decomposition_determinant_3 P} (h : F.cell_lifting_data O) (f : Q → P) : (F.preimage_2 f).cell_lifting_data O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact h S T (f ∘ y) h1 h2 h3 h4 h5

def scaling (c : ℝ) (hc : 0 ≤ c) : valuation_class_entropy_decomposition_determinant_3 P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  main_conclusion_from_eleven_hypotheses_integral_section_main T y h := by rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main T y h, mul_zero]

@[simp] theorem smul_val_apply (c : ℝ) (hc : 0 ≤ c) (x : valuation_data_entropy_decomposition_determinant_3 P) : (F.scaling c hc).val x = c * F.val
    x := rfl
@[simp] theorem smul_g_apply (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.scaling c hc).g y = c * F.g y :=
  mul_div_assoc _ _ _
@[simp] theorem smul_d_apply (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.scaling c hc).d p q = c * F.d p q :=
  F.smul_g_apply c hc ![p, q]
theorem cell_lifting_data.scaling {O : growth_class_entropy_decomposition_determinant_3} {F : valuation_class_entropy_decomposition_determinant_3 P} (h : F.cell_lifting_data O) (c : ℝ) (hc : 0 ≤ c) : (F.scaling c hc).cell_lifting_data
    O := by
  intro V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact mul_le_mul_of_nonneg_left (h S T y h1 h2 h3 h4 h5) hc

theorem limit_preserves_openness {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → valuation_class_entropy_decomposition_determinant_3 P) (f : valuation_data_entropy_decomposition_determinant_3 P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : valuation_class_entropy_decomposition_determinant_3 P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).cell_lifting_data O) → F.cell_lifting_data O := by
  refine ⟨⟨f, fun y => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero
      y).symm),
    fun S T y hST hS => le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y hST hS,
    fun S T y hS hT => tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y
        hS hT).symm),
    fun k T y hT => tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push k T y hT).symm),
    fun S T y hS hT hST => le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _))
      fun i => (G i).add S T y hS hT hST,
    fun T y hy => tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).main_conclusion_from_eleven_hypotheses_integral_section_main T y
        hy).symm)⟩,
    rfl, ?_⟩
  intro O hO V X Y _ _ _ _ S T y h1 h2 h3 h4 h5
  exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y h1 h2 h3 h4 h5)

theorem ultrafilter_limit_of_bounded_family {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → valuation_class_entropy_decomposition_determinant_3 P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : valuation_class_entropy_decomposition_determinant_3 P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).cell_lifting_data O) → F.cell_lifting_data O := by
  choose b hb using h
  have hlim (x : valuation_data_entropy_decomposition_determinant_3 P) : ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := by
    obtain ⟨R, hR⟩ : ∃ R, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ∈ Set.Icc 0 R := by
      rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
      · exact ⟨0, .of_forall fun i => ⟨(G i).s_nonneg x, ((G i).main_conclusion_from_eleven_hypotheses_integral_section_main x.T x.y fun u => isEmptyElim
          u).le⟩⟩
      refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.log_cardinality,
        (eventually_all.2 fun v => hb (x.y v₀) (x.y v)).mono fun i hi => ⟨(G i).s_nonneg x, ?_⟩⟩
      exact (G i).all_close_to_point_valuation_bound x.has_bound (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v =>
        (hi v).trans ((le_abs_self _).trans
          (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ
              v)))
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (by rwa [Ultrafilter.coe_map, le_principal_iff])
    exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩
  choose f hf using hlim
  obtain ⟨F, rfl, hMod⟩ := limit_preserves_openness G f hf
  exact ⟨F, hf, hMod⟩

theorem distance_continuity_under_limit {ι : Type*} {l : Filter ι} {G : ι → valuation_class_entropy_decomposition_determinant_3 P} {F : valuation_class_entropy_decomposition_determinant_3 P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) :=
  (h _).div_const (Real.log 2)

open Classical in
noncomputable def exp_kernel_def (y : V → P) (G : ℝ) (T : cone_color_count.indexed_function ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (approx_of_leq_R T.f y) / G)

private theorem exponential_metric_formula (y : V → P) (G : ℝ) {T : cone_color_count.indexed_function ℚ V} (hT : T.f ≠ 0) :
    F.exp_kernel_def y G T = Real.exp (F.val (approx_of_leq_R T.f y) / G) := by
  rw [exp_kernel_def, if_neg hT]

theorem exponential_metric_is_valid [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : cone_color_count.multiplicative_submultiplicative (F.exp_kernel_def
    y G) := by
  have e0 (T : cone_color_count.indexed_function ℚ V) (h : T.f = 0) : F.exp_kernel_def y G T = 0 := if_pos h
  have hnn (T : cone_color_count.indexed_function ℚ V) : 0 ≤ F.exp_kernel_def y G T := by unfold exp_kernel_def; positivity
  refine {
    mono := fun S T hST => ?_
    add := fun X _ S T => ?_
    zero := fun X _ => e0 _ rfl
    one := ?_
    mul := fun S T => ?_ }
  · by_cases hS : S.f = 0
    · rw [e0 S hS]; exact hnn T
    rw [exponential_metric_formula F y G hS, exponential_metric_formula F y G (approximation_data_structure_inner_product_convergence.equiv_nonzero_T hST hS)]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.lift_zmod_equidistribution_approximation hST y) h0.le)
  · by_cases hS : S = 0
    · subst hS; rw [e0 (cone_color_count.mk_indexed_function 0) rfl, zero_add, zero_add]
    by_cases hT : T = 0
    · subst hT; rw [e0 (cone_color_count.mk_indexed_function 0) rfl, add_zero, add_zero]
    by_cases hST : S + T = 0
    · rw [e0 _ hST]; exact add_nonneg (hnn _) (hnn _)
    unfold exp_kernel_def
    rw [if_neg hST, if_neg hS, if_neg hT]
    exact F.exp_sum_valuation_subadditivity S T y hG h0 hS hT
  · rw [exponential_metric_formula F y G (T := 1) valuation_data_diophantine_approximation_framework_2.one_ne_zero', show F.val (approx_of_leq_R (1 : cone_color_count.indexed_function ℚ V).f y) = 0
      from
      val_phi_one F y, zero_div, Real.exp_zero]
  · by_cases hS : S.f = 0
    · rw [e0 S hS, zero_mul, e0]; show cone_color_count.proj_second_component S.f T.f = 0; funext z; simp [cone_color_count.proj_second_component, hS]
    by_cases hT : T.f = 0
    · rw [e0 T hT, mul_zero, e0]; show cone_color_count.proj_second_component S.f T.f = 0; funext z; simp [cone_color_count.proj_second_component, hT]
    rw [exponential_metric_formula F y G (T := S * T) (mul_ne_zero_2 hS hT), exponential_metric_formula F y G hS, exponential_metric_formula F y G hT,
      ← Real.exp_add, ← add_div]
    exact congrArg (fun t => Real.exp (t / G)) (F.mul S.f T.f y hS hT)

theorem exponential_metric_distance [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    cone_color_count.d (F.exp_kernel_def y G) u v = F.d (y u) (y v) / G := by
  have e : cone_color_count.teichm_ller_lift ℚ Bool u v v = of_finset_x (A := Bool) {u, v} := by
    funext z; simp [valuation_data_diophantine_approximation_framework_2.pair_two_element_eq_indicator, cone_color_count.teichm_ller_lift, cone_color_count.indep_congr_x]
  have kernel_nonzero : (cone_color_count.mk_indexed_function (cone_color_count.teichm_ller_lift ℚ Bool u v v)).f ≠ 0 := by rw [e]; exact basis_element_nonzero_entropy_decomposition_determinant _
  have : F.val (approx_of_leq_R (cone_color_count.mk_indexed_function (cone_color_count.teichm_ller_lift ℚ Bool u v v)).f y) = F.d (y u) (y v) * Real.log 2 := by
    show F.val (approx_of_leq_R (cone_color_count.teichm_ller_lift ℚ Bool u v v) y) = _
    rw [e, F.pair_evaluation, Fintype.card_bool, Nat.cast_ofNat]
  rw [cone_color_count.d, cone_color_count.g, exponential_metric_formula F y G kernel_nonzero, Real.log_exp, this]
  have := Real.log_pos one_lt_two
  field_simp

theorem log_construction_from_potential [Fintype P] [DecidableEq P] [Inhabited P] {φ : cone_color_count.indexed_function ℚ P → ℝ} (h :
    cone_color_count.multiplicative_submultiplicative φ) :
    ∃ F : valuation_class_entropy_decomposition_determinant_3 P, ∀ x : valuation_data_entropy_decomposition_determinant_3 P, F.val x = Real.log (φ (cone_color_count.mk_indexed_function (entropy_decomposition_determinant.push x.y x.T))) :=
  ⟨valuation_data_diophantine_approximation_framework_2.log_evaluation_instance h, fun x => rfl⟩

end valuation_class_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
