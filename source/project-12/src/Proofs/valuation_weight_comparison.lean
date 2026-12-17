import Proofs.valuation_geometric_conditions
import Proofs.valuation_dichotomy_permutation_2

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem zero_valuation_int_part_algebraic_laws : valuation_int_part (0 : Γ) = 0 := by simp [valuation_int_part]
section
variable (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g : F} {Y : Γ}
theorem weight_le_of_val_zero_le (hY : valuation_int_part Y = 0) (h : S.w d g ≤ Y) : S.base_valuation g ≤ Y := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  have covering_property_fast_growing_bounds_algebraic : Y ≠ 0 := fun z => n (by simpa [z] using h)
  rw [lex_order_le_iff_lex_order_valuation_injectivity (by simpa) covering_property_fast_growing_bounds_algebraic] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.valuation_int_zero]⟩
theorem weight_ge_of_val_zero_ge (hY : valuation_int_part Y = 0) (h : Y ≤ S.w d g) : Y ≤ S.base_valuation g := by
  rcases eq_or_ne Y 0 with rfl | covering_property_fast_growing_bounds_algebraic
  · exact zero_le'
  have n : g ≠ 0 := fun z => covering_property_fast_growing_bounds_algebraic (by simpa [z] using h)
  rw [lex_order_le_iff_lex_order_valuation_injectivity covering_property_fast_growing_bounds_algebraic (by simpa)] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.valuation_int_zero]⟩
theorem weight_lt_of_val_zero_lt (hY : valuation_int_part Y = 0) (h : S.base_valuation g < Y) : S.w d g < Y := lt_of_not_ge fun z => h.not_ge (weight_ge_of_val_zero_ge S d hY z)
theorem weight_le_of_val_zero_le_nonneg (hY : valuation_int_part Y = 0) (h : S.base_valuation g ≤ Y) (h' : 0 ≤ valuation_int_part (S.w d g)) : S.w d g ≤ Y := by
  rcases h.lt_or_eq with c | rfl
  · exact (weight_lt_of_val_zero_lt S d hY c).le
  rcases eq_or_ne g 0 with rfl | n
  · simp
  exact (lex_order_le_iff_lex_order_valuation_injectivity (by simpa) (by simpa)).2 (.inr ⟨S.size _ _, by rwa [S.valuation_int_zero]⟩)
theorem swap_sum_components (h : valuation_int_part (S.w d g) = 0) : S.w d g = S.base_valuation g := le_antisymm (weight_ge_of_val_zero_ge S d h le_rfl) (weight_le_of_val_zero_le S d h le_rfl)
theorem weight_eq_on_algebra_map (c : K) : S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) := swap_sum_components S d (S.const d c)
theorem of_target {h : F} (a : S.base_valuation (h - g) < S.base_valuation g) : S.w d h = S.w d g :=
  (S.w d).map_eq_of_sub_lt (complex_structure_derivation_valuation_complex.valuation_order_respects_height S d a)
theorem val_weight_zero_of_nonneg (h : ∀ d, 0 ≤ valuation_int_part (S.w d g)) : valuation_int_part (S.w d g) = 0 := nonneg_finsupp_sum_zero_implies_zero (S.fin g) h (S.sum g).le d
theorem flat (f : S.Dir → F) (hY : valuation_int_part Y = 0) (h1 : ∀ d', S.base_valuation (f d' - f d) < S.base_valuation (f d)) (h2 : ∀ d', S.w d' (f d') ≤ Y)
    (h3 : S.w d (f d) = Y) (d' : S.Dir) : S.w d' (f d') = Y := by
  have e : S.base_valuation (f d) = Y := (swap_sum_components S d (h3 ▸ hY)).symm.trans h3
  have n : f d ≠ 0 := fun z => by simpa [z] using h1 d
  rw [of_target S d' (h1 d'), swap_sum_components S d' (val_weight_zero_of_nonneg S d' fun c => ?_), e]
  have := h2 c
  rw [of_target S c (h1 c), ← e, lex_order_le_iff_lex_order_valuation_injectivity (by simpa) (by simpa), S.size, S.valuation_int_zero] at this
  exact (this.resolve_left (lt_irrefl _)).2
theorem delta_weight_additive : approximation_sequence 2 S.base_valuation (S.δ d) where
  add g h := by
    rcases max_choice (S.w d g) (S.w d h) with c | c <;> have := (S.ap d).add g h <;> rw [c, ← map_mul] at this <;>
      refine (complex_structure_derivation_valuation_complex.valuation_min_monotone S d this).trans ?_ <;> rw [map_mul]
    exacts [mul_le_mul' le_rfl (le_max_left _ _), mul_le_mul' le_rfl (le_max_right _ _)]
  mul g h := by simpa only [map_mul] using complex_structure_derivation_valuation_complex.valuation_min_monotone S d (h := (2 : ℕ) * (g * h)) (by simpa only [map_mul] using (S.ap d).mul g h)
  prime := by simpa only [map_mul] using complex_structure_derivation_valuation_complex.valuation_min_monotone S d (h := (2 : ℕ) * (2 : ℕ)) (by simpa only [map_mul] using (S.ap d).prime)
theorem quasimorphism_bound_transfer {q : F → F} (h : q_add_mul_structure (S.w d) (S.δ d) q) : q_add_mul_structure S.base_valuation (S.δ d) q where
  bound g := (complex_structure_derivation_valuation_complex.valuation_min_monotone S d ((h.bound g).trans_eq (map_pow _ _ _).symm)).trans_eq (map_pow _ _ _)
  add x y := by
    rcases max_choice (S.w d x) (S.w d y) with c | c <;> have := h.add x y <;> rw [c, ← map_pow, ← map_mul] at this <;>
      refine (complex_structure_derivation_valuation_complex.valuation_min_monotone S d this).trans ?_ <;> rw [map_mul, map_pow]
    exacts [mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2),
      mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2)]
  mul x y := by
    have := h.mul x y
    rw [← map_mul, ← map_pow, ← map_mul] at this ⊢
    exact complex_structure_derivation_valuation_complex.valuation_min_monotone S d this
theorem delta_approximation_exists (d' : S.Dir) : ∃ φ, ∀ g, S.base_valuation (S.δ d' g - S.δ d g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
  obtain ⟨φ, h⟩ := S.compat d
  obtain ⟨φ', h'⟩ := S.compat d'
  refine ⟨φ' - φ, fun g => ?_⟩
  have := S.base_valuation.map_sub_le (h' g) (h g)
  rw [Nat.cast_ofNat] at this
  exact (congrArg S.base_valuation (by ring)).trans_le this
end
theorem valuation_binomial_inequality (w : Valuation F Γ) {a x y : F} {n : ℕ} (h : w (a * (y - x) ^ n) < w (a * x ^ n)) :
    w (a * y ^ n - a * x ^ n) < w (a * x ^ n) := by
  rw [map_mul, map_mul, map_pow, map_pow] at h
  have a0 : 0 < w a := zero_lt_iff.2 fun z => by simp [z] at h
  have b := lt_of_pow_lt_pow_left₀ n zero_le' (lt_of_mul_lt_mul_left h zero_le')
  have x0 : 0 < w x := zero_le'.trans_lt b
  rw [← mul_sub, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ a0
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y ^ (n + 1) - x ^ (n + 1) = y * (y ^ n - x ^ n) + x ^ n * (y - x) by ring]
    refine w.map_add_lt ?_ ?_
    · rw [pow_succ', map_mul, map_mul, w.map_eq_of_sub_lt b]; exact mul_lt_mul_of_pos_left ih x0
    · rw [pow_succ, map_mul, map_mul]; exact mul_lt_mul_of_pos_left b (by rw [map_pow]; exact pow_pos x0 n)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T)
abbrev residue_ball_data : Type := Σ x, (C.S x).Dir
abbrev W (e : residue_ball_data C) : Valuation F Γ := (C.S e.1).w e.2
abbrev frobenius_lift_quotient_rule (e : residue_ball_data C) : F → F := (C.S e.1).δ e.2
abbrev bounded_degree_condition_witness_weighted_valuation (e : residue_ball_data C) : Set F := T (frobenius_lift_quotient_rule C e) (C.q e.1 e.2)
theorem weight_invariant_on_adjacent_edges {e e' : residue_ball_data C} (he : C.Edge e e') {g : F} (hg : g ∈ bounded_degree_condition_witness_weighted_valuation C e) (h : valuation_int_part (W C e g) = 0) :
    W C e' g = W C e g := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  obtain ⟨-, -, l, -, b⟩ := C.edge e e' he
  exact valuation_injective_on_positive (by simpa) (by simpa) (by rw [(b g hg).2.1, h]; simp) (by rw [(b g hg).1, h]; simp)
theorem edge_valuation_ratio_equivalence {e e' : residue_ball_data C} (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : x / y ∈ bounded_degree_condition_witness_weighted_valuation C e) :
    W C e x ≤ W C e y ↔ W C e' x ≤ W C e' y := by
  obtain ⟨-, -, _, -, b⟩ := C.edge _ _ he
  have := (b _ h).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem valuation_of_algebra_map_eq (c : K) (h : ∀ e, algebraMap K F c ∈ bounded_degree_condition_witness_weighted_valuation C e) (x y : C.V) :
    (C.S y).base_valuation (algebraMap K F c) = (C.S x).base_valuation (algebraMap K F c) :=
  C.lift_to_QD (fun y => (C.S y).base_valuation (algebraMap K F c) = (C.S x).base_valuation (algebraMap K F c)) (fun e e' he b => by
    rw [← b, ← weight_eq_on_algebra_map _ e.2, ← weight_eq_on_algebra_map _ e'.2]; exact weight_invariant_on_adjacent_edges C he (h e) ((C.S e.1).const _ _)) rfl y
theorem weight_dichotomy (f : residue_ball_data C → F) {Y : Γ} (covering_property_fast_growing_bounds_algebraic : Y ≠ 0) (hY : valuation_int_part Y = 0) (hT : ∀ e, f e = 0 ∨ f e ∈ bounded_degree_condition_witness_weighted_valuation C e)
    (hE : ∀ e e', C.Edge e e' → f e' = f e)
    (hC : ∀ x d d', Y < (C.S x).base_valuation (f ⟨x, d⟩) → (C.S x).base_valuation (f ⟨x, d'⟩ - f ⟨x, d⟩) < (C.S x).base_valuation (f ⟨x, d⟩))
    (hN : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (W C e (f e))) :
    (∀ e, W C e (f e) ≤ Y) ∨ ∀ e, Y < W C e (f e) ∧ valuation_int_part (W C e (f e)) = 0 := by
  have key : ∀ e : residue_ball_data C, f e ≠ 0 → (Y < (C.S e.1).base_valuation (f e) ↔ log_cubed_bound Y < log_cubed_bound (W C e (f e))) := fun e n => by
    rw [lex_order_lt_iff_lex_order_valuation_injectivity covering_property_fast_growing_bounds_algebraic (by simpa), (C.S e.1).size, hY, (C.S e.1).valuation_int_zero]; simp
  have ev : ∀ e e', C.Edge e e' → W C e (f e) ≠ 0 → W C e' (f e') ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      log_cubed_bound (W C e' (f e')) = log_cubed_bound (W C e (f e)) - l * valuation_int_part (W C e (f e)) := fun e e' he n => by
    rw [hE e e' he]; exact C.edge_valuation_difference_bound he ((hT e).resolve_left (by simpa using n)) n
  by_cases h : ∃ e : residue_ball_data C, Y < (C.S e.1).base_valuation (f e)
  · obtain ⟨e0, h⟩ := h
    have n0 : f e0 ≠ 0 := fun z => by simp [z] at h
    obtain ⟨Z, -, quotient_eval_jacobian_determinant, morphism_evaluation_at_points⟩ := C.max (fun e => W C e (f e)) (fun r => log_cubed_bound Y < r) (fun _ _ => lt_of_lt_of_le)
      (fun x d n b => by
        have n' : f ⟨x, d⟩ ≠ 0 := by simpa using n
        have c := fun d' => of_target (C.S x) d' (hC x d d' ((key ⟨x, d⟩ n').2 b))
        refine ⟨fun d' => ⟨(c d').trans_ne (by simpa), ?_⟩, fun z d' => ?_⟩
        · exact (congrArg log_cubed_bound (c d')).trans (((C.S x).size _ _).trans ((C.S x).size _ _).symm)
        · exact (congrArg valuation_int_part (c d')).trans (val_weight_zero_of_nonneg _ _ fun d'' => (z d'').trans_eq (congrArg valuation_int_part (c d''))))
      ev hN (e0 := e0) (by simpa using n0) ((key e0 n0).1 h)
    refine Or.inr fun e => ⟨?_, (congrArg valuation_int_part (morphism_evaluation_at_points e)).trans quotient_eval_jacobian_determinant⟩
    exact (lt_of_not_ge fun z => h.not_ge (weight_le_of_val_zero_le _ _ hY z)).trans_eq ((morphism_evaluation_at_points e0).trans (morphism_evaluation_at_points e).symm)
  · refine Or.inl fun e => le_of_not_gt fun z => ?_
    have n : W C e (f e) ≠ 0 := (zero_le'.trans_lt z).ne'
    have b : ¬ 0 ≤ valuation_int_part (W C e (f e)) := fun c => z.not_ge (weight_le_of_val_zero_le_nonneg _ _ hY (le_of_not_gt fun c' => h ⟨e, c'⟩) c)
    obtain ⟨e', he⟩ := (hN e).resolve_right b
    obtain ⟨n', l, relative_measure_of_cell_submodule, hl⟩ := ev e e' he n
    refine h ⟨e', (key e' (by simpa using n')).2 ?_⟩
    have g23_has_valuation_one : log_cubed_bound Y ≤ log_cubed_bound (W C e (f e)) := ((lex_order_lt_iff_lex_order_valuation_injectivity covering_property_fast_growing_bounds_algebraic n).1 z).elim le_of_lt fun c => c.1.le
    have product_le_exponential : ((valuation_int_part (W C e (f e)) : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.1 b
    nlinarith
structure edge_property_structure (build_step_result : C.V → Prop) (A : residue_ball_data C → Prop) : Prop where
  edge : ∀ e e', C.Edge e e' → A e → A e'
  inner : ∀ x, ¬ build_step_result x → ∀ d d', A ⟨x, d⟩ → A ⟨x, d'⟩
  ex : ∃ e : residue_ball_data C, build_step_result e.1
variable {C} {build_step_result : C.V → Prop} {A : residue_ball_data C → Prop} (R : edge_property_structure C build_step_result A) (f : (F → F) → F) {Y : Γ} (covering_property_fast_growing_bounds_algebraic : Y ≠ 0)
  (hY : valuation_int_part Y = 0) (hT : ∀ e, f (frobenius_lift_quotient_rule C e) ∈ bounded_degree_condition_witness_weighted_valuation C e)
include R hY hT
include covering_property_fast_growing_bounds_algebraic in
theorem edge_property_structure.le (hC : ∀ x, ¬ build_step_result x → ∀ d d', A ⟨x, d⟩ → Y < (C.S x).base_valuation (f ((C.S x).δ d)) →
      (C.S x).base_valuation (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).base_valuation (f ((C.S x).δ d)))
    (hB : ∀ e : residue_ball_data C, build_step_result e.1 → A e → (C.S e.1).base_valuation (f (frobenius_lift_quotient_rule C e)) ≤ Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (W C e (f (frobenius_lift_quotient_rule C e)))) (e : residue_ball_data C) (h : A e) :
    W C e (f (frobenius_lift_quotient_rule C e)) ≤ Y := by
  have b : ∀ e : residue_ball_data C, build_step_result e.1 → (C.S e.1).base_valuation (if A e then f (frobenius_lift_quotient_rule C e) else 0) ≤ Y := fun e c => by
    split_ifs with z
    exacts [hB e c z, by simp]
  rcases weight_dichotomy C (fun e => if A e then f (frobenius_lift_quotient_rule C e) else 0) covering_property_fast_growing_bounds_algebraic hY
    (fun e => (Classical.em (A e)).elim (fun z => Or.inr (by rw [if_pos z]; exact hT e)) fun z => Or.inl (if_neg z))
    (fun e e' he => if_congr ⟨R.edge _ _ (C.symm _ _ he), R.edge _ _ he⟩ (congrArg f (C.edge _ _ he).1.symm) rfl)
    (fun x d d' c => by
      have nb : ¬ build_step_result x := fun z => c.not_ge (b ⟨x, d⟩ z)
      have a : A ⟨x, d⟩ := by_contra fun z => by simp [z] at c
      simp only [if_pos a, if_pos (R.inner x nb d d' a)] at c ⊢
      exact hC x nb d d' a c)
    (fun e => (Classical.em (A e)).elim (fun z => by simp only [if_pos z]; exact hN e z) fun z => Or.inr (by simp [z, zero_valuation_int_part_algebraic_laws]))
    with c | c
  · simpa only [if_pos h] using c e
  · obtain ⟨e0, h0⟩ := R.ex
    exact ((c e0).1.not_ge ((swap_sum_components _ _ (c e0).2).trans_le (b e0 h0))).elim
theorem edge_property_structure.top (hC : ∀ x, ¬ build_step_result x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).base_valuation (f ((C.S x).δ d)) →
      (C.S x).base_valuation (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).base_valuation (f ((C.S x).δ d)))
    (h : ∀ e, A e → W C e (f (frobenius_lift_quotient_rule C e)) ≤ Y) : edge_property_structure C build_step_result fun e => A e ∧ W C e (f (frobenius_lift_quotient_rule C e)) = Y where
  edge e e' he a := ⟨R.edge _ _ he a.1, (congrArg (fun δ => W C e' (f δ)) (C.edge _ _ he).1.symm).trans
    ((weight_invariant_on_adjacent_edges C he (hT e) ((congrArg valuation_int_part a.2).trans hY)).trans a.2)⟩
  inner x nb d d' a := ⟨R.inner x nb d d' a.1, flat (C.S x) d (fun d => f ((C.S x).δ d)) hY
    (fun d' => hC x nb d d' a.1 (weight_ge_of_val_zero_ge _ d hY a.2.ge)) (fun d' => h ⟨x, d'⟩ (R.inner x nb d d' a.1)) a.2 d'⟩
  ex := R.ex
omit hY hT in
theorem edge_property_structure.valuation_bound_for_eta {e : residue_ball_data C} (h : A e) : ∃ e', build_step_result e'.1 ∧ A e' := by
  by_contra c
  have nb : ∀ e', A e' → ¬ build_step_result e'.1 := fun e' a z => c ⟨e', z, a⟩
  obtain ⟨e0, h0⟩ := R.ex
  obtain ⟨d, a⟩ := C.lift_to_QD (fun x => ∃ d, A ⟨x, d⟩) (fun e e' he ⟨d, a⟩ =>
    ⟨e'.2, R.edge _ _ he (R.inner _ (nb _ a) d e.2 a)⟩) (x := e.1) ⟨e.2, h⟩ e0.1
  exact nb _ a h0

end bounded_height_framework.valuation_geometric_conditions
