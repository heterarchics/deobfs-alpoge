module

public import Proofs.pairing_involution

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ J hensel_lift_structure Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv]
  {s s' : ℕ}
def reindexed_product_function (u f : F) : p_adic_condition := if u = 1 then lift_equiv (f = 1) else if f = 1 then -1 else 1
private lemma sigma_symm_inverse (u f : F) : is_sign_type_value (reindexed_product_function u f) := by unfold reindexed_product_function; tactic_2
private lemma zero_zero_circuit_complexity_encoding : reindexed_product_function 0 0 = 1 := by
  unfold reindexed_product_function; rw [if_neg (by decide), if_neg (by decide)]
private lemma col_eval_mul (a : F) : reindexed_product_function 0 (a + 1) = -reindexed_product_function 0 a := by
  have z : (0 : F) ≠ 1 := by decide
  have o : (1 : F) + 1 = 0 := by decide
  rcases binary_field_element_circuit_complexity_encoding_3 a with rfl | rfl <;> simp [reindexed_product_function, z, o]
lemma involution_weighted_sum_zero {α : Type} {P : α → Prop} {f : α → α} {W : α → p_adic_condition} (e : ∀ a, f (f a) = a)
    (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * lift_equiv (P a) + W (f a) * lift_equiv (P (f a)) = 0 := by
  by_cases p : P a
  · rw [positive_eq_one p, positive_eq_one (h a p), w a p]; ring
  · rw [negative_eq_zero p, negative_eq_zero fun q => p (e a ▸ h _ q)]; ring
lemma singleton_support_weighted_sum {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → p_adic_condition} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * lift_equiv (p b) = lift_equiv q := by
  rw [Fintype.sum_eq_single a fun b hb => by simp [h, hb]]; simp [h, w]
lemma decomposition_existence_circuit_complexity_encoding_3 {k : ℕ} (left_kernel_of_one_minus_eps : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → p_adic_condition)
    (r : J × ((Unit ⊕ hensel_lift_structure) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A),
    card A ≤ card J * (card Kv + 2 * k + 2) ∧
    expressible_by_small_circuit (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, is_sign_type_value (L x)) ∧ ∀ x : J × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F,
      e7_structure x = ∑ a, L (Sum.elim x a) * invariant_function_structure fun i => Sum.elim x a (r i) := by
  have h_s_c_ne_zero : ∀ j, approx_norm (inv_fun_decode k (Fintype.equivFin J j)) = Fintype.equivFin J j :=
    fun j => binary_inverse_left ((Fin.is_lt _).trans_le left_kernel_of_one_minus_eps)
  obtain ⟨e, he, he0⟩ : ∃ e : J → Fin (k + 1) → F, Function.Injective e ∧ ∀ j, e j 0 = 0 :=
    ⟨fun j => Fin.cons 0 (inv_fun_decode k (Fintype.equivFin J j)), fun i j h =>
      (Fintype.equivFin J).injective <|
      Fin.ext <| by simpa only [Fin.tail_cons, h_s_c_ne_zero] using congrArg (fun g => approx_norm (Fin.tail g)) h,
      fun _ => Fin.cons_zero _ _⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, fun y =>
    (∏ j, reindexed_product_function 0 (y (.inr (j, .inr (true, 0))) + y (.inr (j, .inr (false, 0))))) *
    lift_equiv (∀ j, (∀ v, y (.inr (j, .inl v)) = y (.inl (j, .inl (.inl true))) * y (.inl (j, .inr v))) ∧
      ∀ monomial_eval_polynomial_representation_degree : Bool × Fin (k + 1), (y (.inl (j, .inl (.inl true))) = 1 →
        (y (.inl (j, .inl (.inl false))) = 1 ↔ monomial_eval_polynomial_representation_degree.1 = true) → y (.inr (j, .inr monomial_eval_polynomial_representation_degree)) = e j monomial_eval_polynomial_representation_degree.2) ∧
        (y (.inl (j, .inl (.inl true))) ≠ 1 → y (.inr (j, .inr monomial_eval_polynomial_representation_degree)) = 0)),
    fun w => w.2.elim (fun u => .inl (w.1, .inl (u.map (fun _ => true) id))) fun c => .inr (w.1, c),
    le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; ring),
    ?_, fun y => (is_sign_type_value.height_prod_le fun _ => sigma_symm_inverse _ _).mul (is_sign_type_value.lift_equiv _), fun x => ?_⟩
  · refine (expressible_by_small_circuit.mul (product_measure_bound fun j => expressible_by_small_circuit.val (depends_on_single_coord.projection_2 (.inr (j, .inr (true, 0))))
      (depends_on_single_coord.projection_2 (.inr (j, .inr (false, 0)))) (depends_on_single_coord.projection_2 (.inr (j, .inr (false, 0))))
      (fun u v _ => reindexed_product_function 0 (u + v)) fun _ _ _ => sigma_symm_inverse _ _) (universal_quantifier_measure_bound fun j => conjunction_measure_additive
      (universal_quantifier_measure_bound fun v => measurable_ternary_op (depends_on_single_coord.projection_2 (.inr (j, .inl v))) (depends_on_single_coord.projection_2 (.inl (j, .inl (.inl true))))
        (depends_on_single_coord.projection_2 (.inl (j, .inr v))) fun m a b => m = a * b)
      (universal_quantifier_measure_bound fun monomial_eval_polynomial_representation_degree => measurable_ternary_op (depends_on_single_coord.projection_2 (.inl (j, .inl (.inl true))))
        (depends_on_single_coord.projection_2 (.inl (j, .inl (.inl false)))) (depends_on_single_coord.projection_2 (.inr (j, .inr monomial_eval_polynomial_representation_degree)))
        fun a ρ m => (a = 1 → (ρ = 1 ↔ monomial_eval_polynomial_representation_degree.1 = true) → m = e j monomial_eval_polynomial_representation_degree.2) ∧ (a ≠ 1 → m = 0)))).mono
      (le_of_eq (by simp; ring)) fun _ => rfl
  let a := fun j => x (j, .inl (.inl true))
  let o := fun j => x (j, .inl (.inl false))
  let M := compatible_pair_circuit_complexity_encoding fun j k => x (j, .inl k)
  let W : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → p_adic_condition := fun b =>
    ∏ j, reindexed_product_function 0 (b (j, .inr (true, 0)) + b (j, .inr (false, 0)))
  let P : (J × (Kv ⊕ Bool × Fin (k + 1)) → F) → Prop := fun b =>
    (∀ j, (∀ v, b (j, .inl v) = a j * x (j, .inr v)) ∧
      ∀ monomial_eval_polynomial_representation_degree : Bool × Fin (k + 1), (a j = 1 →
        (o j = 1 ↔ monomial_eval_polynomial_representation_degree.1) → b (j, .inr monomial_eval_polynomial_representation_degree) = e j monomial_eval_polynomial_representation_degree.2) ∧
        (a j ≠ 1 → b (j, .inr monomial_eval_polynomial_representation_degree) = 0)) ∧
    ∀ i j, (∀ u : Unit ⊕ hensel_lift_structure, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) → ∀ w, b (i, w) = b (j, w)
  refine Eq.trans ?_ (Fintype.sum_congr (fun a => W a * lift_equiv (P a)) _ fun a =>
    ((congrArg (HMul.hMul (W a)) (prop_to_field_indicator_mul _ _)).symm.trans (mul_assoc _ _ _).symm))
  have hU : ∀ i j, (∀ u : Unit ⊕ hensel_lift_structure, x (i, .inl (u.map (fun _ => true) id)) =
      x (j, .inl (u.map (fun _ => true) id))) ↔ a i = a j ∧
      ∀ t, x (i, .inl (.inr t)) = x (j, .inl (.inr t)) := fun i j => by simp [Sum.forall, a]
  have fl : ∀ (a c : F) (β : Bool), a ≠ c → ((c = 1 ↔ β) ↔ ¬(a = 1 ↔ β)) := by decide
  have two : ∀ a b c : F, a ≠ b → a ≠ c → b = c := by decide
  have mtr : ∀ i j l, M i j → M i l →
      M j l :=
    fun i j l m m' => ⟨m.2.1, m'.2.1, fun t => (m.2.2 t).symm.trans (m'.2.2 t)⟩
  have map_ofReal_formula : ∀ b, P b → ∀ i j, M i j → ∀ w, b (i, w) = b (j, w) :=
    fun b hb i j m => hb.2 i j ((hU i j).2 ⟨m.1.trans m.2.1.symm, m.2.2⟩)
  have own : ∀ b, P b → ∀ j, a j = 1 → ∀ (β : Bool) t,
      (o j = 1 ↔ β) → b (j, .inr (β, t)) = e j t :=
    fun b hb j h β t hβ => ((hb.1 j).2 (β, t)).1 h hβ
  have joint_condition_transfer : ∀ b, P b → ∀ i j, M i j →
      o i = o j → i = j :=
    fun b hb i j m hr => he (funext fun t => by
      rw [← own b hb i m.1 (decide (o i = 1)) t (by simp), map_ofReal_formula b hb i j m,
        own b hb j m.2.1 (decide (o i = 1)) t (by simp [hr])])
  rw [e7_structure]
  by_cases H : ∀ i, a i = 1 → ∃ μ, M i μ ∧
      o i ≠ o μ
  · choose! μ hμ using H
    obtain ⟨a0, hm, hn⟩ : ∃ a0 : J × (Kv ⊕ Bool × Fin (k + 1)) → F,
        (∀ j v, a0 (j, .inl v) = a j * x (j, .inr v)) ∧ ∀ j β t,
        a0 (j, .inr (β, t)) = if a j = 1 then
          (if (o j = 1 ↔ β) then e j t else e (μ j) t) else 0 :=
      ⟨fun w => w.2.elim (fun v => a w.1 * x (w.1, .inr v)) fun monomial_eval_polynomial_representation_degree =>
        if a w.1 = 1 then (if (o w.1 = 1 ↔ monomial_eval_polynomial_representation_degree.1)
          then e w.1 monomial_eval_polynomial_representation_degree.2 else e (μ w.1) monomial_eval_polynomial_representation_degree.2) else 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
    symm
    refine singleton_support_weighted_sum a0 ?_ fun b => ?_
    · exact prod_eq_one fun j _ => by rw [hn, hn]; split_ifs <;> simp [he0, zero_zero_circuit_complexity_encoding]
    constructor
    · intro hb
      have other : ∀ i j, M i j →
          o i ≠ o j → j = μ i :=
        fun i j m hr => joint_condition_transfer b hb j (μ i) (mtr i j (μ i) m (hμ i m.1).1) (two _ _ _ hr (hμ i m.1).2)
      refine ⟨funext fun ⟨j, w⟩ => ?_, fun i h => ⟨μ i, (hμ i h).1, (hμ i h).2, fun l m => ?_⟩,
        fun i j m v => ?_⟩
      · rcases w with v | ⟨β, t⟩
        · rw [hm]; exact (hb.1 j).1 v
        · rw [hn]; split_ifs with h1 h2
          · exact own b hb j h1 β t h2
          · rw [map_ofReal_formula b hb j (μ j) (hμ j h1).1]
            exact own b hb _ (hμ j h1).1.2.1 β t ((fl _ _ β (hμ j h1).2).2 h2)
          · exact ((hb.1 j).2 (β, t)).2 h1
      · by_cases hr : o i = o l
        · exact .inl (joint_condition_transfer b hb i l m hr).symm
        · exact .inr (other i l m hr)
      · have := map_ofReal_formula b hb i j m (.inl v)
        have m1 : a i = 1 := m.1
        have double_poly_map : a j = 1 := m.2.1
        rw [(hb.1 i).1, (hb.1 j).1, m1, double_poly_map, one_mul, one_mul] at this; exact this
    · rintro ⟨rfl, boolean_component_weight, complex_sign_to_zmod2⟩
      have uniq : ∀ i l, M i l → l = i ∨ l = μ i := fun i l m => by
        obtain ⟨j, -, -, decomposition_preserved_under_polynomial_op⟩ := boolean_component_weight i m.1
        rcases decomposition_preserved_under_polynomial_op (μ i) (hμ i m.1).1 with h | h
        · exact absurd (congrArg o h.symm) (hμ i m.1).2
        · rw [h]; exact decomposition_preserved_under_polynomial_op l m
      refine ⟨fun j => ⟨hm j, fun ⟨β, t⟩ => ⟨fun h1 h2 => by rw [hn, if_pos h1, if_pos h2],
        fun h1 => by rw [hn, if_neg h1]⟩⟩, fun i j hij => ?_⟩
      obtain ⟨ha, divisibility_property_for_object⟩ := (hU i j).1 hij
      rintro (v | ⟨β, t⟩)
      · rw [hm, hm, ha]
        rcases binary_field_element_circuit_complexity_encoding_3 (a j) with h | h
        · rw [h, zero_mul, zero_mul]
        · rw [complex_sign_to_zmod2 i j ⟨ha.trans h, h, divisibility_property_for_object⟩ v]
      · rw [hn, hn, ha]
        by_cases h : a j = 1
        · rw [if_pos h, if_pos h]
          have m : M i j := ⟨ha.trans h, h, divisibility_property_for_object⟩
          rcases uniq i j m with rfl | hj
          · rfl
          rcases uniq j i (mtr i j i m ⟨m.1, m.1, fun _ => rfl⟩) with rfl | hi
          · rfl
          have hr : o i ≠ o j := by
            rw [hj]; exact (hμ i m.1).2
          rw [← hj, ← hi]
          by_cases hA : (o i = 1 ↔ β)
          · rw [if_pos hA, if_neg fun hB => (fl _ _ β hr).1 hB hA]
          · rw [if_neg hA, if_pos ((fl _ _ β hr).2 hA)]
        · rw [if_neg h, if_neg h]
  · push_neg at H
    obtain ⟨i, hi, hno⟩ := H
    have h_diag_mem : M i i := ⟨hi, hi, fun _ => rfl⟩
    refine (negative_eq_zero ?_).trans ?_
    · rintro ⟨boolean_component_weight, -⟩; obtain ⟨j, m, r, -⟩ := boolean_component_weight i hi; exact r (hno j m)
    obtain ⟨δ, h_triple_bound_2, h_degree_bound_12⟩ : ∃ δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F, (∀ j v, δ (j, .inl v) = 0) ∧
        ∀ j β t, δ (j, .inr (β, t)) = if M i j ∧
          ¬(o i = 1 ↔ β) ∧ t = 0 then 1 else 0 :=
      ⟨fun w => w.2.elim (fun _ => 0) fun monomial_eval_polynomial_representation_degree => if M i w.1 ∧
        ¬(o i = 1 ↔ monomial_eval_polynomial_representation_degree.1) ∧ monomial_eval_polynomial_representation_degree.2 = 0 then 1 else 0,
        fun _ _ => rfl, fun _ _ _ => rfl⟩
    have cls : ∀ b, P b → ∀ j, M i j → j = i :=
      fun b hb j m => (joint_condition_transfer b hb i j m (hno j m)).symm
    have hP : ∀ b, P b → P (b + δ) := fun b hb =>
      ⟨fun j => ⟨fun v => by rw [Pi.add_apply, h_triple_bound_2, add_zero]; exact (hb.1 j).1 v,
        fun ⟨β, t⟩ => ⟨fun h1 h2 => by
          rw [Pi.add_apply, h_degree_bound_12, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).1 h1 h2
          · exact fun c => c.2.1 (by rwa [hno j c.1]),
        fun h1 => by
          rw [Pi.add_apply, h_degree_bound_12, if_neg, add_zero]
          · exact ((hb.1 j).2 (β, t)).2 h1
          · exact fun c => h1 c.1.2.1⟩⟩,
      fun i' j' hij w => by
        obtain ⟨ha, divisibility_property_for_object⟩ := (hU i' j').1 hij
        have hm : M i i' ↔ M i j' :=
          ⟨fun m => ⟨m.1, ha.symm.trans m.2.1, fun t => (m.2.2 t).trans (divisibility_property_for_object t)⟩,
           fun m => ⟨m.1, ha.trans m.2.1, fun t => (m.2.2 t).trans (divisibility_property_for_object t).symm⟩⟩
        rcases w with v | ⟨β, t⟩
        · rw [Pi.add_apply, Pi.add_apply, h_triple_bound_2, h_triple_bound_2, hb.2 i' j' hij]
        · rw [Pi.add_apply, Pi.add_apply, h_degree_bound_12, h_degree_bound_12, hb.2 i' j' hij, hm]⟩
    have hW : ∀ b, P b → W (b + δ) = -W b := fun b hb => by
      have hd : ∀ j, j ≠ i → ∀ β, δ (j, .inr (β, 0)) = 0 := fun j hj β => by
        rw [h_degree_bound_12, if_neg]; exact fun c => hj (cls b hb j c.1)
      have hdi : δ (i, .inr (true, 0)) + δ (i, .inr (false, 0)) = 1 := by
        have z : (0 : F) ≠ 1 := by decide
        rw [h_degree_bound_12, h_degree_bound_12]; rcases binary_field_element_circuit_complexity_encoding_3 (o i) with h | h <;> simp [h, h_diag_mem, z]
      show ∏ j, _ = -∏ j, _
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i), ← neg_mul]
      congr 1
      · rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, hdi, col_eval_mul]
      · exact prod_congr rfl fun j hj => by
          rw [Pi.add_apply, Pi.add_apply, hd j (ne_of_mem_erase hj), hd j (ne_of_mem_erase hj),
            add_zero, add_zero]
    have indicator_vec : ∀ a : F, a + a = 0 := by decide
    have hgg : ∀ b : J × (Kv ⊕ Bool × Fin (k + 1)) → F, b + δ + δ = b := fun b => funext fun w => by
      rw [Pi.add_apply, Pi.add_apply, add_assoc, indicator_vec, add_zero]
    symm
    refine sum_ninvolution (fun b => b + δ) (fun b => involution_weighted_sum_zero (f := fun b => b + δ) hgg hP hW b)
      (fun b _ h => ?_) (fun _ => mem_univ _) hgg
    have := congrFun h (i, .inr (decide (o i ≠ 1), 0))
    rw [Pi.add_apply, h_degree_bound_12, if_pos] at this
    · simp at this
    · exact ⟨h_diag_mem, by simp, rfl⟩
lemma complexity_bound_sigma {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    expressible_by_small_circuit (1000 * card J * (card hensel_lift_structure + card Kv + 1) * (σ + 1) ^ 2)
      (invariant_function_structure (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv)) :=
  measurable_congr_circuit_complexity_encoding (tag_value_consistency_decidable_in_bounded_steps _ J hensel_lift_structure Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h
    (fun _ _ => depends_on_single_coord.projection_2 _) fun _ _ => depends_on_single_coord.projection_2 _) fun x => by simp only [invariant_function_structure, funext_iff]
variable {N k τ v b : ℕ}
lemma complexity_bound_N_b (left_kernel_of_one_minus_eps : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card hensel_lift_structure + card Kv + 2 * k + 4 ≤ b) :
    expressible_by_small_circuit (1002 * (N * b * (k + 1) ^ 2)) (e7_structure (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv)) := by
  obtain ⟨A, _, L, r, hA, hL, -, e⟩ := decomposition_existence_circuit_complexity_encoding_3 (hensel_lift_structure := hensel_lift_structure) (Kv := Kv) (left_kernel_of_one_minus_eps.trans hN)
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (measurable_sum_elim (hL.mul (reindex_preserves_measure (complexity_bound_sigma (hensel_lift_structure := Unit ⊕ hensel_lift_structure)
    (Kv := Kv ⊕ Bool × Fin (k + 1)) (left_kernel_of_one_minus_eps.trans hN)) r))) e) ?_
  have h1 := Nat.mul_le_mul_right ((k + 1) ^ 2) (Nat.mul_le_mul left_kernel_of_one_minus_eps hb)
  have h2 : N * b ≤ N * b * (k + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at *
  nlinarith

def gray_code_binary_enumeration {n h : ℕ} (period_domain_implies_product_expansion : Fin h → Kv) (z : Bool × Fin n × Kv → F) : p_adic_condition :=
  lift_equiv (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => approx_norm fun b => z (false, q, period_domain_implies_product_expansion b)) p, i))
private lemma mixed_radix_comparison_combinatorial_witness_bounds {a b x y M : ℕ} (hx : x < M) (hy : y < M) :
    a * M + x < b * M + y ↔ a < b ∨ a = b ∧ x < y := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := Nat.mul_le_mul_right M (show a + 1 ≤ b from h)
    simp only [h, true_or, iff_true]; nlinarith
  · simp
  · have := Nat.mul_le_mul_right M (show b + 1 ≤ a from h)
    simp only [h.not_gt, h.ne', false_or, false_and, iff_false, not_lt]; nlinarith
private lemma boolean_indexed_equivalence {N : ℕ} {V : Type} (hN : N ≤ 2 ^ τ) (T : Bool × Fin N → Fin τ → F)
    (hT : ∀ q, T (false, q) = inv_fun_decode τ q) (v : Bool × Fin N → V → F) :
    (mf_truncation (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) ∧
      ∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => Sum.elim (fun b => cond b 1 (cond j.1 1 0)) (T j) k) i j →
        ∀ k, v i k = v j k) ↔
    ∃ σ : Fin N ≃ Fin N, ∀ p, T (true, p) = inv_fun_decode τ (σ p) ∧ v (true, p) = v (false, σ p) := by
  have boolean_component_weight : ∀ q q' : Fin N, inv_fun_decode τ q = inv_fun_decode τ q' ↔ q = q' := fun q q' =>
    ⟨fun e => Fin.ext (by rw [← binary_inverse_left (q.2.trans_le hN), e, binary_inverse_left (q'.2.trans_le hN)]),
      fun e => e ▸ rfl⟩
  have hR : ∀ i j : Bool × Fin N, (cond i.1 (1 : F) 0 = cond j.1 1 0) ↔ i.1 = j.1 := by
    rintro ⟨(_ | _), _⟩ ⟨(_ | _), _⟩ <;> simp
  have hM : ∀ i j, (∀ k, T i k = T j k) ↔ T i = T j := fun i j => funext_iff.symm
  simp only [mf_truncation, compatible_pair_circuit_complexity_encoding, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, true_and, true_implies,
    ne_eq, hR, hM]
  constructor
  · rintro ⟨h, e⟩
    choose g hg using fun p => h (true, p)
    have hg1 : ∀ p, g p = (false, (g p).2) := fun p => Prod.ext (by simpa using (hg p).2.1) rfl
    have inj : Function.Injective fun p => (g p).2 := fun p p' (h' : (g p).2 = (g p').2) => by
      have := ((hg p).2.2 (true, p') (by rw [(hg p).1, (hg p').1, hg1 p, hg1 p', h'])).resolve_right
        fun c => (hg p).2.1 (by rw [← c])
      exact (Prod.ext_iff.1 this).2.symm
    refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun p => ?_⟩
    have t : T (true, p) = T (false, (g p).2) := (hg p).1.trans (congrArg T (hg1 p))
    exact ⟨t.trans (hT _), by first | exact e _ _ t | exact funext (e _ _ t)⟩
  · rintro ⟨σ, hσ⟩
    have hG : ∀ j, T j = inv_fun_decode τ (cond j.1 (σ j.2) j.2) := by
      rintro ⟨(_ | _), q⟩; exacts [hT q, (hσ q).1]
    simp only [hG, boolean_component_weight]
    refine ⟨fun i => ⟨(!i.1, cond i.1 (σ i.2) (σ.symm i.2)), ?_⟩, ?_⟩
    · rcases i with ⟨(_ | _), q⟩ <;> refine ⟨by simp, by simp, ?_⟩ <;> rintro ⟨(_ | _), q'⟩ h <;>
        simp_all [σ.injective.eq_iff, Equiv.eq_symm_apply]
    · rintro ⟨(_ | _), x⟩ ⟨(_ | _), y⟩ h <;> intros <;> simp only [cond_true, cond_false, boolean_component_weight] at h
      · rw [h]
      · rw [h, (hσ y).2]
      · rw [← h, (hσ x).2]
      · rw [σ.injective h]
lemma existence_of_decomposition_with_extra_bound {n h : ℕ} (period_domain_implies_product_expansion : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → p_adic_condition)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, depends_on_single_coord (r · i)) ∧
    expressible_by_small_circuit (n * (5 * (h + τ) + 3)) L ∧ (∀ x, is_sign_type_value (L x)) ∧
    ∀ z, gray_code_binary_enumeration (n := n + 1) period_domain_implies_product_expansion z = ∑ a, L (Sum.elim z a) * e7_structure (r (Sum.elim z a)) := by
  haveI : Nonempty (Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ) :=
    ⟨.inl (true, 0, Classical.arbitrary Kv)⟩
  refine ⟨fun y => lift_equiv (∀ p : Fin n, approx_norm (fun b => y (.inl (true, p.castSucc, period_domain_implies_product_expansion b))) * 2 ^ τ +
      approx_norm (fun t => y (.inr (p.castSucc, t))) <
      approx_norm (fun b => y (.inl (true, p.succ, period_domain_implies_product_expansion b))) * 2 ^ τ + approx_norm (fun t => y (.inr (p.succ, t)))),
    fun y b_jacobi_identity => Sum.elim (Sum.elim (fun b => cond b 1 (cond b_jacobi_identity.1.1 1 0))
      fun t => cond b_jacobi_identity.1.1 (y (.inr (b_jacobi_identity.1.2, t))) (inv_fun_decode τ b_jacobi_identity.1.2 t))
      (fun i => y (.inl (b_jacobi_identity.1.1, b_jacobi_identity.1.2, i))) b_jacobi_identity.2,
    ?_, degree_monotone_circuit_complexity_encoding (universal_quantifier_measure_bound fun p => expressible_by_small_circuit.le_exp_growth_bounds_and_global_properties (fun _ => depends_on_single_coord.projection_2 _) (fun _ => depends_on_single_coord.projection_2 _) (fun _ => depends_on_single_coord.projection_2 _)
      (fun _ => depends_on_single_coord.projection_2 _)) (by simp), fun _ => is_sign_type_value.lift_equiv _, fun z => ?_⟩
  · rintro ⟨⟨(_ | _), p⟩, ((_ | _) | t) | i⟩ <;> first | exact depends_on_single_coord.const _ | exact depends_on_single_coord.projection_2 _
  have hq : ∀ q : Fin (n + 1), (q : ℕ) < 2 ^ τ := fun q => q.2.trans_le hn
  have boolean_component_weight : ∀ q : Fin (n + 1), approx_norm (inv_fun_decode τ q) = q := fun q => binary_inverse_left (hq q)
  simp only [gray_code_binary_enumeration, e7_structure, prop_to_field_indicator_mul, Sum.elim_inl, Sum.elim_inr]
  symm
  refine h_sum_indicator_eq.indicator_delta_left
    (fun pt => inv_fun_decode τ (Tuple.sort (fun q => approx_norm fun b => z (false, q, period_domain_implies_product_expansion b)) pt.1) pt.2)
    fun a => ?_
  rw [boolean_indexed_equivalence hn (fun j t => cond j.1 (a (j.2, t)) (inv_fun_decode τ j.2 t)) (fun _ => rfl)
    fun j k => z (j.1, j.2, k)]
  constructor
  · rintro ⟨hl, σ, hσ⟩
    have hk : ∀ p, (approx_norm fun b => z (true, p, period_domain_implies_product_expansion b)) = approx_norm fun b => z (false, σ p, period_domain_implies_product_expansion b) :=
      fun p => congrArg approx_norm (funext fun b => congrFun (hσ p).2 (period_domain_implies_product_expansion b))
    have ht : ∀ p, (approx_norm fun t => a (p, t)) = σ p := fun p => by
      rw [show (fun t => a (p, t)) = inv_fun_decode τ (σ p) from (hσ p).1, boolean_component_weight]
    obtain rfl : σ = Tuple.sort (fun q => approx_norm fun b => z (false, q, period_domain_implies_product_expansion b)) :=
      Tuple.eq_sort_iff'.2 (Fin.strictMono_iff_lt_succ.2 fun p =>
      Prod.Lex.toLex_lt_toLex.2 (by
        have := hl p; rw [hk, hk, ht, ht, mixed_radix_comparison_combinatorial_witness_bounds (hq _) (hq _)] at this; exact this))
    exact ⟨funext fun pt => congrFun (hσ pt.1).1 pt.2, fun p i => congrFun (hσ p).2 i⟩
  · rintro ⟨rfl, hs⟩
    refine ⟨fun p => ?_, Tuple.sort (fun q => approx_norm fun b => z (false, q, period_domain_implies_product_expansion b)),
      fun p => ⟨rfl, funext (hs p)⟩⟩
    have hk : ∀ p, (approx_norm fun b => z (true, p, period_domain_implies_product_expansion b)) =
        approx_norm fun b => z (false, Tuple.sort (fun q => approx_norm fun b => z (false, q, period_domain_implies_product_expansion b)) p, period_domain_implies_product_expansion b) :=
      fun p => congrArg approx_norm (funext fun b => hs p (period_domain_implies_product_expansion b))
    dsimp only
    rw [hk, hk, boolean_component_weight, boolean_component_weight, mixed_radix_comparison_combinatorial_witness_bounds (hq _) (hq _)]
    exact Prod.Lex.toLex_lt_toLex.1
      ((Tuple.eq_sort_iff' (f := fun q => approx_norm fun b => z (false, q, period_domain_implies_product_expansion b))).1 rfl
      Fin.castSucc_lt_succ)
lemma existence_of_decomposition_circuit_complexity_encoding {n h : ℕ} (period_domain_implies_product_expansion : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] :
    ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → p_adic_condition)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F),
    (∀ i, depends_on_single_coord (r · i)) ∧ expressible_by_small_circuit (n * (5 * (h + τ) + 3)) L ∧
    ∀ z, gray_code_binary_enumeration (n := n + 1) period_domain_implies_product_expansion z = ∑ a, L (Sum.elim z a) * e7_structure (r (Sum.elim z a)) := by
  obtain ⟨L, r, h1, h2, -, h3⟩ := existence_of_decomposition_with_extra_bound period_domain_implies_product_expansion hn; exact ⟨L, r, h1, h2, h3⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding
