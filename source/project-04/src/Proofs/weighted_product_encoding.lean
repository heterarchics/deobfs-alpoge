module

public import Proofs.partial_sum_injection

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace sign_decomposition_obstruction

def bool_unit_to_optional_bool_elim : Bool ⊕ Unit → optional_bool := Sum.elim some fun _ => none
def has_unique_one (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def sign_to_pair (act : Prop) (g : optional_bool → main_structure_valuation_derivation_bounds_2) (b : Bool ⊕ Unit → F) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero ((act → has_unique_one b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (bool_unit_to_optional_bool_elim t) else 1

lemma both_true_implies_zero (act : Prop) (g : optional_bool → main_structure_valuation_derivation_bounds_2) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : sign_to_pair act g b = 0 := by
  rw [sign_to_pair, indicator_of_false, zero_mul]
  rintro ⟨h, h'⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h ha
    simpa using ((hs _).1 h0).trans ((hs _).1 h1).symm
  · exact h' ha _ h0

lemma indicator_sum_decomposition (act : Prop) (g : optional_bool → main_structure_valuation_derivation_bounds_2) (s : optional_bool) : (if act then g s else ite_one_zero (s = none)) =
    ∑ b : Bool ⊕ Unit → F, ite_one_zero (∀ c, b (.inl c) = ite_one_zero (s = some c)) * sign_to_pair act g b := by
  have two : ∀ Φ : (Unit → F) → main_structure_valuation_derivation_bounds_2, ∑ v, Φ v = Φ (fun _ => 0) + Φ fun _ => 1 := fun Φ => by
    rw [← (Equiv.funUnique Unit F).symm.sum_comp]
    exact Fin.sum_univ_two fun a : F => Φ fun _ => a
  rw [sum_split_sum_type_circuit_complexity_encoding_2]
  simp only [Sum.elim_inl, ← funext_iff, ← mul_sum, sum_ite_eq_right]
  rw [two]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sign_to_pair, has_unique_one, ha, bool_unit_to_optional_bool_elim, Fintype.prod_sum_type, prop_to_field_indicator_unfold]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : gate_structure}

abbrev derivation_approximation_framework (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def conditional_weight (β ld r : ℕ) (b : derivation_approximation_framework z H → F) (i : derivation_approximation_framework z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then group_side_count (card H) β ld (bool_unit_to_optional_bool_elim i.2) else 0
def count_below_r (r : ℕ) (b : derivation_approximation_framework z H → F) : ℕ := count_in_set fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

lemma count_below_r_bound (T : Type) [Fintype T] : count_in_set (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  have : count_in_set (fun i : Fin z => i < r) ≤ r := by simp [eq_card, Fin.card_filter_val_lt]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))
  simp only [counting_of_eq_sum_indicator, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma count_below_r_bound_bool (b : derivation_approximation_framework z H → F) : count_below_r r b ≤ r * card H * 2 :=
  (mono_2 fun _ h => h.1).trans ((count_below_r_bound Bool).trans_eq (by simp))

lemma sum_weighted_bound (b : derivation_approximation_framework z H → F) :
    ∑ i, conditional_weight β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * count_below_r r b := by
  have e : ∑ i, conditional_weight β ld r b i = ∑ p : (Fin z × H) × Bool, conditional_weight β ld r b (p.1, .inl p.2) +
      ∑ p : (Fin z × H) × Unit, conditional_weight β ld r b (p.1, .inr p.2) := by
    simp only [Fintype.sum_prod_type (α₁ := Fin z × H), Fintype.sum_sum_type, sum_add_distrib]
  rw [e, add_comm]
  refine add_le_add (le_trans ?_ (Nat.mul_le_mul_right _
    ((count_below_r_bound (z := z) (H := H) (r := r) Unit).trans_eq (by simp)))) (le_of_eq ?_)
  · rw [counting_of_eq_sum_indicator, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [conditional_weight]
    split_ifs with h h'
    exacts [(one_mul _).ge, absurd h.1 h', zero_le, zero_le]
  · rw [count_below_r, counting_of_eq_sum_indicator, mul_sum]
    exact sum_congr rfl fun p _ => by simp [conditional_weight, bool_unit_to_optional_bool_elim, group_side_count]

lemma sum_weighted_simplified_bound (b : derivation_approximation_framework z H → F) : ∑ i, conditional_weight β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r :=
  (sum_weighted_bound b).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (count_below_r_bound_bool b)) _).trans_eq (by ring))

def of_option (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma twist_action_surjective (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, perm_apply_cond fl (of_option fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  exacts [⟨false, rfl⟩, ⟨true, by simp [perm_apply_cond, of_option]⟩]

def sum_over_theta_product (fl : G → Equiv.Perm H) (A : group_assignment_family 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : optional_bool) : main_structure_valuation_derivation_bounds_2 :=
  ∑ θ : H × G → Fin (group_side_count (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (of_option fl v q.1) q.2)

def bad_place_set (r : ℕ) (b : derivation_approximation_framework z H → F) : Option (Fin z × H) → Prop
  | none => #{i : derivation_approximation_framework z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ has_unique_one fun t => b (j, t)

lemma option_condition_count_bound (b : derivation_approximation_framework z H → F) : count_in_set (bad_place_set r b) ≤ 1 + r * card H := by
  rw [counting_of_eq_sum_indicator, Fintype.sum_option]
  refine add_le_add (by split_ifs <;> simp) ?_
  rw [← counting_of_eq_sum_indicator fun j => bad_place_set r b (some j)]
  refine (le_k_sq (q := fun p : (Fin z × H) × Unit => p.1.1 < r) Prod.fst fun j h => ⟨(j, ()), h.1, rfl⟩).trans ?_
  simpa using count_below_r_bound (z := z) (H := H) (r := r) Unit

lemma nonvanishing_iff_componentwise (b : derivation_approximation_framework z H → F) : (∀ i, ¬ bad_place_set r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → has_unique_one fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  simp only [Option.forall, bad_place_set, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, forall_const, not_and,
    forall_and]
  exact ⟨fun h => ⟨h.2, fun j hj t => h.1 (x := (j, t)) hj⟩, fun h => ⟨fun i hi => h.2 i.1 hi i.2, h.1⟩⟩

variable [Fact (2 ≤ z)]
def choice_function_on_sum (fl : G → Equiv.Perm H) (A : H → group_assignment_family 𝓦.W H G β ld) (curry_pair : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : derivation_approximation_framework z H → F) (v : H) (c : derivation_approximation_framework z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → main_structure_valuation_derivation_bounds_2 :=
  c.elim (fun i => lift_assignment_with_offset (of_option fl) (fun v w => A i.1.2 (bool_unit_to_optional_bool_elim i.2) v fun l => w (l.map (curry_pair v i.1) id))
    (i.1.1 < r ∧ b i = 1) (sqrt_2 (conditional_weight β ld r b) i) v) fun i _ => ite_one_zero (¬ bad_place_set r b i)

lemma pigeonhole_bound_with_choice [Nonempty H] (fl : G → Equiv.Perm H) (A : H → group_assignment_family 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.cone_small_valuation _ (A q s v))
    (curry_pair : H → Fin z × H → Bool × Fin β → Λ) (b : derivation_approximation_framework z H → F) (hz : ∑ i, conditional_weight β ld r b i ≤ z) :
    ratio_shift_condition (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (perm_apply_cond fl)
      (fun _ => ∑ i, conditional_weight β ld r b i)
      (fun x => ∏ j : Fin z × H, sign_to_pair (j.1 < r) (sum_over_theta_product fl (A j.2) fun v t => x v (curry_pair v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, perm_apply_cond fl s.1 c = v) ∧ s.2 < ∑ i, conditional_weight β ld r b i)
      (choice_function_on_sum fl A curry_pair r b) := by
  obtain ⟨h1, h2, h3⟩ := ratio_shift_condition.guard (product_bound_with_indexed_families (Λ := Λ) (of_option fl) (twist_action_surjective fl) (fun i : derivation_approximation_framework z H => i.1.1 < r ∧ b i = 1)
    (fun i => group_side_count (card H) β ld (bool_unit_to_optional_bool_elim i.2)) (fun i v w => A i.1.2 (bool_unit_to_optional_bool_elim i.2) v fun l => w (l.map (curry_pair v i.1) id))
    (fun i v => gate_structure.comp (hA ..) _) (wd := conditional_weight β ld r b) (fun i => by rw [conditional_weight]; congr) rfl hz) (bad_place_set r b)
  refine ⟨h1, h2.trans ?_, fun x => Eq.trans ?_ (h3 x)⟩
  · have large_exponent_constant : count_in_set (fun i : derivation_approximation_framework z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 :=
      (mono_2 fun _ h => h.1).trans ((count_below_r_bound _).trans_eq (by simp))
    have degree_formula_local_embedding_approximation := Nat.mul_le_mul_left (card H * card G) (sum_weighted_simplified_bound (β := β) (ld := ld) (r := r) b)
    have unit_shift_lemma := option_condition_count_bound (r := r) b
    rw [← mul_add, mul_assoc, Fintype.card_prod]
    refine Nat.mul_le_mul_left _ ?_
    generalize card H * (ld + 1 + 4 * β * card H) = L at *
    nlinarith [Nat.zero_le (card H * card G * L)]
  · have e : ∀ (j : Fin z × H) (v : H) (m : ℕ) (θ : (Bool × G) × Fin m → 𝓦.W),
        (fun l => Sum.elim (x v) θ (Sum.map (curry_pair v j) id l)) = Sum.elim (fun t => x v (curry_pair v j t)) θ :=
      fun j v m θ => by ext (l | l) <;> rfl
    simp only [sign_to_pair, prod_mul_distrib, prod_ite_eq_ite_all, nonvanishing_iff_componentwise, e, sum_over_theta_product, Fintype.prod_prod_type (α₁ := Fin z × H)]
    congr!

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
