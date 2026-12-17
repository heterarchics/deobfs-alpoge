module
public import Proofs.partial_sum_weight_decomposition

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
def sign_to_pair (act : Prop) (g : optional_bool → valuation_and_derivative_properties) (b : Bool ⊕ Unit → F) : valuation_and_derivative_properties :=
  of_submodule ((act → has_unique_one b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (bool_unit_to_optional_bool_elim t) else 1

private lemma indicator_unique_eq_g {act : Prop} (ha : act) (g : optional_bool → valuation_and_derivative_properties) {b : Bool ⊕ Unit → F} (s : Bool ⊕ Unit)
    (hb : ∀ t, b t = 1 ↔ t = s) : sign_to_pair act g b = g (bool_unit_to_optional_bool_elim s) := by
  unfold sign_to_pair
  rw [positive_eq_one ⟨fun _ => ⟨s, hb⟩, fun h => absurd ha h⟩, one_mul,
    prod_eq_single s (fun t _ ht => by simp [(hb t).not.2 ht]) (by simp)]
  simp [ha, (hb s).2 rfl]

private lemma all_nonone_act_eq_zero {act : Prop} (ha : act) (g : optional_bool → valuation_and_derivative_properties) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : sign_to_pair act g b = 0 := by
  unfold sign_to_pair
  rw [negative_eq_zero, zero_mul]
  rintro ⟨h, -⟩
  obtain ⟨s, hs⟩ := h ha
  exact hb s ((hs s).2 rfl)

private lemma all_nonone_not_act_eq_one {act : Prop} (ha : ¬ act) (g : optional_bool → valuation_and_derivative_properties) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : sign_to_pair act g b = 1 := by
  unfold sign_to_pair
  rw [positive_eq_one ⟨fun h => absurd h ha, fun _ => hb⟩, one_mul]
  simp [ha]

private lemma single_one_not_act_eq_zero {act : Prop} (ha : ¬ act) (g : optional_bool → valuation_and_derivative_properties) {b : Bool ⊕ Unit → F} (t : Bool ⊕ Unit)
    (hb : b t = 1) : sign_to_pair act g b = 0 := by
  unfold sign_to_pair
  rw [negative_eq_zero fun h => h.2 ha t hb, zero_mul]

private lemma two_ones_eq_zero (act : Prop) (g : optional_bool → valuation_and_derivative_properties) {b : Bool ⊕ Unit → F} {t t' : Bool ⊕ Unit} (ht : t ≠ t')
    (h : b t = 1) (h' : b t' = 1) : sign_to_pair act g b = 0 := by
  unfold sign_to_pair
  rw [negative_eq_zero, zero_mul]
  rintro ⟨h2, h3⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h2 ha
    exact ht (((hs _).1 h).trans ((hs _).1 h').symm)
  · exact h3 ha _ h

lemma both_bool_inl_one_eq_zero (act : Prop) (g : optional_bool → valuation_and_derivative_properties) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : sign_to_pair act g b = 0 := by
  exact two_ones_eq_zero act g (by simp) h0 h1

lemma conditional_sum_decomposition (act : Prop) (g : optional_bool → valuation_and_derivative_properties) (s : optional_bool) : (if act then g s else of_submodule (s = none)) =
    ∑ b : Bool ⊕ Unit → F, of_submodule (∀ c, b (.inl c) = of_submodule (s = some c)) * sign_to_pair act g b := by
  rw [sum_split_sum_type_circuit_complexity_encoding_2]
  simp only [Sum.elim_inl]
  simp_rw [show ∀ u : Bool → F, (of_submodule (∀ c, u c = of_submodule (s = some c)) : valuation_and_derivative_properties) = of_submodule (u = fun c => of_submodule (s = some c))
    from fun u => prop_to_field_indicator_iff funext_iff.symm, ← mul_sum, indicator_delta_right]
  have height_zero_one_bound_2 : (fun _ => 0 : Unit → F) ≠ fun _ => 1 := fun h => by simpa using congrFun h ()
  rw [Fintype.sum_eq_add _ _ height_zero_one_bound_2 fun v boolean_component_weight => by
    exfalso
    have : v () = 0 ∨ v () = 1 := by generalize v () = y; fin_cases y; exacts [Or.inl rfl, Or.inr rfl]
    rcases this with h | h
    · exact boolean_component_weight.1 (funext fun u => by cases u; exact h)
    · exact boolean_component_weight.2 (funext fun u => by cases u; exact h)]
  by_cases ha : act <;> rcases s with _ | c
  · rw [all_nonone_act_eq_zero ha g (by rintro ((_ | _) | _) <;> simp [of_submodule]),
      indicator_unique_eq_g ha g (.inr ()) (by rintro ((_ | _) | _) <;> simp [of_submodule]), zero_add]
    simp [ha, bool_unit_to_optional_bool_elim]
  · rw [indicator_unique_eq_g ha g (.inl c) (by rintro ((_ | _) | _) <;> cases c <;> simp [of_submodule]),
      two_ones_eq_zero act g (t := .inl c) (t' := .inr ()) (by simp) (by simp [of_submodule]) (by simp), add_zero]
    simp [ha, bool_unit_to_optional_bool_elim]
  · rw [all_nonone_not_act_eq_one ha g (by rintro ((_ | _) | _) <;> simp [of_submodule]),
      single_one_not_act_eq_zero ha g (.inr ()) (by simp), add_zero]
    simp [ha, of_submodule]
  · rw [single_one_not_act_eq_zero ha g (.inl c) (by simp [of_submodule]), single_one_not_act_eq_zero ha g (.inl c) (by simp [of_submodule]), add_zero]
    simp [ha, of_submodule]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : gate_structure}

abbrev derivation_approximation_framework (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def conditional_weight (β ld r : ℕ) (b : derivation_approximation_framework z H → F) (i : derivation_approximation_framework z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then group_side_count (card H) β ld (bool_unit_to_optional_bool_elim i.2) else 0
def count_below_r (r : ℕ) (b : derivation_approximation_framework z H → F) : ℕ := counting_of_predicate fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

private lemma fin_lt_r_card_le_r : #{i : Fin z | (i : ℕ) < r} ≤ r := by
  calc #{i : Fin z | (i : ℕ) < r} ≤ #(range r) :=
        card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => by simp at hi ⊢; exact hi)
          fun a _ b _ h => Fin.ext h
    _ = r := card_range r

lemma count_lt_r_times_card_bound (T : Type) [Fintype T] : counting_of_predicate (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  unfold counting_of_predicate
  refine (congrArg card (?_ : _ = ((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) ×ˢ
    (univ : Finset T))).le.trans ?_
  · ext p; simp
  rw [card_product, card_product, card_univ, card_univ]
  gcongr
  exact fin_lt_r_card_le_r

lemma z_sigma_le_w_unit (b : derivation_approximation_framework z H → F) : count_below_r r b ≤ r * card H * 2 := by
  refine le_trans ?_ ((count_lt_r_times_card_bound (z := z) (H := H) (r := r) Bool).trans (by simp))
  exact card_le_card fun p hp => by simp at hp ⊢; exact hp.1

lemma K_bound (b : derivation_approximation_framework z H → F) :
    ∑ i, conditional_weight β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * count_below_r r b := by
  have hA : ∑ j : Fin z × H, ∑ c : Bool, conditional_weight β ld r b (j, .inl c) = 2 * β * card H * count_below_r r b := by
    rw [← Fintype.sum_prod_type', count_below_r, counting_of_predicate, card_filter, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold conditional_weight
    split_ifs <;> simp [bool_unit_to_optional_bool_elim, group_side_count]
  have hB : ∑ j : Fin z × H, conditional_weight β ld r b (j, .inr ()) ≤ r * card H * (ld + 1) := by
    calc _ ≤ ∑ j : Fin z × H, if (j.1 : ℕ) < r then ld + 1 else 0 := sum_le_sum fun j _ => by
            unfold conditional_weight; split_ifs <;> simp_all [bool_unit_to_optional_bool_elim, group_side_count]
      _ = #{j : Fin z × H | (j.1 : ℕ) < r} * (ld + 1) := by rw [card_filter, sum_mul]; simp
      _ ≤ _ := by
        gcongr
        refine (congrArg card (?_ : _ = (univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H))).le.trans ?_
        · ext p; simp
        rw [card_product, card_univ]; gcongr; exact fin_lt_r_card_le_r
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_add_distrib]
  rw [hA, add_comm]
  exact Nat.add_le_add_right hB _

lemma sum_simplified_bound (b : derivation_approximation_framework z H → F) : ∑ i, conditional_weight β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r := by
  calc _ ≤ _ := K_bound b
    _ ≤ r * card H * (ld + 1) + 2 * β * card H * (r * card H * 2) := by gcongr; exact z_sigma_le_w_unit b
    _ = _ := by ring

def twist_action (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma exists_preimage_under_perm (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, perm_apply_cond fl (twist_action fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, by simp [perm_apply_cond, twist_action]⟩

def sum_over_theta_product (fl : G → Equiv.Perm H) (A : group_assignment_family 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : optional_bool) : valuation_and_derivative_properties :=
  ∑ θ : H × G → Fin (group_side_count (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (twist_action fl v q.1) q.2)

def option_condition (r : ℕ) (b : derivation_approximation_framework z H → F) : Option (Fin z × H) → Prop
  | none => #{i : derivation_approximation_framework z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ has_unique_one fun t => b (j, t)

lemma count_bound_bounded_encoding_sum_decomposition (b : derivation_approximation_framework z H → F) : counting_of_predicate (option_condition r b) ≤ 1 + r * card H := by
  unfold counting_of_predicate
  rw [card_filter, Fintype.sum_option]
  have h2 : ∑ a : Fin z × H, (if option_condition r b (some a) then 1 else 0) ≤ r * card H := by
    rw [← card_filter]
    calc _ ≤ #((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) :=
          card_le_card (by
            intro a ha
            rw [mem_filter] at ha
            simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
            exact ha.2.1)
      _ ≤ _ := by rw [card_product, card_univ]; gcongr; exact fin_lt_r_card_le_r
  have h1 : (if option_condition r b none then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

lemma iff_characterization (b : derivation_approximation_framework z H → F) : (∀ i, ¬ option_condition r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → has_unique_one fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  rw [Option.forall]
  simp only [option_condition, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨h0, h1⟩ j
    exact ⟨h1 j, fun hj t => h0 (x := (j, t)) hj⟩
  · intro h
    exact ⟨fun i hi => (h i.1).2 hi i.2, fun j hj => (h j).1 hj⟩

variable [Fact (2 ≤ z)]
def choice_function_on_sum (fl : G → Equiv.Perm H) (A : H → group_assignment_family 𝓦.W H G β ld) (curry_pair : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : derivation_approximation_framework z H → F) (v : H) (c : derivation_approximation_framework z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → valuation_and_derivative_properties :=
  c.elim (fun i => lift_assignment_with_offset (twist_action fl) (fun v w => A i.1.2 (bool_unit_to_optional_bool_elim i.2) v fun l => w (l.map (curry_pair v i.1) id))
    (i.1.1 < r ∧ b i = 1) (sqrt_2 (conditional_weight β ld r b) i) v) fun i _ => of_submodule (¬ option_condition r b i)

lemma main_combinatorial_bound_bounded_encoding_sum_decomposition [Nonempty H] (fl : G → Equiv.Perm H) (A : H → group_assignment_family 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.augmented_predicate _ (A q s v))
    (curry_pair : H → Fin z × H → Bool × Fin β → Λ) (b : derivation_approximation_framework z H → F) (hz : ∑ i, conditional_weight β ld r b i ≤ z) :
    decomposition_bounded_approximation_arrays (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (perm_apply_cond fl)
      (fun _ => ∑ i, conditional_weight β ld r b i)
      (fun x => ∏ j : Fin z × H, sign_to_pair (j.1 < r) (sum_over_theta_product fl (A j.2) fun v t => x v (curry_pair v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, perm_apply_cond fl s.1 c = v) ∧ s.2 < ∑ i, conditional_weight β ld r b i)
      (choice_function_on_sum fl A curry_pair r b) := by
  obtain ⟨h1, h2, h3⟩ := decomposition_bounded_approximation_arrays.guard (product_bound_bounded_encoding_sum_decomposition (twist_action fl) (exists_preimage_under_perm fl) (fun i : derivation_approximation_framework z H => i.1.1 < r ∧ b i = 1)
    (fun i => group_side_count (card H) β ld (bool_unit_to_optional_bool_elim i.2)) (fun i v w => A i.1.2 (bool_unit_to_optional_bool_elim i.2) v fun l => w (l.map (curry_pair v i.1) id))
    (fun i v => gate_structure.comp (hA _ _ v) _) (wd := conditional_weight β ld r b) (fun i => by unfold conditional_weight; split_ifs <;> rfl) rfl hz) (option_condition r b)
  refine ⟨h1, h2.trans ?_, fun x => (?_ : _ = _).trans (h3 x)⟩
  · have e1 := sum_simplified_bound (β := β) (ld := ld) (r := r) b
    have e2 : counting_of_predicate (fun i : derivation_approximation_framework z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 := by
      refine le_trans ?_ ((count_lt_r_times_card_bound (z := z) (H := H) (r := r) (Bool ⊕ Unit)).trans (by simp))
      unfold counting_of_predicate
      exact card_le_card (by intro p hp; simp at hp ⊢; exact hp.1)
    have eval_rename_sum_inr_eq_aeval_map := count_bound_bounded_encoding_sum_decomposition (r := r) b
    rw [Fintype.card_prod]
    calc _ ≤ card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H) * r) + r * card H * 3) +
          card H * (1 + r * card H) := by gcongr
      _ ≤ _ := le_of_le_of_eq (Nat.le_add_right _ (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H))) +
          4 * card H * card H + card H * r)) (by ring)
  · simp only [sign_to_pair, prod_mul_distrib, indicator_prod_eq_forall]
    rw [← iff_characterization, ← Fintype.prod_prod_type']
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · unfold sum_over_theta_product
      refine sum_congr rfl fun θ _ => prod_congr rfl fun v _ => ?_
      congr 1
      funext l
      rcases l with _ | _ <;> rfl
    · rfl

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
