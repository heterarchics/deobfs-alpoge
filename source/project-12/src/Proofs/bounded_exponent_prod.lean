import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace main_theorem_12

variable {F : Type} [Field F]

def bounded_exponent_product_set (L : List F) (B : ℕ) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ B) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i}

lemma bounded_exponent_product_nonzero {L : List F} {B : ℕ} {g : F} (hg : g ∈ bounded_exponent_product_set L B) : g ≠ 0 := by
  obtain ⟨e, -, he, rfl⟩ := hg
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : L.get i = 0
  · rw [he i h, zpow_zero]; exact one_ne_zero
  · exact zpow_ne_zero _ h

lemma bounded_exponent_product_monotone {L : List F} {B B' : ℕ} (h : B ≤ B') : bounded_exponent_product_set L B ⊆ bounded_exponent_product_set L B' := by
  rintro g ⟨e, hb, he, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), he, rfl⟩

lemma bounded_exponent_product_subset_span {L : List F} {B : ℕ} (h : B ≤ 400) : bounded_exponent_product_set L B ⊆ bounded_integer_span_derivation_valuation_complex 400 L := by
  rintro g ⟨e, hb, -, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), rfl⟩

lemma one_in_gen_set_zero (L : List F) : (1 : F) ∈ bounded_exponent_product_set L 0 :=
  ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩

lemma nonzero_mem_in_gen_set_one {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) : x ∈ bounded_exponent_product_set L 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
    fun j hj => ?_, ?_⟩
  · have : j ≠ i := by rintro rfl; exact h0 hj
    simp [this]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

lemma gen_set_mul_closed {L : List F} {sl2_triple_module_conversion etale_lifting : ℕ} {g h : F} (hg : g ∈ bounded_exponent_product_set L sl2_triple_module_conversion) (hh : h ∈ bounded_exponent_product_set L etale_lifting) :
    g * h ∈ bounded_exponent_product_set L (sl2_triple_module_conversion + etale_lifting) := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  obtain ⟨f, hb', hf, rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [he i hi, hf i hi], ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [he i h0, hf i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

lemma gen_set_inv_closed {L : List F} {B : ℕ} {g : F} (hg : g ∈ bounded_exponent_product_set L B) : g⁻¹ ∈ bounded_exponent_product_set L B := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using hb i, fun i hi => by simp [he i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

variable (L : List F) (w w' : Valuation F Γ)

def R (B : ℕ) (x x' : Γ) : Prop := (x = 0 ∧ x' = 0) ∨ ∃ g ∈ bounded_exponent_product_set L B, x = w g ∧ x' = w' g

def valuation_bounded_condition : Prop := ∀ g ∈ bounded_integer_span_derivation_valuation_complex 400 L, (w g ≤ 1 ↔ w' g ≤ 1)

variable {L w w'}

lemma R_monotone_level {B B' : ℕ} (h : B ≤ B') {x x' : Γ} (hx : R L w w' B x x') : R L w w' B' x x' := by
  rcases hx with h0 | ⟨g, hg, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, bounded_exponent_product_monotone h hg, rfl, rfl⟩

lemma R_zero_one_one : R L w w' 0 1 1 := Or.inr ⟨1, one_in_gen_set_zero L, by simp, by simp⟩

lemma R_generator {x : F} (hx : x ∈ L) : R L w w' 1 (w x) (w' x) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  · exact Or.inr ⟨x, nonzero_mem_in_gen_set_one hx h0, rfl, rfl⟩

lemma R_mul_bounded_exponent_product_closure {sl2_triple_module_conversion etale_lifting : ℕ} {x x' y y' : Γ} (hx : R L w w' sl2_triple_module_conversion x x') (hy : R L w w' etale_lifting y y') :
    R L w w' (sl2_triple_module_conversion + etale_lifting) (x * y) (x' * y') := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g * h, gen_set_mul_closed hg hh, by simp, by simp⟩

lemma R_inv {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : R L w w' B x⁻¹ x'⁻¹ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g⁻¹, gen_set_inv_closed hg, by simp, by simp⟩

lemma R_div {sl2_triple_module_conversion etale_lifting : ℕ} {x x' y y' : Γ} (hx : R L w w' sl2_triple_module_conversion x x') (hy : R L w w' etale_lifting y y') :
    R L w w' (sl2_triple_module_conversion + etale_lifting) (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact R_mul_bounded_exponent_product_closure hx (R_inv hy)

lemma R_pow_bounded_exponent_product_closure {B : ℕ} {x x' : Γ} (n : ℕ) (hx : R L w w' B x x') :
    R L w w' (n * B) (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using (R_zero_one_one : R L w w' 0 1 1)
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact R_mul_bounded_exponent_product_closure ih hx

lemma R_zero_iff {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : x = 0 ↔ x' = 0 := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  · simp [bounded_exponent_product_nonzero hg]

lemma R_le_iff (hA : valuation_bounded_condition L w w') {sl2_triple_module_conversion etale_lifting : ℕ} (hB : sl2_triple_module_conversion + etale_lifting ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' sl2_triple_module_conversion x x') (hy : R L w w' etale_lifting y y') : x ≤ y ↔ x' ≤ y' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · simp [bounded_exponent_product_nonzero hg]
  have h0 := bounded_exponent_product_nonzero hh
  have key := hA (g * h⁻¹) (bounded_exponent_product_subset_span hB (gen_set_mul_closed hg (gen_set_inv_closed hh)))
  rw [← div_eq_mul_inv, map_div₀, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr h0)),
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w').mpr h0))] at key
  exact key

lemma R_lt_iff (hA : valuation_bounded_condition L w w') {sl2_triple_module_conversion etale_lifting : ℕ} (hB : sl2_triple_module_conversion + etale_lifting ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' sl2_triple_module_conversion x x') (hy : R L w w' etale_lifting y y') : x < y ↔ x' < y' := by
  rw [← not_le, ← not_le, R_le_iff hA (by omega) hy hx]

lemma rel_equality_iff (hA : valuation_bounded_condition L w w') {sl2_triple_module_conversion etale_lifting : ℕ} (hB : sl2_triple_module_conversion + etale_lifting ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' sl2_triple_module_conversion x x') (hy : R L w w' etale_lifting y y') : x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, R_le_iff hA hB hx hy, R_le_iff hA (by omega) hy hx]

lemma rel_max {B : ℕ} {x x' y y' : Γ} (hxy : x ≤ y ↔ x' ≤ y')
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, max_eq_right (hxy.mp h)]; exact hy
  · have h' : ¬ x' ≤ y' := fun h' => h (hxy.mpr h')
    rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge h')]; exact hx

lemma rel_max_of_bound (hA : valuation_bounded_condition L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') :=
  rel_max (R_le_iff hA hB hx hy) hx hy

lemma rel_min_of_bound (hA : valuation_bounded_condition L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (min x y) (min x' y') := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left ((R_le_iff hA hB hx hy).mp h)]; exact hx
  · have h' : ¬ x' ≤ y' := fun h' => h ((R_le_iff hA hB hx hy).mpr h')
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]; exact hy

lemma rel_finset_sup_bounded_exponent_product_closure (hA : valuation_bounded_condition L w w') {B : ℕ} (hB : B + B ≤ 400) {ι : Type} [Fintype ι] [Nonempty ι]
    (f f' : ι → Γ) (hf : ∀ c, R L w w' B (f c) (f' c)) :
    R L w w' B (Finset.univ.sup f) (Finset.univ.sup f') := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  have hle : ∀ d, f' d ≤ f' c := fun d =>
    (R_le_iff hA hB (hf d) (hf c)).mp (hc ▸ Finset.le_sup (Finset.mem_univ d))
  have hc' : Finset.univ.sup f' = f' c :=
    le_antisymm (Finset.sup_le fun d _ => hle d) (Finset.le_sup (Finset.mem_univ c))
  rw [hc, hc']; exact hf c

lemma rel_if {B : ℕ} {p p' : Prop} [Decidable p] [Decidable p'] (hp : p ↔ p') {a a' b b' : Γ}
    (ha : R L w w' B a a') (hb : R L w w' B b b') :
    R L w w' B (if p then a else b) (if p' then a' else b') := by
  by_cases h : p
  · simp only [h, hp.mp h, ↓reduceIte]; exact ha
  · have h' : ¬ p' := fun h' => h (hp.mpr h')
    simp only [h, h', ↓reduceIte]; exact hb

lemma rel_prod_four {B : ℕ} (f f' : Fin 4 → Γ) (hf : ∀ i, R L w w' B (f i) (f' i)) :
    R L w w' (B + B + B + B) (∏ i, f i) (∏ i, f' i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact R_mul_bounded_exponent_product_closure (R_mul_bounded_exponent_product_closure (R_mul_bounded_exponent_product_closure (hf 0) (hf 1)) (hf 2)) (hf 3)

lemma choose_eq_of_iff_bounded_exponent_product_closure {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a ↔ Q a) (h : ∃ a, P a)
    (h' : ∃ a, Q a) : h.choose = h'.choose := by
  have : P = Q := funext fun a => propext (hPQ a)
  subst this; rfl

section section_open

variable {K : Type} [Field K] [Algebra K F]

def good_tuple (D : Derivation K F F) (δ : F → F) (L : List F) (v : Fin 4 → F) : Prop :=
  ∀ i j k, v i ∈ L ∧ v i + v j ∈ L ∧ derivative_ratio_valuation_dichotomy_main D (v i / v j) ∈ L ∧ delta_symbol_half D δ (v i / v k) (v j / v k) ∈ L

variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}

lemma good_tuple.comp {v : Fin 4 → F} (boolean_component_weight : good_tuple D δ L v) (f : Fin 4 → Fin 4) : good_tuple D δ L (v ∘ f) :=
  fun i j k => boolean_component_weight (f i) (f j) (f k)

lemma good_tuple.good_tuple_drop {v : Fin 4 → F} (boolean_component_weight : good_tuple D δ L v) (i : Fin 3) : good_tuple D δ L (good_tuple_drop i v) :=
  boolean_component_weight.comp (Equiv.swap 1 i.succ)

omit [Field F] in
lemma as_composition (v : Fin 4 → F) : swap_last_two v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

lemma good_tuple.swap_last_two {v : Fin 4 → F} (boolean_component_weight : good_tuple D δ L v) : good_tuple D δ L (swap_last_two v) := by
  rw [as_composition]; exact boolean_component_weight.comp _

variable (hA : valuation_bounded_condition L w w') {v : Fin 4 → F} (boolean_component_weight : good_tuple D δ L v)
include hA boolean_component_weight

lemma rel_2 : R L w w' 1 (norm_sup w v) (norm_sup w' v) := by
  unfold norm_sup; exact rel_finset_sup_bounded_exponent_product_closure hA (by norm_num) _ _ fun i => R_generator (boolean_component_weight i i i).1

lemma rel_pp (i j : Fin 4) : R L w w' 11 (pp D w v i j) (pp D w' v i j) := by
  unfold pp; simp only [map_mul, map_pow]
  exact R_monotone_level (by norm_num) (R_div (R_mul_bounded_exponent_product_closure (R_mul_bounded_exponent_product_closure (R_generator (boolean_component_weight i j i).1) (R_generator (boolean_component_weight j i i).1))
    (R_pow_bounded_exponent_product_closure 7 (R_generator (boolean_component_weight i j i).2.2.1))) (R_pow_bounded_exponent_product_closure 2 (rel_2 hA boolean_component_weight)))

lemma rel_3 : R L w w' 11 (pair_sup D w v) (pair_sup D w' v) := by
  unfold pair_sup; exact rel_finset_sup_bounded_exponent_product_closure hA (by norm_num) _ _ fun c => rel_pp hA boolean_component_weight c.1 c.2

lemma relation_preserved_under : R L w w' 11 (cross_pair_norm D w v) (cross_pair_norm D w' v) := by
  unfold cross_pair_norm; exact rel_max_of_bound hA (by norm_num) (rel_pp hA boolean_component_weight 0 1) (rel_pp hA boolean_component_weight 2 3)

lemma relation_preserved_under_2 : R L w w' 15 (product_weight D w δ v) (product_weight D w' δ v) := by
  unfold product_weight; simp only [map_mul, map_pow, map_prod]
  exact R_monotone_level (by norm_num) (R_div (R_mul_bounded_exponent_product_closure (rel_prod_four _ _ fun i => R_generator (boolean_component_weight i i i).1)
    (R_pow_bounded_exponent_product_closure 7 (R_generator (boolean_component_weight 1 2 3).2.2.2))) (R_pow_bounded_exponent_product_closure 4 (rel_2 hA boolean_component_weight)))

lemma relation_preserved_under_dist_scaled_column_bound : R L w w' 2 (min_pair_ratio w v) (min_pair_ratio w' v) := by
  unfold min_pair_ratio
  exact R_monotone_level (by norm_num) (R_div (rel_min_of_bound hA (by norm_num)
    (rel_max_of_bound hA (by norm_num) (R_generator (boolean_component_weight 0 0 0).1) (R_generator (boolean_component_weight 1 1 1).1))
    (rel_max_of_bound hA (by norm_num) (R_generator (boolean_component_weight 2 2 2).1) (R_generator (boolean_component_weight 3 3 3).1))) (rel_2 hA boolean_component_weight))

lemma pairwise_extension_property_equivalence : witt_congruence_pair D w v ↔ witt_congruence_pair D w' v := by
  unfold witt_congruence_pair
  rw [R_lt_iff hA (by norm_num) (relation_preserved_under hA boolean_component_weight) (rel_3 hA boolean_component_weight),
    R_lt_iff hA (by norm_num) (R_generator (boolean_component_weight 0 1 0).2.1) (R_generator (boolean_component_weight 1 1 1).1),
    R_lt_iff hA (by norm_num) (R_generator (boolean_component_weight 0 1 0).2.1) (R_generator (boolean_component_weight 3 3 3).1)]

lemma relation_preserved_under_delta_adjusted_norm_at_bound_15 (hj : sum_ratio_term D δ v ∈ L) : R L w w' 15 (case_bound D w δ v) (case_bound D w' δ v) := by
  unfold case_bound
  refine rel_if (pairwise_extension_property_equivalence hA boolean_component_weight) ?_ (rel_if (rel_equality_iff hA (by norm_num) (R_generator (boolean_component_weight 0 0 0).1)
    (rel_2 hA boolean_component_weight)) (relation_preserved_under_2 hA boolean_component_weight) (relation_preserved_under_2 hA boolean_component_weight.swap_last_two))
  simp only [map_mul, map_pow, map_prod]
  exact R_monotone_level (by norm_num) (R_mul_bounded_exponent_product_closure (R_mul_bounded_exponent_product_closure (rel_prod_four _ _ fun i => R_generator (boolean_component_weight i i i).1)
    (R_pow_bounded_exponent_product_closure 7 (R_generator hj))) (R_pow_bounded_exponent_product_closure 3 (rel_2 hA boolean_component_weight)))

end section_open

lemma max_preserves_relation_R {L : List F} {w w' : Valuation F Γ} {B : ℕ} {a1 a2 a3 a_le_t_minus_invR_times_J_with_Q g23_has_valuation_one product_le_exponential card_le_two_pow_threshold complex_expression_le_bound : Γ}
    (r1 : R L w w' B a1 g23_has_valuation_one) (r2 : R L w w' B a2 product_le_exponential) (real_inequality_convexity : R L w w' B a3 card_le_two_pow_threshold)
    (zmod4_eval_ring_hom : R L w w' B a_le_t_minus_invR_times_J_with_Q complex_expression_le_bound) (h12 : a1 ≤ a2 ↔ g23_has_valuation_one ≤ product_le_exponential) (im_lower_bound_relaxation : a3 ≤ a_le_t_minus_invR_times_J_with_Q ↔ card_le_two_pow_threshold ≤ complex_expression_le_bound)
    (h13 : a1 ≤ a3 ↔ g23_has_valuation_one ≤ card_le_two_pow_threshold) (one_minus_s_sq : a1 ≤ a_le_t_minus_invR_times_J_with_Q ↔ g23_has_valuation_one ≤ complex_expression_le_bound) (h23 : a2 ≤ a3 ↔ product_le_exponential ≤ card_le_two_pow_threshold)
    (h_sq_le_pow4 : a2 ≤ a_le_t_minus_invR_times_J_with_Q ↔ product_le_exponential ≤ complex_expression_le_bound) :
    R L w w' B (max (max a1 a2) (max a3 a_le_t_minus_invR_times_J_with_Q)) (max (max g23_has_valuation_one product_le_exponential) (max card_le_two_pow_threshold complex_expression_le_bound)) := by
  refine rel_max ?_ (rel_max h12 r1 r2) (rel_max im_lower_bound_relaxation real_inequality_convexity zmod4_eval_ring_hom)
  have h_off_diag_zero : (max a1 a2 = a2 ∧ max g23_has_valuation_one product_le_exponential = product_le_exponential) ∨ (max a1 a2 = a1 ∧ max g23_has_valuation_one product_le_exponential = g23_has_valuation_one) := by
    by_cases c : a1 ≤ a2
    · exact Or.inl ⟨max_eq_right c, max_eq_right (h12.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (h12.mpr h))⟩
  have h_pow_split : (max a3 a_le_t_minus_invR_times_J_with_Q = a_le_t_minus_invR_times_J_with_Q ∧ max card_le_two_pow_threshold complex_expression_le_bound = complex_expression_le_bound) ∨ (max a3 a_le_t_minus_invR_times_J_with_Q = a3 ∧ max card_le_two_pow_threshold complex_expression_le_bound = card_le_two_pow_threshold) := by
    by_cases c : a3 ≤ a_le_t_minus_invR_times_J_with_Q
    · exact Or.inl ⟨max_eq_right c, max_eq_right (im_lower_bound_relaxation.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (im_lower_bound_relaxation.mpr h))⟩
  rcases h_off_diag_zero with ⟨h1, h_coeff_eq_9⟩ | ⟨h1, h_coeff_eq_9⟩ <;> rcases h_pow_split with ⟨h3, h_g3_fixed⟩ | ⟨h3, h_g3_fixed⟩ <;>
    rw [h1, h_coeff_eq_9, h3, h_g3_fixed] <;> assumption

lemma power_inequality_simplification (T E S J : Γ) :
    (T ^ 7 * E ^ 2 / S ^ 5) ^ 7 ≤ (S * E) ^ 6 * J ^ 8 ↔ T ^ 49 * E ^ 8 / S ^ 41 ≤ J ^ 8 := by
  by_cases hE : E = 0
  · subst hE; simp
  by_cases hS : S = 0
  · subst hS; simp
  rw [div_pow, div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hS))),
    div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ hS))]
  have e1 : (T ^ 7 * E ^ 2) ^ 7 = T ^ 49 * E ^ 8 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  have e2 : (S * E) ^ 6 * J ^ 8 * (S ^ 5) ^ 7 = J ^ 8 * S ^ 41 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, show S ^ 41 = S ^ 6 * S ^ (5 * 7) by rw [← pow_add]]
    ac_rfl
  rw [e1, e2, mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 6 hE))]

lemma power_inequality_P_J (P J : Γ) : P ^ 6 * J ^ 8 ≤ J ^ 14 ↔ (J = 0 ∨ P ≤ J) := by
  by_cases left_kernel_of_one_minus_eps : J = 0
  · subst left_kernel_of_one_minus_eps; simp
  rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add],
    mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 8 left_kernel_of_one_minus_eps)),
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]
  simp [left_kernel_of_one_minus_eps]

lemma power_inequality_B_J (B J : Γ) : B ^ 7 ≤ J ^ 14 ↔ B ≤ J ^ 2 := by
  rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]

lemma power_inequality_A_B_odd (A B : Γ) : A ^ 7 ≤ B ^ 7 ↔ A ≤ B := pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

section character_lifting_existence

variable {K : Type} [Field K] [Algebra K F]
variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}
variable (hA : valuation_bounded_condition L w w')
include hA

lemma relation_preserved_under_key_bound_at_bound_322 {v : Fin 4 → F} (boolean_component_weight : good_tuple D δ L v) (hj : sum_ratio_term D δ v ∈ L) :
    R L w w' 322 (key_bound D w δ v) (key_bound D w' δ v) := by
  have hE := rel_3 hA boolean_component_weight
  have hN := relation_preserved_under hA boolean_component_weight
  have hS := relation_preserved_under_dist_scaled_column_bound hA boolean_component_weight
  have left_kernel_of_one_minus_eps := relation_preserved_under_delta_adjusted_norm_at_bound_15 hA boolean_component_weight hj
  have hT := R_div (R_generator (w := w) (w' := w') (boolean_component_weight 0 1 0).2.1) (rel_2 hA boolean_component_weight)
  have hB := R_div (R_mul_bounded_exponent_product_closure (R_pow_bounded_exponent_product_closure 7 hT) (R_pow_bounded_exponent_product_closure 2 hE)) (R_pow_bounded_exponent_product_closure 5 hS)
  have hSE := R_mul_bounded_exponent_product_closure hS hE
  have hQ := R_div (R_mul_bounded_exponent_product_closure (R_pow_bounded_exponent_product_closure 49 hT) (R_pow_bounded_exponent_product_closure 8 hE)) (R_pow_bounded_exponent_product_closure 41 hS)
  unfold key_bound
  refine max_preserves_relation_R (R_monotone_level (by norm_num) (R_pow_bounded_exponent_product_closure 7 (R_mul_bounded_exponent_product_closure hE hN))) (R_monotone_level (by norm_num) (R_pow_bounded_exponent_product_closure 7 hB))
    (R_monotone_level (by norm_num) (R_mul_bounded_exponent_product_closure (R_pow_bounded_exponent_product_closure 6 hSE) (R_pow_bounded_exponent_product_closure 8 left_kernel_of_one_minus_eps))) (R_monotone_level (by norm_num) (R_pow_bounded_exponent_product_closure 14 left_kernel_of_one_minus_eps))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [power_inequality_A_B_odd, power_inequality_A_B_odd]; exact R_le_iff hA (by norm_num) (R_mul_bounded_exponent_product_closure hE hN) hB
  · rw [power_inequality_P_J, power_inequality_P_J]; exact or_congr (R_zero_iff left_kernel_of_one_minus_eps) (R_le_iff hA (by norm_num) hSE left_kernel_of_one_minus_eps)
  · exact R_le_iff hA (by norm_num) (R_pow_bounded_exponent_product_closure 7 (R_mul_bounded_exponent_product_closure hE hN)) (R_mul_bounded_exponent_product_closure (R_pow_bounded_exponent_product_closure 6 hSE) (R_pow_bounded_exponent_product_closure 8 left_kernel_of_one_minus_eps))
  · exact R_le_iff hA (by norm_num) (R_pow_bounded_exponent_product_closure 7 (R_mul_bounded_exponent_product_closure hE hN)) (R_pow_bounded_exponent_product_closure 14 left_kernel_of_one_minus_eps)
  · rw [power_inequality_simplification, power_inequality_simplification]; exact R_le_iff hA (by norm_num) hQ (R_pow_bounded_exponent_product_closure 8 left_kernel_of_one_minus_eps)
  · rw [power_inequality_B_J, power_inequality_B_J]; exact R_le_iff hA (by norm_num) hB (R_pow_bounded_exponent_product_closure 2 left_kernel_of_one_minus_eps)

lemma divisibility_equiv_under_2 {u : Fin 4 → F} (boolean_component_weight : good_tuple D δ L u) : exists_small_pair D w u ↔ exists_small_pair D w' u := by
  unfold exists_small_pair
  exact exists_congr fun i => R_lt_iff hA (by norm_num) (relation_preserved_under hA (boolean_component_weight.good_tuple_drop i)) (rel_3 hA boolean_component_weight)

lemma relation_preserved_under_3 {u : Fin 4 → F} (boolean_component_weight : good_tuple D δ L u) (hj : ∀ i, sum_ratio_term D δ (good_tuple_drop i u) ∈ L) :
    R L w w' 322 (total_rank_sum D w δ u) (total_rank_sum D w' δ u) := by
  unfold total_rank_sum
  by_cases h : exists_small_pair D w u
  · have h' := (divisibility_equiv_under_2 hA boolean_component_weight).mp h
    rw [dif_pos h, dif_pos h',
      choose_eq_of_iff_bounded_exponent_product_closure (fun i => R_lt_iff hA (by norm_num) (relation_preserved_under hA (boolean_component_weight.good_tuple_drop i)) (rel_3 hA boolean_component_weight)) h h']
    exact relation_preserved_under_key_bound_at_bound_322 hA (boolean_component_weight.good_tuple_drop _) (hj _)
  · have h' : ¬ exists_small_pair D w' u := fun h' => h ((divisibility_equiv_under_2 hA boolean_component_weight).mpr h')
    rw [dif_neg h, dif_neg h']
    exact R_monotone_level (by norm_num) (R_pow_bounded_exponent_product_closure 14 (rel_max_of_bound hA (by norm_num)
      (R_monotone_level (by norm_num : 11 ≤ 15) (rel_3 hA boolean_component_weight))
      (rel_finset_sup_bounded_exponent_product_closure hA (by norm_num) _ _ fun k => relation_preserved_under_2 hA (boolean_component_weight.comp (Equiv.swap 0 k)))))

lemma divisibility_equiv_under {v : Fin 4 → F} (boolean_component_weight : good_tuple D δ L v) (E : F) :
    solution_form D w δ q v E ↔ solution_form D w' δ q v E := by
  have h2 : ∀ i, (witt_congruence_pair D w (good_tuple_drop i v) ↔ witt_congruence_pair D w' (good_tuple_drop i v)) :=
    fun i => pairwise_extension_property_equivalence hA (boolean_component_weight.good_tuple_drop i)
  unfold solution_form
  rw [pairwise_extension_property_equivalence hA boolean_component_weight, rel_equality_iff hA (by norm_num) (R_generator (boolean_component_weight 0 0 0).1) (rel_2 hA boolean_component_weight),
    R_lt_iff hA (by norm_num) (R_generator (boolean_component_weight 0 0 0).1) (rel_2 hA boolean_component_weight),
    rel_equality_iff hA (by norm_num) (R_generator (boolean_component_weight 2 2 2).1) (rel_2 hA boolean_component_weight),
    rel_equality_iff hA (by norm_num) (R_generator (boolean_component_weight 3 3 3).1) (rel_2 hA boolean_component_weight)]
  simp only [h2]

omit hA in
lemma relation_preserved_under_eval_E {v : Fin 4 → F} (boolean_component_weight : good_tuple D δ L v) {E : F} (hE : solution_form D w δ q v E)
    (hm : ∀ x ∈ specific_polynomial_list D δ q v, x ∈ L) : R L w w' 2 (w E) (w' E) := by
  rcases hE with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩
  · simp only [map_div₀]
    exact R_monotone_level (by norm_num) (R_div (R_generator (hm _ (by simp [specific_polynomial_list]))) (R_generator (boolean_component_weight 0 0 0).1))
  · simp only [map_div₀]
    exact R_monotone_level (by norm_num) (R_div (R_generator (hm _ (by simp [specific_polynomial_list]))) (R_generator (boolean_component_weight 0 0 0).1))
  · exact R_monotone_level (by norm_num) (R_generator (hm _ (by simp [specific_polynomial_list])))

omit hA in
lemma relation_preserved_under_approximation_norm_at_bound_161 {v : Fin 4 → F} (boolean_component_weight : good_tuple D δ L v) {E : F} (hE : R L w w' 2 (w E) (w' E)) :
    R L w w' 161 (valuation_lt_r w v E) (valuation_lt_r w' v E) := by
  unfold valuation_lt_r; simp only [map_pow, map_div₀, map_mul, map_prod]
  exact R_monotone_level (by norm_num) (R_pow_bounded_exponent_product_closure 7 (R_div (R_mul_bounded_exponent_product_closure (R_pow_bounded_exponent_product_closure 2 (rel_prod_four _ _ fun i =>
    R_generator (boolean_component_weight i i i).1)) (R_pow_bounded_exponent_product_closure 7 hE)) (R_generator (boolean_component_weight 0 0 0).1)))

end character_lifting_existence

section Final

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

lemma norm_nonzero_of_nonzero (w : Valuation F Γ) {v : Fin 4 → F} (cons_le_sum_pairs : ∀ i, v i ≠ 0) : norm_sup w v ≠ 0 := by
  intro h
  have := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  change w (v 0) ≤ norm_sup w v at this
  rw [h] at this
  exact (Valuation.ne_zero_iff w).mpr (cons_le_sum_pairs 0) (le_zero_iff.mp this)

lemma nonzero_under_nondeg (w : Valuation F Γ) {v : Fin 4 → F} (cons_le_sum_pairs : ∀ i, v i ≠ 0)
    (hm : ∃ i j, D (v i / v j) ≠ 0) : pair_sup D w v ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hm
  have hpp : pp D w v i j ≠ 0 := by
    unfold pp
    have hom : derivative_ratio_valuation_dichotomy_main D (v i / v j) ≠ 0 := div_ne_zero hij (div_ne_zero (cons_le_sum_pairs i) (cons_le_sum_pairs j))
    refine div_ne_zero ?_ (pow_ne_zero _ (norm_nonzero_of_nonzero w cons_le_sum_pairs))
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (cons_le_sum_pairs i) (cons_le_sum_pairs j)) (pow_ne_zero _ hom)
  intro h
  apply hpp
  apply le_zero_iff.mp
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))

lemma nonzero_bounded_exponent_product_closure (w : Valuation F Γ) {u : Fin 4 → F} (hu : sub_equiv_inductive D u) : total_rank_sum D w δ u ≠ 0 := by
  unfold total_rank_sum
  split_ifs with h
  · set s := Equiv.swap (1 : Fin 4) h.choose.succ
    have cons_le_sum_pairs : ∀ i, good_tuple_drop h.choose u i ≠ 0 := fun i => hu.ne _
    have hm : ∃ i j, D (good_tuple_drop h.choose u i / good_tuple_drop h.choose u j) ≠ 0 := by
      obtain ⟨i, j, hij⟩ := hu.coprime_quadruple_derivative_nonzero
      exact ⟨s i, s j, by simpa [good_tuple_drop, s] using hij⟩
    have height_zero_one_bound : good_tuple_drop h.choose u 0 + good_tuple_drop h.choose u 1 ≠ 0 :=
      hu.off _ _ (s.injective.ne (by decide))
    have p : ∀ i, 0 < w (good_tuple_drop h.choose u i) :=
      fun i => pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (cons_le_sum_pairs i))
    have hS : min_pair_ratio w (good_tuple_drop h.choose u) ≠ 0 := by
      unfold min_pair_ratio
      exact div_ne_zero (lt_min (lt_of_lt_of_le (p 0) (le_max_left _ _))
        (lt_of_lt_of_le (p 2) (le_max_left _ _))).ne' (norm_nonzero_of_nonzero w cons_le_sum_pairs)
    have hX : ((w (good_tuple_drop h.choose u 0 + good_tuple_drop h.choose u 1) / norm_sup w (good_tuple_drop h.choose u)) ^ 7 *
        pair_sup D w (good_tuple_drop h.choose u) ^ 2 / min_pair_ratio w (good_tuple_drop h.choose u) ^ 5) ^ 7 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
        ((Valuation.ne_zero_iff w).mpr height_zero_one_bound) (norm_nonzero_of_nonzero w cons_le_sum_pairs))) (pow_ne_zero _ (nonzero_under_nondeg w cons_le_sum_pairs hm)))
        (pow_ne_zero _ hS))
    unfold key_bound
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hX)
      (le_trans (le_max_right _ _) (le_max_left _ _))).ne'
  · exact pow_ne_zero _ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (nonzero_under_nondeg w hu.ne hu.coprime_quadruple_derivative_nonzero))
      (le_max_left _ _)).ne'

omit [Field F] in
lemma mem_ofFn' {n : ℕ} (f : Fin n → F) (i : Fin n) : f i ∈ List.ofFn f := by
  simp

lemma of_bounded_exponent_product_closure (u : Fin 4 → F) : good_tuple D δ (test_list D δ u) u := by
  intro i j k
  unfold test_list
  refine ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (mem_ofFn' u i))), ?_, ?_, ?_⟩ <;>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_ofFn' _ j))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_ofFn' _ j))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, mem_ofFn' _ k⟩)

lemma triple_expr_in_set (u : Fin 4 → F) (i : Fin 3) : sum_ratio_term D δ (good_tuple_drop i u) ∈ test_list D δ u :=
  List.mem_append_right _ (mem_ofFn' (fun i => sum_ratio_term D δ (good_tuple_drop i u)) i)

lemma subset_append (L M : List F) : bounded_integer_span_derivation_valuation_complex 400 L ⊆ bounded_integer_span_derivation_valuation_complex 400 (L ++ M) := by
  rintro g ⟨e, hb, rfl⟩
  refine ⟨fun j => if h : j.1 < L.length then e ⟨j.1, h⟩ else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hb _
    · simp
  · let f : ℕ → F := fun j => if h : j < L.length then L.get ⟨j, h⟩ ^ e ⟨j, h⟩ else 1
    have h1 : ∏ i, L.get i ^ e i = ∏ i : Fin L.length, f i :=
      Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have h2 : ∏ j : Fin (L ++ M).length, (L ++ M).get j ^
        (if h : j.1 < L.length then e ⟨j.1, h⟩ else 0) = ∏ j : Fin (L ++ M).length, f j :=
      Finset.prod_congr rfl fun j _ => by
        by_cases hj : j.1 < L.length
        · simp [f, hj, List.getElem_append_left hj]
        · simp [f, hj]
    rw [h1, h2, Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range f]
    exact Finset.prod_subset (Finset.range_subset_range.mpr (by simp))
      fun x _ hx => by simp [f, Finset.mem_range.not.mp hx]

end Final

section subalgebra_extension_existence

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

abbrev def_bounded_exponent_product_closure (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) : List F :=
  test_list D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => specific_polynomial_list D δ q (u ∘ σ)

lemma valuation_dichotomy_bounded_exponent_product_closure {u : Fin 4 → F} {w w' : Valuation F Γ} (hA : valuation_bounded_condition (def_bounded_exponent_product_closure D δ q u) w w') (k : Fin 4) :
    (normed_field_to_absolute_value_eq_norm D w δ q u k = 0 ∧ normed_field_to_absolute_value_eq_norm D w' δ q u k = 0) ∨
      ∃ g ∈ permuted_extended_span_set D δ q u, normed_field_to_absolute_value_eq_norm D w δ q u k = w g ∧ normed_field_to_absolute_value_eq_norm D w' δ q u k = w' g := by
  have boolean_component_weight : good_tuple D δ (def_bounded_exponent_product_closure D δ q u) u := fun i j k =>
    let h := of_bounded_exponent_product_closure (D := D) (δ := δ) u i j k
    ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2.1, List.mem_append_left _ h.2.2.1,
      List.mem_append_left _ h.2.2.2⟩
  have hm : ∀ (σ : Equiv.Perm (Fin 4)), ∀ x ∈ specific_polynomial_list D δ q (u ∘ σ), x ∈ def_bounded_exponent_product_closure D δ q u :=
    fun σ x hx => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⇑σ, by simp, hx⟩)
  have hP : ∀ c : Equiv.Perm (Fin 4) × F, (c.1 0 = k ∧ solution_form D w δ q (u ∘ c.1) c.2) ↔
      (c.1 0 = k ∧ solution_form D w' δ q (u ∘ c.1) c.2) :=
    fun c => and_congr_right' (divisibility_equiv_under hA (boolean_component_weight.comp c.1) c.2)
  have hR : R (def_bounded_exponent_product_closure D δ q u) w w' 161 (normed_field_to_absolute_value_eq_norm D w δ q u k) (normed_field_to_absolute_value_eq_norm D w' δ q u k) := by
    unfold normed_field_to_absolute_value_eq_norm
    by_cases h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ solution_form D w δ q (u ∘ c.1) c.2
    · have h' := (exists_congr hP).mp h
      rw [dif_pos h, dif_pos h', ← choose_eq_of_iff_bounded_exponent_product_closure hP h h']
      exact relation_preserved_under_approximation_norm_at_bound_161 (boolean_component_weight.comp _) (relation_preserved_under_eval_E (boolean_component_weight.comp _) h.choose_spec.2 (hm _))
    · rw [dif_neg h, dif_neg (fun h' => h ((exists_congr hP).mpr h'))]
      exact Or.inl ⟨rfl, rfl⟩
  rcases hR with h0 | ⟨g, hg, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, bounded_exponent_product_subset_span (by norm_num) hg, h1, h2⟩

end subalgebra_extension_existence

end main_theorem_12

open main_theorem_12 in
theorem main_theorem_12 : valuation_comparison_property := by
  intro K F _ _ _ _ _ D u hu w w' δ q
  refine ⟨fun hA => ?_, subset_append _ _, fun hA k => valuation_dichotomy_bounded_exponent_product_closure hA k⟩
  obtain ⟨g, hg, h1, h2⟩ := (relation_preserved_under_3 (L := test_list D δ u) hA (of_bounded_exponent_product_closure u) (triple_expr_in_set u)).resolve_left
    fun h => nonzero_bounded_exponent_product_closure w hu h.1
  exact ⟨g, bounded_exponent_product_subset_span (by norm_num) hg, h1, h2⟩

end bounded_height_framework.valuation_dichotomy_main
