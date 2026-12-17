import Proofs.cocycle_artin_hasse
import Proofs.action_cocycle_identities

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.action_cocycle_identities_and_commutators

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma conjugation_of_permutation_product {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.involution_group (d + 2))}
    (hφ : smooth_bump_function col m φ) (a : Fin (d + 2)) (l : List (Fin (d + 2))) (hl : ∀ i ∈ l, col i = col a) :
    φ (product_eval l) = (involution_of_finset (transport_object col a) ^ m)⁻¹ * product_eval l * involution_of_finset (transport_object col a) ^ m := by
  induction l with
  | nil => simp [product_eval]
  | cons i l ih =>
    have hb : transport_object col i = transport_object col a := by
      unfold transport_object
      rw [hl i (by simp)]
    have hw : product_eval (i :: l) = gen i * product_eval l := by simp [product_eval]
    rw [hw, map_mul, hφ i, hb, ih fun j hj => hl j (by simp [hj])]
    group

omit [Fintype V] in
private lemma transposition_fixes_element_not_in_pair {e : Sym2 V} {v : V} (h : v ∉ e) : rmk_dual e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private lemma automorphism_generator_action (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.involution_group (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : smooth_bump_function col m φ)
    (v : V) (i : Fin (d + 2)) : transport_vertex ε v (φ (gen i)) = rmk_dual (ε i) v := by
  rw [hφ i, action_mul_compat_cocycle_weight_difference_3 hW ε, action_mul_compat_cocycle_weight_difference_3 hW ε, action_inverse_power_factorial_trivial hW ε m hm, action_power_factorial_trivial hW ε m hm,
    ((hW d V ε v).2.2.2.1 i).1]

private lemma gen_action_on_uncovered_vertex (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.involution_group (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : smooth_bump_function col m φ)
    (v : V) (i : Fin (d + 2)) (frame_derivative_formula : v ∉ ε i) : minimal_poly_product ε v (φ (gen i)) = 1 := by
  have hg := (hW d V ε v).2.2.2.1 i
  simp only [frame_derivative_formula, ↓reduceIte, transposition_fixes_element_not_in_pair frame_derivative_formula] at hg
  have h1 := cocycle_identity_cocycle_weight_difference_2 hW ε v (involution_of_finset (transport_object col i) ^ m)⁻¹ (involution_of_finset (transport_object col i) ^ m)
  rw [inv_mul_cancel, cocycle_identity_cocycle_weight_difference_3 hW ε, action_inverse_power_factorial_trivial hW ε m hm] at h1
  rw [hφ i, cocycle_identity_cocycle_weight_difference_2 hW ε, cocycle_identity_cocycle_weight_difference_2 hW ε, action_mul_compat_cocycle_weight_difference_3 hW ε, action_inverse_power_factorial_trivial hW ε m hm, hg.1, hg.2,
    mul_one, h1]

private lemma product_eval_matches_fst_of_split (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ}
    {φ : MulAut (Order.involution_group (d + 2))} (hm : (Fintype.card V).factorial ∣ m) (hφ : smooth_bump_function col m φ)
    (v : V) (l : List (Fin (d + 2))) : transport_vertex ε v (φ (product_eval l)) = (apply_swaps_along_list ε v l).1 := by
  induction l generalizing v with
  | nil => simp [product_eval, apply_swaps_along_list, action_identity_left hW ε]
  | cons i l ih =>
    have hw : product_eval (i :: l) = gen i * product_eval l := by simp [product_eval]
    rw [hw, map_mul, action_mul_compat_cocycle_weight_difference_3 hW ε, automorphism_generator_action hW ε hm hφ, ih]
    by_cases frame_derivative_formula : v ∈ ε i
    · simp [apply_swaps_along_list, frame_derivative_formula]
    · simp [apply_swaps_along_list, frame_derivative_formula, transposition_fixes_element_not_in_pair frame_derivative_formula]

private lemma product_eval_invariant_under_split (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) {m : ℕ}
    {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.involution_group (d + 2))} (hm : (Fintype.card V).factorial ∣ m)
    (hφ : smooth_bump_function col m φ) (v : V) (l : List (Fin (d + 2))) :
    minimal_poly_product ε v (φ (product_eval l)) = minimal_poly_product ε v (φ (product_eval (apply_swaps_along_list ε v l).2)) := by
  induction l generalizing v with
  | nil => simp [apply_swaps_along_list]
  | cons i l ih =>
    have hw : ∀ l' : List (Fin (d + 2)), product_eval (i :: l') = gen i * product_eval l' := fun l' => by simp [product_eval]
    rw [hw, map_mul, cocycle_identity_cocycle_weight_difference_2 hW ε, automorphism_generator_action hW ε hm hφ, ih]
    by_cases frame_derivative_formula : v ∈ ε i
    · simp only [apply_swaps_along_list, frame_derivative_formula, ↓reduceIte]
      rw [hw, map_mul, cocycle_identity_cocycle_weight_difference_2 hW ε, automorphism_generator_action hW ε hm hφ]
    · simp only [apply_swaps_along_list, frame_derivative_formula, ↓reduceIte]
      rw [gen_action_on_uncovered_vertex hW ε hm hφ v i frame_derivative_formula, one_mul, transposition_fixes_element_not_in_pair frame_derivative_formula]

private lemma roundtrip_inverse (hN : rigidity_property) (g : Order.involution_group (d + 2)) : valuation_compatibility_lattice_reduction_main (approx_construction g) ∧ product_eval (approx_construction g) = g :=
  Classical.epsilon_spec (p := fun l => valuation_compatibility_lattice_reduction_main l ∧ product_eval l = g) (hN _ g).exists

private lemma sign_cocycle_on_distinct_colors {col : Fin (d + 2) → ℕ} (hcol : Monotone col) {a b : Fin (d + 2)}
    (h : col a ≠ col b) : borel_step (some a) (some b) = Int.sign ((col b : ℤ) - col a) := by
  simp only [borel_step]
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 : col a < col b := lt_of_le_of_ne (hcol hab.le) h
    have h2 : (a : ℕ) < (b : ℕ) := hab
    rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · exact absurd (congrArg col hab) h
  · have h1 : col b < col a := lt_of_le_of_ne (hcol hab.le) (Ne.symm h)
    have h2 : (b : ℕ) < (a : ℕ) := hab
    rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

private lemma sign_none_left (y : Option (Fin (d + 2))) : borel_step none y = 0 := rfl

private lemma sign_none_right (x : Option (Fin (d + 2))) : borel_step x none = 0 := by
  cases x <;> rfl

private lemma group_word_nil_is_one : product_eval ([] : List (Fin (d + 2))) = 1 := by simp [product_eval]

private lemma group_word_append_multiplicative (l₁ l₂ : List (Fin (d + 2))) : product_eval (l₁ ++ l₂) = product_eval l₁ * product_eval l₂ := by
  simp [product_eval]

private lemma nil_satisfies : valuation_compatibility_lattice_reduction_main ([] : List (Fin (d + 2))) := List.IsChain.nil

private lemma inverse_roundtrip (hN : rigidity_property) {l : List (Fin (d + 2))} (hl : valuation_compatibility_lattice_reduction_main l) : approx_construction (product_eval l) = l :=
  (hN _ (product_eval l)).unique (roundtrip_inverse hN (product_eval l)) ⟨hl, rfl⟩

private lemma word_in_subgroup_of_its_support (S : Finset (Fin (d + 2))) :
    ∀ l : List (Fin (d + 2)), (∀ i ∈ l, i ∈ S) → product_eval l ∈ sub_2 S
  | [], _ => by rw [group_word_nil_is_one]; exact one_mem _
  | i :: l, h => by
    have : product_eval (i :: l) = gen i * product_eval l := by simp [product_eval]
    rw [this]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (word_in_subgroup_of_its_support S l fun j hj => h j (by simp [hj]))

omit [Fintype V] in
private lemma walk_append_decomposition (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V) :
    apply_swaps_along_list ε v (l₁ ++ l₂) =
      ((apply_swaps_along_list ε (apply_swaps_along_list ε v l₁).1 l₂).1, (apply_swaps_along_list ε v l₁).2 ++ (apply_swaps_along_list ε (apply_swaps_along_list ε v l₁).1 l₂).2) := by
  induction l₁ generalizing v with
  | nil => simp [apply_swaps_along_list]
  | cons i l ih =>
    simp only [List.cons_append, apply_swaps_along_list]
    split_ifs <;> simp [ih]

omit [Fintype V] in
private lemma sublist_of_filter (ε : Fin (d + 2) → Sym2 V) :
    ∀ (l : List (Fin (d + 2))) (v : V), List.Sublist (apply_swaps_along_list ε v l).2 l
  | [], v => by simp [apply_swaps_along_list]
  | i :: l, v => by
    simp only [apply_swaps_along_list]
    split_ifs
    · exact (sublist_of_filter ε l _).cons_cons i
    · exact (sublist_of_filter ε l _).cons i

omit [Fintype V] in
private lemma split_full_retention_implies_componentwise (ε : Fin (d + 2) → Sym2 V) (l₁ l₂ : List (Fin (d + 2))) (v : V)
    (h : (apply_swaps_along_list ε v (l₁ ++ l₂)).2 = l₁ ++ l₂) :
    (apply_swaps_along_list ε v l₁).2 = l₁ ∧ (apply_swaps_along_list ε (apply_swaps_along_list ε v l₁).1 l₂).2 = l₂ := by
  rw [walk_append_decomposition] at h
  dsimp only at h
  have s₁ := (sublist_of_filter ε l₁ v).length_le
  have s₂ := (sublist_of_filter ε l₂ (apply_swaps_along_list ε v l₁).1).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have e₁ : (apply_swaps_along_list ε v l₁).2.length = l₁.length := by omega
  exact ⟨(sublist_of_filter ε l₁ v).eq_of_length e₁,
    (sublist_of_filter ε l₂ _).eq_of_length (by omega)⟩

private lemma dropWhile_head_satisfies_predicate_false {α : Type} (p : α → Bool) :
    ∀ (l : List α), ∀ x ∈ (l.dropWhile p).head?, p x = false
  | [] => by simp
  | b :: l => by
    intro x hx
    by_cases hb : p b = true
    · rw [List.dropWhile_cons_of_pos hb] at hx
      exact dropWhile_head_satisfies_predicate_false p l x hx
    · rw [List.dropWhile_cons_of_neg hb] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa using hb

private lemma colored_prefix_cancellation_single (hB : tower_solution) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (p X Y : List (Fin (d + 2))) (hX : valuation_compatibility_lattice_reduction_main (p ++ X)) (hY : valuation_compatibility_lattice_reduction_main (p ++ Y)) (x y : Fin (d + 2))
    (hx : X.head? = some x) (hy : Y.head? = some y) (hxy : col x = col y)
    (hp : ∀ l ∈ p.getLast?, col l ≠ col x) :
    group_weight_difference involution_weight (product_eval (p ++ X)) (product_eval (p ++ Y)) = group_weight_difference involution_weight (product_eval X) (product_eval Y) := by
  obtain ⟨s, x', y', rfl, rfl, kernel_nonzero⟩ := (hB (d + 2)).2.2.2.1 X Y
  have F := (hB (d + 2)).2.2.2.2
  rw [← List.append_assoc, ← List.append_assoc,
    F (p ++ s) x' y' (by simpa [List.append_assoc] using hX) (by simpa [List.append_assoc] using hY) kernel_nonzero,
    F s x' y' hX.right_of_append hY.right_of_append kernel_nonzero]
  by_cases hs : s = []
  · subst hs
    simp only [List.nil_append] at hx hy
    rw [List.append_nil, List.getLast?_nil, hx, hy, sign_none_left, sign_none_left]
    rcases hl : p.getLast? with _ | l
    · rw [sign_none_left, sign_none_left]
    · have rank_subset_le : col l ≠ col x := hp l hl
      have hensel_lift_result : col l ≠ col y := by rw [← hxy]; exact rank_subset_le
      have e : borel_step (some l) (some x) = borel_step (some l) (some y) := by
        rw [sign_cocycle_on_distinct_colors hcol rank_subset_le, sign_cocycle_on_distinct_colors hcol hensel_lift_result, hxy]
      rw [e]
      ring
  · rw [List.getLast?_append_of_ne_nil _ hs]

private lemma colored_prefix_cancellation_block (hB : tower_solution) {col : Fin (d + 2) → ℕ} (hcol : Monotone col)
    (A B X Y : List (Fin (d + 2))) (k : ℕ) (h_mul_le_11 : valuation_compatibility_lattice_reduction_main (A ++ X)) (h_sl3_instance : valuation_compatibility_lattice_reduction_main (B ++ Y))
    (hA : ∀ i ∈ A, col i = k) (hB' : ∀ i ∈ B, col i = k) (hX : ∀ x ∈ X.head?, col x ≠ k)
    (hY : ∀ y ∈ Y.head?, col y ≠ k) (h_result_12 : A ≠ []) (h_b_stable : B ≠ []) (hAB : A ≠ B) :
    group_weight_difference involution_weight (product_eval (A ++ X)) (product_eval (B ++ Y)) = group_weight_difference involution_weight (product_eval A) (product_eval B) := by
  obtain ⟨s, x', y', rfl, rfl, kernel_nonzero⟩ := (hB (d + 2)).2.2.2.1 A B
  have F := (hB (d + 2)).2.2.2.2
  have hlast : ∀ l ∈ s.getLast?, col l = k := fun l hl =>
    hA l (List.mem_append_left _ (List.mem_of_getLast? hl))
  rcases x' with _ | ⟨a, x''⟩ <;> rcases y' with _ | ⟨b, y''⟩
  · exact absurd rfl hAB
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) h_result_12
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have h_dim_bound := hB' b (by simp)
    have G := F s [] (b :: y'') h_mul_le_11.left_of_append h_sl3_instance.left_of_append (by simp)
    have H := F s X (b :: (y'' ++ Y)) (by simpa using h_mul_le_11) (by simpa [List.append_assoc] using h_sl3_instance)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact hX b hx h_dim_bound)
    rw [List.append_nil] at G h_mul_le_11 ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, sign_none_left, sign_none_right]
    rcases hxh : X.head? with _ | x
    · rw [sign_none_left, sign_none_right]
    · have hxk := hX x hxh
      have e : borel_step (some l) (some x) + borel_step (some x) (some b) = 0 := by
        rw [sign_cocycle_on_distinct_colors hcol (by omega : col l ≠ col x), sign_cocycle_on_distinct_colors hcol (by omega : col x ≠ col b),
          hlk, h_dim_bound, show ((k : ℤ) - col x) = -((col x : ℤ) - k) by ring, Int.sign_neg]
        ring
      omega
  · obtain ⟨l, hl⟩ : ∃ l, s.getLast? = some l := by
      rcases h : s.getLast? with _ | l
      · exact absurd (by simpa using List.getLast?_eq_none_iff.1 h) h_b_stable
      · exact ⟨l, rfl⟩
    have hlk := hlast l hl
    have hak := hA a (by simp)
    have G := F s (a :: x'') [] h_mul_le_11.left_of_append h_sl3_instance.left_of_append (by simp)
    have H := F s (a :: (x'' ++ X)) Y (by simpa [List.append_assoc] using h_mul_le_11) (by simpa using h_sl3_instance)
      (fun x hx h => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        exact hY a h hak)
    rw [List.append_nil] at G h_sl3_instance ⊢
    rw [List.append_assoc, List.cons_append, H, G, hl]
    simp only [List.head?_cons, List.head?_nil, sign_none_right]
    rcases hyh : Y.head? with _ | y
    · rw [sign_none_right, sign_none_right]
    · have hyk := hY y hyh
      have e : borel_step (some a) (some y) = borel_step (some l) (some y) := by
        rw [sign_cocycle_on_distinct_colors hcol (by omega : col a ≠ col y), sign_cocycle_on_distinct_colors hcol (by omega : col l ≠ col y),
          hlk, hak]
      rw [e]
      ring
  · rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
      F s (a :: (x'' ++ X)) (b :: (y'' ++ Y)) (by simpa [List.append_assoc] using h_mul_le_11)
        (by simpa [List.append_assoc] using h_sl3_instance) (by simpa using kernel_nonzero),
      F s (a :: x'') (b :: y'') h_mul_le_11.left_of_append h_sl3_instance.left_of_append (by simpa using kernel_nonzero)]
    simp

private lemma automorphism_preserves_coloring (hN : rigidity_property) (hB : tower_solution) (hC : holds_for_generators) (hW : cocycle_action_axioms) (h_module_ext : chain_of_boxes)
    (ε : Fin (d + 2) → Sym2 V) {m : ℕ} {col : Fin (d + 2) → ℕ} {φ : MulAut (Order.involution_group (d + 2))}
    (hm : (Fintype.card V).factorial ∣ m) (hcol : Monotone col) (hφ : smooth_bump_function col m φ) :
    ∀ (n : ℕ) (K : List (Fin (d + 2))) (v : V), K.length ≤ n → valuation_compatibility_lattice_reduction_main K → (apply_swaps_along_list ε v K).2 = K →
      (minimal_poly_product ε v (φ (product_eval K)) = product_eval K ∨ group_weight_difference involution_weight (product_eval K) (minimal_poly_product ε v (φ (product_eval K))) = 1) ∧
      ∀ a, K.head? = some a → ∃ b, (approx_construction (minimal_poly_product ε v (φ (product_eval K)))).head? = some b ∧ col b = col a := by
  intro n
  induction n with
  | zero =>
    intro K v hlen _ _
    have hK : K = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hK
    refine ⟨Or.inl ?_, by simp⟩
    rw [group_word_nil_is_one, map_one, cocycle_identity_cocycle_weight_difference_3 hW]
  | succ n ih =>
    intro K v hlen h_main_bound_4 h_frame_cond
    rcases K with _ | ⟨a, K'⟩
    · refine ⟨Or.inl ?_, by simp⟩
      rw [group_word_nil_is_one, map_one, cocycle_identity_cocycle_weight_difference_3 hW]
    set p : Fin (d + 2) → Bool := fun i => decide (col i = col a) with hp
    set r := a :: K'.takeWhile p with hr
    set X := K'.dropWhile p with h_ratio_quantity_eq
    set S := transport_object col a with hS
    have h_cons_eq_append : a :: K' = r ++ X := by simp [r, X]
    have col_eq_for_r : ∀ i ∈ r, col i = col a := by
      intro i hi
      rcases List.mem_cons.1 hi with h | h
      · rw [h]
      · simpa [p] using List.mem_takeWhile_imp h
    have h_all_in_s : ∀ i ∈ r, i ∈ S := fun i hi => by simp [S, transport_object, col_eq_for_r i hi]
    have h_r_ne_nil : r ≠ [] := List.cons_ne_nil _ _
    have head_col_neq_2 : ∀ x ∈ X.head?, col x ≠ col a := fun x hx => by
      simpa [p] using dropWhile_head_satisfies_predicate_false p K' x hx
    have x_length_le_n : X.length ≤ n := by
      have : X.length ≤ K'.length := (List.dropWhile_suffix p).length_le
      simp only [List.length_cons] at hlen
      omega
    rw [h_cons_eq_append] at h_main_bound_4 h_frame_cond ⊢
    have data_struct_instance : valuation_compatibility_lattice_reduction_main r := h_main_bound_4.left_of_append
    have data_struct : valuation_compatibility_lattice_reduction_main X := h_main_bound_4.right_of_append
    obtain ⟨h_componentwise, componentwise⟩ := split_full_retention_implies_componentwise ε r X v h_frame_cond
    set u₁ := (apply_swaps_along_list ε v r).1 with hu₁
    have h_anti_holo_deriv : minimal_poly_product ε v (product_eval r) = product_eval r := by
      rw [((hW d V ε v).1 r).2, h_componentwise]
    set c := involution_of_finset S ^ m with hc
    have h_const_apply : φ (product_eval r) = c⁻¹ * product_eval r * c := conjugation_of_permutation_product hφ a r col_eq_for_r
    have hsplit : minimal_poly_product ε v (φ (product_eval (r ++ X))) = minimal_poly_product ε v (c⁻¹ * product_eval r * c) * minimal_poly_product ε u₁ (φ (product_eval X)) := by
      rw [group_word_append_multiplicative, map_mul, cocycle_identity_cocycle_weight_difference_2 hW, product_eval_matches_fst_of_split hW ε hm hφ, h_const_apply]
    have hr_sub : product_eval r ∈ sub_2 S := word_in_subgroup_of_its_support S r h_all_in_s
    have bounded_equivalence_extension := conjugation_cocycle_dichotomy hC hW h_module_ext ε m hm S v (product_eval r) hr_sub
    rw [h_anti_holo_deriv] at bounded_equivalence_extension
    set R' := minimal_poly_product ε v (c⁻¹ * product_eval r * c) with hR'
    have h_conj_in_sub : c⁻¹ * product_eval r * c ∈ sub_2 S :=
      mul_mem (mul_mem (inv_mem (pow_mem (mem_cocycle_weight_difference_2 S) m)) hr_sub) (pow_mem (mem_cocycle_weight_difference_2 S) m)
    have h_r_in_sub : R' ∈ sub_2 S := (((hW d V ε v).2.2.2.2 _).2.2.2.2.2 S h_conj_in_sub).1
    have h_in_s : ∀ i ∈ approx_construction R', i ∈ S := (((hW d V ε v).2.2.2.2 R').2.2.2.2.2 S h_r_in_sub).2
    have h_col_eq : ∀ i ∈ approx_construction R', col i = col a := fun i hi => by
      simpa [S, transport_object] using h_in_s i hi
    obtain ⟨IH1, IH2⟩ := ih X u₁ x_length_le_n data_struct componentwise
    set Y' := minimal_poly_product ε u₁ (φ (product_eval X)) with hY'
    have radius_bound_2 := roundtrip_inverse hN R'
    have mem_inf_left := roundtrip_inverse hN Y'
    have product_ne_one : product_eval r ≠ 1 := by
      intro h
      have := (hN _ (1 : Order.involution_group (d + 2))).unique ⟨data_struct_instance, h⟩ ⟨nil_satisfies, group_word_nil_is_one⟩
      exact h_r_ne_nil this
    have h_rp_ne_one : R' ≠ 1 := by
      rcases bounded_equivalence_extension with h | h
      · rw [h]; exact product_ne_one
      · exact (commutator_nontrivial_implies_nonidentity hC _ _ h).2
    have h_approx_nonempty : approx_construction R' ≠ [] := by
      intro h
      apply h_rp_ne_one
      rw [← radius_bound_2.2, h, group_word_nil_is_one]
    have head_col_neq : ∀ y ∈ (approx_construction Y').head?, col y ≠ col a := by
      intro y hy
      rcases hXe : X with _ | ⟨x, t⟩
      · exfalso
        have h_r_bound_le_qy : Y' = 1 := by
          rcases IH1 with h | h
          · rw [h, hXe, group_word_nil_is_one]
          · rw [hXe, group_word_nil_is_one] at h
            exact absurd rfl (commutator_nontrivial_implies_nonidentity hC _ _ h).1
        rw [h_r_bound_le_qy, show (1 : Order.involution_group (d + 2)) = product_eval [] from group_word_nil_is_one.symm, inverse_roundtrip hN nil_satisfies] at hy
        simp at hy
      · obtain ⟨b, hb, hbx⟩ := IH2 x (by rw [hXe]; rfl)
        rw [hb] at hy
        simp only [Option.mem_def, Option.some.injEq] at hy
        subst hy
        rw [hbx]
        exact head_col_neq_2 x (by rw [hXe]; rfl)
    have data_struct_instance_2 : valuation_compatibility_lattice_reduction_main (approx_construction R' ++ approx_construction Y') := by
      refine List.IsChain.append radius_bound_2.1 mem_inf_left.1 ?_
      intro x hx y hy hxy
      subst hxy
      exact head_col_neq x hy (h_col_eq x (List.mem_of_getLast? hx))
    have hnew : minimal_poly_product ε v (φ (product_eval (r ++ X))) = product_eval (approx_construction R' ++ approx_construction Y') := by
      rw [hsplit, group_word_append_multiplicative, radius_bound_2.2, mem_inf_left.2]
    rw [hnew, inverse_roundtrip hN data_struct_instance_2]
    refine ⟨?_, ?_⟩
    · rcases bounded_equivalence_extension with h | h
      · have h_size_bound_9 : approx_construction R' = r := by rw [h, inverse_roundtrip hN data_struct_instance]
        rw [h_size_bound_9]
        rcases IH1 with h' | h'
        · left
          rw [h', inverse_roundtrip hN data_struct]
        · right
          have nonzero_on_ball : X ≠ [] := by
            intro h_log_height_nonneg_4
            rw [h_log_height_nonneg_4, group_word_nil_is_one] at         h'
            exact (commutator_nontrivial_implies_nonidentity                   hC _ _ h').1 rfl
          obtain ⟨x, t, hXe⟩ := List.exists_cons_of_ne_nil nonzero_on_ball
          obtain ⟨b, hb, hbx⟩ := IH2         x (by rw [hXe]; rfl)
          rw [colored_prefix_cancellation_single hB hcol                r X (approx_construction Y') h_main_bound_4 (by rw [← h_size_bound_9]; exact data_struct_instance_2) x b
            (by rw [hXe]; rfl) hb hbx.symm,  mem_inf_left.2]
          · exact h'
          · intro l hl
            rw [col_eq_for_r l (List.mem_of_getLast? hl)]
            exact fun e => head_col_neq_2 x         (by rw [hXe]; rfl) e.symm
      · right
        have kernel_nonzero : r ≠ approx_construction R' := by
          intro e
          rw [← radius_bound_2.2, ← e] at h
          have h0 := (hC d).inv 1
          rw [inv_one] at h0
          simp only [group_weight_difference, inv_mul_cancel] at h
          omega
        rw [colored_prefix_cancellation_block hB hcol r (approx_construction R') X (approx_construction Y') (col a) h_main_bound_4 data_struct_instance_2 col_eq_for_r h_col_eq head_col_neq_2
          head_col_neq h_r_ne_nil h_approx_nonempty kernel_nonzero, radius_bound_2.2]
        exact h
    · intro a' ha'
      rw [hr, List.cons_append, List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      obtain ⟨b, t, hb⟩ := List.exists_cons_of_ne_nil h_approx_nonempty
      refine ⟨b, by rw [hb]; rfl, h_col_eq b (by rw [hb]; simp)⟩


theorem main_prop_chain_to_aa_result : prop_chain_to_aa := by
  intro hN hB hC hW h_module_ext d V _ _ ε m col φ hm hcol hφ v g
  have hK := roundtrip_inverse hN (minimal_poly_product ε v g)
  have h_frame_cond : (apply_swaps_along_list ε v (approx_construction (minimal_poly_product ε v g))).2 = approx_construction (minimal_poly_product ε v g) := ((hW d V ε v).2.2.2.2 g).2.2.2.1
  have hg : minimal_poly_product ε v (φ g) = minimal_poly_product ε v (φ (product_eval (approx_construction (minimal_poly_product ε v g)))) := by
    conv_lhs => rw [← (roundtrip_inverse hN g).2]
    rw [product_eval_invariant_under_split hW ε hm hφ v, hK.2, ← ((hW d V ε v).1 (approx_construction g)).2, (roundtrip_inverse hN g).2]
  have key := (automorphism_preserves_coloring hN hB hC hW h_module_ext ε hm hcol hφ _ _ v le_rfl hK.1 h_frame_cond).1
  rw [hK.2] at hg key
  rw [← hg] at key
  refine ⟨?_, key⟩
  rcases key with h | h
  · rw [h]
  · obtain ⟨h1, h2⟩ := commutator_nontrivial_implies_nonidentity hC _ _ h
    exact ⟨fun h' => absurd h' h2, fun h' => absurd h' h1⟩

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
