import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {d : ℕ}

private lemma sign_of_some_pair (a b : Fin d) :
    borel_step (some a) (some b) = if (a : ℕ) < b then 1 else if (b : ℕ) < a then -1 else 0 := by
  simp only [borel_step]
  split_ifs with h₁ h₂
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((b : ℕ) : ℤ) - (a : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma sign_none_left (y : Option (Fin d)) : borel_step none y = 0 := rfl

private lemma sign_none_right (x : Option (Fin d)) : borel_step x none = 0 := by
  cases x <;> rfl

private lemma sign_triangle_inequality (x y z : Option (Fin d))
    (hxy : ∀ c ∈ x, ∀ a ∈ y, c ≠ a) (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b)
    (hyz : ∀ a ∈ y, ∀ b ∈ z, a ≠ b) (h_mul_cancel : y ≠ none ∨ z ≠ none)
    (hx : x ≠ none ∨ (y ≠ none ∧ z ≠ none)) :
    borel_step x y + borel_step y z - borel_step x z = 1 ∨ borel_step x y + borel_step y z - borel_step x z = -1 := by
  have complex_sign_to_zmod2 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases y with _ | a <;> rcases z with _ | b
  · simp at h_mul_cancel
  · simp at hx
  · simp at hx
  · have := complex_sign_to_zmod2 a b (hyz a rfl b rfl)
    simp only [sign_none_left, sign_of_some_pair]
    split_ifs <;> omega
  · simp at h_mul_cancel
  · have := complex_sign_to_zmod2 c b (hxz c rfl b rfl)
    simp only [sign_none_left, sign_none_right, sign_of_some_pair]
    split_ifs <;> omega
  · have := complex_sign_to_zmod2 c a (hxy c rfl a rfl)
    simp only [sign_none_right, sign_of_some_pair]
    split_ifs <;> omega
  · have := complex_sign_to_zmod2 a b (hyz a rfl b rfl)
    have := complex_sign_to_zmod2 c b (hxz c rfl b rfl)
    have := complex_sign_to_zmod2 c a (hxy c rfl a rfl)
    simp only [sign_of_some_pair]
    split_ifs <;> omega

private lemma option_chain_step_bound (x z : Option (Fin d)) (a : Fin d)
    (hxa : ∀ c ∈ x, (a : ℕ) = c + 1) (hx0 : x = none → (a : ℕ) = 0) (hza : z ≠ some a)
    (hxz : ∀ c ∈ x, ∀ b ∈ z, c ≠ b) (hz : x = none → z ≠ none) :
    borel_step x (some a) + borel_step (some a) z - borel_step x z = 1 := by
  have complex_sign_to_zmod2 : ∀ p q : Fin d, p ≠ q → (p : ℕ) ≠ q := fun p q h h' => h (Fin.ext h')
  rcases x with _ | c <;> rcases z with _ | b
  · exact absurd rfl (hz rfl)
  · have h0 := hx0 rfl
    have := complex_sign_to_zmod2 b a fun h => hza (h ▸ rfl)
    simp only [sign_none_left, sign_of_some_pair]
    split_ifs <;> omega
  · have := hxa c rfl
    simp only [sign_none_right, sign_of_some_pair]
    split_ifs <;> omega
  · have := hxa c rfl
    have := complex_sign_to_zmod2 b a fun h => hza (h ▸ rfl)
    have := complex_sign_to_zmod2 c b (hxz c rfl b rfl)
    simp only [sign_of_some_pair]
    split_ifs <;> omega

private lemma list_prod_nil_eq_one : product_eval ([] : List (Fin d)) = 1 := by
  simp [product_eval]

private lemma append_last_head_distinct {u v : List (Fin d)} (h : valuation_compatibility_lattice_reduction_main (u ++ v)) :
    ∀ c ∈ u.getLast?, ∀ a ∈ v.head?, c ≠ a :=
  (List.isChain_append.1 h).2.2

private lemma finRange_is_chain_succ (n : ℕ) :
    (List.finRange n).IsChain fun a b : Fin n => (b : ℕ) = a + 1 :=
  List.isChain_iff_getElem.2 fun i h => by simp

private lemma finRange_satisfies_subtype_eligible_extensions (n : ℕ) : valuation_compatibility_lattice_reduction_main (List.finRange n) :=
  (finRange_is_chain_succ n).imp fun a b h hab => by subst hab; omega

private lemma univ_eq_finRange (n : ℕ) : involution_of_finset (d := n) Finset.univ = product_eval (List.finRange n) := by
  simp [involution_of_finset]

private lemma finRange_succ_getLast (n : ℕ) :
    (List.finRange (n + 1)).getLast? = some (Fin.last n) := by
  simp [List.getLast?_eq_getElem?, Fin.ext_iff]

private lemma finRange_succ_head (n : ℕ) : (List.finRange (n + 1)).head? = some 0 := by
  simp [List.finRange_succ]

theorem implies_order_prop_5 : order_prop_5_order_weight_and_properties_2 := by
  intro hN hB hC d
  obtain ⟨-, -, hinv, hsplit, scaled_sum_bound⟩ := hB (d + 2)
  refine ⟨hinv, ?_, ?_, fun g _ h hh => hC d g h hh⟩
  · intro g h hg hh hgh
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    obtain ⟨l', hl', rfl⟩ := (hN (d + 2) h).exists
    obtain ⟨u, v, w, rfl, rfl, hvw⟩ := hsplit l l'
    rw [scaled_sum_bound u v w hl hl' hvw]
    refine sign_triangle_inequality _ _ _ (append_last_head_distinct hl)
      (append_last_head_distinct hl') (fun a ha b hb hab => hvw a ha (hab ▸ hb)) ?_ ?_
    · by_contra hcon
      simp only [ne_eq, List.head?_eq_none_iff, not_not, not_or] at hcon
      obtain ⟨rfl, rfl⟩ := hcon
      exact hgh rfl
    · by_contra hcon
      simp only [ne_eq, List.getLast?_eq_none_iff, List.head?_eq_none_iff, not_or, not_and,
        not_not] at hcon
      obtain ⟨rfl, hcon⟩ := hcon
      by_cases frame_derivative_formula : v = []
      · subst frame_derivative_formula
        exact hg (by simp [list_prod_nil_eq_one])
      · exact hh (by simp [hcon frame_derivative_formula, list_prod_nil_eq_one])
  · intro g hg hgd
    obtain ⟨l, hl, rfl⟩ := (hN (d + 2) g).exists
    rw [univ_eq_finRange] at hgd ⊢
    obtain ⟨u, v, w, huv, rfl, hvw⟩ := hsplit (List.finRange (d + 2)) l
    have h_main_bound_4 := finRange_satisfies_subtype_eligible_extensions (d + 2)
    rw [huv] at h_main_bound_4 hgd ⊢
    rw [scaled_sum_bound u v w h_main_bound_4 hl hvw]
    have hsucc := finRange_is_chain_succ (d + 2)
    rw [huv] at hsucc
    have h_bound_chain := (List.isChain_append.1 hsucc).2.2
    rcases v with _ | ⟨a, v⟩
    · rw [List.append_nil] at huv hgd
      have hlast : u.getLast? = some (Fin.last (d + 1)) := by rw [← huv, finRange_succ_getLast]
      have hw : w ≠ [] := by
        rintro rfl
        exact hgd (by simp)
      obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil hw
      have hb := append_last_head_distinct hl _ hlast b rfl
      rw [hlast]
      simp only [List.head?_nil, List.head?_cons, sign_none_left, sign_none_right, sign_of_some_pair,
        Fin.val_last, zero_add, zero_sub]
      have hb' : (b : ℕ) ≠ d + 1 := fun h => hb (Fin.ext (by simp [h]))
      have := b.isLt
      split_ifs <;> omega
    · refine option_chain_step_bound _ _ a (fun c hc => h_bound_chain c hc a rfl) ?_ (hvw a rfl)
        (append_last_head_distinct hl) ?_
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        have h0 : (List.finRange (d + 2)).head? = some 0 := finRange_succ_head (d + 1)
        rw [huv] at h0
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at h0
        simp [h0]
      · intro hu
        rw [List.getLast?_eq_none_iff] at hu
        subst hu
        rw [ne_eq, List.head?_eq_none_iff]
        rintro rfl
        exact hg (by simp [list_prod_nil_eq_one])

end bounded_height_framework.height_bound_conjectures_2.Order
