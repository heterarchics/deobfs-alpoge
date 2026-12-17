import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

private def mod_fin_order_weight_and_properties (d k : ℕ) : Fin (d + 2) := ⟨k % (d + 2), Nat.mod_lt _ (by omega)⟩

private lemma mod_fin_val (d k : ℕ) : (mod_fin_order_weight_and_properties d k).val = k % (d + 2) := rfl

private def cyclic_list (d n : ℕ) : List (Fin (d + 2)) := (List.range n).map fun k => mod_fin_order_weight_and_properties d k

private lemma list_prod_append {d : ℕ} (l l' : List (Fin d)) : product_eval (l ++ l') = product_eval l * product_eval l' := by
  simp [product_eval]

private lemma gen_sq_eq_one {d : ℕ} (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private lemma mod_succ_cases (D i : ℕ) (hD : 0 < D) :
    (i + 1) % D = i % D + 1 ∨ ((i + 1) % D = 0 ∧ i % D + 1 = D) := by
  have hr := Nat.mod_lt i hD
  have hi : i + 1 = (i % D + 1) + D * (i / D) := by have := Nat.mod_add_div i D; omega
  rw [hi, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (i % D + 1) D with h | h
  · left; exact Nat.mod_eq_of_lt h
  · right
    have h' : i % D + 1 = D := by omega
    rw [h', Nat.mod_self]
    exact ⟨rfl, rfl⟩

private lemma int_sign_nat_sub (x y : ℕ) :
    Int.sign ((x : ℤ) - y) = if y < x then 1 else if x < y then -1 else 0 := by
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have : (x : ℤ) - y = 0 := by omega
    rw [this, Int.sign_zero]

private lemma cyclic_list_getLast (d j : ℕ) : (cyclic_list d (j + 1)).getLast? = some (mod_fin_order_weight_and_properties d j) := by
  simp [cyclic_list, List.range_succ]

private lemma cyclic_list_has_property (d n : ℕ) : valuation_compatibility_lattice_reduction_main (cyclic_list d n) := by
  induction n with
  | zero => simp [cyclic_list, valuation_compatibility_lattice_reduction_main]
  | succ n ih =>
    have h : cyclic_list d (n + 1) = cyclic_list d n ++ [mod_fin_order_weight_and_properties d n] := by simp [cyclic_list, List.range_succ]
    rw [valuation_compatibility_lattice_reduction_main, h, List.isChain_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    rcases n with _ | i
    · simp [cyclic_list] at hx
    · rw [cyclic_list_getLast] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      intro hxy
      have := congrArg Fin.val hxy
      rw [mod_fin_val, mod_fin_val] at this
      rcases mod_succ_cases (d + 2) i (by omega) with h1 | ⟨h1, h2⟩ <;> omega

private lemma cyclic_full_periods (d q : ℕ) :
    product_eval (cyclic_list d ((d + 2) * q)) = involution_of_finset (d := d + 2) Finset.univ ^ q := by
  induction q with
  | zero => simp [cyclic_list, product_eval]
  | succ q ih =>
    have h : cyclic_list d ((d + 2) * (q + 1)) = cyclic_list d ((d + 2) * q) ++ List.finRange (d + 2) := by
      rw [Nat.mul_succ, cyclic_list, List.range_add, List.map_append, ← cyclic_list, List.map_map]
      congr 1
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      conv_rhs => rw [← List.map_id (List.finRange (d + 2))]
      apply List.map_congr_left
      intro k _
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, mod_fin_val]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
    rw [h, list_prod_append, ih, pow_succ]
    simp [involution_of_finset]

private lemma cyclic_list_split_at (d j k : ℕ) (h : j < k) :
    ∃ epsilon_index, cyclic_list d k = cyclic_list d j ++ mod_fin_order_weight_and_properties d j :: epsilon_index := by
  obtain ⟨r, rfl⟩ : ∃ r, k = j + (r + 1) := ⟨k - j - 1, by omega⟩
  refine ⟨(List.range r).map fun i => mod_fin_order_weight_and_properties d (j + (i + 1)), ?_⟩
  simp [cyclic_list, List.range_add, List.range_succ_eq_map, Function.comp_def]

private lemma list_eq_map_or_has_mismatch {α : Type} (f : ℕ → α) (m : List α) :
    m = (List.range m.length).map f ∨ ∃ j e m', m = (List.range j).map f ++ e :: m' ∧ e ≠ f j := by
  induction m generalizing f with
  | nil => simp
  | cons a m ih =>
    by_cases ha : a = f 0
    · rcases ih (fun i => f (i + 1)) with h | ⟨j, e, m', h, he⟩
      · left
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, ← ha]
        exact congrArg (a :: ·) h
      · right
        refine ⟨j + 1, e, m', ?_, he⟩
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← ha, List.cons_append]
        exact congrArg (a :: ·) h
    · right
      exact ⟨0, a, m, by simp, ha⟩

private lemma split_list_product_decomposition {d : ℕ} (y : List (Fin d)) : ∀ x : List (Fin d), valuation_compatibility_lattice_reduction_main x → valuation_compatibility_lattice_reduction_main y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ valuation_compatibility_lattice_reduction_main (x₁ ++ y₂) ∧
      product_eval (x₁ ++ y₂) = product_eval x * product_eval y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [product_eval]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : valuation_compatibility_lattice_reduction_main y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : valuation_compatibility_lattice_reduction_main x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, list_prod_append, show a :: y = [a] ++ y from rfl, list_prod_append]
      simp only [product_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), gen_sq_eq_one, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [list_prod_append]⟩
      rw [valuation_compatibility_lattice_reduction_main, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v frame_derivative_formula kernel_nonzero
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at frame_derivative_formula
      subst frame_derivative_formula kernel_nonzero
      exact hl hu

private lemma triangle_inequality_step {d : ℕ} (j : ℕ) (e : Fin (d + 2)) (he : e ≠ mod_fin_order_weight_and_properties d j)
    (hr : ∀ a, (cyclic_list d j).getLast? = some a → e ≠ a) :
    borel_step (cyclic_list d j).getLast? (some (mod_fin_order_weight_and_properties d j)) + borel_step (some (mod_fin_order_weight_and_properties d j)) (some e) -
      borel_step (cyclic_list d j).getLast? (some e) = 1 := by
  have hlt := e.isLt
  rcases j with _ | i
  · have h0 : e.val ≠ 0 := fun h => he (Fin.ext (by simp [h, mod_fin_val]))
    simp only [cyclic_list, List.range_zero, List.map_nil, List.getLast?_nil, borel_step, mod_fin_val, Nat.zero_mod, int_sign_nat_sub]
    split_ifs <;> omega
  · rw [cyclic_list_getLast]
    have h1 : e.val ≠ i % (d + 2) := fun h => hr _ (cyclic_list_getLast d i) (Fin.ext (by simp [h, mod_fin_val]))
    have h2 : e.val ≠ (i + 1) % (d + 2) := fun h => he (Fin.ext (by simp [h, mod_fin_val]))
    have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
    simp only [borel_step, mod_fin_val, int_sign_nat_sub]
    rcases mod_succ_cases (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at h2 ⊢ <;>
      split_ifs <;> omega

private lemma boundary_triangle_identity {d : ℕ} (k : ℕ) (hk : k % (d + 2) ≠ 0) :
    borel_step (cyclic_list d k).getLast? (some (mod_fin_order_weight_and_properties d k)) + borel_step (some (mod_fin_order_weight_and_properties d k)) none -
      borel_step (cyclic_list d k).getLast? none = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by rcases k with _ | k <;> simp_all⟩
  rw [cyclic_list_getLast]
  have hi := Nat.mod_lt i (show 0 < d + 2 by omega)
  simp only [borel_step, mod_fin_val, int_sign_nat_sub]
  rcases mod_succ_cases (d + 2) i (by omega) with h | ⟨h, h'⟩ <;> rw [h] at hk ⊢ <;>
    split_ifs <;> omega

theorem main_order_theorem_order_weight_and_properties_2 : order_prop_4_order_weight_and_properties_2 := by
  intro hN hB d g h hh
  obtain ⟨p, ⟨hp, rfl⟩, -⟩ := hN (d + 2) g
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := hN (d + 2) h
  obtain ⟨-, -, -, -, neg_low_s⟩ := hB (d + 2)
  obtain ⟨n, hn⟩ : ∃ n, n = p.length + m.length + 1 := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  obtain ⟨x₁, x₂, y₂, hx, hlen, h_main_bound_4, hw⟩ := split_list_product_decomposition p (cyclic_list d ((d + 2) * n)) (cyclic_list_has_property d _) hp
  rw [← cyclic_full_periods, ← hw]
  have hN' : n ≤ (d + 2) * n := Nat.le_mul_of_pos_left n (by omega)
  have hl : x₁.length + x₂.length = (d + 2) * n := by
    have := congrArg List.length hx
    simp [cyclic_list] at this
    omega
  have hk : x₁ = cyclic_list d x₁.length := by
    have := congrArg (List.take x₁.length) hx
    rw [List.take_left] at this
    conv_lhs => rw [← this]
    rw [cyclic_list, ← List.map_take, List.take_range, min_eq_left (by omega)]
    rfl
  rcases list_eq_map_or_has_mismatch (fun k => mod_fin_order_weight_and_properties d k) m with hA | ⟨j, e, m', hm', he⟩
  · obtain ⟨k, final_assembly_result⟩ : ∃ k, m.length = k := ⟨_, rfl⟩
    change m = cyclic_list d m.length at hA
    rw [final_assembly_result] at hA
    subst hA
    have exists_compatible_beta : (cyclic_list d k).length = k := by simp [cyclic_list]
    by_cases hdvd : (d + 2) ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      exact absurd (by rw [cyclic_full_periods]; exact Subgroup.npow_mem_zpowers _ q) hh
    · obtain ⟨epsilon_index, h_prod_bound⟩ := cyclic_list_split_at d k x₁.length (by omega)
      have hsplit : x₁ ++ y₂ = cyclic_list d k ++ mod_fin_order_weight_and_properties d k :: (epsilon_index ++ y₂) := by
        rw [hk, h_prod_bound]; simp
      have derivation_matrix_from_linear_polynomials := neg_low_s (cyclic_list d k) (mod_fin_order_weight_and_properties d k :: (epsilon_index ++ y₂)) [] (hsplit ▸ h_main_bound_4) (by simpa using hm)
        (by simp)
      rw [List.append_nil] at derivation_matrix_from_linear_polynomials
      rw [hsplit, derivation_matrix_from_linear_polynomials]
      exact boundary_triangle_identity _ (fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0))
  · change m = cyclic_list d j ++ e :: m' at hm'
    have hj : j < x₁.length := by
      have := congrArg List.length hm'
      simp [cyclic_list] at this
      omega
    obtain ⟨epsilon_index, h_prod_bound⟩ := cyclic_list_split_at d j x₁.length hj
    have hsplit : x₁ ++ y₂ = cyclic_list d j ++ mod_fin_order_weight_and_properties d j :: (epsilon_index ++ y₂) := by
      rw [hk, h_prod_bound]; simp
    have hr : ∀ a, (cyclic_list d j).getLast? = some a → e ≠ a := by
      intro a ha h_remainder_10
      have := (List.isChain_append.1 (hm' ▸ hm : valuation_compatibility_lattice_reduction_main (cyclic_list d j ++ e :: m'))).2.2 a ha e (by simp)
      exact this h_remainder_10.symm
    rw [hsplit, hm', neg_low_s _ _ _ (hsplit ▸ h_main_bound_4) (hm' ▸ hm) (by
      intro a ha; simp only [List.head?_cons, Option.some.injEq] at ha ⊢; rw [← ha]; exact fun h => he (Option.some.inj h))]
    exact triangle_inequality_step j e he hr

end bounded_height_framework.height_bound_conjectures_2.Order
