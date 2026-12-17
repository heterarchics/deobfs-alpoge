import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace main_result_positivity

theorem zero_valuation_int_part_algebraic_laws : valuation_int_part (0 : Γ) = 0 := by simp [valuation_int_part]

theorem valuation_of_lex_decomposition (u : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [valuation_int_part]

theorem one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, valuation_of_lex_decomposition]; simp

theorem second_component_multiplicative (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, valuation_of_lex_decomposition, valuation_of_lex_decomposition, valuation_of_lex_decomposition, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem log_valuation_inv (x : Γ) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_valuation_int_part_algebraic_laws]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, valuation_of_lex_decomposition, valuation_of_lex_decomposition, toAdd_inv]
  simp only [ofLex_neg, Prod.snd_neg]

theorem central_idempotent_mul {x y : Γ} (hx : 0 ≤ valuation_int_part x) (hy : 0 ≤ valuation_int_part y) : 0 ≤ valuation_int_part (x * y) := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [zero_valuation_int_part_algebraic_laws]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [zero_valuation_int_part_algebraic_laws]
  rw [second_component_multiplicative _ _ h1 h2]; omega

theorem mul_zero_valuation_int_part_algebraic_laws {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x * y) = 0 := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [zero_valuation_int_part_algebraic_laws]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [zero_valuation_int_part_algebraic_laws]
  rw [second_component_multiplicative _ _ h1 h2]; omega

theorem div_nonneg_2 {x y : Γ} (hx : 0 ≤ valuation_int_part x) (hy : valuation_int_part y = 0) : 0 ≤ valuation_int_part (x / y) := by
  rw [div_eq_mul_inv]; exact central_idempotent_mul hx (by rw [log_valuation_inv, hy]; simp)

theorem Z_div {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact mul_zero_valuation_int_part_algebraic_laws hx (by rw [log_valuation_inv, hy]; simp)

theorem valuation_nonneg_pow_valuation_int_part_algebraic_laws {x : Γ} (hx : 0 ≤ valuation_int_part x) (n : ℕ) : 0 ≤ valuation_int_part (x ^ n) := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n ih => rw [pow_succ]; exact central_idempotent_mul ih hx

theorem Z_pow {x : Γ} (hx : valuation_int_part x = 0) (n : ℕ) : valuation_int_part (x ^ n) = 0 := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n ih => rw [pow_succ]; exact mul_zero_valuation_int_part_algebraic_laws ih hx

theorem valuation_nonneg_max_valuation_int_part_algebraic_laws {x y : Γ} (hx : 0 ≤ valuation_int_part x) (hy : 0 ≤ valuation_int_part y) : 0 ≤ valuation_int_part (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem Z_max {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem valuation_nonneg_finset_sup_valuation_int_part_algebraic_laws {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ valuation_int_part (f i)) :
    0 ≤ valuation_int_part (s.sup f) :=
  Finset.sup_induction (p := fun γ => 0 ≤ valuation_int_part γ) (by show 0 ≤ valuation_int_part 0; rw [zero_valuation_int_part_algebraic_laws])
    (fun _ h1 _ h2 => valuation_nonneg_max_valuation_int_part_algebraic_laws h1 h2) (fun i _ => h i)

theorem Z_finset_sup {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, valuation_int_part (f i) = 0) :
    valuation_int_part (s.sup f) = 0 :=
  Finset.sup_induction (p := fun γ => valuation_int_part γ = 0) (by show valuation_int_part 0 = 0; rw [zero_valuation_int_part_algebraic_laws])
    (fun _ h1 _ h2 => Z_max h1 h2) (fun i _ => h i)

theorem valuation_zero_implies_nonneg {x : Γ} (h : valuation_int_part x = 0) : 0 ≤ valuation_int_part x := h.ge


section alg
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (g : F) : Prop := g ∈ R ∧ g⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem unit_group_mul {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem unit_group_inv {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem unit_group_div {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact unit_group_mul hx (unit_group_inv hy)

theorem unit_group_pow {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem unit_group_neg {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem unit_group_algebra_map (c : K) : U R (algebraMap K F c) :=
  ⟨R.algebraMap_mem c, by rw [← map_inv₀]; exact R.algebraMap_mem _⟩

theorem unit_group_two : U R (2 : F) := by
  have := unit_group_algebra_map (R := R) (2 : K); rwa [map_ofNat] at this

theorem four_mem_subalgebra : (4 : F) ∈ R := by
  have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this

theorem div_mem_of_mem_and_unit {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem unit_implies_mem {x : F} (hx : U R x) : x ∈ R := hx.1

theorem det_mem_of_entries_mem (M : Matrix (Fin 3) (Fin 3) F) (h : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_fin_three]
  apply_rules (maxDepth := 400) [sub_mem, add_mem, mul_mem]

variable (D : Derivation K F F) (δ : F → F) (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R)
include hD

theorem mem_of_entries_mem {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (i j : Fin 4) : pairwise_wronskian D b i j ∈ R :=
  sub_mem (mul_mem (hb i) (hD _ (hb j))) (mul_mem (hb j) (hD _ (hb i)))

include hδ

theorem subalgebra_closure {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (k : Fin 4) : scaled_cross_difference D δ b k ∈ R := by
  unfold scaled_cross_difference three_by_three_determinant_minor
  refine mul_mem four_mem_subalgebra (det_mem_of_entries_mem _ fun i j => ?_)
  simp only [Matrix.of_apply]
  fin_cases j
  · simpa using hb _
  · simpa using hD _ (hb _)
  · simpa using hδ _ (hb _)

theorem mem_of_unit_entries_valuation_int_part_algebraic_laws_2 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (diff_eighth_powers b)) : def_valuation_family_main_theorem_3 D δ b ∈ R := by
  unfold def_valuation_family_main_theorem_3 lam symbol
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  apply_rules (maxDepth := 400)
    [mul_mem, sub_mem, div_mem_of_mem_and_unit, mem_of_entries_mem, hD, hδ, unit_implies_mem, unit_group_mul, unit_group_div, unit_group_pow, unit_group_two]

theorem mem_of_unit_entries_valuation_int_part_algebraic_laws_3 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : def_valuation_family_main_theorem_4 D δ b ∈ R := by
  unfold def_valuation_family_main_theorem_4
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, scaled_cross_difference D δ b k ∈ R := subalgebra_closure D δ hD hδ hm
  have intertwining_structured_decomposition_partition_3 : ∀ i j, pairwise_wronskian D b i j ∈ R := mem_of_entries_mem D hD hm
  apply_rules (maxDepth := 400) [hmi, intertwining_structured_decomposition_partition_3, mul_mem, add_mem, pow_mem, div_mem_of_mem_and_unit, unit_group_pow]

theorem mem_of_unit_entries_valuation_int_part_algebraic_laws_4 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : def_valuation_family_main_theorem_5 D δ b ∈ R := by
  unfold def_valuation_family_main_theorem_5 diff_eighth_powers
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, scaled_cross_difference D δ b k ∈ R := subalgebra_closure D δ hD hδ hm
  have intertwining_structured_decomposition_partition_3 : ∀ i j, pairwise_wronskian D b i j ∈ R := mem_of_entries_mem D hD hm
  apply_rules (maxDepth := 400) [hmi, intertwining_structured_decomposition_partition_3, mul_mem, add_mem, sub_mem, pow_mem, div_mem_of_mem_and_unit, unit_group_pow]

end alg


section val
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ)
  (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g))

theorem four_is_unit : U R (4 : F) := by
  have := unit_group_algebra_map (R := R) (4 : K); rwa [map_ofNat] at this

include hw

theorem of_unit_g_is_zero {g : F} (hg : U R g) : valuation_int_part (w g) = 0 := by
  have h1 := hw g hg.1
  have h2 := hw _ hg.2
  rw [map_inv₀, log_valuation_inv] at h2
  omega

theorem of_is_zero_2 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : valuation_int_part (norm_sup w b) = 0 :=
  Z_finset_sup _ _ fun i => of_unit_g_is_zero w hw (hb i)

theorem of_is_zero {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : valuation_int_part (term_qmmesj w b) = 0 :=
  Z_div (Z_max (of_unit_g_is_zero w hw (hb 0)) (of_unit_g_is_zero w hw (hb 1))) (of_is_zero_2 w hw hb)

theorem of_is_zero_3 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (diff_eighth_powers b)) : valuation_int_part (term_ajacic w b) = 0 :=
  Z_div (of_unit_g_is_zero w hw hbe) (Z_pow (of_is_zero_2 w hw hb) 8)

include hD

theorem of_nonneg_2 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ valuation_int_part (pair_sup D w b) :=
  div_nonneg_2 (valuation_nonneg_finset_sup_valuation_int_part_algebraic_laws _ _ fun _ => hw _ (mem_of_entries_mem D hD (fun i => (hb i).1) _ _)) (Z_pow (of_is_zero_2 w hw hb) 2)

theorem of_nonneg_x {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ valuation_int_part (cross_pair_norm D w b) :=
  div_nonneg_2 (valuation_nonneg_max_valuation_int_part_algebraic_laws (hw _ (mem_of_entries_mem D hD (fun i => (hb i).1) _ _))
    (hw _ (mem_of_entries_mem D hD (fun i => (hb i).1) _ _))) (Z_pow (of_is_zero_2 w hw hb) 2)

theorem of_nonneg_valuation_int_part_algebraic_laws {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ valuation_int_part (def_valuation_family_main_theorem_6 D w b) :=
  div_nonneg_2 (hw _ (mem_of_entries_mem D hD (fun i => (hb i).1) _ _)) (Z_pow (of_is_zero_2 w hw hb) 2)

include hδ

theorem componentwise_valuation_nonneg_k {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k : Fin 4) : 0 ≤ valuation_int_part (extended_model D w δ b k) :=
  div_nonneg_2 (hw _ (subalgebra_closure D δ hD hδ (fun i => (hb i).1) k)) (Z_pow (of_is_zero_2 w hw hb) 3)

theorem valuation_nonneg_of_aggregate_b {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ valuation_int_part (def_valuation_family_main_theorem_8 D w δ b) :=
  valuation_nonneg_finset_sup_valuation_int_part_algebraic_laws _ _ fun k => componentwise_valuation_nonneg_k D δ w hD hδ hw hb k

theorem valuation_nonneg_of_aggregate_b_extra {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (diff_eighth_powers b)) :
    0 ≤ valuation_int_part (def_valuation_family_main_theorem_10 D w δ b) := by
  unfold def_valuation_family_main_theorem_10 term_hjnnub
  have hn := of_nonneg_x D w hD hw hb
  have he := of_nonneg_2 D w hD hw hb
  have hm := of_is_zero w hw hb
  have hnb := of_is_zero_3 w hw hb hbe
  refine valuation_nonneg_max_valuation_int_part_algebraic_laws (valuation_nonneg_max_valuation_int_part_algebraic_laws (valuation_nonneg_pow_valuation_int_part_algebraic_laws (central_idempotent_mul hn he) 2) (div_nonneg_2 (central_idempotent_mul (valuation_nonneg_pow_valuation_int_part_algebraic_laws he 4) (valuation_nonneg_pow_valuation_int_part_algebraic_laws (valuation_zero_implies_nonneg hnb) 2))
    (mul_zero_valuation_int_part_algebraic_laws (Z_pow hm 4) (Z_max hnb (mul_zero_valuation_int_part_algebraic_laws (of_unit_g_is_zero w hw four_is_unit) (Z_pow hm 8)))))) ?_
  split_ifs
  · exact valuation_nonneg_pow_valuation_int_part_algebraic_laws (hw _ (mem_of_unit_entries_valuation_int_part_algebraic_laws_2 D δ hD hδ hb hbe)) 2
  · rw [zero_valuation_int_part_algebraic_laws]

theorem valuation_nonneg_of_aggregate_b_alt {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ valuation_int_part (Le_one_valuation_le_one D w δ b) := by
  unfold Le_one_valuation_le_one
  refine central_idempotent_mul (valuation_zero_implies_nonneg (of_is_zero_2 w hw hb)) ?_
  have hb' : ∀ i, U R (![b 0, b 2, b 1, b 3] i) := by
    intro i; fin_cases i <;> simp <;> exact hb _
  split_ifs
  · exact hw _ (mem_of_unit_entries_valuation_int_part_algebraic_laws_3 D δ hD hδ hb)
  · exact hw _ (mem_of_unit_entries_valuation_int_part_algebraic_laws_4 D δ hD hδ hb)
  · exact hw _ (mem_of_unit_entries_valuation_int_part_algebraic_laws_4 D δ hD hδ hb')

omit hD hδ hw in
theorem ring_membership_of_transformed_component {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k i : Fin 4) : U R (four_permutations k b i) := by
  fin_cases k <;> fin_cases i <;> simp [four_permutations, swap_last_two] <;> exact hb _

theorem valuation_nonneg_of_aggregate_b_alt2 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ valuation_int_part (sup_of_transformed_values D w δ b) :=
  valuation_nonneg_finset_sup_valuation_int_part_algebraic_laws _ _ fun k => valuation_nonneg_of_aggregate_b_alt D δ w hD hδ hw (ring_membership_of_transformed_component hb k)

theorem valuation_nonneg_of_aggregate_b_alt3 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ valuation_int_part (conditional_bound_or_sup D w δ b) := by
  unfold conditional_bound_or_sup
  split_ifs
  · exact central_idempotent_mul (of_nonneg_x D w hD hw hb) (of_nonneg_2 D w hD hw hb)
  · exact valuation_nonneg_of_aggregate_b_alt2 D δ w hD hδ hw hb

end val

section sigma_type_weight_level_sets
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}

theorem ring_membership_of_combined_element {a : Fin 4 → F} {ζ : F} (ha : ∀ i, U R (a i)) (hζ : U R ζ) (q : Fin 3 × Bool)
    (i : Fin 4) : U R (permuted_b a ζ q i) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two] <;>
    first | exact ha _ | exact unit_group_mul hζ (ha _)

theorem ring_membership_of_transformed_combined (D : Derivation K F F) {a : Fin 4 → F} {ζ : F} (hA : ∀ g ∈ le_base D a, U R g)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : U R (diff_eighth_powers (permuted_b a ζ q)) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, diff_eighth_powers, mul_pow, hζ] <;>
    first | exact hA _ ⟨_, _, Or.inr (Or.inr (Or.inl rfl))⟩ | exact hA _ ⟨_, _, Or.inr (Or.inl rfl)⟩

end sigma_type_weight_level_sets

end main_result_positivity

theorem main_result_positivity : choice_nonneg_valuation := by
  intro K F _ _ _ _ _ D S a z X hz _ d B hB h_generic
  obtain ⟨R, h_subalgebra_le, hR⟩ := h_generic
  have hD : ∀ g ∈ R, D g ∈ R := fun g hg => (hR g hg).1
  have hδ : ∀ g ∈ R, S.δ d g ∈ R := fun g hg => (hR g hg).2.1
  have hw : ∀ g ∈ R, 0 ≤ valuation_int_part (S.w d g) := fun g hg => (hR g hg).2.2
  have hA : ∀ g ∈ le_base D a, main_result_positivity.U R g := fun g hg => h_subalgebra_le g (hB hg)
  have ha : ∀ i, main_result_positivity.U R (a i) := fun i => hA _ ⟨i, i, Or.inl rfl⟩
  have hζ : main_result_positivity.U R (algebraMap K F z) := main_result_positivity.unit_group_algebra_map z
  have z_pow_eight_eq_neg_one : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hc := main_result_positivity.ring_membership_of_combined_element ha hζ
  have hcb := main_result_positivity.ring_membership_of_transformed_combined D hA z_pow_eight_eq_neg_one
  refine ⟨?_, ?_, fun g hg => main_result_positivity.of_unit_g_is_zero (S.w d) hw (hA g hg)⟩
  · unfold case_split_max_value
    split_ifs with h1 h2
    · exact main_result_positivity.valuation_nonneg_of_aggregate_b_extra D _ _ hD hδ hw (hc _) (hcb _)
    · exact main_result_positivity.valuation_nonneg_pow_valuation_int_part_algebraic_laws (main_result_positivity.valuation_nonneg_max_valuation_int_part_algebraic_laws
        (main_result_positivity.central_idempotent_mul (main_result_positivity.of_nonneg_valuation_int_part_algebraic_laws D _ hD hw (hc _))
          (main_result_positivity.of_nonneg_2 D _ hD hw ha))
        (main_result_positivity.valuation_nonneg_pow_valuation_int_part_algebraic_laws (main_result_positivity.componentwise_valuation_nonneg_k D _ _ hD hδ hw (hc _) 2) 2)) 2
    · exact main_result_positivity.valuation_nonneg_pow_valuation_int_part_algebraic_laws (main_result_positivity.valuation_nonneg_max_valuation_int_part_algebraic_laws (main_result_positivity.of_nonneg_2 D _ hD hw ha)
        (main_result_positivity.valuation_nonneg_of_aggregate_b D _ _ hD hδ hw ha)) 4
  · unfold case_split_companion_value
    split_ifs with h1 h2
    · exact main_result_positivity.valuation_nonneg_of_aggregate_b_alt3 D _ _ hD hδ hw (hc _)
    · exact main_result_positivity.valuation_nonneg_of_aggregate_b_alt2 D _ _ hD hδ hw (hc _)
    · exact main_result_positivity.valuation_nonneg_of_aggregate_b_alt2 D _ _ hD hδ hw ha

end bounded_height_framework.valuation_family_main_theorem
