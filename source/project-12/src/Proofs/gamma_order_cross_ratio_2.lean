import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField


namespace valuation_core_properties


def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_mk_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (log_cubed_bound x) (-valuation_int_part x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, log_cubed_bound, valuation_int_part, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem gamma_surj_mk {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, eq_mk_of_ne_zero hx⟩

theorem real_part_mk (r : ℝ) (n : ℤ) : log_cubed_bound (mk r n) = r := by
  simp [log_cubed_bound, mk]

theorem int_part_mk (r : ℝ) (n : ℤ) : valuation_int_part (mk r n) = -n := by
  simp [valuation_int_part, mk]

theorem mk_nonzero (r : ℝ) (n : ℤ) : mk r n ≠ 0 := WithZero.coe_ne_zero

theorem mk_le_mk_iff_gamma_order_cross_ratio {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem mk_lt_mk_iff_gamma_order_cross_ratio {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem gamma_mk_mul_gamma_ordered_group_construction (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem gamma_one_eq_mk_zero_zero : (1 : Γ) = mk 0 0 := rfl

theorem valuation_log_additive {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨r, n, rfl⟩ := gamma_surj_mk hx
  obtain ⟨r', n', rfl⟩ := gamma_surj_mk hy
  rw [gamma_mk_mul_gamma_ordered_group_construction]
  refine ⟨by simp [real_part_mk], ?_⟩
  simp only [int_part_mk]
  ring

theorem gamma_lt_via_norm {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ log_cubed_bound x < log_cubed_bound y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := gamma_surj_mk hx
    obtain ⟨r', n', rfl⟩ := gamma_surj_mk hy
    simp only [real_part_mk] at h
    exact mk_lt_mk_iff_gamma_order_cross_ratio.mpr (Or.inl h)

theorem le_one_iff_when_fst_zero {x : Γ} (hx : x ≠ 0) (h : log_cubed_bound x = 0) : x ≤ 1 ↔ 0 ≤ valuation_int_part x := by
  obtain ⟨r, n, rfl⟩ := gamma_surj_mk hx
  simp only [real_part_mk] at h
  subst h
  rw [gamma_one_eq_mk_zero_zero, mk_le_mk_iff_gamma_order_cross_ratio, int_part_mk]
  simp only [lt_irrefl, false_or, true_and]
  omega



structure mirror_pair_structure {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K) : Prop where
  valuation_component_zero_or_eight : z ^ 8 = -1
  constrained_kernel_image_submodule : sub_equiv_inductive D a
  max_valuation_uniform_2 : max_valuation_uniform K a
  place : theory_with_continuous_lub K u
  reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1
  del : ∀ g, u (δ g) ≤ u g
  valuation_bound_13 : ∀ g ∈ closure_set D δ a (algebraMap K F z), valuation_int_part (w g) = valuation_int_part (u g) ∧ (w g ≤ 1 → u g ≤ 1)

def extended_valuation_family {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (b : Fin 4 → F) : Prop :=
  ∃ i k, b = four_permutations k (flat_case_split ζ i a)

def valuation_agreement {F : Type} [Field F] (w u : Valuation F Γ) (g : F) : Prop :=
  valuation_int_part (w g) = valuation_int_part (u g) ∧ (u g ≤ 1 → 0 ≤ valuation_int_part (w g))

theorem prod_eq_zero_implies_factor_zero {F : Type} [Field F] (L : List F) (e : Fin L.length → ℤ)
    (h : ∏ i, L.get i ^ e i = 0) : ∃ i, L.get i = 0 ∧ e i ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
  refine ⟨i, ?_, ?_⟩
  · by_contra kernel_nonzero_3
    exact zpow_ne_zero _ kernel_nonzero_3 hi
  · intro he
    rw [he, zpow_zero] at hi
    exact one_ne_zero hi

theorem single_exponent_product_recovers_element {F : Type} [Field F] (L : List F) (i : Fin L.length) :
    ∏ j, L.get j ^ (Pi.single i (1 : ℤ) : Fin L.length → ℤ) j = L.get i := by
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

theorem valuation_ring_closure_properties {F : Type} [Field F] (L : List F) :
    (∀ x ∈ L, x ∈ bounded_integer_span_derivation_valuation_complex 1 L) ∧ (1 : F) ∈ bounded_integer_span_derivation_valuation_complex 0 L ∧
    (∀ (N M : ℕ) (g h : F), g ∈ bounded_integer_span_derivation_valuation_complex N L → h ∈ bounded_integer_span_derivation_valuation_complex M L → g * h ∈ bounded_integer_span_derivation_valuation_complex (N + M) L) ∧
    (∀ (N : ℕ) (g : F), g ∈ bounded_integer_span_derivation_valuation_complex N L → g⁻¹ ∈ bounded_integer_span_derivation_valuation_complex N L) ∧
    (∀ (N M : ℕ) (g : F), N ≤ M → g ∈ bounded_integer_span_derivation_valuation_complex N L → g ∈ bounded_integer_span_derivation_valuation_complex M L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    refine ⟨Pi.single i 1, fun j => ?_, (single_exponent_product_recovers_element L i).symm⟩
    by_cases hj : j = i <;> simp [hj]
  · exact ⟨0, fun i => by simp, by simp⟩
  · rintro N M g h ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    by_cases h0 : (∏ i, L.get i ^ e i) * ∏ i, L.get i ^ f i = 0
    · rw [h0]
      have hex : ∃ i, L.get i = 0 ∧ (e i ≠ 0 ∨ f i ≠ 0) := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · obtain ⟨i, hi, explicit_5x5_matrix⟩ := prod_eq_zero_implies_factor_zero L e h1
          exact ⟨i, hi, Or.inl explicit_5x5_matrix⟩
        · obtain ⟨i, hi, explicit_5x5_matrix⟩ := prod_eq_zero_implies_factor_zero L f h1
          exact ⟨i, hi, Or.inr explicit_5x5_matrix⟩
      obtain ⟨i, hi, explicit_5x5_matrix⟩ := hex
      have h1 : (1 : ℤ) ≤ ((N + M : ℕ) : ℤ) := by
        have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        push_cast
        rcases explicit_5x5_matrix with explicit_5x5_matrix | explicit_5x5_matrix
        · have := he i
          have := Int.one_le_abs explicit_5x5_matrix
          linarith
        · have := hf i
          have := Int.one_le_abs explicit_5x5_matrix
          linarith
      refine ⟨Pi.single i 1, fun j => le_trans ?_ h1, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · rw [single_exponent_product_recovers_element, hi]
    · refine ⟨e + f, fun i => ?_, ?_⟩
      · calc |(e + f) i| ≤ |e i| + |f i| := abs_add_le _ _
          _ ≤ N + M := add_le_add (he i) (hf i)
          _ = ((N + M : ℕ) : ℤ) := by push_cast; ring
      · rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply]
        by_cases hi : L.get i = 0
        · have he0 : e i = 0 := by
            by_contra kernel_nonzero_3
            apply h0
            exact mul_eq_zero.mpr
              (Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ kernel_nonzero_3])))
          have rational_in_zmultiples_implies_zero : f i = 0 := by
            by_contra kernel_nonzero_3
            apply h0
            exact mul_eq_zero.mpr
              (Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ kernel_nonzero_3])))
          rw [he0, rational_in_zmultiples_implies_zero]
          simp
        · exact (zpow_add₀ hi _ _).symm
  · rintro N g ⟨e, he, rfl⟩
    refine ⟨-e, fun i => by simpa using he i, ?_⟩
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, zpow_neg]
  · rintro N M g hNM ⟨e, he, rfl⟩
    exact ⟨e, fun i => (he i).trans (by exact_mod_cast hNM), rfl⟩

theorem perm_action_on_fin4 {F : Type} [Field F] (k : Fin 4) :
    ∃ π : Equiv.Perm (Fin 4), ∀ (x : Fin 4 → F) j, four_permutations k x j = x (π j) := by
  fin_cases k
  · exact ⟨1, fun x j => by fin_cases j <;> simp [four_permutations]⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun x j => by
      fin_cases j <;> simp [four_permutations, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun x j => by
      fin_cases j <;> simp [four_permutations, swap_last_two, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, fun x j => by
      fin_cases j <;> simp [four_permutations, Equiv.swap_apply_def]⟩

theorem scaled_perm_decomposition {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, flat_case_split ζ i a j = ζ ^ e j * a (σ j) := by
  fin_cases i
  · exact ⟨1, fun _ => 0, fun j => by fin_cases j <;> simp [flat_case_split]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 0, fun j => by
      fin_cases j <;> simp [flat_case_split, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 1 3, ![0, 1, 0, 1], fun j => by
      fin_cases j <;> simp [flat_case_split, Equiv.swap_apply_def]⟩

theorem perm_composition_closure {F : Type} [Field F] (k k' : Fin 4) (x : Fin 4 → F) :
    ∃ k'', four_permutations k (four_permutations k' x) = four_permutations k'' x := by
  fin_cases k <;> fin_cases k' <;>
  first
  | (refine ⟨0, ?_⟩; funext j; fin_cases j <;> simp [four_permutations, swap_last_two] <;> done)
  | (refine ⟨1, ?_⟩; funext j; fin_cases j <;> simp [four_permutations, swap_last_two] <;> done)
  | (refine ⟨2, ?_⟩; funext j; fin_cases j <;> simp [four_permutations, swap_last_two] <;> done)
  | (refine ⟨3, ?_⟩; funext j; fin_cases j <;> simp [four_permutations, swap_last_two] <;> done)

theorem perm_preserves_eighth_power_sum_gamma_mk_commutator_bounds {F : Type} [Field F] (k : Fin 4) (x : Fin 4 → F)
    (h : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) :
    four_permutations k x 0 ^ 8 + four_permutations k x 3 ^ 8 = four_permutations k x 1 ^ 8 + four_permutations k x 2 ^ 8 := by
  fin_cases k <;> simp [four_permutations, swap_last_two] <;>
    first | linear_combination h | linear_combination -h

theorem scaled_perm_preserves_eighth_power_sum {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (hz : ζ ^ 8 = -1) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    flat_case_split ζ i a 0 ^ 8 + flat_case_split ζ i a 3 ^ 8 = flat_case_split ζ i a 1 ^ 8 + flat_case_split ζ i a 2 ^ 8 := by
  fin_cases i <;> simp [flat_case_split]
  · linear_combination h
  · linear_combination h
  · linear_combination h + (a 1 ^ 8 - a 3 ^ 8) * hz

theorem equivalence_class_properties {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) :
    extended_valuation_family a ζ a ∧ (∀ q, extended_valuation_family a ζ (permuted_b a ζ q)) ∧ (∀ b k, extended_valuation_family a ζ b → extended_valuation_family a ζ (four_permutations k b)) ∧
    (∀ b, extended_valuation_family a ζ b → ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, b j = ζ ^ e j * a (σ j)) ∧
    (ζ ^ 8 = -1 → a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → ∀ b, extended_valuation_family a ζ b →
      b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) := by
  refine ⟨⟨0, 0, by funext j; fin_cases j <;> simp [four_permutations, flat_case_split]⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    cases s
    · exact ⟨i, 0, by simp [permuted_b, conditional_swap, four_permutations]⟩
    · exact ⟨i, 2, by simp [permuted_b, conditional_swap, four_permutations]⟩
  · rintro b k ⟨i, k', rfl⟩
    obtain ⟨k'', h⟩ := perm_composition_closure k k' (flat_case_split ζ i a)
    exact ⟨i, k'', h⟩
  · rintro b ⟨i, k, rfl⟩
    obtain ⟨π, hπ⟩ := perm_action_on_fin4 (F := F) k
    obtain ⟨σ, e, he⟩ := scaled_perm_decomposition a ζ i
    exact ⟨σ * π, e ∘ π, fun j => by rw [hπ, he]; rfl⟩
  · rintro hz ha b ⟨i, k, rfl⟩
    exact perm_preserves_eighth_power_sum_gamma_mk_commutator_bounds k _ (scaled_perm_preserves_eighth_power_sum a ζ i hz ha)

theorem derivation_valuation_ring_closure {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ test_list D δ a ζ ∧ (∀ j, a j ∈ test_list D δ a ζ) ∧ (∀ p q, pairwise_wronskian D a p q ∈ test_list D δ a ζ) ∧
    ∀ b, extended_valuation_family a ζ b → diff_eighth_powers b ∈ test_list D δ a ζ ∧ def_valuation_family_main_theorem_3 D δ b ∈ test_list D δ a ζ ∧
      def_valuation_family_main_theorem_4 D δ b ∈ test_list D δ a ζ ∧ def_valuation_family_main_theorem_5 D δ b ∈ test_list D δ a ζ ∧
      def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3] ∈ test_list D δ a ζ ∧ ∀ m, scaled_cross_difference D δ b m ∈ test_list D δ a ζ := by
  refine ⟨by simp [test_list], fun j => ?_, fun p q => ?_, fun b hb => ?_⟩
  · simp only [test_list, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  · simp only [test_list, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨p, List.mem_finRange p, q, rfl⟩)
  · obtain ⟨i, k, rfl⟩ := hb
    simp only [test_list, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ <;>
      exact Or.inr ⟨i, List.mem_finRange i, k, List.mem_finRange k, by simp⟩

theorem derivation_commutator_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (i j : Fin 4)
    (hij : u (b j) ≤ u (b i)) : u (pairwise_wronskian D b i j) ≤ u (b i) ^ 2 := by
  by_cases hi : b i = 0
  · have hj : b j = 0 := by
      rw [hi, Valuation.map_zero] at hij
      exact (Valuation.zero_iff u).mp (le_antisymm hij zero_le)
    simp [pairwise_wronskian, hi, hj]
  · obtain ⟨q, hq⟩ : ∃ q, b j = q * b i := ⟨b j / b i, (div_mul_cancel₀ _ hi).symm⟩
    have hui : u (b i) ≠ 0 := (Valuation.ne_zero_iff u).mpr hi
    have integral_valued_implies_bounded_denominator : u q ≤ 1 := by
      have h1 : u q * u (b i) ≤ u (b i) := by rw [← Valuation.map_mul, ← hq]; exact hij
      calc u q = u q * u (b i) * (u (b i))⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hui, mul_one]
        _ ≤ u (b i) * (u (b i))⁻¹ := mul_le_mul' h1 le_rfl
        _ = 1 := mul_inv_cancel₀ hui
    have intertwining_structured_decomposition_partition_3 : pairwise_wronskian D b i j = b i ^ 2 * D q := by
      simp only [pairwise_wronskian, hq, Derivation.leibniz, smul_eq_mul]
      ring
    rw [intertwining_structured_decomposition_partition_3, Valuation.map_mul, Valuation.map_pow]
    calc u (b i) ^ 2 * u (D q) ≤ u (b i) ^ 2 * 1 := mul_le_mul' le_rfl (reg q integral_valued_implies_bounded_denominator)
      _ = u (b i) ^ 2 := mul_one _

theorem derivation_commutator_uniform_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    (hb : ∀ j, u (b j) ≤ μ) (i j : Fin 4) : u (pairwise_wronskian D b i j) ≤ μ ^ 2 := by
  rcases le_total (u (b j)) (u (b i)) with h | h
  · exact (derivation_commutator_valuation_bound D u b reg i j h).trans (pow_le_pow_left' (hb i) 2)
  · have hs : pairwise_wronskian D b i j = -pairwise_wronskian D b j i := by simp only [pairwise_wronskian]; ring
    rw [hs, Valuation.map_neg]
    exact (derivation_commutator_valuation_bound D u b reg j i h).trans               (pow_le_pow_left' (hb j) 2)

theorem triple_commutator_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b c : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D b c k = c (k.succAbove 2) * pairwise_wronskian D b (k.succAbove 0) (k.succAbove 1)
      - c (k.succAbove 1) * pairwise_wronskian D b (k.succAbove 0) (k.succAbove 2)
      + c (k.succAbove 0) * pairwise_wronskian D b (k.succAbove 1) (k.succAbove 2) := by
  simp only [three_by_three_determinant_minor, Matrix.det_fin_three, pairwise_wronskian, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem valuation_bounds_triple_commutator {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (hb : ∀ j, u (b j) ≤ μ) :
    (∀ i j, u (pairwise_wronskian D b i j) ≤ μ ^ 2) ∧ (∀ k, u (three_by_three_determinant_minor D b (δ ∘ b) k) ≤ μ ^ 3) ∧
    u (diff_eighth_powers b) ≤ μ ^ 8 := by
  have intertwining_structured_decomposition_partition_3 := derivation_commutator_uniform_bound D u b μ reg hb
  refine ⟨intertwining_structured_decomposition_partition_3, fun k => ?_, ?_⟩
  · have ht : ∀ r p q, u (δ (b r) * pairwise_wronskian D b p q) ≤ μ ^ 3 := by
      intro r p q
      rw [Valuation.map_mul]
      calc u (δ (b r)) * u (pairwise_wronskian D b p q) ≤ μ * μ ^ 2 :=
            mul_le_mul' ((del _).trans (hb r)) (intertwining_structured_decomposition_partition_3 p q)
        _ = μ ^ 3 := (pow_succ' μ 2).symm
    rw [triple_commutator_expansion]
    simp only [Function.comp_apply]
    exact Valuation.map_add_le u (Valuation.map_sub_le u (ht _ _ _) (ht _ _ _)) (ht _ _ _)
  · simp only [diff_eighth_powers]
    refine Valuation.map_sub_le u ?_ ?_ <;> rw [Valuation.map_pow] <;>
      exact pow_le_pow_left' (hb _) 8

theorem division_valuation_bound {F : Type} [Field F] (u : Valuation F Γ) {x c n : F} (hc : c ≠ 0)
    (hx : x * c = n) (hn : u n ≤ u c) : u x ≤ 1 := by
  have hpos : 0 < u c := zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hc)
  refine le_of_mul_le_mul_right (a := u c) ?_ hpos
  rw [← Valuation.map_mul, hx, one_mul]
  exact hn

theorem product_valuation_bound_gamma_mk_commutator_bounds {F : Type} [Field F] (u : Valuation F Γ) {x y : F} {s t : Γ}
    (hx : u x ≤ s) (hy : u y ≤ t) : u (x * y) ≤ s * t := by
  rw [Valuation.map_mul]
  exact mul_le_mul' hx hy

theorem valuation_pow_le_gamma_mk_commutator_bounds {F : Type} [Field F] (u : Valuation F Γ) {x : F} {s : Γ}
    (hx : u x ≤ s) (n : ℕ) : u (x ^ n) ≤ s ^ n := by
  rw [Valuation.map_pow]
  exact pow_le_pow_left' hx n

theorem derivation_term_valuation_bound_gamma_mk_commutator_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ) (h2 : u 2 = 1)
    (hm : ∀ k, u (three_by_three_determinant_minor D b (δ ∘ b) k) ≤ μ ^ 3) (k : Fin 4) : u (scaled_cross_difference D δ b k) ≤ μ ^ 3 := by
  have h4 : u 4 = 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]
  unfold scaled_cross_difference
  rw [Valuation.map_mul, h4, one_mul]
  exact hm k

theorem derivation_valuation_triple_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (h2 : u 2 = 1)
    (hb : ∀ j, u (b j) ≤ μ) (kernel_nonzero_3 : ∀ j, b j ≠ 0) :
    (u (b 0) = μ → u (def_valuation_family_main_theorem_4 D δ b * b 0) ≤ 1) ∧ (u (b 2) = μ → u (def_valuation_family_main_theorem_5 D δ b * b 2) ≤ 1) ∧
    ((∀ j, u (b j) = μ) → u (def_valuation_family_main_theorem_3 D δ b) ≤ 1) := by
  obtain ⟨intertwining_structured_decomposition_partition_3, exists_orthogonal_nilpotent_element, hbe⟩ := valuation_bounds_triple_commutator D u δ b μ reg del hb
  have hmi := derivation_term_valuation_bound_gamma_mk_commutator_bounds D u δ b μ h2 exists_orthogonal_nilpotent_element
  have hb1 : ∀ j, u (b j) ≤ μ ^ 1 := fun j => (pow_one μ).symm ▸ hb j
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun cubic_diophantine_bound_for_helper_fn => ?_⟩
  · refine division_valuation_bound u (c := b 0 ^ 6) (pow_ne_zero _ (kernel_nonzero_3 0)) (n := scaled_cross_difference D δ b 0 ^ 2 +
      b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) ?_ ?_
    · have := kernel_nonzero_3 0
      unfold def_valuation_family_main_theorem_4
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have := valuation_pow_le_gamma_mk_commutator_bounds u (hmi 0) 2
        rwa [← pow_mul] at this
      · have := product_valuation_bound_gamma_mk_commutator_bounds u (product_valuation_bound_gamma_mk_commutator_bounds u (product_valuation_bound_gamma_mk_commutator_bounds u (hb1 1) (hb1 2))
          (intertwining_structured_decomposition_partition_3 1 3)) (intertwining_structured_decomposition_partition_3 2 3)
        rwa [← pow_add, ← pow_add, ← pow_add] at this
  · refine division_valuation_bound u (c := b 2 ^ 13) (pow_ne_zero _ (kernel_nonzero_3 2)) (n := b 0 ^ 7 *
      scaled_cross_difference D δ b 2 ^ 2 + pairwise_wronskian D b 1 3 * (b 2 ^ 8 * b 3 * pairwise_wronskian D b 0 1 + diff_eighth_powers b * b 0 * pairwise_wronskian D b 1 3))
      ?_ ?_
    · have := kernel_nonzero_3 2
      unfold def_valuation_family_main_theorem_5
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have reduction_coordinate_height_dichotomy := valuation_pow_le_gamma_mk_commutator_bounds u (hmi 2) 2
        rw [← pow_mul] at reduction_coordinate_height_dichotomy
        have := product_valuation_bound_gamma_mk_commutator_bounds u (valuation_pow_le_gamma_mk_commutator_bounds u (hb 0) 7) reduction_coordinate_height_dichotomy
        rwa [← pow_add] at this
      · have hA := product_valuation_bound_gamma_mk_commutator_bounds u (product_valuation_bound_gamma_mk_commutator_bounds u (valuation_pow_le_gamma_mk_commutator_bounds u (hb 2) 8) (hb1 3))
          (intertwining_structured_decomposition_partition_3 0 1)
        have hB := product_valuation_bound_gamma_mk_commutator_bounds u (product_valuation_bound_gamma_mk_commutator_bounds u hbe (hb1 0)) (intertwining_structured_decomposition_partition_3 1 3)
        rw [← pow_add, ← pow_add] at hA hB
        have := product_valuation_bound_gamma_mk_commutator_bounds u (intertwining_structured_decomposition_partition_3 1 3) (Valuation.map_add_le u hA hB)
        rwa [← pow_add] at this
  · by_cases hz : diff_eighth_powers b = 0
    · unfold def_valuation_family_main_theorem_3
      rw [hz, zero_mul, zero_mul, zero_div, Valuation.map_zero]
      exact zero_le
    have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h2
      exact zero_ne_one h2
    have hμ : μ ≠ 0 := by
      rw [← cubic_diophantine_bound_for_helper_fn 1]
      exact (Valuation.ne_zero_iff u).mpr (kernel_nonzero_3 1)
    have is_homogeneous : u (lam D b) ≤ 1 := by
      refine division_valuation_bound u (c := b 1 * b 3) (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)) (n := pairwise_wronskian D b 3 1)
        ?_ ?_
      · have := kernel_nonzero_3 1
        have := kernel_nonzero_3 3
        unfold lam
        field_simp
      · rw [Valuation.map_mul, cubic_diophantine_bound_for_helper_fn 1, cubic_diophantine_bound_for_helper_fn 3, ← pow_two]
        exact intertwining_structured_decomposition_partition_3 3 1
    have hg : u (diff_eighth_powers b / b 3 ^ 8) ≤ 1 := by
      refine division_valuation_bound u (c := b 3 ^ 8) (pow_ne_zero _ (kernel_nonzero_3 3)) (n := diff_eighth_powers b) ?_ ?_
      · have := kernel_nonzero_3 3
        field_simp
      · rw [Valuation.map_pow, cubic_diophantine_bound_for_helper_fn 3]
        exact hbe
    have hh : u (b 1 / b 3) ≤ 1 := by
      rw [Valuation.map_div, cubic_diophantine_bound_for_helper_fn 1, cubic_diophantine_bound_for_helper_fn 3, div_self hμ]
    have hN : u (δ (diff_eighth_powers b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (diff_eighth_powers b / b 3 ^ 8))
        ≤ 1 := by
      refine le_trans (Valuation.map_sub u _ _) (max_le ?_ ?_)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hg) (reg _ hh)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hh) (reg _ hg)
    refine division_valuation_bound u (c := 2 * b 1 ^ 5) (mul_ne_zero h_pow_le_pow_6 (pow_ne_zero _ (kernel_nonzero_3 1)))
      (n := lam D b * (δ (diff_eighth_powers b / b 3 ^ 8) * D (b 1 / b 3) -
        δ (b 1 / b 3) * D (diff_eighth_powers b / b 3 ^ 8)) * b 3 ^ 5) ?_ ?_
    · have := kernel_nonzero_3 1
      have := kernel_nonzero_3 3
      unfold def_valuation_family_main_theorem_3 symbol
      generalize δ (diff_eighth_powers b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (diff_eighth_powers b / b 3 ^ 8) = N
      field_simp
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, h2, cubic_diophantine_bound_for_helper_fn 1, cubic_diophantine_bound_for_helper_fn 3, one_mul]
      calc u (lam D b) * u _ * μ ^ 5 ≤ 1 * 1 * μ ^ 5 :=
            mul_le_mul' (mul_le_mul' is_homogeneous hN) le_rfl
        _ = μ ^ 5 := by rw [one_mul, one_mul]

theorem mk_pow_mul (r : ℝ) (n : ℤ) (k : ℕ) : mk r n ^ k = mk (k * r) (k * n) := by
  induction k with
  | zero => rw [pow_zero, gamma_one_eq_mk_zero_zero]; simp
  | succ k ih =>
    rw [pow_succ, ih, gamma_mk_mul_gamma_ordered_group_construction]
    push_cast
    congr 1 <;> ring

theorem eighth_root_of_one_is_one {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨r, n, rfl⟩ := gamma_surj_mk hx
  rw [mk_pow_mul, gamma_one_eq_mk_zero_zero] at h
  have h1 := congrArg log_cubed_bound h
  have h2 := congrArg valuation_int_part h
  simp only [real_part_mk, int_part_mk] at h1 h2
  push_cast at h1 h2
  have hr : r = 0 := by linarith
  have hn : n = 0 := by omega
  rw [hr, hn, gamma_one_eq_mk_zero_zero]

theorem valuation_of_eighth_root_of_neg_one {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  apply eighth_root_of_one_is_one
  rw [← map_pow, hz, Valuation.map_neg, map_one]

theorem valuation_invariant_under_root_of_unity_perm {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : v ζ = 1)
    {a b : Fin 4 → F} {σ : Equiv.Perm (Fin 4)} {e : Fin 4 → ℕ}
    (he : ∀ j, b j = ζ ^ e j * a (σ j)) (j : Fin 4) : v (b j) = v (a (σ j)) := by
  rw [he, map_mul, map_pow, hz, one_pow, one_mul]

theorem valuation_norm_permutation_invariant {F : Type} [Field F] (v : Valuation F Γ) {a b : Fin 4 → F}
    (σ : Equiv.Perm (Fin 4)) (boolean_component_weight : ∀ j, v (b j) = v (a (σ j))) : norm_sup v b = norm_sup v a := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [boolean_component_weight]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    have := Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ (σ.symm j))
    simpa [boolean_component_weight] using this

theorem quotient_product_in_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {x y : F} (hx : x ∈ test_list D δ a ζ)
    (hy : y ∈ test_list D δ a ζ) : x / y ∈ closure_set D δ a ζ ∧ x * y ∈ closure_set D δ a ζ := by
  obtain ⟨h1, -, hmul, hinv, hmono⟩ := valuation_ring_closure_properties (test_list D δ a ζ)
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (hinv 1 _ (h1 y hy)))
  · exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (h1 y hy))

theorem valuation_div_le_iff {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hvy)]

theorem construction_b_properties {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : mirror_pair_structure D w u δ a z) (b : Fin 4 → F) (hb : extended_valuation_family a (algebraMap K F z) b) :
    (∀ j, b j ≠ 0) ∧ b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 ∧ norm_sup w b = norm_sup w a ∧
    norm_sup u b = norm_sup u a ∧ norm_sup u a ≠ 0 ∧ (∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) ∧
    (∀ j j', j ≠ j' → max (u (b j)) (u (b j')) = norm_sup u a) ∧ u 2 = 1 ∧ valuation_int_part (w 4) = 0 ∧ w 4 ≠ 0 := by
  set ζ := algebraMap K F z with h_zeta_def
  have z_upper_bound : ζ ^ 8 = -1 := by rw [h_zeta_def, ← map_pow, h.valuation_component_zero_or_eight, map_neg, map_one]
  obtain ⟨-, -, -, dg_deg_bot_eq, h_result_4⟩ := equivalence_class_properties a ζ
  obtain ⟨σ, e, he⟩ := dg_deg_bot_eq b hb
  have zeta_nonneg : ζ ≠ 0 := by
    intro h0
    rw [h0] at z_upper_bound
    norm_num at z_upper_bound
  have hw := valuation_invariant_under_root_of_unity_perm w (valuation_of_eighth_root_of_neg_one w z_upper_bound) he
  have hu := valuation_invariant_under_root_of_unity_perm u (valuation_of_eighth_root_of_neg_one u z_upper_bound) he
  obtain ⟨h2g, h_sum_le_tower, -, -⟩ := derivation_valuation_ring_closure D δ a ζ
  have hK : ∀ c : K, c ≠ 0 → algebraMap K F c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr hc
  have h4 : (4 : F) ≠ 0 := by
    have := hK 4 (by norm_num)
    rwa [map_ofNat] at this
  have house_one_le_one_house_function_and_theta_polynomials : ∀ c : K, c ≠ 0 → u (algebraMap K F c) = 1 := by
    intro c hc
    have kernel_nonzero_3 : u (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff u).mpr (hK c hc)
    rw [eq_mk_of_ne_zero kernel_nonzero_3, h.place.1, h.place.2 c, neg_zero, gamma_one_eq_mk_zero_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [he j]
    exact mul_ne_zero (pow_ne_zero _ zeta_nonneg) (h.constrained_kernel_image_submodule.ne _)
  · exact h_result_4 z_upper_bound h.constrained_kernel_image_submodule.eq b hb
  · exact valuation_norm_permutation_invariant w σ hw
  · exact valuation_norm_permutation_invariant u σ hu
  · intro h0
    have hle : u (a 0) ≤ norm_sup u a := Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at hle
    exact h.constrained_kernel_image_submodule.ne 0 hle
  · intro j j' j_eq_j_prime
    rw [hw, hw] at j_eq_j_prime
    rw [hu, hu]
    have kernel_nonzero_3 := h.constrained_kernel_image_submodule.ne (σ j')
    have hmem := (quotient_product_in_set D δ a ζ (h_sum_le_tower (σ j)) (h_sum_le_tower (σ j'))).1
    have hs := (h.valuation_bound_13 _ hmem).2 ((valuation_div_le_iff w kernel_nonzero_3).mpr j_eq_j_prime)
    exact (valuation_div_le_iff u kernel_nonzero_3).mp hs
  · intro j j' j_eq_j_prime
    rw [hu, hu]
    exact h.max_valuation_uniform_2 u h.place (σ j) (σ j') (σ.injective.ne j_eq_j_prime)
  · have := house_one_le_one_house_function_and_theta_polynomials 2 two_ne_zero
    rwa [map_ofNat] at this
  · have hmem : (4 : F) ∈ closure_set D δ a ζ := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact (quotient_product_in_set D δ a ζ h2g h2g).2
    rw [(h.valuation_bound_13 4 hmem).1]
    have := house_one_le_one_house_function_and_theta_polynomials 4 (by norm_num)
    rw [map_ofNat] at this
    rw [this, gamma_one_eq_mk_zero_zero, int_part_mk, neg_zero]
  · exact (Valuation.ne_zero_iff w).mpr h4

theorem valuation_of_algebra_map_eighth_root_neg_one {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    {z : K} (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have z_sub_x_ne_zero : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem derivation_algebra_map_pow_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (n : ℕ) (x : F) : D (algebraMap K F z ^ n * x) = algebraMap K F z ^ n * D x := by
  rw [← map_pow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    smul_eq_mul]

theorem power_membership_in_generated_set {F : Type} [Field F] (L : List F) (N : ℕ) (g : F)
    (hg : g ∈ bounded_integer_span_derivation_valuation_complex N L) : ∀ k : ℕ, g ^ k ∈ bounded_integer_span_derivation_valuation_complex (k * N) L
  | 0 => by simpa using (valuation_ring_closure_properties L).2.1
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (valuation_ring_closure_properties L).2.2.1 _ _ _ _ (power_membership_in_generated_set L N g hg k) hg

theorem valuation_equivalence_preserved_under_unit_scaling {K F : Type} [Field K] [Field F] [Algebra K F]
    (w u : Valuation F Γ) (T : Set F) (hP : theory_with_continuous_lub K u)
    (hs : ∀ g ∈ T, valuation_int_part (w g) = valuation_int_part (u g) ∧ (w g ≤ 1 → u g ≤ 1)) {g c : F} (hg : g ∈ T)
    (hw : w c = 1) (hu : u c = 1) : valuation_agreement w u (g * c) := by
  simp only [valuation_agreement, map_mul, hw, hu, mul_one]
  refine ⟨(hs g hg).1, fun h1 => ?_⟩
  by_cases h0 : u g = 0
  · have : g = 0 := (Valuation.zero_iff u).mp h0
    rw [this, map_zero]
    simp [valuation_int_part]
  · rw [(hs g hg).1]
    exact (le_one_iff_when_fst_zero h0 (hP.1 g)).mp h1

theorem valuation_equivalence_for_b_ratios {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : mirror_pair_structure D w u δ a z) (b : Fin 4 → F) (hb : extended_valuation_family a (algebraMap K F z) b) :
    (∀ j j', valuation_agreement w u (b j / b j')) ∧ (∀ p q j, valuation_agreement w u (pairwise_wronskian D b p q / b j ^ 2)) ∧
    (∀ j, valuation_agreement w u (diff_eighth_powers b / b j ^ 8)) ∧ (∀ m j, valuation_agreement w u (scaled_cross_difference D δ b m / b j ^ 3)) ∧
    (∀ j, valuation_agreement w u (def_valuation_family_main_theorem_4 D δ b * b j)) ∧ (∀ j, valuation_agreement w u (def_valuation_family_main_theorem_5 D δ b * b j)) ∧
    (∀ j, valuation_agreement w u (def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3] * b j)) ∧ valuation_agreement w u (def_valuation_family_main_theorem_3 D δ b) := by
  set ζ := algebraMap K F z with hζ
  obtain ⟨σ, e, he⟩ := (equivalence_class_properties a ζ).2.2.2.1 b hb
  have hC := derivation_valuation_ring_closure D δ a ζ
  have hA := valuation_ring_closure_properties (test_list D δ a ζ)
  have g1 : ∀ x, x ∈ test_list D δ a ζ → x ∈ bounded_integer_span_derivation_valuation_complex 1 (test_list D δ a ζ) := hA.1
  have fin : ∀ N g, N ≤ 200 → g ∈ bounded_integer_span_derivation_valuation_complex N (test_list D δ a ζ) → g ∈ closure_set D δ a ζ :=
    fun N g hN hg => hA.2.2.2.2 N 200 g hN hg
  have S : ∀ g c, g ∈ closure_set D δ a ζ → w c = 1 → u c = 1 → valuation_agreement w u (g * c) :=
    fun g c hg hw hu => valuation_equivalence_preserved_under_unit_scaling w u _ h.place h.valuation_bound_13 hg hw hu
  have hr : ∀ v : Valuation F Γ, v ζ = 1 := fun v => valuation_of_algebra_map_eighth_root_neg_one v h.valuation_component_zero_or_eight
  have hDz : ∀ (n : ℕ) (x : F), D (ζ ^ n * x) = ζ ^ n * D x := fun n x => derivation_algebra_map_pow_mul D z n x
  have mul := hA.2.2.1
  have inv := hA.2.2.2.1
  have power_2 := power_membership_in_generated_set (test_list D δ a ζ)
  have ga : ∀ j, a j ∈ bounded_integer_span_derivation_valuation_complex 1 (test_list D δ a ζ) := fun j => g1 _ (hC.2.1 j)
  have hc := hC.2.2.2 b hb
  refine ⟨fun j j' => ?_, fun p q j => ?_, fun j => ?_, fun m j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · have : b j / b j' = (a (σ j) * (a (σ j'))⁻¹) * (ζ ^ e j * (ζ ^ e j')⁻¹) := by
      simp only [he]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (ga _) (inv _ _ (ga _))))
      (by simp [hr]) (by simp [hr])
  · have : pairwise_wronskian D b p q / b j ^ 2 =
        (pairwise_wronskian D a (σ p) (σ q) * (a (σ j) ^ 2)⁻¹) * (ζ ^ e p * ζ ^ e q * ((ζ ^ e j) ^ 2)⁻¹) := by
      simp only [pairwise_wronskian, he, hDz]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hC.2.2.1 _ _))
      (inv _ _ (power_2 1 _ (ga _) 2)))) (by simp [hr]) (by simp [hr])
  · have : diff_eighth_powers b / b j ^ 8 = (diff_eighth_powers b * (a (σ j) ^ 8)⁻¹) * ((ζ ^ e j) ^ 8)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.1)
      (inv _ _ (power_2 1 _ (ga _) 8)))) (by simp [hr]) (by simp [hr])
  · have : scaled_cross_difference D δ b m / b j ^ 3 = (scaled_cross_difference D δ b m * (a (σ j) ^ 3)⁻¹) * ((ζ ^ e j) ^ 3)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hc.2.2.2.2.2 m))
      (inv _ _ (power_2 1 _ (ga _) 3)))) (by simp [hr]) (by simp [hr])
  · have : def_valuation_family_main_theorem_4 D δ b * b j = (def_valuation_family_main_theorem_4 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.1)         (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : def_valuation_family_main_theorem_5 D δ b * b j = (def_valuation_family_main_theorem_5 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.1)       (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3] * b j =
        (def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3] * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.2.1) (ga _)))
      (by simp [hr]) (by simp [hr])
  · rw [← mul_one (def_valuation_family_main_theorem_3 D δ b)]
    exact S _ _ (fin _ _ (by norm_num) (g1 _ hc.2.1)) (by simp) (by simp)

theorem exists_max_valuation_index_under_transform {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : mirror_pair_structure D w u δ a z) (b : Fin 4 → F) (hb : extended_valuation_family a (algebraMap K F z) b) :
    ∃ drop_first_var_aeval, w (b drop_first_var_aeval) = norm_sup w b ∧ u (b drop_first_var_aeval) = norm_sup u a ∧ ∀ j, u (b j) ≤ norm_sup u a := by
  obtain ⟨_, _, _, hu, _, add_order_eq_n, _⟩ := construction_b_properties D w u δ a z h b hb
  obtain ⟨drop_first_var_aeval, -, transition_matrix_existence⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  have hle : ∀ j, u (b j) ≤ norm_sup u a := fun j => by
    rw [← hu]
    exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  refine ⟨drop_first_var_aeval, transition_matrix_existence.symm, le_antisymm (hle drop_first_var_aeval) ?_, hle⟩
  rw [← hu]
  show Finset.univ.sup (fun i => u (b i)) ≤ u (b drop_first_var_aeval)
  refine Finset.sup_le fun j _ => add_order_eq_n j drop_first_var_aeval ?_
  exact le_of_le_of_eq (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)) transition_matrix_existence

theorem nonneg_degree_shifted_ratio {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ)
    (drop_first_var_aeval : Fin 4) (n : ℕ) (g : F) (hw : w (b drop_first_var_aeval) = norm_sup w b) (hu : u (b drop_first_var_aeval) = μ) (hμ : μ ≠ 0)
    (hg : u g ≤ μ ^ n) (hs : valuation_agreement w u (g / b drop_first_var_aeval ^ n)) : 0 ≤ valuation_int_part (w g / norm_sup w b ^ n) := by
  rw [← hw, ← Valuation.map_pow, ← Valuation.map_div]
  refine hs.2 ?_
  rw [Valuation.map_div, Valuation.map_pow, hu]
  exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero n hμ))).mpr hg

theorem nonneg_degree_of_key_expressions {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : mirror_pair_structure D w u δ a z) (b : Fin 4 → F) (hb : extended_valuation_family a (algebraMap K F z) b) :
    0 ≤ valuation_int_part (pair_sup D w b) ∧ valuation_int_part (term_qmmesj w b) = 0 ∧ term_qmmesj w b ≠ 0 ∧ 0 ≤ valuation_int_part (cross_pair_norm D w b) ∧
    0 ≤ valuation_int_part (term_ajacic w b) ∧ 0 ≤ valuation_int_part (def_valuation_family_main_theorem_6 D w b) := by
  obtain ⟨kernel_nonzero_3, _, _, _, hμ, add_order_eq_n, hmax, _⟩ := construction_b_properties D w u δ a z h b hb
  obtain ⟨log_height_rational_bound, intertwining_structured_decomposition_partition_3, hbe, _⟩ := valuation_equivalence_for_b_ratios D w u δ a z h b hb
  obtain ⟨drop_first_var_aeval, hw, hu, hle⟩ := exists_max_valuation_index_under_transform D w u δ a z h b hb
  obtain ⟨local_cont_diff_congruence_2, -, h_d8_ge_one⟩ := valuation_bounds_triple_commutator D u δ b (norm_sup u a) h.reg h.del hle
  have hP : ∀ p q, 0 ≤ valuation_int_part (w (pairwise_wronskian D b p q) / norm_sup w b ^ 2) := fun p q =>
    nonneg_degree_shifted_ratio w u b _ drop_first_var_aeval 2 _ hw hu hμ (local_cont_diff_congruence_2 p q) (intertwining_structured_decomposition_partition_3 p q drop_first_var_aeval)
  have hem : ∃ j, w (b j) = max (w (b 0)) (w (b 1)) ∧ u (b j) = norm_sup u a := by
    rcases le_total (w (b 0)) (w (b 1)) with height_zero_one_bound | eval_sum_result
    · refine ⟨1, (max_eq_right height_zero_one_bound).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_right (add_order_eq_n 0 1 height_zero_one_bound)] at this
    · refine ⟨0, (max_eq_left eval_sum_result).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_left (add_order_eq_n 1 0 eval_sum_result)] at this
  obtain ⟨j, hj, uj_nonzero⟩ := hem
  have e_def_unfold : term_qmmesj w b = w (b j / b drop_first_var_aeval) := by
    show max (w (b 0)) (w (b 1)) / norm_sup w b = _
    rw [Valuation.map_div, hw, hj]
  refine ⟨?_, ?_, ?_, ?_, nonneg_degree_shifted_ratio w u b _ drop_first_var_aeval 8 _ hw hu hμ h_d8_ge_one (hbe drop_first_var_aeval), hP 0 1⟩
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
    show 0 ≤ valuation_int_part ((Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) / norm_sup w b ^ 2)
    rw [hq]
    exact hP q.1 q.2
  · rw [e_def_unfold, (log_height_rational_bound j drop_first_var_aeval).1, Valuation.map_div, uj_nonzero, hu, div_self hμ, gamma_one_eq_mk_zero_zero, int_part_mk, neg_zero]
  · rw [e_def_unfold]
    exact (Valuation.ne_zero_iff w).mpr (div_ne_zero (kernel_nonzero_3 j) (kernel_nonzero_3 drop_first_var_aeval))
  · show 0 ≤ valuation_int_part (max (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) / norm_sup w b ^ 2)
    rcases max_choice (w (pairwise_wronskian D b 0 1)) (w (pairwise_wronskian D b 2 3)) with hm | hm <;> rw [hm]
    · exact hP 0 1
    · exact hP 2 3

theorem exists_max_valuation_index {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ∃ j, w (b j) = norm_sup w b := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  exact ⟨j, hj.symm⟩

theorem monotone_valuation_preserves_max_index {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F)
    (hmono : ∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) (ring_int_embedding : Fin 4)
    (hj0 : w (b ring_int_embedding) = norm_sup w b) : u (b ring_int_embedding) = norm_sup u b := by
  apply le_antisymm
  · exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ ring_int_embedding)
  · refine Finset.sup_le fun j _ => hmono j ring_int_embedding ?_
    rw [hj0]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem max_valuation_from_eighth_power_identity {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h_result_4 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : w (b 0) ≠ norm_sup w b)
    (h2 : w (b 2) ≠ norm_sup w b) : w (b 1) = norm_sup w b := by
  have hle : ∀ j, w (b j) ≤ norm_sup w b := fun j =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)
  by_contra h1
  obtain ⟨ring_int_embedding, hj0⟩ := exists_max_valuation_index w b
  have h3 : w (b 3) = norm_sup w b := by
    fin_cases ring_int_embedding
    exacts [absurd hj0 h0, absurd hj0 h1, absurd hj0 h2, hj0]
  have relative_measure_of_cell_submodule : w (b 0) < norm_sup w b := lt_of_le_of_ne (hle 0) h0
  have l1 : w (b 1) < norm_sup w b := lt_of_le_of_ne (hle 1) h1
  have height_2_decomposition : w (b 2) < norm_sup w b := lt_of_le_of_ne (hle 2) h2
  have e1 : w (b 0 ^ 8 + b 3 ^ 8) = norm_sup w b ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact pow_lt_pow_left₀ relative_measure_of_cell_submodule zero_le (by norm_num)
  have e2 : w (b 1 ^ 8 + b 2 ^ 8) < norm_sup w b ^ 8 := by
    apply Valuation.map_add_lt
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ height_2_decomposition zero_le (by norm_num)
  rw [h_result_4] at e1
  exact absurd e1 (ne_of_lt e2)

theorem nonneg_degree_of_derived_expressions {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : mirror_pair_structure D w u δ a z) (b : Fin 4 → F) (hb : extended_valuation_family a (algebraMap K F z) b) :
    (∀ k, 0 ≤ valuation_int_part (extended_model D w δ b k)) ∧ 0 ≤ valuation_int_part (Le_one_valuation_le_one D w δ b) := by
  obtain ⟨kernel_nonzero_3, h_result_4, -, norm_sq_eq_x, h_v_nonneg, hmono, -, hu2, -, -⟩ := construction_b_properties D w u δ a z h b hb
  obtain ⟨-, -, -, h_valuation_equiv, h_ga_le_as, h_extra_3, h_valuation_eq_3, -⟩ := valuation_equivalence_for_b_ratios D w u δ a z h b hb
  have hbu : ∀ j, u (b j) ≤ norm_sup u b := fun j =>
    Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  have hE := derivation_valuation_triple_bound D u δ b (norm_sup u b) h.reg h.del hu2 hbu kernel_nonzero_3
  constructor
  · intro k
    obtain ⟨ring_int_embedding, hj0⟩ := exists_max_valuation_index w b
    have monotone_max_index := monotone_valuation_preserves_max_index w u b hmono ring_int_embedding hj0
    have hD := (valuation_bounds_triple_commutator D u δ b (norm_sup u b) h.reg h.del hbu).2.1 k
    have eta_in_interval : u 4 = 1 := by
      have h4 : (4 : F) = 2 * 2 := by norm_num
      rw [h4, map_mul, hu2, one_mul]
    have hle : u (scaled_cross_difference D δ b k / b ring_int_embedding ^ 3) ≤ 1 := by
      rw [map_div₀, map_pow, monotone_max_index, scaled_cross_difference, map_mul, eta_in_interval, one_mul]
      exact div_le_one_of_le₀ hD zero_le
    have hk := (h_valuation_equiv k ring_int_embedding).2 hle
    rw [map_div₀, map_pow, hj0] at hk
    exact hk
  · unfold Le_one_valuation_le_one
    split_ifs with hA hB
    · have hk := (h_ga_le_as 0).2 (hE.1 (monotone_valuation_preserves_max_index w u b hmono 0 hA))
      rw [map_mul, hA, mul_comm] at hk
      exact hk
    · have hk := (h_extra_3 2).2 (hE.2.1 (monotone_valuation_preserves_max_index w u b hmono 2 hB))
      rw [map_mul, hB, mul_comm] at hk
      exact hk
    · have hw1 := max_valuation_from_eighth_power_identity w b h_result_4 hA hB
      have hb' : ∀ j, u (![b 0, b 2, b 1, b 3] j) ≤ norm_sup u b := by
        intro j
        fin_cases j <;> simp [hbu]
      have hne' : ∀ j, ![b 0, b 2, b 1, b 3] j ≠ 0 := by
        intro j
        fin_cases j <;> simp [kernel_nonzero_3]
      have h_k_exists := derivation_valuation_triple_bound D u δ ![b 0, b 2, b 1, b 3] (norm_sup u b) h.reg h.del hu2 hb' hne'
      have hu1 : u (b 1) = norm_sup u b := monotone_valuation_preserves_max_index w u b hmono 1 hw1
      have hle : u (def_valuation_family_main_theorem_5 D δ ![b 0, b 2, b 1, b 3] * b 1) ≤ 1 := h_k_exists.2.1 hu1
      have hk := (h_valuation_eq_3 1).2 hle
      rw [map_mul, hw1, mul_comm] at hk
      exact hk

theorem max_valuation_of_four_equals_max {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ _)

theorem equal_valuation_from_small_eighth_power_diff {F : Type} [Field F] (v : Valuation F Γ) (x y : F)
    (h : v (x ^ 8 - y ^ 8) < max (v x) (v y) ^ 8) : v x = v y := by
  by_contra kernel_nonzero_3
  rcases lt_or_gt_of_ne kernel_nonzero_3 with hlt | hlt
  · have z_sub_x_ne_zero : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ z_sub_x_ne_zero, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have z_sub_x_ne_zero : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem nonneg_degree_under_strict_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : mirror_pair_structure D w u δ a z) (b : Fin 4 → F) (hb : extended_valuation_family a (algebraMap K F z) b) :
    def_valuation_family_main_theorem_9 D w δ b → term_ajacic w b < term_qmmesj w b ^ 8 → 0 ≤ valuation_int_part (w (def_valuation_family_main_theorem_3 D δ b)) := by
  intro hR hnb
  obtain ⟨kernel_nonzero_3, h_result_4, -, -, -, hmono, hmax, hu2, -, -⟩ := construction_b_properties D w u δ a z h b hb
  have hw0 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
  have hN : norm_sup w b ≠ 0 := by
    have hle : w (b 0) ≤ norm_sup w b := by
      rw [max_valuation_of_four_equals_max]; exact le_max_of_le_left (le_max_left _ _)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hw0) hle)
  have valuation_bound_submodule_2 : 0 < norm_sup w b ^ 8 := pow_pos (zero_lt_iff.mpr hN) 8
  have hbe : w (diff_eighth_powers b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold term_ajacic term_qmmesj at hnb
    rw [div_pow] at hnb
    exact (div_lt_div_iff_of_pos_right valuation_bound_submodule_2).mp hnb
  have height_zero_one_bound : w (b 0) = w (b 1) := equal_valuation_from_small_eighth_power_diff w _ _ hbe
  have max_eq_norm_sup : max (w (b 2)) (w (b 3)) = norm_sup w b := by
    unfold def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with hem
    · unfold term_qmmesj at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hN), max_valuation_of_four_equals_max] at hem
      rw [max_valuation_of_four_equals_max]
      have hP : max (w (b 0)) (w (b 1)) < max (w (b 2)) (w (b 3)) := by
        rcases lt_max_iff.mp hem with h' | h'
        · exact absurd h' (lt_irrefl _)
        · exact h'
      exact (max_eq_right hP.le).symm
    · have norm_sup_smooth_eq : norm_sup w (swap_last_two b) = norm_sup w b := by
        rw [max_valuation_of_four_equals_max, max_valuation_of_four_equals_max]
        simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        exact max_comm _ _
      have hA := hR.1
      unfold term_qmmesj at hA
      rw [norm_sup_smooth_eq, div_eq_one_iff_eq hN] at hA
      simpa only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hA
  have h23 : w (b 2) = w (b 3) := by
    apply equal_valuation_from_small_eighth_power_diff w
    have h_b_e_scaling : diff_eighth_powers b = b 2 ^ 8 - b 3 ^ 8 := by unfold diff_eighth_powers; linear_combination h_result_4
    rw [← h_b_e_scaling, max_eq_norm_sup]
    have hM : max (w (b 0)) (w (b 1)) ≤ norm_sup w b := by rw [max_valuation_of_four_equals_max]; exact le_max_left _ _
    exact lt_of_lt_of_le hbe (pow_le_pow_left₀ zero_le hM 8)
  have u_zero_one_zero : u (b 0) = u (b 1) := le_antisymm (hmono 0 1 height_zero_one_bound.le) (hmono 1 0 height_zero_one_bound.ge)
  have u_sq_le_u_cube : u (b 2) = u (b 3) := le_antisymm (hmono 2 3 h23.le) (hmono 3 2 h23.ge)
  have h_upper_unipotent_apply := hmax 0 1 (by decide)
  have h_log_sum_two_three := hmax 2 3 (by decide)
  rw [← u_zero_one_zero, max_self] at h_upper_unipotent_apply
  rw [← u_sq_le_u_cube, max_self] at h_log_sum_two_three
  have cubic_diophantine_bound_for_helper_fn : ∀ j, u (b j) = norm_sup u a := by
    intro j
    fin_cases j
    exacts [h_upper_unipotent_apply, u_zero_one_zero ▸ h_upper_unipotent_apply, h_log_sum_two_three, u_sq_le_u_cube ▸ h_log_sum_two_three]
  have hE := (derivation_valuation_triple_bound D u δ b (norm_sup u a) h.reg h.del hu2 (fun j => (cubic_diophantine_bound_for_helper_fn j).le) kernel_nonzero_3).2.2 cubic_diophantine_bound_for_helper_fn
  exact (valuation_equivalence_for_b_ratios D w u δ a z h b hb).2.2.2.2.2.2.2.2 hE

theorem degree_of_zero_gamma_mk_commutator_bounds : valuation_int_part (0 : Γ) = 0 := by simp [valuation_int_part]

theorem degree_of_one_gamma_mk_commutator_bounds : valuation_int_part (1 : Γ) = 0 := by rw [gamma_one_eq_mk_zero_zero, int_part_mk, neg_zero]

theorem degree_of_product_gamma_mk_commutator_bounds {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y :=
  (valuation_log_additive hx hy).2

theorem degree_of_inverse (x : Γ) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, degree_of_zero_gamma_mk_commutator_bounds, neg_zero]
  have h1 := degree_of_product_gamma_mk_commutator_bounds hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, degree_of_one_gamma_mk_commutator_bounds] at h1
  omega

theorem degree_of_power (x : Γ) (n : ℕ) : valuation_int_part (x ^ n) = n * valuation_int_part x := by
  by_cases hx : x = 0
  · subst hx
    rcases n with _ | n
    · rw [pow_zero, degree_of_one_gamma_mk_commutator_bounds, degree_of_zero_gamma_mk_commutator_bounds, mul_zero]
    · rw [zero_pow (Nat.succ_ne_zero n), degree_of_zero_gamma_mk_commutator_bounds, mul_zero]
  induction n with
  | zero => rw [pow_zero, degree_of_one_gamma_mk_commutator_bounds]; simp
  | succ n ih =>
    rw [pow_succ, degree_of_product_gamma_mk_commutator_bounds (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem nonneg_degree_of_product {x y : Γ} (hx : 0 ≤ valuation_int_part x) (hy : 0 ≤ valuation_int_part y) : 0 ≤ valuation_int_part (x * y) := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul, degree_of_zero_gamma_mk_commutator_bounds]
  by_cases h1 : y = 0
  · rw [h1, mul_zero, degree_of_zero_gamma_mk_commutator_bounds]
  rw [degree_of_product_gamma_mk_commutator_bounds h0 h1]
  omega

theorem valuation_nonneg_pow_gamma_mk_commutator_bounds {x : Γ} (hx : 0 ≤ valuation_int_part x) (n : ℕ) : 0 ≤ valuation_int_part (x ^ n) := by
  rw [degree_of_power]
  exact mul_nonneg (Int.natCast_nonneg n) hx

theorem valuation_nonneg_max_gamma_mk_commutator_bounds {x y : Γ} (hx : 0 ≤ valuation_int_part x) (hy : 0 ≤ valuation_int_part y) : 0 ≤ valuation_int_part (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem valuation_nonneg_finset_sup_gamma_mk_commutator_bounds {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, 0 ≤ valuation_int_part (f i)) :
    0 ≤ valuation_int_part (s.sup f) := by
  apply Finset.sup_induction (p := fun x : Γ => 0 ≤ valuation_int_part x)
  · have hb : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le
    show 0 ≤ valuation_int_part ⊥
    rw [hb, degree_of_zero_gamma_mk_commutator_bounds]
  · intro x hx y hy
    rcases le_total x y with h | h
    · rw [sup_of_le_right h]; exact hy
    · rw [sup_of_le_left h]; exact hx
  · intro i _
    exact hf i

theorem valuation_nonneg_rational_expression {e n m f : Γ} (he : 0 ≤ valuation_int_part e) (hn : 0 ≤ valuation_int_part n) (hm : valuation_int_part m = 0)
    (hm0 : m ≠ 0) (hf : valuation_int_part f = 0) (rational_in_zmultiples_implies_zero : f ≠ 0) :
    0 ≤ valuation_int_part (e ^ 4 * n ^ 2 / (m ^ 4 * max n (f * m ^ 8))) := by
  by_cases he0 : e = 0
  · rw [he0, zero_pow (by norm_num), zero_mul, zero_div, degree_of_zero_gamma_mk_commutator_bounds]
  by_cases quadratic_form_real_part_nonnegativity : n = 0
  · rw [quadratic_form_real_part_nonnegativity, zero_pow (by norm_num), mul_zero, zero_div, degree_of_zero_gamma_mk_commutator_bounds]
  have hc : valuation_int_part (f * m ^ 8) = 0 := by
    rw [degree_of_product_gamma_mk_commutator_bounds rational_in_zmultiples_implies_zero (pow_ne_zero _ hm0), degree_of_power, hf, hm]
    simp
  have omega1_relation : max n (f * m ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr quadratic_form_real_part_nonnegativity) (le_max_left _ _))
  have hM : valuation_int_part (max n (f * m ^ 8)) = valuation_int_part n ∨ valuation_int_part (max n (f * m ^ 8)) = 0 := by
    rcases le_total n (f * m ^ 8) with h | h
    · right; rw [max_eq_right h, hc]
    · left; rw [max_eq_left h]
  rw [div_eq_mul_inv, degree_of_product_gamma_mk_commutator_bounds (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ quadratic_form_real_part_nonnegativity))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hm0) omega1_relation)), degree_of_inverse,
    degree_of_product_gamma_mk_commutator_bounds (pow_ne_zero _ he0) (pow_ne_zero _ quadratic_form_real_part_nonnegativity),
    degree_of_product_gamma_mk_commutator_bounds (pow_ne_zero _ hm0) omega1_relation, degree_of_power, degree_of_power,
    degree_of_power, hm]
  push_cast
  rcases hM with h | h <;> rw [h] <;> omega

theorem valuation_nonneg_main_technical {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h4 : valuation_int_part (w 4) = 0) (h_a4_ne_zero : w 4 ≠ 0)
    (hc : ∀ b, extended_valuation_family a ζ b → 0 ≤ valuation_int_part (pair_sup D w b) ∧ valuation_int_part (term_qmmesj w b) = 0 ∧ term_qmmesj w b ≠ 0 ∧
      0 ≤ valuation_int_part (cross_pair_norm D w b) ∧ 0 ≤ valuation_int_part (term_ajacic w b) ∧ 0 ≤ valuation_int_part (def_valuation_family_main_theorem_6 D w b) ∧ (∀ k, 0 ≤ valuation_int_part (extended_model D w δ b k)) ∧
      0 ≤ valuation_int_part (Le_one_valuation_le_one D w δ b) ∧ (def_valuation_family_main_theorem_9 D w δ b → term_ajacic w b < term_qmmesj w b ^ 8 → 0 ≤ valuation_int_part (w (def_valuation_family_main_theorem_3 D δ b)))) :
    0 ≤ valuation_int_part (case_split_max_value D w δ a ζ) ∧ 0 ≤ valuation_int_part (case_split_companion_value D w δ a ζ) := by
  have hB := equivalence_class_properties a ζ
  have hz2 : ∀ b, extended_valuation_family a ζ b → def_valuation_family_main_theorem_9 D w δ b → 0 ≤ valuation_int_part (def_valuation_family_main_theorem_10 D w δ b) := by
    intro b hb hR
    obtain ⟨hep, hem, h_pow_ne_zero_3, hnn, hnb, -, -, -, h_final_prop⟩ := hc b hb
    unfold def_valuation_family_main_theorem_10
    refine valuation_nonneg_max_gamma_mk_commutator_bounds (valuation_nonneg_max_gamma_mk_commutator_bounds (valuation_nonneg_pow_gamma_mk_commutator_bounds (nonneg_degree_of_product hnn hep) 2) ?_) ?_
    · unfold term_hjnnub
      exact valuation_nonneg_rational_expression hep hnb hem h_pow_ne_zero_3 h4 h_a4_ne_zero
    · split_ifs with hlt
      · exact valuation_nonneg_pow_gamma_mk_commutator_bounds (h_final_prop hR hlt) 2
      · rw [degree_of_zero_gamma_mk_commutator_bounds]
  have h_val_nonneg_2 : ∀ b, extended_valuation_family a ζ b → 0 ≤ valuation_int_part (sup_of_transformed_values D w δ b) := by
    intro b hb
    unfold sup_of_transformed_values
    exact valuation_nonneg_finset_sup_gamma_mk_commutator_bounds _ _ fun k => (hc _ (hB.2.2.1 b k hb)).2.2.2.2.2.2.2.1
  obtain ⟨h_cover_exists, -, -, -, -, -, h_seventh, -, -⟩ := hc a hB.1
  refine ⟨?_, ?_⟩
  · unfold case_split_max_value
    split_ifs with h1 h2
    · exact hz2 _ (hB.2.1 _) h1.choose_spec
    · obtain ⟨-, -, -, -, -, hpn, hmn, -, -⟩ := hc _ (hB.2.1 h2.choose)
      exact valuation_nonneg_pow_gamma_mk_commutator_bounds (valuation_nonneg_max_gamma_mk_commutator_bounds (nonneg_degree_of_product hpn h_cover_exists)
        (valuation_nonneg_pow_gamma_mk_commutator_bounds (hmn 2) 2)) 2
    · exact valuation_nonneg_pow_gamma_mk_commutator_bounds (valuation_nonneg_max_gamma_mk_commutator_bounds h_cover_exists (valuation_nonneg_finset_sup_gamma_mk_commutator_bounds _ _ h_seventh)) 4
  · unfold case_split_companion_value
    split_ifs with h1 h2
    · unfold conditional_bound_or_sup
      split_ifs
      · obtain ⟨hep, -, -, hnn, -⟩ := hc _ (hB.2.1 h1.choose)
        exact nonneg_degree_of_product hnn hep
      · exact h_val_nonneg_2 _ (hB.2.1 _)
    · exact h_val_nonneg_2 _ (hB.2.1 _)
    · exact h_val_nonneg_2 _ hB.1

end valuation_core_properties

theorem valuation_core_properties : choice_nonneg_extended := by
  intro K F _ _ _ _ _ D S a z X hz h_solution_exists h_ultrafilter_empty d n hn h_log_bound_5
  obtain ⟨u, hlg, hcst, hD, h_deriv_formula, h_upper_bound⟩ := h_log_bound_5
  have reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
    intro g hg
    by_cases h_valuation_bound_7 : D g = 0
    · rw [h_valuation_bound_7, map_zero]; exact zero_le
    have hg0 : g ≠ 0 := fun h0 => h_valuation_bound_7 (by rw [h0, map_zero])
    have h_valuation_bounds : u g ≠ 0 := (Valuation.ne_zero_iff u).mpr hg0
    have h_coeff_mul_inv : u (D g) ≠ 0 := (Valuation.ne_zero_iff u).mpr h_valuation_bound_7
    rw [valuation_core_properties.le_one_iff_when_fst_zero h_valuation_bounds (hlg g)] at hg
    rw [valuation_core_properties.le_one_iff_when_fst_zero h_coeff_mul_inv (hlg _)]
    exact le_trans hn ((hD g h_valuation_bound_7).1 hg)
  have hS : valuation_core_properties.mirror_pair_structure D (S.w d) u (S.δ d) a z :=
    ⟨hz, h_solution_exists, h_ultrafilter_empty, ⟨hlg, hcst⟩, reg, h_deriv_formula, h_upper_bound⟩
  have hB := valuation_core_properties.equivalence_class_properties a (algebraMap K F z)
  have hc : ∀ b, valuation_core_properties.extended_valuation_family a (algebraMap K F z) b → _ := fun b hb =>
    let h1 := valuation_core_properties.nonneg_degree_of_key_expressions D (S.w d) u (S.δ d) a z hS b hb
    let h2 := valuation_core_properties.nonneg_degree_of_derived_expressions D (S.w d) u (S.δ d) a z hS b hb
    let h3 := valuation_core_properties.nonneg_degree_under_strict_bound D (S.w d) u (S.δ d) a z hS b hb
    And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1 (And.intro h1.2.2.2.1 (And.intro
      h1.2.2.2.2.1 (And.intro h1.2.2.2.2.2 (And.intro h2.1 (And.intro h2.2 h3)))))))
  have hF := valuation_core_properties.construction_b_properties D (S.w d) u (S.δ d) a z hS a hB.1
  obtain ⟨hx, he⟩ := valuation_core_properties.valuation_nonneg_main_technical D (S.w d) (S.δ d) a (algebraMap K F z)
    hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2 hc
  refine ⟨hx, he, (valuation_core_properties.nonneg_degree_of_key_expressions D (S.w d) u (S.δ d) a z hS a hB.1).1, fun q => ?_⟩
  have hq := valuation_core_properties.nonneg_degree_of_key_expressions D (S.w d) u (S.δ d) a z hS _ (hB.2.1 q)
  exact ⟨hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩

end bounded_height_framework.valuation_family_main_theorem
