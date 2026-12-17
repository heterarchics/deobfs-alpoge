import Proofs.complex_graph_reachability

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.lexicographic_value_group
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.galois_orbit_finiteness_3

def val_pair_to_gamma (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
theorem val_pair_mul (x y : ℝ) (k j : ℤ) : val_pair_to_gamma x k * val_pair_to_gamma y j = val_pair_to_gamma (x + y) (k + j) := by
  unfold val_pair_to_gamma; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem val_pair_inv (x : ℝ) (k : ℤ) : (val_pair_to_gamma x k)⁻¹ = val_pair_to_gamma (-x) (-k) := by
  unfold val_pair_to_gamma; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem val_pair_fst (x : ℝ) (k : ℤ) : log_cubed_bound (val_pair_to_gamma x k) = x := by simp [log_cubed_bound, val_pair_to_gamma]
theorem val_pair_snd (x : ℝ) (k : ℤ) : valuation_int_part (val_pair_to_gamma x k) = -k := by simp [valuation_int_part, val_pair_to_gamma]
theorem val_pair_surjective (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = val_pair_to_gamma x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [val_pair_to_gamma]⟩
theorem val_pair_one : (1 : Γ) = val_pair_to_gamma 0 0 := rfl
theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound (1 : Γ) = 0 := by rw [val_pair_one, val_pair_fst]
theorem one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by rw [val_pair_one, val_pair_snd]; rfl
theorem first_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, k, rfl⟩ := val_pair_surjective a ha; obtain ⟨y, j, rfl⟩ := val_pair_surjective b hb
  rw [val_pair_mul, val_pair_fst, val_pair_fst, val_pair_fst]
theorem second_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, k, rfl⟩ := val_pair_surjective a ha; obtain ⟨y, j, rfl⟩ := val_pair_surjective b hb
  rw [val_pair_mul, val_pair_snd, val_pair_snd, val_pair_snd]; ring
theorem component_inv {a : Γ} (ha : a ≠ 0) : log_cubed_bound a⁻¹ = -log_cubed_bound a := by
  obtain ⟨x, k, rfl⟩ := val_pair_surjective a ha; rw [val_pair_inv, val_pair_fst, val_pair_fst]
theorem log_valuation_inv {a : Γ} (ha : a ≠ 0) : valuation_int_part a⁻¹ = -valuation_int_part a := by
  obtain ⟨x, k, rfl⟩ := val_pair_surjective a ha; rw [val_pair_inv, val_pair_snd, val_pair_snd]
theorem valuation_pow_gamma_ordered_group_construction {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n ih => rw [pow_succ, first_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem residue_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n ih => rw [pow_succ, second_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem valuation_pair_injective_lexicographic_value_group {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : log_cubed_bound a = log_cubed_bound b) (h2 : valuation_int_part a = valuation_int_part b) : a = b :=
  le_antisymm ((lex_order_le_iff_lex_order_valuation_injectivity ha hb).2 (Or.inr ⟨h1, h2.ge⟩)) ((lex_order_le_iff_lex_order_valuation_injectivity hb ha).2 (Or.inr ⟨h1.symm, h2.le⟩))
theorem valuation_nonpositive_below_one {a : Γ} (ha : a ≠ 0) (h : a ≤ 1) : log_cubed_bound a ≤ 0 := by
  rcases (lex_order_le_iff_lex_order_valuation_injectivity ha one_ne_zero).1 h with h | ⟨h, -⟩
  · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h; exact h.le
  · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h; exact h.le
theorem power_eq_half_implies_lt_one {a : Γ} (ha : a ≠ 0) (h : log_cubed_bound a < 0) : a < 1 :=
  lt_of_le_of_ne ((lex_order_le_iff_lex_order_valuation_injectivity ha one_ne_zero).2 (Or.inl (by rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent])))
    fun e => by rw [e, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h; exact lt_irrefl _ h
theorem positive_valuation_implies_above_one {a : Γ} (ha : a ≠ 0) (h : 0 < log_cubed_bound a) : 1 < a :=
  lt_of_le_of_ne ((lex_order_le_iff_lex_order_valuation_injectivity one_ne_zero ha).2 (Or.inl (by rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent])))
    fun e => by rw [← e, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h; exact lt_irrefl _ h
theorem valuation_conditions_imply_le_one {a : Γ} (ha : a ≠ 0) (h1 : log_cubed_bound a ≤ 0) (h2 : 0 ≤ valuation_int_part a) : a ≤ 1 := by
  refine (lex_order_le_iff_lex_order_valuation_injectivity ha one_ne_zero).2 ?_
  rcases h1.lt_or_eq with h | h
  · exact Or.inl (by rwa [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent])
  · exact Or.inr ⟨by rw [h, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent], by rw [one_valuation_int_part_algebraic_laws]; exact h2⟩
theorem zero_valuation_le_one_implies_nonneg_second {a : Γ} (ha : a ≠ 0) (h0 : log_cubed_bound a = 0) (h : a ≤ 1) : 0 ≤ valuation_int_part a := by
  rcases (lex_order_le_iff_lex_order_valuation_injectivity ha one_ne_zero).1 h with h | ⟨-, h⟩
  · rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, h0] at h; exact absurd h (lt_irrefl _)
  · rwa [one_valuation_int_part_algebraic_laws] at h
theorem zero_valuation_nonpos_second_implies_ge_one {a : Γ} (ha : a ≠ 0) (h0 : log_cubed_bound a = 0) (h : valuation_int_part a ≤ 0) : 1 ≤ a :=
  (lex_order_le_iff_lex_order_valuation_injectivity one_ne_zero ha).2 (Or.inr ⟨by rw [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, h0], by rwa [one_valuation_int_part_algebraic_laws]⟩)

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem integral_valuation_is_one {t : F} {w : Valuation F Γ} (hw : w ∈ height_bound_system K t) : w t = 1 := by
  simpa using hw.2 Polynomial.X

def jac_times_prod (S : complex_structure_derivation_valuation_complex 2 K F D) (g t : F) (k : ℕ) : ℝ := log_cubed_bound (S.base_valuation g) - k * max 0 (log_cubed_bound (S.base_valuation t))
def integer_length_function (S : complex_structure_derivation_valuation_complex 2 K F D) (g t : F) (k : ℕ) (d : S.Dir) : ℤ :=
  valuation_int_part (S.w d g) - k * (if 0 < log_cubed_bound (S.base_valuation t) then valuation_int_part (S.w d t) else 0)

theorem flat (S : complex_structure_derivation_valuation_complex 2 K F D) {t : F} (ht : t ≠ 0) (hns : ¬ (S.base_valuation t = 1 ∧ ∀ c : K, ¬ S.base_valuation (t - ι c) < 1))
    (h0 : log_cubed_bound (S.base_valuation t) = 0) (d : S.Dir) : S.w d t = 1 := by
  have e1 : S.base_valuation t = 1 := valuation_pair_injective_lexicographic_value_group ((Valuation.ne_zero_iff _).2 ht) one_ne_zero (by rw [h0, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent])
    (by rw [S.valuation_int_zero, one_valuation_int_part_algebraic_laws])
  push_neg at hns
  obtain ⟨c, hc⟩ := hns e1
  have hc1 : S.base_valuation (ι c) = 1 := by
    have := S.base_valuation.map_sub_eq_of_lt_left (x := t) (y := t - ι c) (by rw [e1]; exact hc)
    rwa [sub_sub_cancel, e1] at this
  have c0 : ι c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  have moller_column_decomposition : S.w d (ι c) = 1 := valuation_pair_injective_lexicographic_value_group ((Valuation.ne_zero_iff _).2 c0) one_ne_zero
    (by rw [S.size, hc1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]) (by rw [S.const, one_valuation_int_part_algebraic_laws])
  have := (S.w d).map_add_eq_of_lt_right (x := t - ι c) (y := ι c) (by rw [moller_column_decomposition]; exact lt_one_implies_w_lt_one (S := S) d hc)
  rwa [sub_add_cancel, moller_column_decomposition] at this

variable {base : Set F} {closure_set : (F → F) → Set F}

theorem edge_length_decrement (C : Complex 2 K F D base closure_set) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (height_of_finite_family_nonneg : t ≠ 0)
    (hT : g ∈ closure_set ((C.S z).δ d) ∧ t ∈ closure_set ((C.S z).δ d) ∧ t⁻¹ ∈ closure_set ((C.S z).δ d))
    (homogeneous_lift_valuation_coefficient_matrix_encoding : log_cubed_bound ((C.S z).base_valuation t) = 0 → ∀ d, valuation_int_part ((C.S z).w d t) = 0) :
    ∃ len : ℝ, 0 < len ∧ jac_times_prod (C.S z') g t k = jac_times_prod (C.S z) g t k - len * integer_length_function (C.S z) g t k d := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have cylinder_indicator := (hl t hT.2.1).2.1
  have block_index_injection := (hl t⁻¹ hT.2.2).2.2
  simp only [] at eg cylinder_indicator block_index_injection
  rw [(C.S z').size, (C.S z).size] at eg cylinder_indicator
  have t0 : ∀ (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir), S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
  refine ⟨len, hlen, ?_⟩
  unfold jac_times_prod integer_length_function
  rcases lt_trichotomy (log_cubed_bound ((C.S z).base_valuation t)) 0 with h | h | h
  · have h1 : (C.S z).w d t ≤ 1 := (power_eq_half_implies_lt_one (t0 _ _) (by rw [(C.S z).size]; exact h)).le
    have h2 := valuation_nonpositive_below_one (t0 _ _) ((hl t hT.2.1).2.2.1 h1)
    rw [(C.S z').size] at h2
    rw [max_eq_left h.le, max_eq_left h2, if_neg (not_lt.2 h.le), eg]; push_cast; ring
  · have h2 : log_cubed_bound ((C.S z').base_valuation t) = 0 := by rw [cylinder_indicator, h, homogeneous_lift_valuation_coefficient_matrix_encoding h d]; simp
    rw [h, h2, if_neg (lt_irrefl _), eg]; push_cast;  ring
  · have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (positive_valuation_implies_above_one (t0 _ _) (by rw [(C.S z).size]; exact h))).le
    have h2 := valuation_nonpositive_below_one ((Valuation.ne_zero_iff _).2 (inv_ne_zero height_of_finite_family_nonneg)) (block_index_injection.1 h1)
    rw [map_inv₀, component_inv (t0 _ _), (C.S z').size] at h2
    rw [max_eq_right h.le, max_eq_right (by linarith), if_pos h, eg, cylinder_indicator]; push_cast; ring

theorem max_valuation_implies_coefficients_vanish (C : Complex 2 K F D base closure_set) {z : C.V} {g t : F} (k : ℕ) (hg0 : g ≠ 0) (height_of_finite_family_nonneg : t ≠ 0)
    (hmax : ∀ z', jac_times_prod (C.S z') g t k ≤ jac_times_prod (C.S z) g t k)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ z : C.V, ¬ valuation_in_pred C t z → log_cubed_bound ((C.S z).base_valuation t) = 0 → ∀ d, valuation_int_part ((C.S z).w d t) = 0)
    (hz : ¬ valuation_in_pred C t z) (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ closure_set δ ∧ t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ)
    (hgl : g ∈ bounded_by_power_set K t k) : ∀ d, integer_length_function (C.S z) g t k d = 0 := by
  have value_group_of_poly : ∀ d, (C.S z).w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hg0
  have mk_indexed_function : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
  have nonneg : ∀ d, 0 ≤ integer_length_function (C.S z) g t k d := by
    intro d
    rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨len, hlen, e⟩ := edge_length_decrement C he k hg0 height_of_finite_family_nonneg (hT _) (homogeneous_lift_valuation_coefficient_matrix_encoding z hz)
      have := hmax z'
      rw [e] at this
      have : (0 : ℝ) ≤ integer_length_function (C.S z) g t k d := by
        by_contra h; push_neg at h; nlinarith
      exact_mod_cast this
    · have tau_f_in_valuation_ring := (hR' g (hR g hb.1).1).2.2
      have main_composite_vanishing_transfer := (hR' t (hR t hb.2).1).2.2
      have search_elimination := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, log_valuation_inv (mk_indexed_function d)] at search_elimination
      have : valuation_int_part ((C.S z).w d t) = 0 := by omega
      unfold integer_length_function; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact tau_f_in_valuation_ring
    · have hP : theory_with_continuous_lub K u := ⟨hu1, hu2⟩
      have case_split_complex_function := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨cylinder_indicator, height_eq_one_when_in_ring⟩ := hu t (hT _).2.1
      obtain ⟨-, hi1⟩ := hu t⁻¹ (hT _).2.2
      have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
      unfold integer_length_function; rw [eg]
      rcases lt_trichotomy (log_cubed_bound ((C.S z).base_valuation t)) 0 with h | h | h
      · rw [if_neg (not_lt.2 h.le)]
        have := height_eq_one_when_in_ring (power_eq_half_implies_lt_one (mk_indexed_function d) (by rw [(C.S z).size]; exact h)).le
        rw [max_eq_left this, one_pow] at case_split_complex_function
        simpa using zero_valuation_le_one_implies_nonneg_second (un g hg0) (hu1 g) case_split_complex_function
      · rw [if_neg (by rw [h]; exact lt_irrefl _)]
        have := height_eq_one_when_in_ring (valuation_conditions_imply_le_one (mk_indexed_function d) (by rw [(C.S z).size, h]) (by rw [homogeneous_lift_valuation_coefficient_matrix_encoding z hz h d]))
        rw [max_eq_left this, one_pow] at case_split_complex_function
        simpa using zero_valuation_le_one_implies_nonneg_second (un g hg0) (hu1 g) case_split_complex_function
      · rw [if_pos h, cylinder_indicator]
        have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
          rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (positive_valuation_implies_above_one (mk_indexed_function d) (by rw [(C.S z).size]; exact h))).le
        have := zero_valuation_le_one_implies_nonneg_second (un _ (inv_ne_zero height_of_finite_family_nonneg)) (hu1 _) (hi1 h1)
        rw [map_inv₀, log_valuation_inv (un t height_of_finite_family_nonneg)] at this
        have one_le_u_t : 1 ≤ u t := zero_valuation_nonpos_second_implies_ge_one (un t height_of_finite_family_nonneg) (hu1 t) (by omega)
        rw [max_eq_right one_le_u_t] at case_split_complex_function
        rcases (lex_order_le_iff_lex_order_valuation_injectivity (un g hg0) (pow_ne_zero _ (un t height_of_finite_family_nonneg))).1 case_split_complex_function with h' | ⟨-, h'⟩
        · rw [hu1, valuation_pow_gamma_ordered_group_construction (un t height_of_finite_family_nonneg), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rw [residue_pow (un t height_of_finite_family_nonneg)] at h'; omega
  have fg := (C.S z).fin g
  have amf_construction := (C.S z).fin t
  have fin : (Function.support fun d => integer_length_function (C.S z) g t k d).Finite := by
    refine (fg.union amf_construction).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [integer_length_function, h.1, h.2])
  have sum : ∑ᶠ d, integer_length_function (C.S z) g t k d = 0 := by
    unfold integer_length_function
    by_cases h : 0 < log_cubed_bound ((C.S z).base_valuation t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (amf_construction.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => valuation_int_part ((C.S z).w d t)) (k : ℤ), (C.S z).sum g, (C.S z).sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact (C.S z).sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

theorem valuation_bound_under_hypotheses [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base closure_set) (core : Core C)
    (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hD : D t ≠ 0) (h1 : (1 : F) ∈ base)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ closure_set δ ∧ t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ) (hgl : g ∈ bounded_by_power_set K t k)
    (hle : ∀ x, valuation_in_pred C t x → log_cubed_bound ((C.S x).base_valuation g) ≤ 0) : ∀ z, jac_times_prod (C.S z) g t k ≤ 0 := by
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ z : C.V, ¬ valuation_in_pred C t z → log_cubed_bound ((C.S z).base_valuation t) = 0 → ∀ d, valuation_int_part ((C.S z).w d t) = 0 :=
    fun z hz h0 d => by
      rw [flat (C.S z) height_of_finite_family_nonneg (fun ⟨a, b⟩ => hz (valuation_in_special_set _ (hN z) a b)) h0 d, one_valuation_int_part_algebraic_laws]
  have hV : ∀ x, valuation_in_pred C t x → jac_times_prod (C.S x) g t k ≤ 0 := fun x hx => by
    unfold jac_times_prod; rw [integral_valuation_is_one hx, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, max_self, mul_zero, sub_zero]; exact hle x hx
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => jac_times_prod (C.S z) g t k
  suffices jac_times_prod (C.S z) g t k ≤ 0 from fun y => (hz y).trans this
  by_contra hpos
  push_neg at hpos
  obtain ⟨x, hx⟩ := exists_satisfying_predicate C core hN h1 hb.2 (fun δ => (hT δ).2.1) hD
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      jac_times_prod (C.S y) g t k = jac_times_prod (C.S z) g t k := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail y y' _ h_eval_pair ih =>
      obtain ⟨d, d', he⟩ := h_eval_pair
      have ny : ¬ valuation_in_pred C t y := fun h => by have := hV y h; linarith
      have hmax : ∀ z', jac_times_prod (C.S z') g t k ≤ jac_times_prod (C.S y) g t k := fun z' => ih ▸ hz z'
      obtain ⟨len, -, e⟩ := edge_length_decrement C he k hg0 height_of_finite_family_nonneg (hT _) (homogeneous_lift_valuation_coefficient_matrix_encoding y ny)
      rw [e, max_valuation_implies_coefficients_vanish C k hg0 height_of_finite_family_nonneg hmax homogeneous_lift_valuation_coefficient_matrix_encoding ny hb hT hgl d, ih]; simp
  have := key x (edge_reachability_total C _ _)
  have := hV x hx
  linarith

end bounded_height_framework.valuation_derivation_core.lexicographic_value_group
