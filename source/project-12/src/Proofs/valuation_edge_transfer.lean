import Proofs.val_pair_gamma_map

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.local_approximation_and_group_action
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.galois_orbit_finiteness_3 bounded_height_framework.valuation_derivation_core.lexicographic_value_group

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem nat_le_pow_self_iterative_descent_bounds (S : complex_structure_derivation_valuation_complex 2 K F D) (hN : valuation_respects_norm K S.base_valuation) {c : K} (hc : ‖c‖ ≤ 1) (d : S.Dir) :
    S.w d (ι c) ≤ 1 := by
  have : S.base_valuation (ι c) ≤ 1 := by
    have := (hN c 1).2 (by rw [norm_one]; exact hc); rwa [map_one, Valuation.map_one] at this
  exact valuation_bound_trivial d this (S.const d c)

theorem valuation_lt_one_uniform (S : complex_structure_derivation_valuation_complex 2 K F D) {c : K} {d : S.Dir} (h : S.w d (ι c) < 1) (d' : S.Dir) :
    S.w d' (ι c) < 1 := by
  by_cases c0 : ι c = 0
  · rw [c0, Valuation.map_zero]; exact zero_lt_one
  have n : ∀ d, S.w d (ι c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 c0
  have l : log_cubed_bound (S.w d (ι c)) < 0 := by
    rcases (valuation_nonpositive_below_one (n d) h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (valuation_pair_injective_lexicographic_value_group (n d) one_ne_zero (by rw [h', log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]) (by rw [S.const, one_valuation_int_part_algebraic_laws])) h.ne
  rw [S.size] at l
  exact power_eq_half_implies_lt_one (n d') (by rw [S.size]; exact l)

theorem norm_le_one_from_valuation (S : complex_structure_derivation_valuation_complex 2 K F D) (hN : valuation_respects_norm K S.base_valuation) {c : K} {d : S.Dir} (h : S.w d (ι c) ≤ 1) :
    ‖c‖ ≤ 1 := by
  by_cases c0 : ι c = 0
  · rw [(map_eq_zero_iff _ (algebraMap K F).injective).1 c0, norm_zero]; exact zero_le_one
  have n := (Valuation.ne_zero_iff S.base_valuation).2 c0
  have l := valuation_nonpositive_below_one ((Valuation.ne_zero_iff _).2 c0) h
  rw [S.size] at l
  have : S.base_valuation (ι c) ≤ 1 := valuation_conditions_imply_le_one n l (by rw [S.valuation_int_zero])
  have := (hN c 1).1 (by rwa [map_one, Valuation.map_one])
  rwa [norm_one] at this

section
variable {base : Set F} {closure_set : (F → F) → Set F} (C : Complex 2 K F D base closure_set)

theorem valuation_power_bound_valuation_edge_transfer_bounds {t g : F} (k : ℕ) (height_of_finite_family_nonneg : t ≠ 0) (hg0 : g ≠ 0) (hb : g ∈ base ∧ t ∈ base)
    (hT : ∀ δ, g ∈ closure_set δ ∧ t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ) (hgl : g ∈ bounded_by_power_set K t k)
    (hmax : ∀ z, jac_times_prod (C.S z) g t k ≤ 0) {x : C.V} (hx : valuation_in_pred C t x) (hle : (C.S x).base_valuation g ≤ 1)
    (d : (C.S x).Dir) : (C.S x).w d g ≤ max 1 ((C.S x).w d t) ^ k := by
  have value_group_of_poly : ∀ (S : complex_structure_derivation_valuation_complex 2 K F D) d, S.w d g ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 hg0
  have mk_indexed_function : ∀ (S : complex_structure_derivation_valuation_complex 2 K F D) d, S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
  have canonical_valuation_bound : log_cubed_bound ((C.S x).w d t) = 0 := by rw [(C.S x).size, integral_valuation_is_one hx, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  have exp_local_factorization : log_cubed_bound ((C.S x).w d g) ≤ 0 := by
    rw [(C.S x).size]; exact valuation_nonpositive_below_one ((Valuation.ne_zero_iff _).2 hg0) hle
  rcases exp_local_factorization.lt_or_eq with hl | hl
  · exact (power_eq_half_implies_lt_one (value_group_of_poly _ d) hl).le.trans (one_le_pow₀ (le_max_left _ _))
  have Q : (0 ≤ valuation_int_part ((C.S x).w d t) → 0 ≤ valuation_int_part ((C.S x).w d g)) ∧
      (valuation_int_part ((C.S x).w d t) < 0 → k * valuation_int_part ((C.S x).w d t) ≤ valuation_int_part ((C.S x).w d g)) := by
    rcases C.kinds x d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨-, len, hlen, hl'⟩ := C.edge _ _ he
      have eg := (hl' g (hT _).1).2.1
      have cylinder_indicator := (hl' t (hT _).2.1).2.1
      simp only [] at eg cylinder_indicator
      rw [(C.S z').size] at eg cylinder_indicator
      have hm := hmax z'
      unfold jac_times_prod at hm
      rw [eg, cylinder_indicator, hl, canonical_valuation_bound] at hm
      constructor
      · intro h
        have : max 0 (0 - len * (valuation_int_part ((C.S x).w d t) : ℝ)) = 0 :=
          max_eq_left (by have h0 : (0 : ℝ) ≤ valuation_int_part ((C.S x).w d t) := (by exact_mod_cast h); nlinarith)
        rw [this] at hm
        have : (0 : ℝ) ≤ valuation_int_part ((C.S x).w d g) := by by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
      · intro h
        have h' : (valuation_int_part ((C.S x).w d t) : ℝ) < 0 := by exact_mod_cast h
        have : max 0 (0 - len * (valuation_int_part ((C.S x).w d t) : ℝ)) = 0 - len * valuation_int_part ((C.S x).w d t) :=
          max_eq_right (by nlinarith)
        rw [this] at hm
        have : (k : ℝ) * valuation_int_part ((C.S x).w d t) ≤ valuation_int_part ((C.S x).w d g) := by
          by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
    · have tau_f_in_valuation_ring := (hR' g (hR g hb.1).1).2.2
      have main_composite_vanishing_transfer := (hR' t (hR t hb.2).1).2.2
      have search_elimination := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, log_valuation_inv (mk_indexed_function _ d)] at search_elimination
      exact ⟨fun _ => tau_f_in_valuation_ring, fun h => by omega⟩
    · have hP : theory_with_continuous_lub K u := ⟨hu1, hu2⟩
      have case_split_complex_function := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨cylinder_indicator, -⟩ := hu t (hT _).2.1
      have un : ∀ y : F, y ≠ 0 → u y ≠ 0 := fun y hy => (Valuation.ne_zero_iff _).2 hy
      rw [eg, cylinder_indicator]
      constructor
      · intro h
        have : u t ≤ 1 := valuation_conditions_imply_le_one (un t height_of_finite_family_nonneg) (by rw [hu1]) h
        rw [max_eq_left this, one_pow] at case_split_complex_function
        exact zero_valuation_le_one_implies_nonneg_second (un g hg0) (hu1 g) case_split_complex_function
      · intro h
        have one_le_u_t : 1 ≤ u t := zero_valuation_nonpos_second_implies_ge_one (un t height_of_finite_family_nonneg) (hu1 t) h.le
        rw [max_eq_right one_le_u_t] at case_split_complex_function
        rcases (lex_order_le_iff_lex_order_valuation_injectivity (un g hg0) (pow_ne_zero _ (un t height_of_finite_family_nonneg))).1 case_split_complex_function with h' | ⟨-, h'⟩
        · rw [hu1, valuation_pow_gamma_ordered_group_construction (un t height_of_finite_family_nonneg), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rwa [residue_pow (un t height_of_finite_family_nonneg)] at h'
  rcases le_or_gt 0 (valuation_int_part ((C.S x).w d t)) with h | h
  · have : (C.S x).w d t ≤ 1 := valuation_conditions_imply_le_one (mk_indexed_function _ d) canonical_valuation_bound.le h
    rw [max_eq_left this, one_pow]
    exact valuation_conditions_imply_le_one (value_group_of_poly _ d) hl.le (Q.1 h)
  · have one_le_u_t : 1 ≤ (C.S x).w d t := zero_valuation_nonpos_second_implies_ge_one (mk_indexed_function _ d) canonical_valuation_bound h.le
    rw [max_eq_right one_le_u_t]
    refine (lex_order_le_iff_lex_order_valuation_injectivity (value_group_of_poly _ d) (pow_ne_zero _ (mk_indexed_function _ d))).2 (Or.inr ⟨?_, ?_⟩)
    · rw [valuation_pow_gamma_ordered_group_construction (mk_indexed_function _ d), canonical_valuation_bound, hl, mul_zero]
    · rw [residue_pow (mk_indexed_function _ d)]; exact Q.2 h
end

theorem transgen_preserves_predicate {α : Type*} {r : α → α → Prop} {P : α → Prop} (h : ∀ a b, r a b → P a → P b) {a b : α}
    (hab : Relation.TransGen r a b) (ha : P a) : P b := by
  induction hab with
  | single hs => exact h _ _ hs ha
  | tail _ hs ih => exact h _ _ hs ih

section steps
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {closure_set : (F → F) → Set F} (C : Complex 2 K F D base closure_set)

theorem valuation_inverse_lower_bound_valuation_edge_transfer_bounds {v : Valuation F Γ} {t : F} (height_of_finite_family_nonneg : t ≠ 0) (h : v t⁻¹ ≤ 1) : 1 ≤ v t :=
  calc (1 : Γ) = v (t * t⁻¹) := by rw [mul_inv_cancel₀ height_of_finite_family_nonneg, Valuation.map_one]
    _ = v t * v t⁻¹ := Valuation.map_mul _ _ _
    _ ≤ v t * 1 := mul_le_mul_right h _
    _ = v t := mul_one _

theorem inv_le_one' {v : Valuation F Γ} {t : F} (height_of_finite_family_nonneg : t ≠ 0) (h : 1 ≤ v t) : v t⁻¹ ≤ 1 := by
  by_contra b
  rw [not_le] at b
  have : (1 : Γ) < v t * v t⁻¹ := lt_of_lt_of_le b (le_mul_of_one_le_left' h)
  rw [← Valuation.map_mul, mul_inv_cancel₀ height_of_finite_family_nonneg, Valuation.map_one] at this
  exact lt_irrefl _ this

theorem valuation_edge_transfer_max_one (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation) {t m : F} (height_of_finite_family_nonneg : t ≠ 0) (h_tendsto : ∀ δ, t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ)
    (hm : m = 1 ∨ m = t) {e1 e2 : Σ x, (C.S x).Dir} (hs : complex_graph_edges C t e1 e2)
    (h : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t)) :
    (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) := by
  cases hs with
  | edge he =>
    obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
    have c1 := (hl t (h_tendsto _).1).2.2
    have c2 := (hl t⁻¹ (h_tendsto _).2).2.2
    rcases hm with rfl | rfl
    · rw [Valuation.map_one] at h ⊢
      have : (C.S e1.1).w e1.2 t ≤ 1 := by
        have := le_max_right 1 ((C.S e1.1).w e1.2 t); rwa [← h] at this
      exact (max_eq_left (c1.1 this)).symm
    · have : 1 ≤ (C.S e1.1).w e1.2 m := by
        have := le_max_left 1 ((C.S e1.1).w e1.2 m); rwa [← h] at this
      exact (max_eq_right (valuation_inverse_lower_bound_valuation_edge_transfer_bounds height_of_finite_family_nonneg (c2.1 (inv_le_one' height_of_finite_family_nonneg this)))).symm
  | good_tuple_drop d d' hz =>
    dsimp only at h ⊢
    rename_i z
    have hns : ¬ ((C.S z).base_valuation t = 1 ∧ ∀ c : K, ¬ (C.S z).base_valuation (t - ι c) < 1) := fun ⟨a, b⟩ =>
      hz (valuation_in_special_set _ (hN z) a b)
    rcases weighted_by_measure (C.S z) hns with hl | hg
    · rw [max_eq_left (hl d)] at h; rw [max_eq_left (hl d')]
      rcases hm with rfl | rfl
      · exact Valuation.map_one _
      · have relative_measure_of_cell_submodule : log_cubed_bound ((C.S z).base_valuation m) = 0 := by rw [← (C.S z).size d, h, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
        exact flat (C.S z) height_of_finite_family_nonneg hns relative_measure_of_cell_submodule d'
    · rw [max_eq_right (hg d).le] at h; rw [max_eq_right (hg d').le]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one] at h; exact absurd h (hg d).ne
      · rfl

theorem valuation_quotient_power_log_sub {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    log_cubed_bound (v (g / m ^ k)) = log_cubed_bound (v g) - k * log_cubed_bound (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, first_component_multiplicative hg (inv_ne_zero (pow_ne_zero _ hm)),
    component_inv (pow_ne_zero _ hm), valuation_pow_gamma_ordered_group_construction hm]; ring

theorem valuation_quotient_power_log_sub_alt {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    valuation_int_part (v (g / m ^ k)) = valuation_int_part (v g) - k * valuation_int_part (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, second_component_multiplicative hg (inv_ne_zero (pow_ne_zero _ hm)),
    log_valuation_inv (pow_ne_zero _ hm), residue_pow hm]; ring

theorem valuation_quotient_power_graph_bound (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation) {t g m : F} (k : ℕ) (height_of_finite_family_nonneg : t ≠ 0) (hg0 : g ≠ 0)
    (hm : m = 1 ∨ m = t) {z : C.V} (hz : ¬ valuation_in_pred C t z) {d : (C.S z).Dir}
    (h : (C.S z).w d m = max 1 ((C.S z).w d t)) :
    log_cubed_bound ((C.S z).base_valuation (g / m ^ k)) = jac_times_prod (C.S z) g t k ∧ ∀ d'', valuation_int_part ((C.S z).w d'' (g / m ^ k)) = integer_length_function (C.S z) g t k d'' := by
  have hns : ¬ ((C.S z).base_valuation t = 1 ∧ ∀ c : K, ¬ (C.S z).base_valuation (t - ι c) < 1) := fun ⟨a, b⟩ =>
    hz (valuation_in_special_set _ (hN z) a b)
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, height_of_finite_family_nonneg]
  have inv_fun_decode : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
  unfold jac_times_prod integer_length_function
  rcases lt_trichotomy (log_cubed_bound ((C.S z).base_valuation t)) 0 with hl | hl | hl
  ·
    have valuation_lt_one_preserved_valuation_transcendence_basis_3 : (C.S z).w d t < 1 := power_eq_half_implies_lt_one (inv_fun_decode _ height_of_finite_family_nonneg) (by rw [(C.S z).size]; exact hl)
    have e1 : m = 1 := by
      rcases hm with rfl | rfl
      · rfl
      · rw [max_eq_left valuation_lt_one_preserved_valuation_transcendence_basis_3.le] at h; exact absurd h valuation_lt_one_preserved_valuation_transcendence_basis_3.ne
    subst e1
    simp only [one_pow, div_one, max_eq_left hl.le, mul_zero, sub_zero, if_neg (not_lt.2 hl.le), implies_true,
      and_self]
  · have fl := flat (C.S z) height_of_finite_family_nonneg hns hl
    have period_matrix_col0 : (C.S z).base_valuation t = 1 := valuation_pair_injective_lexicographic_value_group (inv_fun_decode _ height_of_finite_family_nonneg) one_ne_zero (by rw [hl, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]) (by rw [(C.S z).valuation_int_zero, one_valuation_int_part_algebraic_laws])
    refine ⟨?_, fun d'' => ?_⟩
    · rw [valuation_quotient_power_log_sub k (inv_fun_decode _ hg0) (inv_fun_decode _ m0), hl, max_self, mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, mul_zero, sub_zero]
      · rw [period_matrix_col0, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, mul_zero, sub_zero]
    · rw [valuation_quotient_power_log_sub_alt k (inv_fun_decode _ hg0) (inv_fun_decode _ m0), if_neg (by rw [hl]; exact lt_irrefl _), mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, one_valuation_int_part_algebraic_laws, mul_zero, sub_zero]
      · rw [fl d'', one_valuation_int_part_algebraic_laws, mul_zero, sub_zero]
  ·
    have valuation_one_on_special_set : 1 < (C.S z).w d t := positive_valuation_implies_above_one (inv_fun_decode _ height_of_finite_family_nonneg) (by rw [(C.S z).size]; exact hl)
    have e1 : m = t := by
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, max_eq_right valuation_one_on_special_set.le] at h; exact absurd h.symm valuation_one_on_special_set.ne'
      · rfl
    subst e1
    refine ⟨?_, fun d'' => ?_⟩
    · rw [valuation_quotient_power_log_sub k (inv_fun_decode _ hg0) (inv_fun_decode _ height_of_finite_family_nonneg), max_eq_right hl.le]
    · rw [valuation_quotient_power_log_sub_alt k (inv_fun_decode _ hg0) (inv_fun_decode _ height_of_finite_family_nonneg), if_pos hl]

theorem valuation_edge_propagation_sub_lt_one (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation) {t g m : F} (k : ℕ) (height_of_finite_family_nonneg : t ≠ 0) (hg0 : g ≠ 0)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ closure_set δ ∧ t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ)
    (eval_nonzero_4 : ∀ δ, g / m ^ k ∈ closure_set δ) (hgl : g ∈ bounded_by_power_set K t k) (hmax : ∀ z, jac_times_prod (C.S z) g t k ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ closure_set ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    (hm : m = 1 ∨ m = t) {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : complex_graph_edges C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (boolean_component_weight : (C.S e1.1).w e1.2 (g / m ^ k - ι c) < 1) : (C.S e2.1).w e2.2 (g / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    refine hlast _ _ he _ (eval_nonzero_4 _) c ?_ boolean_component_weight
    rw [show g / m ^ k = (g / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le boolean_component_weight.le (nat_le_pow_self_iterative_descent_bounds _ (hN _) hc _))
  | good_tuple_drop d d' hz =>
    dsimp only at hI boolean_component_weight ⊢
    rename_i z
    have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, height_of_finite_family_nonneg]
    have x0 : g / m ^ k ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ m0)
    have inv_fun_decode : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
    obtain ⟨hlg, specialized_chart_implication⟩ := valuation_quotient_power_graph_bound C hN k height_of_finite_family_nonneg hg0 hm hz hI
    have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ z : C.V, ¬ valuation_in_pred C t z → log_cubed_bound ((C.S z).base_valuation t) = 0 → ∀ d, valuation_int_part ((C.S z).w d t) = 0 :=
      fun z hz h0 d => by rw [flat (C.S z) height_of_finite_family_nonneg (fun ⟨a, b⟩ => hz (valuation_in_special_set _ (hN z) a b)) h0 d, one_valuation_int_part_algebraic_laws]
    rcases (hmax z).lt_or_eq with hp | hp
    · have xl : ∀ d'', (C.S z).w d'' (g / m ^ k) < 1 := fun d'' =>
        power_eq_half_implies_lt_one (inv_fun_decode _ x0) (by rw [(C.S z).size, hlg]; exact hp)
      have cl : (C.S z).w d (ι c) < 1 := by
        rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d) boolean_component_weight)
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d') (valuation_lt_one_uniform _ cl d'))
    · have h_log_product_bound : ∀ z', jac_times_prod (C.S z') g t k ≤ jac_times_prod (C.S z) g t k := fun z' => (hmax z').trans hp.symm.le
      have h_valuation_transfer := max_valuation_implies_coefficients_vanish C k hg0 height_of_finite_family_nonneg h_log_product_bound homogeneous_lift_valuation_coefficient_matrix_encoding hz hb hT hgl
      have x1 : ∀ d'', (C.S z).w d'' (g / m ^ k) ≤ 1 := fun d'' =>
        valuation_conditions_imply_le_one (inv_fun_decode _ x0) (by rw [(C.S z).size, hlg, hp]) (by rw [specialized_chart_implication, h_valuation_transfer])
      obtain ⟨c', hc'⟩ := (C.S z).regular _ x1
      have l' : ∀ d'', (C.S z).w d'' (g / m ^ k - ι c') < 1 := fun d'' => lt_one_implies_w_lt_one (S := C.S z) d'' hc'
      have cd : (C.S z).w d (ι (c' - c)) < 1 := by
        rw [map_sub, show ι c' - ι c = (g / m ^ k - ι c) - (g / m ^ k - ι c') by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt boolean_component_weight (l' d))
      have h_cont_diff_2 := valuation_lt_one_uniform _ cd d'
      rw [map_sub] at h_cont_diff_2
      rw [show g / m ^ k - ι c = (g / m ^ k - ι c') + (ι c' - ι c) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (l' d') h_cont_diff_2)
end steps

section implies_sieve_eventually
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {closure_set : (F → F) → Set F}
  {C : Complex 2 K F D base closure_set}

theorem structure_property_gamma (core : Core C) (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation) (hc : ∀ x, valuation_dichotomy_main.set_derivative_valuation_condition (C.S x) ∅) {t : F}
    (hcov : ∀ w ∈ height_bound_system K t, ∃ x, (C.S x).base_valuation.IsEquiv w) (x0 : {x // valuation_in_pred C t x}) (G : Set (ℕ × F))
    (hD : D t ≠ 0) (h1 : (1 : F) ∈ base) (product_valuation_bound_relation_valuation_construction : t ∈ base) (approx_comap_prop : ∀ s ∈ G, s.2 ∈ base)
    (hT : ∀ δ, t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ ∧ ∀ s ∈ G, s.2 ∈ closure_set δ ∧ s.2 / t ^ s.1 ∈ closure_set δ)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ closure_set ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (param_matrix hc hcov x0).tendsto_cubic_bound G := by
  rintro ⟨k, g⟩ hs hgl hle
  dsimp only at hgl hle ⊢
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have h_tendsto : ∀ δ, t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ := fun δ => ⟨(hT δ).1, (hT δ).2.1⟩
  have h_trans_gen : ∀ {m : F}, m = 1 ∨ m = t → ∀ {e1 e2 : Σ x, (C.S x).Dir}, Relation.TransGen (complex_graph_edges C t) e1 e2 →
      (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t) → (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) :=
by
    intro m hm e1 e2 p h
    exact transgen_preserves_predicate (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t))
      (fun _ _ s h => valuation_edge_transfer_max_one C hN height_of_finite_family_nonneg h_tendsto hm s h) p h
  have mem : ∀ {m : F}, m ∈ ({1, t} : Set F) → m = 1 ∨ m = t := fun hm => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨fun x d => by rw [Valuation.map_zero]; exact zero_le', fun e e' he m hm h => ⟨h_trans_gen (mem hm) he h, 0, ?_, ?_⟩⟩
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
  have h_threshold_le_t : ∀ δ, g ∈ closure_set δ ∧ t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ := fun δ => ⟨((hT δ).2.2 _ hs).1, (hT δ).1, (hT δ).2.1⟩
  have hb : g ∈ base ∧ t ∈ base := ⟨approx_comap_prop _ hs, product_valuation_bound_relation_valuation_construction⟩
  have le_of_eq_translate : ∀ x, valuation_in_pred C t x → (C.S x).base_valuation g ≤ 1 := fun x hx => by
    have := hle _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have hlg : ∀ x, valuation_in_pred C t x → log_cubed_bound ((C.S x).base_valuation g) ≤ 0 := fun x hx =>
    valuation_nonpositive_below_one ((Valuation.ne_zero_iff _).2 hg0) (le_of_eq_translate x hx)
  have hmax := valuation_bound_under_hypotheses C core hN k hg0 hD h1 hb h_threshold_le_t hgl hlg
  have g1 : ∀ (x : {x // valuation_in_pred C t x}) d, (C.S x.1).w d g ≤ max 1 ((C.S x.1).w d t) ^ k := fun x d =>
    valuation_power_bound_valuation_edge_transfer_bounds C k height_of_finite_family_nonneg hg0 hb h_threshold_le_t hgl hmax x.2 (le_of_eq_translate _ x.2) d
  refine ⟨fun x d => g1 x d, fun e e' he m hm h => ?_⟩
  change (C.S e.1.1).w e.2 m = max 1 ((C.S e.1.1).w e.2 t) at h
  change (C.S e'.1.1).w e'.2 m = max 1 ((C.S e'.1.1).w e'.2 t) ∧ ∃ c : K,
    (C.S e.1.1).w e.2 (g / m ^ k - ι c) < 1 ∧ (C.S e'.1.1).w e'.2 (g / m ^ k - ι c) < 1
  have hm' := mem hm
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, height_of_finite_family_nonneg]
  have eval_nonzero_4 : ∀ δ, g / m ^ k ∈ closure_set δ := fun δ => by
    rcases hm' with rfl | rfl
    · rw [one_pow, div_one]; exact ((hT δ).2.2 _ hs).1
    · exact ((hT δ).2.2 _ hs).2
  have st : (C.S e.1.1).w e.2 (g / m ^ k) ≤ 1 := by
    have hw : (C.S e.1.1).w e.2 m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
    rw [map_div₀, Valuation.map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hw))]
    have := g1 e.1 e.2; rwa [← h] at this
  obtain ⟨c, h_s_c_ne_zero⟩ := (C.S e.1.1).value e.2 _ st
  have hc : ‖c‖ ≤ 1 := by
    refine norm_le_one_from_valuation (C.S e.1.1) (hN _) (d := e.2) ?_
    rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le st h_s_c_ne_zero.le)
  have res := transgen_preserves_predicate (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t) ∧
      (C.S e.1).w e.2 (g / m ^ k - ι c) < 1)
    (fun _ _ s ⟨hI, boolean_component_weight⟩ => ⟨valuation_edge_transfer_max_one C hN height_of_finite_family_nonneg h_tendsto hm' s hI,
      valuation_edge_propagation_sub_lt_one C hN k height_of_finite_family_nonneg hg0 hb h_threshold_le_t eval_nonzero_4 hgl hmax hlast hm' hc s hI boolean_component_weight⟩) he ⟨h, h_s_c_ne_zero⟩
  exact ⟨res.1, c, h_s_c_ne_zero, res.2⟩
end implies_sieve_eventually

end bounded_height_framework.valuation_derivation_core.local_approximation_and_group_action
