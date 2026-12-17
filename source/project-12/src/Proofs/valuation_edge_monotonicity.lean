import Proofs.val_pair_gamma_map

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.valuation_edge_monotonicity
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.galois_orbit_finiteness_3 bounded_height_framework.valuation_derivation_core.lexicographic_value_group

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem rank_mono_x {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  rcases (lex_order_le_iff_lex_order_valuation_injectivity ha hb).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le
theorem valuation_lt_iff {a b : Γ} (ha : a ≠ 0) (h : b = 0 ∨ log_cubed_bound b < log_cubed_bound a) : b < a := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.2 ha
  · by_cases hb : b = 0
    · rw [hb]; exact zero_lt_iff.2 ha
    exact lt_of_le_of_ne ((lex_order_le_iff_lex_order_valuation_injectivity hb ha).2 (Or.inl h)) fun e => by rw [e] at h; exact lt_irrefl _ h

theorem second_derivative (S : complex_structure_derivation_valuation_complex 2 K F D) {g h : F} (hg : g ≠ 0) (hh : S.base_valuation h = 0 ∨ log_cubed_bound (S.base_valuation h) < log_cubed_bound (S.base_valuation g)) :
    S.base_valuation (g + h) = S.base_valuation g ∧ ∀ d, S.w d (g + h) = S.w d g := by
  have l := valuation_lt_iff ((Valuation.ne_zero_iff _).2 hg) hh
  exact ⟨S.base_valuation.map_add_eq_of_lt_left l, fun d => (S.w d).map_add_eq_of_lt_left (strict_implies_w_strict (S := S) d l)⟩

variable {base : Set F} {closure_set : (F → F) → Set F}

theorem edge_valuation_decrease_valuation_edge_monotonicity (C : Complex 2 K F D base closure_set) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (height_of_finite_family_nonneg : t ≠ 0)
    (hT : g ∈ closure_set ((C.S z).δ d) ∧ t ∈ closure_set ((C.S z).δ d)) (h0 : log_cubed_bound ((C.S z).base_valuation t) = 0) :
    ∃ len : ℝ, 0 < len ∧ jac_times_prod (C.S z') g t k =
      jac_times_prod (C.S z) g t k - len * (valuation_int_part ((C.S z).w d g) - k * min 0 (valuation_int_part ((C.S z).w d t)) : ℤ) := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have cylinder_indicator := (hl t hT.2).2.1
  rw [(C.S z').size, (C.S z).size] at eg cylinder_indicator
  refine ⟨len, hlen, ?_⟩
  unfold jac_times_prod
  rw [eg, cylinder_indicator, h0, max_self]
  rcases le_total 0 (valuation_int_part ((C.S z).w d t)) with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [show (0 : ℝ) ≤ valuation_int_part ((C.S z).w d t) by exact_mod_cast h])]
    push_cast; ring
  · rw [min_eq_right h, max_eq_right (by nlinarith [show (valuation_int_part ((C.S z).w d t) : ℝ) ≤ 0 by exact_mod_cast h])]
    push_cast; ring

theorem nonneg_valuation_edge_monotonicity (C : Complex 2 K F D base closure_set) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (height_of_finite_family_nonneg : t ≠ 0) (product_valuation_bound_relation_valuation_construction : t ∈ base) (hT : g ∈ closure_set ((C.S z).δ d) ∧ t ∈ closure_set ((C.S z).δ d) ∧ t⁻¹ ∈ closure_set ((C.S z).δ d))
    (homogeneous_lift_valuation_coefficient_matrix_encoding : log_cubed_bound ((C.S z).base_valuation t) = 0 → ∀ d, valuation_int_part ((C.S z).w d t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → jac_times_prod (C.S z') g t k ≤ jac_times_prod (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, theory_with_continuous_lub K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    0 ≤ integer_length_function (C.S z) g t k d := by
  have mk_indexed_function : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := edge_length_decrement C he k hg0 height_of_finite_family_nonneg hT homogeneous_lift_valuation_coefficient_matrix_encoding
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ integer_length_function (C.S z) g t k d := by
      by_contra h; push_neg at h; nlinarith
    exact_mod_cast this
  · have tau_f_in_valuation_ring := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have main_composite_vanishing_transfer := (hR' t (hR t product_valuation_bound_relation_valuation_construction).1).2.2
    have search_elimination := (hR' t⁻¹ (hR t product_valuation_bound_relation_valuation_construction).2).2.2
    rw [map_inv₀, log_valuation_inv (mk_indexed_function d)] at search_elimination
    have : valuation_int_part ((C.S z).w d t) = 0 := by omega
    unfold integer_length_function; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact tau_f_in_valuation_ring
  · have hP : theory_with_continuous_lub K u := ⟨hu1, hu2⟩
    have case_split_complex_function := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨cylinder_indicator, height_eq_one_when_in_ring⟩ := hu t hT.2.1
    obtain ⟨-, hi1⟩ := hu t⁻¹ hT.2.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    unfold integer_length_function; rw [eg]
    rcases lt_trichotomy (log_cubed_bound ((C.S z).base_valuation t)) 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le)]
      have := height_eq_one_when_in_ring (power_eq_half_implies_lt_one (mk_indexed_function d) (by rw [(C.S z).size]; exact h)).le
      rw [max_eq_left this, one_pow] at case_split_complex_function
      simpa using zero_valuation_le_one_implies_nonneg_second (un g hg0) (hu1 g) case_split_complex_function
    · rw [if_neg (by rw [h]; exact lt_irrefl _)]
      have := height_eq_one_when_in_ring (valuation_conditions_imply_le_one (mk_indexed_function d) (by rw [(C.S z).size, h]) (by rw [homogeneous_lift_valuation_coefficient_matrix_encoding h d]))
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

theorem derivation_lower_bound (C : Complex 2 K F D base closure_set) {z : C.V} (d : (C.S z).Dir) {g t : F} (k : ℕ) (hg0 : g ≠ 0)
    (height_of_finite_family_nonneg : t ≠ 0) (product_valuation_bound_relation_valuation_construction : t ∈ base) (hT : g ∈ closure_set ((C.S z).δ d) ∧ t ∈ closure_set ((C.S z).δ d))
    (h0 : log_cubed_bound ((C.S z).base_valuation t) = 0)
    (hE : ∀ z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → jac_times_prod (C.S z') g t k ≤ jac_times_prod (C.S z) g t k)
    (hF : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → (∀ x ∈ R, D x ∈ R ∧ (C.S z).δ d x ∈ R) → g ∈ R)
    (hU : ∀ u : Valuation F Γ, theory_with_continuous_lub K u → (∀ x, u ((C.S z).δ d x) ≤ u x) → u g ≤ max 1 (u t) ^ k) :
    k * min 0 (valuation_int_part ((C.S z).w d t)) ≤ valuation_int_part ((C.S z).w d g) := by
  rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, hu3, hu⟩
  · obtain ⟨len, hlen, e⟩ := edge_valuation_decrease_valuation_edge_monotonicity C he k hg0 height_of_finite_family_nonneg hT h0
    have := hE z' d' he
    rw [e] at this
    have : (0 : ℝ) ≤ ((valuation_int_part ((C.S z).w d g) - k * min 0 (valuation_int_part ((C.S z).w d t)) : ℤ) : ℝ) := by
      by_contra h; push_neg at h; nlinarith
    have h2 : 0 ≤ valuation_int_part ((C.S z).w d g) - k * min 0 (valuation_int_part ((C.S z).w d t)) := by exact_mod_cast this
    omega
  · have tau_f_in_valuation_ring := (hR' g (hF R hR fun x hx => ⟨(hR' x hx).1, (hR' x hx).2.1⟩)).2.2
    have main_composite_vanishing_transfer := (hR' t (hR t product_valuation_bound_relation_valuation_construction).1).2.2
    have : min 0 (valuation_int_part ((C.S z).w d t)) = 0 := min_eq_left main_composite_vanishing_transfer
    rw [this, mul_zero]; exact tau_f_in_valuation_ring
  · have hP : theory_with_continuous_lub K u := ⟨hu1, hu2⟩
    have case_split_complex_function := hU u hP hu3
    obtain ⟨eg, -⟩ := hu g hT.1
    obtain ⟨cylinder_indicator, -⟩ := hu t hT.2
    have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
    rw [eg, cylinder_indicator]
    rcases le_total 0 (valuation_int_part (u t)) with h | h
    · rw [min_eq_left h, mul_zero]
      rw [max_eq_left (valuation_conditions_imply_le_one (un t height_of_finite_family_nonneg) (by rw [hu1]) h), one_pow] at case_split_complex_function
      exact zero_valuation_le_one_implies_nonneg_second (un g hg0) (hu1 g) case_split_complex_function
    · rw [min_eq_right h]
      rw [max_eq_right (zero_valuation_nonpos_second_implies_ge_one (un t height_of_finite_family_nonneg) (hu1 t) h)] at case_split_complex_function
      rcases (lex_order_le_iff_lex_order_valuation_injectivity (un g hg0) (pow_ne_zero _ (un t height_of_finite_family_nonneg))).1 case_split_complex_function with h' | ⟨-, h'⟩
      · rw [hu1, valuation_pow_gamma_ordered_group_construction (un t height_of_finite_family_nonneg), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
      · rw [residue_pow (un t height_of_finite_family_nonneg)] at h'; exact h'

theorem zero_if_nonneg (S : complex_structure_derivation_valuation_complex 2 K F D) {g t : F} (k : ℕ) (nonneg : ∀ d, 0 ≤ integer_length_function S g t k d) : ∀ d, integer_length_function S g t k d = 0 := by
  have fg := S.fin g
  have amf_construction := S.fin t
  have fin : (Function.support fun d => integer_length_function S g t k d).Finite := by
    refine (fg.union amf_construction).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [integer_length_function, h.1, h.2])
  have sum : ∑ᶠ d, integer_length_function S g t k d = 0 := by
    unfold integer_length_function
    by_cases h : 0 < log_cubed_bound (S.base_valuation t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (amf_construction.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => valuation_int_part (S.w d t)) (k : ℤ), S.sum g, S.sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact S.sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

section flat_case_split
variable (C : Complex 2 K F D base closure_set) (bool_independent_t : (F → F) → F) (t : F) (k : ℕ) (θ : ℝ)

def def_vertex_valuation (z : C.V) : ℝ := if bool_independent_t (C.S z).δ0 = 0 then θ else jac_times_prod (C.S z) (bool_independent_t (C.S z).δ0) t k

structure good_tuple_structure_truncated_gauge_approximation : Prop where
  tm : ∀ δ, bool_independent_t δ ∈ closure_set δ ∧ t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ
  m_theorem : ∀ R : Subalgebra K F, (∀ x ∈ base, x ∈ R ∧ x⁻¹ ∈ R) → ∀ δ : F → F, (∀ x ∈ R, D x ∈ R ∧ δ x ∈ R) → bool_independent_t δ ∈ R
  pl : ∀ (δ : F → F) (u : Valuation F Γ), theory_with_continuous_lub K u → (∀ x, u (δ x) ≤ u x) → u (bool_independent_t δ) ≤ max 1 (u t) ^ k
  cl : ∀ z (d : (C.S z).Dir), (C.S z).base_valuation (bool_independent_t ((C.S z).δ d) - bool_independent_t (C.S z).δ0) = 0 ∨
    log_cubed_bound ((C.S z).base_valuation (bool_independent_t ((C.S z).δ d) - bool_independent_t (C.S z).δ0)) ≤ θ + k * max 0 (log_cubed_bound ((C.S z).base_valuation t))
end flat_case_split

variable {C : Complex 2 K F D base closure_set} {bool_independent_t : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem derivations_agree_under_bound (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t k θ) {z : C.V} (h0 : bool_independent_t (C.S z).δ0 ≠ 0)
    (hM : θ < jac_times_prod (C.S z) (bool_independent_t (C.S z).δ0) t k) (d : (C.S z).Dir) :
    (C.S z).base_valuation (bool_independent_t ((C.S z).δ d)) = (C.S z).base_valuation (bool_independent_t (C.S z).δ0) ∧
      ∀ d', (C.S z).w d' (bool_independent_t ((C.S z).δ d)) = (C.S z).w d' (bool_independent_t (C.S z).δ0) := by
  have := second_derivative (C.S z) h0 (h := bool_independent_t ((C.S z).δ d) - bool_independent_t (C.S z).δ0) (by
    rcases hF.cl z d with h | h
    · exact Or.inl h
    · right; unfold jac_times_prod at hM; linarith)
  rwa [add_sub_cancel] at this

theorem delta_val_bound_by_max (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t k θ) (z : C.V) (d : (C.S z).Dir) (hd : bool_independent_t ((C.S z).δ d) ≠ 0) :
    jac_times_prod (C.S z) (bool_independent_t ((C.S z).δ d)) t k ≤ max (def_vertex_valuation C bool_independent_t t k θ z) θ := by
  have e : bool_independent_t ((C.S z).δ d) = bool_independent_t (C.S z).δ0 + (bool_independent_t ((C.S z).δ d) - bool_independent_t (C.S z).δ0) := by ring
  have nd : (C.S z).base_valuation (bool_independent_t ((C.S z).δ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 hd
  have ultrafilter_primes_congruent_one := (C.S z).base_valuation.map_add (bool_independent_t (C.S z).δ0) (bool_independent_t ((C.S z).δ d) - bool_independent_t (C.S z).δ0)
  rw [← e] at ultrafilter_primes_congruent_one
  unfold def_vertex_valuation jac_times_prod
  rcases max_cases ((C.S z).base_valuation (bool_independent_t (C.S z).δ0)) ((C.S z).base_valuation (bool_independent_t ((C.S z).δ d) - bool_independent_t (C.S z).δ0)) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm] at ultrafilter_primes_congruent_one
    by_cases h0 : bool_independent_t (C.S z).δ0 = 0
    · rw [h0, map_zero] at ultrafilter_primes_congruent_one; exact absurd (le_antisymm ultrafilter_primes_congruent_one zero_le') nd
    · rw [if_neg h0]
      have := rank_mono_x nd ((Valuation.ne_zero_iff _).2 h0) ultrafilter_primes_congruent_one
      exact le_max_of_le_left (by linarith)
  · rw [hm] at ultrafilter_primes_congruent_one
    have bilinear_form_nondegenerate_on_S : (C.S z).base_valuation (bool_independent_t ((C.S z).δ d) - bool_independent_t (C.S z).δ0) ≠ 0 := fun e0 => by
      rw [e0] at ultrafilter_primes_congruent_one; exact nd (le_antisymm ultrafilter_primes_congruent_one zero_le')
    have l1 := rank_mono_x nd bilinear_form_nondegenerate_on_S ultrafilter_primes_congruent_one
    rcases hF.cl z d with h | h
    · exact absurd h bilinear_form_nondegenerate_on_S
    · exact le_max_of_le_right (by linarith)

theorem max_height_propagation (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t k θ) {z : C.V} (height_of_finite_family_nonneg : t ≠ 0) (product_valuation_bound_relation_valuation_construction : t ∈ base)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : log_cubed_bound ((C.S z).base_valuation t) = 0 → ∀ d, valuation_int_part ((C.S z).w d t) = 0)
    (hM : θ < def_vertex_valuation C bool_independent_t t k θ z) (hmax : ∀ z', def_vertex_valuation C bool_independent_t t k θ z' ≤ def_vertex_valuation C bool_independent_t t k θ z) :
    (∀ d, integer_length_function (C.S z) (bool_independent_t (C.S z).δ0) t k d = 0) ∧
      ∀ z' d d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → def_vertex_valuation C bool_independent_t t k θ z' = def_vertex_valuation C bool_independent_t t k θ z := by
  have h0 : bool_independent_t (C.S z).δ0 ≠ 0 := fun h => by unfold def_vertex_valuation at hM; rw [if_pos h] at hM; exact lt_irrefl _ hM
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : def_vertex_valuation C bool_independent_t t k θ z = jac_times_prod (C.S z) (bool_independent_t (C.S z).δ0) t k := by unfold def_vertex_valuation; rw [if_neg h0]
  rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds] at hM hmax
  have cd := derivations_agree_under_bound hF h0 hM
  have nd : ∀ d, bool_independent_t ((C.S z).δ d) ≠ 0 := fun d h => by
    have := (cd d).1; rw [h, map_zero] at this; exact h0 ((Valuation.zero_iff _).1 this.symm)
  have pd : ∀ d, jac_times_prod (C.S z) (bool_independent_t ((C.S z).δ d)) t k = jac_times_prod (C.S z) (bool_independent_t (C.S z).δ0) t k := fun d => by
    unfold jac_times_prod; rw [(cd d).1]
  have tail_span : ∀ d z' d', C.Edge ⟨z, d⟩ ⟨z', d'⟩ → jac_times_prod (C.S z') (bool_independent_t ((C.S z).δ d)) t k ≤ jac_times_prod (C.S z) (bool_independent_t ((C.S z).δ d)) t k := by
    intro d z' d' he
    have h_delta_eq_2 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
    rw [pd d, h_delta_eq_2]
    refine (delta_val_bound_by_max hF z' d' (h_delta_eq_2 ▸ nd d)).trans (max_le (hmax z') hM.le)
  have nonneg : ∀ d, 0 ≤ integer_length_function (C.S z) (bool_independent_t (C.S z).δ0) t k d := fun d => by
    have := nonneg_valuation_edge_monotonicity C d k (nd d) height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction (hF.tm _) homogeneous_lift_valuation_coefficient_matrix_encoding (tail_span d)
      (fun R hR hR' => hF.m_theorem R hR _ hR') (fun u hu hu' => hF.pl _ u hu hu')
    unfold integer_length_function at this ⊢; rwa [(cd d).2 d] at this
  have zero := zero_if_nonneg (C.S z) k nonneg
  refine ⟨zero, fun z' d d' he => le_antisymm (derivation_mul_valuation_bound_valuation_quadratic_form_bounds ▸ hmax z') ?_⟩
  have h_delta_eq_2 : (C.S z).δ d = (C.S z').δ d' := (C.edge _ _ he).1
  obtain ⟨len, -, e⟩ := edge_length_decrement C he k (nd d) height_of_finite_family_nonneg (hF.tm _) homogeneous_lift_valuation_coefficient_matrix_encoding
  have norm_nonneg_z : integer_length_function (C.S z) (bool_independent_t ((C.S z).δ d)) t k d = 0 := by
    have := zero d; unfold integer_length_function at this ⊢; rwa [(cd d).2 d]
  rw [norm_nonneg_z, Int.cast_zero, mul_zero, sub_zero, pd d] at e
  have := delta_val_bound_by_max hF z' d' (h_delta_eq_2 ▸ nd d)
  rw [← h_delta_eq_2, e] at this
  rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds]
  rcases le_max_iff.1 this with h | h
  · exact h
  · exact absurd h (not_le.2 hM)

theorem height_preservation_to_base (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t k θ) (height_of_finite_family_nonneg : t ≠ 0) (product_valuation_bound_relation_valuation_construction : t ∈ base)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ z : C.V, ¬ valuation_in_pred C t z → log_cubed_bound ((C.S z).base_valuation t) = 0 → ∀ d, valuation_int_part ((C.S z).w d t) = 0) {z : C.V}
    (hM : θ < def_vertex_valuation C bool_independent_t t k θ z) (hmax : ∀ z', def_vertex_valuation C bool_independent_t t k θ z' ≤ def_vertex_valuation C bool_independent_t t k θ z) {x0 : C.V} (hx0 : valuation_in_pred C t x0) :
    ∃ x, valuation_in_pred C t x ∧ def_vertex_valuation C bool_independent_t t k θ x = def_vertex_valuation C bool_independent_t t k θ z := by
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      (∃ x, valuation_in_pred C t x ∧ def_vertex_valuation C bool_independent_t t k θ x = def_vertex_valuation C bool_independent_t t k θ z) ∨ def_vertex_valuation C bool_independent_t t k θ y = def_vertex_valuation C bool_independent_t t k θ z := by
    intro y hy
    induction hy with
    | refl => exact Or.inr rfl
    | @tail y y' _ h_eval_pair ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases boolean_component_weight : valuation_in_pred C t y
        · exact Or.inl ⟨y, boolean_component_weight, h⟩
        · obtain ⟨d, d', he⟩ := h_eval_pair
          right
          have := (max_height_propagation hF height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction (homogeneous_lift_valuation_coefficient_matrix_encoding y boolean_component_weight) (by rw [h]; exact hM) (fun z' => by rw [h]; exact hmax z')).2 y' d d' he
          rw [this, h]
  rcases key x0 (edge_reachability_total C _ _) with h | h
  · exact h
  · exact ⟨x0, hx0, h⟩

theorem valuation_of_t_minus_image {t : F} {w : Valuation F Γ} (hw : w ∈ height_bound_system K t) (c : K) : 1 ≤ w (t - ι c) := by
  have e := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
      if_neg one_ne_zero, sub_zero]; exact one_ne_zero
  have := Finset.le_sup (f := fun n => w (ι ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← e] at this
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero,
    map_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  exact this

theorem both (S : complex_structure_derivation_valuation_complex 2 K F D) {A B : F} {M : ℝ} (hA : A ≠ 0) (h_extra_13 : log_cubed_bound (S.base_valuation A) = M) (hM : 0 < M)
    (hB : B = 0 ∨ log_cubed_bound (S.base_valuation B) ≤ M) (hs : S.base_valuation (A + B) ≤ 1) : B ≠ 0 ∧ log_cubed_bound (S.base_valuation B) = M := by
  have norm_sup : S.base_valuation A ≠ 0 := (Valuation.ne_zero_iff _).2 hA
  by_contra hc
  have lt : S.base_valuation B = 0 ∨ log_cubed_bound (S.base_valuation B) < log_cubed_bound (S.base_valuation A) := by
    by_cases index_three : B = 0
    · exact Or.inl (by rw [index_three, map_zero])
    · right; rcases hB with h | h
      · exact absurd h index_three
      · rw [h_extra_13]; exact lt_of_le_of_ne h fun e => hc ⟨index_three, e⟩
  have := (second_derivative S hA lt).1
  rw [this] at hs
  have := valuation_nonpositive_below_one norm_sup hs
  linarith

theorem two_function_contradiction {f_prime : (F → F) → F} (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t 3 θ) (hF' : good_tuple_structure_truncated_gauge_approximation C f_prime t 3 θ) (hθ : θ < 0) (height_of_finite_family_nonneg : t ≠ 0)
    (product_valuation_bound_relation_valuation_construction : t ∈ base) {x : C.V} (hx : valuation_in_pred C t x) {M : ℝ} (hM : 0 < M)
    (hY : ∀ z, def_vertex_valuation C bool_independent_t t 3 θ z ≤ M) (hY' : ∀ z, def_vertex_valuation C f_prime t 3 θ z ≤ M)
    (hat : def_vertex_valuation C bool_independent_t t 3 θ x = M ∨ def_vertex_valuation C f_prime t 3 θ x = M)
    (hs : (C.S x).base_valuation (t ^ 7 * bool_independent_t (C.S x).δ0 + f_prime (C.S x).δ0) ≤ 1) : False := by
  set S := C.S x with hS
  have t1 : S.base_valuation t = 1 := integral_valuation_is_one hx
  have relative_measure_of_cell_submodule : log_cubed_bound (S.base_valuation t) = 0 := by rw [t1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  have mk_indexed_function : ∀ d, S.w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
  have h_interp_eq_log_cubed : ∀ g : F, jac_times_prod S g t 3 = log_cubed_bound (S.base_valuation g) := fun g => by unfold jac_times_prod; rw [relative_measure_of_cell_submodule, max_self, mul_zero, sub_zero]
  have lift_to_zmod_p_pow : ∀ (G : (F → F) → F), G S.δ0 ≠ 0 → def_vertex_valuation C G t 3 θ x = log_cubed_bound (S.base_valuation (G S.δ0)) := fun G h => by
    unfold def_vertex_valuation; rw [if_neg h, h_interp_eq_log_cubed]
  have pair_zero_eq_encode_decode_state : ∀ (G : (F → F) → F), G S.δ0 = 0 ∨ log_cubed_bound (S.base_valuation (G S.δ0)) ≤ def_vertex_valuation C G t 3 θ x := fun G => by
    by_cases h : G S.δ0 = 0
    · exact Or.inl h
    · exact Or.inr (lift_to_zmod_p_pow G h).ge
  have roundtrip : ∀ g : F, S.base_valuation (t ^ 7 * g) = S.base_valuation g := fun g => by rw [map_mul, map_pow, t1, one_pow, one_mul]
  obtain ⟨covering_property_fast_growing_bounds_algebraic, fg_subalgebra_separation, delta_ne_zero, log_cubed_bound_eq⟩ : bool_independent_t S.δ0 ≠ 0 ∧ log_cubed_bound (S.base_valuation (bool_independent_t S.δ0)) = M ∧ f_prime S.δ0 ≠ 0 ∧ log_cubed_bound (S.base_valuation (f_prime S.δ0)) = M := by
    rcases hat with h | h
    · have h0 : bool_independent_t S.δ0 ≠ 0 := fun e => by unfold def_vertex_valuation at h; rw [if_pos e] at h; linarith
      have hm : log_cubed_bound (S.base_valuation (bool_independent_t S.δ0)) = M := by rw [← lift_to_zmod_p_pow _ h0]; exact h
      have := both S (A := t ^ 7 * bool_independent_t S.δ0) (B := f_prime S.δ0) (mul_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) h0) (by rw [roundtrip, hm]) hM
        (by rcases pair_zero_eq_encode_decode_state f_prime with e | e; exact Or.inl e; exact Or.inr (e.trans (hY' x))) hs
      exact ⟨h0, hm, this⟩
    · have h0 : f_prime S.δ0 ≠ 0 := fun e => by unfold def_vertex_valuation at h; rw [if_pos e] at h; linarith
      have hm : log_cubed_bound (S.base_valuation (f_prime S.δ0)) = M := by rw [← lift_to_zmod_p_pow _ h0]; exact h
      have := both S (A := f_prime S.δ0) (B := t ^ 7 * bool_independent_t S.δ0) h0 hm hM
        (by rcases pair_zero_eq_encode_decode_state bool_independent_t with e | e
            · exact Or.inl (by rw [e, mul_zero])
            · exact Or.inr (by rw [roundtrip]; exact e.trans (hY x))) (by rwa [add_comm])
      have covering_property_fast_growing_bounds_algebraic : bool_independent_t S.δ0 ≠ 0 := fun e => this.1 (by rw [e, mul_zero])
      exact ⟨covering_property_fast_growing_bounds_algebraic, by rw [← roundtrip]; exact this.2, h0, hm⟩
  have local_vector : ∀ (G : (F → F) → F), good_tuple_structure_truncated_gauge_approximation C G t 3 θ → G S.δ0 ≠ 0 → log_cubed_bound (S.base_valuation (G S.δ0)) = M →
      (∀ z, def_vertex_valuation C G t 3 θ z ≤ M) → ∀ d, 3 * min 0 (valuation_int_part (S.w d t)) ≤ valuation_int_part (S.w d (G S.δ0)) := by
    intro G hG permuted_u_nonzero ceil_ratio_k h_comap_aeval d
    have hM' : θ < jac_times_prod S (G S.δ0) t 3 := by rw [h_interp_eq_log_cubed, ceil_ratio_k]; linarith
    have cd := derivations_agree_under_bound hG permuted_u_nonzero hM'
    have nd : G (S.δ d) ≠ 0 := fun h => by
      have := (cd d).1; rw [h, map_zero] at this; exact permuted_u_nonzero ((Valuation.zero_iff _).1 this.symm)
    have := derivation_lower_bound C d 3 nd height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction ⟨(hG.tm _).1, (hG.tm _).2.1⟩ relative_measure_of_cell_submodule (fun z' d' he => by
        have h_delta_eq_2 : S.δ d = (C.S z').δ d' := (C.edge _ _ he).1
        rw [h_delta_eq_2]
        refine (delta_val_bound_by_max hG z' d' (h_delta_eq_2 ▸ nd)).trans (max_le (h_comap_aeval z') ?_) |>.trans (le_of_eq ?_)
        · linarith
        · rw [← h_delta_eq_2, h_interp_eq_log_cubed, (cd d).1, ceil_ratio_k])
      (fun R hR hR' => hG.m_theorem R hR _ hR') (fun u hu hu' => hG.pl _ u hu hu')
    rwa [(cd d).2 d] at this
  have h_deficiency := local_vector bool_independent_t hF covering_property_fast_growing_bounds_algebraic fg_subalgebra_separation hY
  have h_lifted_deriv := local_vector f_prime hF' delta_ne_zero log_cubed_bound_eq hY'
  have weight_strict_inequality_implication : ∀ d, valuation_int_part (S.w d (f_prime S.δ0)) = 7 * valuation_int_part (S.w d t) + valuation_int_part (S.w d (bool_independent_t S.δ0)) := by
    intro d
    have a0 : S.w d (t ^ 7 * bool_independent_t S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) covering_property_fast_growing_bounds_algebraic)
    have index_three : S.w d (f_prime S.δ0) ≠ 0 := (Valuation.ne_zero_iff _).2 delta_ne_zero
    have option_elim_int : valuation_int_part (S.w d (t ^ 7 * bool_independent_t S.δ0)) = 7 * valuation_int_part (S.w d t) + valuation_int_part (S.w d (bool_independent_t S.δ0)) := by
      rw [map_mul, map_pow, second_component_multiplicative (pow_ne_zero _ (mk_indexed_function d)) ((Valuation.ne_zero_iff _).2 covering_property_fast_growing_bounds_algebraic), residue_pow (mk_indexed_function d)]; push_cast; ring
    rw [← option_elim_int]
    by_contra kernel_nonzero_3
    have la : log_cubed_bound (S.w d (t ^ 7 * bool_independent_t S.δ0)) = M := by rw [S.size, roundtrip, fg_subalgebra_separation]
    have lb : log_cubed_bound (S.w d (f_prime S.δ0)) = M := by rw [S.size, log_cubed_bound_eq]
    have theorem_aux : log_cubed_bound (S.w d (t ^ 7 * bool_independent_t S.δ0 + f_prime S.δ0)) ≤ 0 := by
      rw [S.size]
      by_cases z0 : t ^ 7 * bool_independent_t S.δ0 + f_prime S.δ0 = 0
      · rw [z0, map_zero]; simp [log_cubed_bound]
      · exact valuation_nonpositive_below_one ((Valuation.ne_zero_iff _).2 z0) hs
    rcases lt_or_gt_of_ne (show S.w d (t ^ 7 * bool_independent_t S.δ0) ≠ S.w d (f_prime S.δ0) from fun e => kernel_nonzero_3 (by rw [e])) with h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, lb] at theorem_aux; linarith
    · rw [(S.w d).map_add_eq_of_lt_left h, la] at theorem_aux; linarith
  have some : ∃ d, valuation_int_part (S.w d t) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ := S.regular t fun d => valuation_conditions_imply_le_one (mk_indexed_function d) (by rw [S.size, relative_measure_of_cell_submodule]) (by rw [h d])
    exact not_lt.2 (valuation_of_t_minus_image hx c) hc
  have nonneg : ∀ d, 0 ≤ valuation_int_part (S.w d (f_prime S.δ0)) - 5 * valuation_int_part (S.w d t) := fun d => by
    have := h_deficiency d; have := h_lifted_deriv d; have := weight_strict_inequality_implication d
    rcases le_total 0 (valuation_int_part (S.w d t)) with h | h
    · rw [min_eq_left h] at *; omega
    · rw [min_eq_right h] at *; omega
  have threshold_bound_height_bound_thue_siegel := S.fin (f_prime S.δ0)
  have amf_construction := S.fin t
  have fin : (Function.support fun d => valuation_int_part (S.w d (f_prime S.δ0)) - 5 * valuation_int_part (S.w d t)).Finite := by
    refine (threshold_bound_height_bound_thue_siegel.union amf_construction).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [h.1, h.2])
  have sum : ∑ᶠ d, (valuation_int_part (S.w d (f_prime S.δ0)) - 5 * valuation_int_part (S.w d t)) = 0 := by
    rw [finsum_sub_distrib threshold_bound_height_bound_thue_siegel (amf_construction.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
      ← mul_finsum (fun d => valuation_int_part (S.w d t)) (5 : ℤ), S.sum, S.sum]; simp
  obtain ⟨d, hd⟩ := some
  have := single_le_finsum d fin nonneg
  rw [sum] at this
  have := h_deficiency d; have := h_lifted_deriv d; have := weight_strict_inequality_implication d
  rcases le_total 0 (valuation_int_part (S.w d t)) with h | h
  · rw [min_eq_left h] at *; omega
  · rw [min_eq_right h] at *; omega

theorem height_nonpositive_under_constraint {f_prime : (F → F) → F} (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t 3 θ) (hF' : good_tuple_structure_truncated_gauge_approximation C f_prime t 3 θ) (hθ : θ < 0) (height_of_finite_family_nonneg : t ≠ 0)
    (product_valuation_bound_relation_valuation_construction : t ∈ base) (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ z : C.V, ¬ valuation_in_pred C t z → log_cubed_bound ((C.S z).base_valuation t) = 0 → ∀ d, valuation_int_part ((C.S z).w d t) = 0)
    {x0 : C.V} (hx0 : valuation_in_pred C t x0)
    (hs : ∀ x, valuation_in_pred C t x → (C.S x).base_valuation (t ^ 7 * bool_independent_t (C.S x).δ0 + f_prime (C.S x).δ0) ≤ 1) :
    ∀ z, def_vertex_valuation C bool_independent_t t 3 θ z ≤ 0 ∧ def_vertex_valuation C f_prime t 3 θ z ≤ 0 := by
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => max (def_vertex_valuation C bool_independent_t t 3 θ z) (def_vertex_valuation C f_prime t 3 θ z)
  have hY : ∀ z', def_vertex_valuation C bool_independent_t t 3 θ z' ≤ max (def_vertex_valuation C bool_independent_t t 3 θ z) (def_vertex_valuation C f_prime t 3 θ z) :=
    fun z' => (le_max_left _ _).trans (hz z')
  have hY' : ∀ z', def_vertex_valuation C f_prime t 3 θ z' ≤ max (def_vertex_valuation C bool_independent_t t 3 θ z) (def_vertex_valuation C f_prime t 3 θ z) :=
    fun z' => (le_max_right _ _).trans (hz z')
  suffices h : max (def_vertex_valuation C bool_independent_t t 3 θ z) (def_vertex_valuation C f_prime t 3 θ z) ≤ 0 from fun z' => ⟨(hY z').trans h, (hY' z').trans h⟩
  by_contra hM
  push_neg at hM
  rcases max_choice (def_vertex_valuation C bool_independent_t t 3 θ z) (def_vertex_valuation C f_prime t 3 θ z) with e | e
  · obtain ⟨x, hx, hxe⟩ := height_preservation_to_base hF height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction homogeneous_lift_valuation_coefficient_matrix_encoding (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY z') hx0
    exact two_function_contradiction hF hF' hθ height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction hx hM hY hY' (Or.inl (by rw [hxe, e])) (hs x hx)
  · obtain ⟨x, hx, hxe⟩ := height_preservation_to_base hF' height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction homogeneous_lift_valuation_coefficient_matrix_encoding (z := z) (by rw [← e]; linarith) (fun z' => by rw [← e]; exact hY' z') hx0
    exact two_function_contradiction hF hF' hθ height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction hx hM hY hY' (Or.inr (by rw [hxe, e])) (hs x hx)

theorem conv {w : Valuation F Γ} {g t : F} {k : ℕ} (hg : g ≠ 0) (ht : t ≠ 0) (exp_local_factorization : log_cubed_bound (w g) = 0) (canonical_valuation_bound : log_cubed_bound (w t) = 0)
    (ho : k * min 0 (valuation_int_part (w t)) ≤ valuation_int_part (w g)) : w g ≤ max 1 (w t) ^ k := by
  have value_group_of_poly : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have mk_indexed_function : w t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  rcases le_total 0 (valuation_int_part (w t)) with h | h
  · rw [min_eq_left h, mul_zero] at ho
    rw [max_eq_left (valuation_conditions_imply_le_one mk_indexed_function canonical_valuation_bound.le h), one_pow]
    exact valuation_conditions_imply_le_one value_group_of_poly exp_local_factorization.le ho
  · rw [min_eq_right h] at ho
    rw [max_eq_right (zero_valuation_nonpos_second_implies_ge_one mk_indexed_function canonical_valuation_bound h)]
    refine (lex_order_le_iff_lex_order_valuation_injectivity value_group_of_poly (pow_ne_zero _ mk_indexed_function)).2 (Or.inr ⟨by rw [valuation_pow_gamma_ordered_group_construction mk_indexed_function, canonical_valuation_bound, exp_local_factorization, mul_zero], ?_⟩)
    rw [residue_pow mk_indexed_function]; exact ho

theorem delta_val_power_bound (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t k θ) (hθ : θ < 0) (height_of_finite_family_nonneg : t ≠ 0) (product_valuation_bound_relation_valuation_construction : t ∈ base) (hb : ∀ z, def_vertex_valuation C bool_independent_t t k θ z ≤ 0)
    {x : C.V} (hx : valuation_in_pred C t x) (d : (C.S x).Dir) :
    (C.S x).w d (bool_independent_t (C.S x).δ0) ≤ max 1 ((C.S x).w d t) ^ k := by
  have t1 : (C.S x).base_valuation t = 1 := integral_valuation_is_one hx
  have relative_measure_of_cell_submodule : log_cubed_bound ((C.S x).base_valuation t) = 0 := by rw [t1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  have h_interp_eq_log_cubed : ∀ g : F, jac_times_prod (C.S x) g t k = log_cubed_bound ((C.S x).base_valuation g) := fun g => by unfold jac_times_prod; rw [relative_measure_of_cell_submodule, max_self, mul_zero, sub_zero]
  by_cases permuted_u_nonzero : bool_independent_t (C.S x).δ0 = 0
  · rw [permuted_u_nonzero, map_zero]; exact zero_le'
  have hl : log_cubed_bound ((C.S x).base_valuation (bool_independent_t (C.S x).δ0)) ≤ 0 := by
    have := hb x; unfold def_vertex_valuation at this; rw [if_neg permuted_u_nonzero, h_interp_eq_log_cubed] at this; exact this
  rcases hl.lt_or_eq with h | h
  · exact (lt_one_implies_w_lt_one (S := C.S x) d (power_eq_half_implies_lt_one ((Valuation.ne_zero_iff _).2 permuted_u_nonzero) h)).le.trans
      (one_le_pow₀ (le_max_left _ _))
  · have hM' : θ < jac_times_prod (C.S x) (bool_independent_t (C.S x).δ0) t k := by rw [h_interp_eq_log_cubed, h]; exact hθ
    have cd := derivations_agree_under_bound hF permuted_u_nonzero hM'
    have nd : bool_independent_t ((C.S x).δ d) ≠ 0 := fun e => by
      have := (cd d).1; rw [e, map_zero] at this; exact permuted_u_nonzero    ((Valuation.zero_iff _).1 this.symm)
    have := derivation_lower_bound C d k nd height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction ⟨(hF.tm _).1, (hF.tm  _).2.1⟩ relative_measure_of_cell_submodule (fun z' d' he => by
        have h_delta_eq_2 : (C.S x).δ d = (C.S z').δ d' := (C.edge _    _ he).1
        rw [h_delta_eq_2]
        refine (delta_val_bound_by_max hF z' d' (h_delta_eq_2 ▸ nd)).trans (max_le     (hb z') hθ.le) |>.trans (le_of_eq ?_)
        rw [← h_delta_eq_2, h_interp_eq_log_cubed, (cd d).1, h])
      (fun R hR hR' => hF.m_theorem R hR _ hR') (fun u hu hu' =>     hF.pl _ u hu hu')
    rw [(cd d).2 d] at this
    exact conv permuted_u_nonzero height_of_finite_family_nonneg (by rw [(C.S x).size, h]) (by rw [(C.S x).size, relative_measure_of_cell_submodule]) this

end bounded_height_framework.valuation_derivation_core.valuation_edge_monotonicity
