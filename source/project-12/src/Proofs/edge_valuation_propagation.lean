import Proofs.valuation_edge_transfer
import Proofs.valuation_edge_monotonicity

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.problem_valid
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.galois_orbit_finiteness_3 bounded_height_framework.valuation_derivation_core.lexicographic_value_group bounded_height_framework.valuation_derivation_core.local_approximation_and_group_action bounded_height_framework.valuation_derivation_core.valuation_edge_monotonicity

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {closure_set : (F → F) → Set F}
  {C : Complex 2 K F D base closure_set} {bool_independent_t : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem valuation_ratio_bound_edge_valuation_propagation (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation) (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t k θ) (hθ : θ < 0) (height_of_finite_family_nonneg : t ≠ 0)
    {m : F} (hm : m = 1 ∨ m = t) {z : C.V} {d : (C.S z).Dir}
    (hI : (C.S z).w d m = max 1 ((C.S z).w d t)) (hz : ¬ valuation_in_pred C t z ∨ log_cubed_bound ((C.S z).base_valuation t) = 0) (d' : (C.S z).Dir) :
    (C.S z).base_valuation ((bool_independent_t ((C.S z).δ d') - bool_independent_t (C.S z).δ0) / m ^ k) < 1 := by
  by_cases h0 : bool_independent_t ((C.S z).δ d') - bool_independent_t (C.S z).δ0 = 0
  · rw [h0, zero_div, map_zero]; exact zero_lt_one
  have cl := hF.cl z d'
  rcases cl with c | c
  · exact absurd ((Valuation.zero_iff _).1 c) h0
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, height_of_finite_family_nonneg]
  have n := (Valuation.ne_zero_iff (C.S z).base_valuation).2 (div_ne_zero h0 (pow_ne_zero k m0))
  refine power_eq_half_implies_lt_one n ?_
  rcases hz with hz | hz
  · rw [(valuation_quotient_power_graph_bound C hN k height_of_finite_family_nonneg h0 hm hz hI).1]; unfold jac_times_prod; linarith
  · have mk_indexed_function : (C.S z).base_valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
    have lm : log_cubed_bound ((C.S z).base_valuation m) = 0 := by
      rcases hm with rfl | rfl
      · rw [map_one, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
      · exact hz
    rw [valuation_quotient_power_log_sub k ((Valuation.ne_zero_iff _).2 h0) ((Valuation.ne_zero_iff _).2 m0)]
    rw [hz, max_self, mul_zero, add_zero] at c
    rw [lm, mul_zero, sub_zero]; linarith

theorem valuation_sub_lt_one_edge_valuation_propagation {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a - b) < 1 :=
  lt_of_le_of_lt (w.map_sub a b) (max_lt ha hb)
theorem valuation_add_lt_one_edge_valuation_propagation {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a + b) < 1 :=
  lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)

theorem edge_propagation_valuation_bound (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation) (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t k θ) (hθ : θ < 0) (height_of_finite_family_nonneg : t ≠ 0) (product_valuation_bound_relation_valuation_construction : t ∈ base)
    {m : F} (hm : m = 1 ∨ m = t) (eval_nonzero_4 : ∀ δ, bool_independent_t δ / m ^ k ∈ closure_set δ) (hb : ∀ z, def_vertex_valuation C bool_independent_t t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ closure_set ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : complex_graph_edges C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (boolean_component_weight : (C.S e1.1).w e1.2 (bool_independent_t ((C.S e1.1).δ e1.2) / m ^ k - ι c) < 1) :
    (C.S e2.1).w e2.2 (bool_independent_t ((C.S e2.1).δ e2.2) / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    have h_delta_eq_2 : (C.S e1.1).δ e1.2 = (C.S e2.1).δ e2.2 := (C.edge _ _ he).1
    rw [← h_delta_eq_2]
    refine hlast _ _ he _ (eval_nonzero_4 _) c ?_ boolean_component_weight
    rw [show bool_independent_t ((C.S e1.1).δ e1.2) / m ^ k = (bool_independent_t ((C.S e1.1).δ e1.2) / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le boolean_component_weight.le (nat_le_pow_self_iterative_descent_bounds _ (hN _) hc _))
  | @good_tuple_drop z d d' hz =>
    dsimp only at hI boolean_component_weight ⊢
    have small : ∀ d1 d2, (C.S z).w d2 ((bool_independent_t ((C.S z).δ d1) - bool_independent_t (C.S z).δ0) / m ^ k) < 1 := fun d1 d2 =>
      lt_one_implies_w_lt_one (S := C.S z) d2 (valuation_ratio_bound_edge_valuation_propagation hN hF hθ height_of_finite_family_nonneg hm hI (Or.inl hz) d1)
    have h_fourth_component_2 : (C.S z).w d (bool_independent_t (C.S z).δ0 / m ^ k - ι c) < 1 := by
      rw [show bool_independent_t (C.S z).δ0 / m ^ k - ι c = (bool_independent_t ((C.S z).δ d) / m ^ k - ι c) -
        (bool_independent_t ((C.S z).δ d) - bool_independent_t (C.S z).δ0) / m ^ k by ring]
      exact valuation_sub_lt_one_edge_valuation_propagation boolean_component_weight (small d d)
    have key : ∀ d2, (C.S z).w d2 (bool_independent_t (C.S z).δ0 / m ^ k - ι c) < 1 := by
      by_cases permuted_u_nonzero : bool_independent_t (C.S z).δ0 = 0
      · rw [permuted_u_nonzero, zero_div, zero_sub, Valuation.map_neg] at h_fourth_component_2
        intro d2; rw [permuted_u_nonzero, zero_div, zero_sub, Valuation.map_neg]; exact valuation_lt_one_uniform _ h_fourth_component_2 d2
      have sh := valuation_quotient_power_graph_bound C hN k height_of_finite_family_nonneg permuted_u_nonzero hm hz hI
      have hp : jac_times_prod (C.S z) (bool_independent_t (C.S z).δ0) t k ≤ 0 := by
        have := hb z; unfold def_vertex_valuation at this; rwa [if_neg permuted_u_nonzero] at this
      have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, height_of_finite_family_nonneg]
      have prime_power_norm : ∀ (v : Valuation F Γ), v (bool_independent_t (C.S z).δ0 / m ^ k) ≠ 0 := fun v =>
        (Valuation.ne_zero_iff _).2 (div_ne_zero permuted_u_nonzero (pow_ne_zero _ m0))
      rcases hp.lt_or_eq with hp | hp
      · have q_bracket_bound : (C.S z).base_valuation (bool_independent_t (C.S z).δ0 / m ^ k) < 1 := power_eq_half_implies_lt_one (prime_power_norm _) (by rw [sh.1]; exact hp)
        have cd : (C.S z).w d (ι c) < 1 := by
          rw [show ι c = bool_independent_t (C.S z).δ0 / m ^ k - (bool_independent_t (C.S z).δ0 / m ^ k - ι c) by ring]
          exact valuation_sub_lt_one_edge_valuation_propagation (lt_one_implies_w_lt_one (S := C.S z) d q_bracket_bound) h_fourth_component_2
        exact fun d2 => valuation_sub_lt_one_edge_valuation_propagation (lt_one_implies_w_lt_one (S := C.S z) d2 q_bracket_bound) (valuation_lt_one_uniform _ cd d2)
      · have hns : ¬ ((C.S z).base_valuation t = 1 ∧ ∀ c : K, ¬ (C.S z).base_valuation (t - ι c) < 1) := fun ⟨a, b⟩ =>
          hz (valuation_in_special_set _ (hN z) a b)
        have homogeneous_lift_valuation_coefficient_matrix_encoding : log_cubed_bound ((C.S z).base_valuation t) = 0 → ∀ d, valuation_int_part ((C.S z).w d t) = 0 := fun h0 d => by
          rw [flat (C.S z) height_of_finite_family_nonneg hns h0 d, one_valuation_int_part_algebraic_laws]
        have cubic_polynomial_log_height_main_inequality : def_vertex_valuation C bool_independent_t t k θ z = 0 := by unfold def_vertex_valuation; rw [if_neg permuted_u_nonzero, hp]
        have zero := (max_height_propagation hF height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction homogeneous_lift_valuation_coefficient_matrix_encoding (by rw [cubic_polynomial_log_height_main_inequality]; exact hθ) (fun z' => by rw [cubic_polynomial_log_height_main_inequality]; exact hb z')).1
        obtain ⟨c', hc'⟩ := (C.S z).regular (bool_independent_t (C.S z).δ0 / m ^ k) fun d'' =>
          valuation_conditions_imply_le_one (prime_power_norm _) (by rw [(C.S z).size, sh.1, hp]) (by rw [sh.2 d'', zero d''])
        have cd : (C.S z).w d (ι c' - ι c) < 1 := by
          rw [show ι c' - ι c = (bool_independent_t (C.S z).δ0 / m ^ k - ι c) - (bool_independent_t (C.S z).δ0 / m ^ k - ι c') by ring]
          exact valuation_sub_lt_one_edge_valuation_propagation h_fourth_component_2 (lt_one_implies_w_lt_one (S := C.S z) d hc')
        rw [← map_sub] at cd
        intro d2
        rw [show bool_independent_t (C.S z).δ0 / m ^ k - ι c = (bool_independent_t (C.S z).δ0 / m ^ k - ι c') + ι (c' - c) by rw [map_sub]; ring]
        exact valuation_add_lt_one_edge_valuation_propagation (lt_one_implies_w_lt_one (S := C.S z) d2 hc') (valuation_lt_one_uniform _ cd d2)
    rw [show bool_independent_t ((C.S z).δ d') / m ^ k - ι c = (bool_independent_t (C.S z).δ0 / m ^ k - ι c) +
      (bool_independent_t ((C.S z).δ d') - bool_independent_t (C.S z).δ0) / m ^ k by ring]
    exact valuation_add_lt_one_edge_valuation_propagation (key d') (small d' d')

theorem global_valuation_construction (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation) (hc : ∀ x, valuation_dichotomy_main.set_derivative_valuation_condition (C.S x) ∅)
    (hcov : ∀ w ∈ height_bound_system K t, ∃ x, (C.S x).base_valuation.IsEquiv w) (x0 : {x // valuation_in_pred C t x})
    (hF : good_tuple_structure_truncated_gauge_approximation C bool_independent_t t k θ) (hθ : θ < 0) (height_of_finite_family_nonneg : t ≠ 0) (product_valuation_bound_relation_valuation_construction : t ∈ base)
    (analytic_approx : ∀ δ, bool_independent_t δ / 1 ^ k ∈ closure_set δ) (h_tendsto : ∀ δ, bool_independent_t δ / t ^ k ∈ closure_set δ) (hb : ∀ z, def_vertex_valuation C bool_independent_t t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ closure_set ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (galois_orbit_finiteness_3.param_matrix hc hcov x0).valuation_structure_valuation_core_properties k fun x => bool_independent_t (C.S x.1).δ0 := by
  refine ⟨fun x d => delta_val_power_bound hF hθ height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction hb x.2 d, fun e e' he m hm hI => ?_⟩
  have hm' : m = 1 ∨ m = t := by simpa using hm
  have eval_nonzero_4 : ∀ δ, bool_independent_t δ / m ^ k ∈ closure_set δ := by rcases hm' with rfl | rfl; exacts [analytic_approx, h_tendsto]
  have h_indep_family : ∀ δ, t ∈ closure_set δ ∧ t⁻¹ ∈ closure_set δ := fun δ => ⟨(hF.tm δ).2.1, (hF.tm δ).2.2⟩
  obtain ⟨x, d⟩ := e
  obtain ⟨x', d'⟩ := e'
  change (C.S x.1).w d m = max 1 ((C.S x.1).w d t) at hI
  change Relation.TransGen (complex_graph_edges C t) ⟨x.1, d⟩ ⟨x'.1, d'⟩ at he
  change (C.S x'.1).w d' m = max 1 ((C.S x'.1).w d' t) ∧ ∃ c : K,
    (C.S x.1).w d (bool_independent_t (C.S x.1).δ0 / m ^ k - ι c) < 1 ∧ (C.S x'.1).w d' (bool_independent_t (C.S x'.1).δ0 / m ^ k - ι c) < 1
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, height_of_finite_family_nonneg]
  have extended_model : (C.S x.1).w d m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
  have start : (C.S x.1).w d (bool_independent_t (C.S x.1).δ0 / m ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 extended_model) _), hI]
    exact delta_val_power_bound hF hθ height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction hb x.2 d
  obtain ⟨c, h_s_c_ne_zero⟩ := (C.S x.1).value d _ start
  have hc1 : ‖c‖ ≤ 1 := by
    refine norm_le_one_from_valuation _ (hN _) (d := d) ?_
    rw [show ι c = bool_independent_t (C.S x.1).δ0 / m ^ k - (bool_independent_t (C.S x.1).δ0 / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le start h_s_c_ne_zero.le)
  have relative_measure_of_cell_submodule : ∀ y : {x // valuation_in_pred C t x}, log_cubed_bound ((C.S y.1).base_valuation t) = 0 := fun y => by rw [integral_valuation_is_one y.2, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  refine ⟨?_, c, h_s_c_ne_zero, ?_⟩
  · exact transgen_preserves_predicate (fun a b h hh => valuation_edge_transfer_max_one C hN height_of_finite_family_nonneg h_indep_family hm' h hh) he hI
  · have P : ∀ a b : Σ x, (C.S x).Dir, complex_graph_edges C t a b →
        ((C.S a.1).w a.2 m = max 1 ((C.S a.1).w a.2 t) ∧ (C.S a.1).w a.2 (bool_independent_t ((C.S a.1).δ a.2) / m ^ k - ι c) < 1) →
        ((C.S b.1).w b.2 m = max 1 ((C.S b.1).w b.2 t) ∧ (C.S b.1).w b.2 (bool_independent_t ((C.S b.1).δ b.2) / m ^ k - ι c) < 1) :=
      fun a b h hh => ⟨valuation_edge_transfer_max_one C hN height_of_finite_family_nonneg h_indep_family hm' h hh.1, edge_propagation_valuation_bound hN hF hθ height_of_finite_family_nonneg product_valuation_bound_relation_valuation_construction hm' eval_nonzero_4 hb hlast hc1 h hh.1 hh.2⟩
    have s0 : (C.S x.1).w d (bool_independent_t ((C.S x.1).δ d) / m ^ k - ι c) < 1 := by
      rw [show bool_independent_t ((C.S x.1).δ d) / m ^ k - ι c = (bool_independent_t (C.S x.1).δ0 / m ^ k - ι c) +
        (bool_independent_t ((C.S x.1).δ d) - bool_independent_t (C.S x.1).δ0) / m ^ k by ring]
      exact valuation_add_lt_one_edge_valuation_propagation h_s_c_ne_zero (lt_one_implies_w_lt_one (S := C.S x.1) d (valuation_ratio_bound_edge_valuation_propagation hN hF hθ height_of_finite_family_nonneg hm' hI (Or.inr (relative_measure_of_cell_submodule x)) d))
    obtain ⟨hI', hv'⟩ := transgen_preserves_predicate P he ⟨hI, s0⟩
    dsimp only at hI' hv'
    rw [show bool_independent_t (C.S x'.1).δ0 / m ^ k - ι c = (bool_independent_t ((C.S x'.1).δ d') / m ^ k - ι c) -
      (bool_independent_t ((C.S x'.1).δ d') - bool_independent_t (C.S x'.1).δ0) / m ^ k by ring]
    exact valuation_sub_lt_one_edge_valuation_propagation hv' (lt_one_implies_w_lt_one (S := C.S x'.1) d' (valuation_ratio_bound_edge_valuation_propagation hN hF hθ height_of_finite_family_nonneg hm' hI' (Or.inr (relative_measure_of_cell_submodule x')) d'))

end bounded_height_framework.valuation_derivation_core.problem_valid
