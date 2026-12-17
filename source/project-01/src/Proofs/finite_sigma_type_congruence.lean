import Proofs.injective_encoding_instances
import Proofs.monomial_product_poly

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace arithmetical_definability.monomial_product_polynomials
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms Classical
structure analytic_prop_bundle : Prop where
  mor : morphism_closure_axioms
  measurable_instance : encodability_closure_axioms
  bprime_vanishes_on_shifted_rep : decidability_closure_properties_godel_encoding_and_encodability
  num : ackermann_growth_bounds_3
  morphism_encodability_closure : complex_function_closure_properties
theorem prop_congruence {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {P Q : Γ.α → Prop} (e : ∀ a, P a ↔ Q a) (h : formula_in_context Γ Q) : formula_in_context Γ P := let ⟨R, g, q⟩ := h; ⟨R, g, fun a => (e a).trans (q a)⟩
theorem tm_instance {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {F G : Γ.α → ℂ} (e : ∀ a, F a = G a) (h : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ F := (_root_.funext e : F = G) ▸ h
namespace analytic_prop_bundle
variable (k : analytic_prop_bundle) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] {σ : Δ.α → Γ.α} {N : Γ.α → ℕ}
include k
theorem index_reindexing_map (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] : homogeneous_injective_system Γ (Γ.index_reindexing_map ι) Sigma.fst := (k.mor Γ ι).2.1
theorem element_family_pullback_morphism (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] : homogeneous_injective_system Γ (Γ.element_family_pullback_morphism ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem empty_columns_is_zero (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] : flatness_data (Γ.index_reindexing_map ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem val_zero_is_zero_valuation_transfer_and_valuation_properties (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] : vec_2 (Γ.element_family_pullback_morphism ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem scaled_y0 (h : homogeneous_injective_system Γ Δ σ) {F : Γ.α → ℂ} (f : bounded_degree_condition_witness_weighted_valuation Γ F) : bounded_degree_condition_witness_weighted_valuation Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F f
theorem mv_polynomial_family_pullback_morphism (h : homogeneous_injective_system Γ Δ σ) (t : adic_completion_fundamentals Γ ι) : adic_completion_fundamentals Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem pderiv_lift_coeff (h : homogeneous_injective_system Γ Δ σ) {v : ∀ a, ι a} (d : flatness_data Γ v) : flatness_data Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v d
theorem pp (h : homogeneous_injective_system Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℂ} (p : transcendence_period_bounds Γ P) : transcendence_period_bounds Δ fun b => P (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.2 P p
theorem approx_of_leq_R (h : homogeneous_injective_system Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : vec_2 Γ x) {v : ∀ b, ι (σ b)} (d : flatness_data Δ v) : bounded_degree_condition_witness_weighted_valuation Δ fun b => x (σ b) (v b) :=
  k.scaled_y0 (((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v d) hx
theorem option_elim_selector (h : homogeneous_injective_system Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : vec_2 Γ x) : vec_2 Δ fun b => x (σ b) :=
  k.approx_of_leq_R (Δ := Δ.index_reindexing_map fun b => ι (σ b)) (σ := fun z => σ z.1) (((k.mor Γ ι).2.2.2.2.2 Δ σ h).1 _ _ (k.index_reindexing_map _)) hx (k.empty_columns_is_zero _)
theorem eval_unit_family (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : bounded_degree_condition_witness_weighted_valuation (Γ.element_family_pullback_morphism fun _ => Unit) fun z => z.2 () :=
  k.approx_of_leq_R (σ := id) (k.mor _ fun _ => Unit).1 (k.val_zero_is_zero_valuation_transfer_and_valuation_properties fun _ : Γ.α => Unit) (v := fun _ => ()) ⟨fun _ => 0, Primrec.const _, fun _ => rfl⟩
theorem mv_poly_zero_coeff (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (z : ℤ) : bounded_degree_condition_witness_weighted_valuation Γ fun _ => (z : ℂ) := k.morphism_encodability_closure.2.1 Γ (fun _ => z) ⟨fun _ => has_injective_code.cd z, Primrec.const _, fun _ => rfl⟩
theorem linear_bound_13b_plus_1 (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : bounded_degree_condition_witness_weighted_valuation Γ fun _ => 0 := tm_instance (fun _ => Int.cast_zero.symm) (k.mv_poly_zero_coeff Γ 0)
theorem computable_add_self (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : bounded_degree_condition_witness_weighted_valuation Γ fun _ => 1 := tm_instance (fun _ => Int.cast_one.symm) (k.mv_poly_zero_coeff Γ 1)
theorem analytic_not {P : Γ.α → Prop} (p : formula_in_context Γ P) : formula_in_context Γ fun a => ¬ P a := (k.measurable_instance.1 Γ P P p).1
theorem and_of_pred {P Q : Γ.α → Prop} (p : formula_in_context Γ P) (q : formula_in_context Γ Q) : formula_in_context Γ fun a => P a ∧ Q a := (k.measurable_instance.1 Γ P Q p).2 q
theorem eq {F G : Γ.α → ℂ} (f : bounded_degree_condition_witness_weighted_valuation Γ F) (g : bounded_degree_condition_witness_weighted_valuation Γ G) : formula_in_context Γ fun a => F a = G a := (k.morphism_encodability_closure.1 Γ F G f g).1
theorem mul {F G : Γ.α → ℂ} (f : bounded_degree_condition_witness_weighted_valuation Γ F) (g : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a * G a := (k.morphism_encodability_closure.1 Γ F G f g).2.2.1
theorem computable_if_computable_function_closure_5 {F G : Γ.α → ℂ} {P : Γ.α → Prop} [DecidablePred P] (p : formula_in_context Γ P) (f : bounded_degree_condition_witness_weighted_valuation Γ F) (g : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => if P a then F a else G a :=
  (k.morphism_encodability_closure.1 Γ F G f g).2.2.2.2.2 P p
theorem eq_measurable {v v' : ∀ a, ι a} (d : flatness_data Γ v) (d' : flatness_data Γ v') : formula_in_context Γ fun a => v a = v' a :=
  k.measurable_instance.2.1 Γ _ (((k.bprime_vanishes_on_shifted_rep Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).2.2.2.1 v' d')
theorem sum_is_type_fn {v : ∀ a, ι a} (d : flatness_data Γ v) : flatness_data Γ fun a => some (v a) := ((k.bprime_vanishes_on_shifted_rep Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).1
theorem term_app {w : ∀ a, Fin (N a) → ι a} {i : ∀ a, Fin (N a)} (d : flatness_data Γ w) (d' : flatness_data Γ i) : flatness_data Γ fun a => w a (i a) := (k.bprime_vanishes_on_shifted_rep Γ ι ι N).2.2.2.2.2.1 w i d d'
theorem fin_measurable (n : prime_ideal_with_homogeneous_conditions Γ N) : adic_completion_fundamentals Γ fun a => Fin (N a) := (k.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) N).2.1 n
theorem iterated_power_tower_bounded_height_finiteness (t : adic_completion_fundamentals Γ ι) (n : prime_ideal_with_homogeneous_conditions Γ N) : adic_completion_fundamentals Γ fun a => Fin (N a) → Option (ι a) :=
  ((k.bprime_vanishes_on_shifted_rep Γ (fun a => Option (ι a)) ι N).2.2.1 ((k.bprime_vanishes_on_shifted_rep Γ ι ι N).2.2.1 t).1).2.1 n
variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι)
include t
theorem G_sum {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, x a i := (k.morphism_encodability_closure.2.2.2 Γ ι t x h).1
theorem prod_2 {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∏ i, x a i := (k.morphism_encodability_closure.2.2.2 Γ ι t x h).2.1
theorem forall_measurable {P : ∀ a, ι a → Prop} (h : formula_in_context (Γ.index_reindexing_map ι) fun z => P z.1 z.2) : formula_in_context Γ fun a => ∀ i, P a i := (k.measurable_instance.2.2 Γ ι t).1 P h
theorem to_algebra_object {P : ∀ a, (ι a → ℂ) → Prop} (h : formula_in_context (Γ.element_family_pullback_morphism ι) fun z => P z.1 z.2) : formula_in_context Γ fun a => ∀ x, P a x := ((k.measurable_instance.2.2 Γ ι t).2 P h).1
theorem B_lt_C {w : ∀ a, Fin (N a) → Option (ι a)} (d : flatness_data Γ w) {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) : vec_2 Γ fun a j => (w a j).elim 1 (x a) :=
  k.approx_of_leq_R (k.index_reindexing_map fun a => Fin (N a)) (k.morphism_encodability_closure.2.2.2 Γ ι t x h).2.2.1 (v := fun z => w z.1 z.2) (k.term_app (k.pderiv_lift_coeff (k.index_reindexing_map _) d) (k.empty_columns_is_zero _))
theorem unit_is_type_fn {P : ∀ a, MvPolynomial (ι a) ℂ} (p : transcendence_period_bounds Γ P) : formula_in_context Γ fun a => IsUnit (P a) :=
  prop_congruence (fun a => isUnit_iff_nonvanishing (P a)) (k.to_algebra_object t (P := fun a x => ¬ eval x (P a) = 0) (k.analytic_not (k.eq p.2 (k.linear_bound_13b_plus_1 _))))
variable (n : prime_ideal_with_homogeneous_conditions Γ N)
include n
theorem product_powers {w : ∀ a, Fin (N a) → Option (ι a)} (d : flatness_data Γ w) {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∏ j, (w a j).elim 1 (x a) :=
  k.prod_2 (k.fin_measurable n) (k.B_lt_C t d h)
theorem ev {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : vec_2 Γ c) {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) : bounded_degree_condition_witness_weighted_valuation Γ fun a => eval (x a) (card_product_bound_T (c a)) :=
  tm_instance (fun a => alternating_sum_eval_at_node (c a) (x a)) (k.G_sum (k.iterated_power_tower_bounded_height_finiteness t n) (x := fun a w => c a w * ∏ j, (w j).elim 1 (x a))
    (k.mul hc (k.product_powers (k.mv_polynomial_family_pullback_morphism (k.index_reindexing_map _) t) (k.pderiv_lift_coeff (k.index_reindexing_map _) n) (k.empty_columns_is_zero _) (k.option_elim_selector (k.index_reindexing_map _) h))))
theorem power_sum_product_bound {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : vec_2 Γ c) : transcendence_period_bounds Γ fun a => card_product_bound_T (c a) :=
  ⟨⟨N, n, fun a => (valuation_integrality_degree_bound _).2 ⟨c a, rfl⟩⟩, k.ev (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism ι) t) (k.pderiv_lift_coeff (k.element_family_pullback_morphism ι) n) (k.option_elim_selector (k.element_family_pullback_morphism ι) hc) (k.val_zero_is_zero_valuation_transfer_and_valuation_properties ι)⟩
theorem discr_abs_ge_one {w : ∀ a, Fin (N a) → Option (ι a)} (d : flatness_data Γ w) {j : ∀ a, Fin (N a)} (index_encoding : flatness_data Γ j) {i : ∀ a, ι a} (inverse_determinant_scalar : flatness_data Γ i) {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => ∏ l, if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.prod_2 (k.fin_measurable n) (x := fun a l => if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.computable_if_computable_function_closure_5 (k.eq_measurable (k.empty_columns_is_zero _) (k.pderiv_lift_coeff (k.index_reindexing_map _) index_encoding)) (k.computable_if_computable_function_closure_5 (k.eq_measurable (k.term_app (k.pderiv_lift_coeff (k.index_reindexing_map _) d) (k.empty_columns_is_zero _)) (k.pderiv_lift_coeff (k.index_reindexing_map _) (k.sum_is_type_fn inverse_determinant_scalar))) (k.computable_add_self _) (k.linear_bound_13b_plus_1 _)) (k.B_lt_C t d h))
theorem poly_g_nonvanishing {w : ∀ a, Fin (N a) → Option (ι a)} (d : flatness_data Γ w) {i : ∀ a, ι a} (inverse_determinant_scalar : flatness_data Γ i) {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ j, ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.G_sum (k.fin_measurable n) (x := fun a j => ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.discr_abs_ge_one (k.mv_polynomial_family_pullback_morphism (k.index_reindexing_map _) t) (k.pderiv_lift_coeff (k.index_reindexing_map _) n) (k.pderiv_lift_coeff (k.index_reindexing_map _) d) (k.empty_columns_is_zero _) (k.pderiv_lift_coeff (k.index_reindexing_map _) inverse_determinant_scalar) (k.option_elim_selector (k.index_reindexing_map _) h))
theorem adjugate_times_eval {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : vec_2 Γ c) {i : ∀ a, ι a} (inverse_determinant_scalar : flatness_data Γ i) {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => eval (x a) (pderiv (i a) (card_product_bound_T (c a))) :=
  tm_instance (fun a => eval_partial_derivative_of_linear_combination (c a) (i a) (x a)) (k.G_sum (k.iterated_power_tower_bounded_height_finiteness t n)
    (x := fun a w => c a w * ∑ j, ∏ l, if l = j then (if w l = some (i a) then 1 else 0) else (w l).elim 1 (x a))
    (k.mul hc (k.poly_g_nonvanishing (k.mv_polynomial_family_pullback_morphism (k.index_reindexing_map _) t) (k.pderiv_lift_coeff (k.index_reindexing_map _) n) (k.empty_columns_is_zero _) (k.pderiv_lift_coeff (k.index_reindexing_map _) inverse_determinant_scalar) (k.option_elim_selector (k.index_reindexing_map _) h))))
theorem equiv_centers {M : Γ.α → ℕ} (m : prime_ideal_with_homogeneous_conditions Γ M) {w : ∀ a, Fin (N a) → Option (ι a)} (d : flatness_data Γ w) {w' : ∀ a, Fin (M a) → Option (ι a)} (d' : flatness_data Γ w') :
    formula_in_context Γ fun a => ∀ x : ι a → ℂ, ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x :=
  k.to_algebra_object t (P := fun a x => ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x) (k.eq (k.product_powers (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism ι) t) (k.pderiv_lift_coeff (k.element_family_pullback_morphism ι) n) (k.pderiv_lift_coeff (k.element_family_pullback_morphism ι) d) (k.val_zero_is_zero_valuation_transfer_and_valuation_properties ι))
    (k.product_powers (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism ι) t) (k.pderiv_lift_coeff (k.element_family_pullback_morphism ι) m) (k.pderiv_lift_coeff (k.element_family_pullback_morphism ι) d') (k.val_zero_is_zero_valuation_transfer_and_valuation_properties ι)))
theorem ad_action_orthogonality {M : Γ.α → ℕ} (m : prime_ideal_with_homogeneous_conditions Γ M) {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : vec_2 Γ c) {w : ∀ a, Fin (M a) → Option (ι a)} (d : flatness_data Γ w) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0 :=
  k.G_sum (k.iterated_power_tower_bounded_height_finiteness t n) (x := fun a w' => if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0)
    (k.computable_if_computable_function_closure_5 (k.equiv_centers (k.mv_polynomial_family_pullback_morphism (k.index_reindexing_map _) t) (k.pderiv_lift_coeff (k.index_reindexing_map _) n) (k.pderiv_lift_coeff (k.index_reindexing_map _) m) (k.empty_columns_is_zero _) (k.pderiv_lift_coeff (k.index_reindexing_map _) d)) hc (k.linear_bound_13b_plus_1 _))
theorem co {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : vec_2 Γ c) {u : Γ.α → ℂ} (hu : bounded_degree_condition_witness_weighted_valuation Γ u) : formula_in_context Γ fun a => ∃ m, (card_product_bound_T (c a)).coeff m = u a :=
  have m : prime_ideal_with_homogeneous_conditions Γ fun a => N a + 1 := (k.num.1 Γ N N n n).1 (fun a _ => a + 1) (Primrec.succ.comp Primrec.fst)
  prop_congruence (fun a => coeff_characterization_via_evaluation (c a) (u a)) (k.analytic_not (k.forall_measurable (k.iterated_power_tower_bounded_height_finiteness t m)
    (P := fun a w => ¬ u a = ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w j).elim 1 x then c a w' else 0)
    (k.analytic_not (k.eq (k.scaled_y0 (k.index_reindexing_map _) hu) (k.ad_action_orthogonality (k.mv_polynomial_family_pullback_morphism (k.index_reindexing_map _) t) (k.pderiv_lift_coeff (k.index_reindexing_map _) n) (k.pderiv_lift_coeff (k.index_reindexing_map _) m) (k.option_elim_selector (k.index_reindexing_map _) hc) (k.empty_columns_is_zero _))))))
theorem rep {P : ∀ a, MvPolynomial (ι a) ℂ} (p : transcendence_period_bounds Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {Φ : ∀ a, MvPolynomial (ι a) ℂ → Prop}
    (h : formula_in_context (Γ.element_family_pullback_morphism fun a => Fin (N a) → Option (ι a)) fun z => Φ z.1 (card_product_bound_T z.2)) : formula_in_context Γ fun a => Φ a (P a) :=
  prop_congruence (fun a => property_iff_linear_combination_property (d a) (Φ a)) (k.to_algebra_object (k.iterated_power_tower_bounded_height_finiteness t n) (P := fun a c => ¬ ((∀ x, eval x (P a) = eval x (card_product_bound_T c)) ∧ ¬ Φ a (card_product_bound_T c))) (k.analytic_not (k.and_of_pred
    (k.to_algebra_object (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism fun a => Fin (N a) → Option (ι a)) t) (P := fun z x => eval x (P z.1) = eval x (card_product_bound_T z.2))
      (k.eq (k.pp (k.element_family_pullback_morphism _) p).2 (k.power_sum_product_bound (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism _) t) (k.pderiv_lift_coeff (k.element_family_pullback_morphism _) n) (k.val_zero_is_zero_valuation_transfer_and_valuation_properties _)).2)) (k.analytic_not h))))
theorem factorization_into_roots {P Q : ∀ a, MvPolynomial (ι a) ℂ} (p : transcendence_period_bounds Γ P) (q : transcendence_period_bounds Γ Q) : formula_in_context Γ fun a => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
    ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (card_product_bound_T c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (card_product_bound_T c')) :=
  have t' := k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism fun a => Fin (N a) → Option (ι a)) t
  have r := k.power_sum_product_bound t' (k.pderiv_lift_coeff (k.element_family_pullback_morphism _) n) (k.val_zero_is_zero_valuation_transfer_and_valuation_properties fun a => Fin (N a) → Option (ι a))
  k.to_algebra_object (k.iterated_power_tower_bounded_height_finiteness t n) (P := fun a c' => ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (card_product_bound_T c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (card_product_bound_T c'))) (k.analytic_not (k.and_of_pred
    (k.to_algebra_object t' (P := fun z x => eval x (P z.1) = eval x (Q z.1) * eval x (card_product_bound_T z.2)) (k.eq (k.pp (k.element_family_pullback_morphism _) p).2 (k.mul (k.pp (k.element_family_pullback_morphism _) q).2 r.2)))
    (k.and_of_pred (k.analytic_not (k.unit_is_type_fn t' (k.pp (k.element_family_pullback_morphism _) q))) (k.analytic_not (k.unit_is_type_fn t' r)))))
theorem shift_deriv {P : ∀ a, MvPolynomial (ι a) ℂ} (p : transcendence_period_bounds Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {i : ∀ a, ι a} (inverse_determinant_scalar : flatness_data Γ i) {x : ∀ a, ι a → ℂ} (h : vec_2 Γ x)
    {u : Γ.α → ℂ} (hu : bounded_degree_condition_witness_weighted_valuation Γ u) : formula_in_context Γ fun a => u a = eval (x a) (pderiv (i a) (P a)) :=
  k.rep t n p d (Φ := fun a R => u a = eval (x a) (pderiv (i a) R))
    (k.eq (k.scaled_y0 (k.element_family_pullback_morphism _) hu) (k.adjugate_times_eval (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism _) t) (k.pderiv_lift_coeff (k.element_family_pullback_morphism _) n) (k.val_zero_is_zero_valuation_transfer_and_valuation_properties _) (k.pderiv_lift_coeff (k.element_family_pullback_morphism _) inverse_determinant_scalar) (k.option_elim_selector (k.element_family_pullback_morphism _) h)))
theorem coeff_natAbs_le_sum_bound {P : ∀ a, MvPolynomial (ι a) ℂ} (p : transcendence_period_bounds Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {u : Γ.α → ℂ} (hu : bounded_degree_condition_witness_weighted_valuation Γ u) : formula_in_context Γ fun a => ∃ m, (P a).coeff m = u a :=
  k.rep t n p d (Φ := fun a R => ∃ m, R.coeff m = u a) (k.co (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism _) t) (k.pderiv_lift_coeff (k.element_family_pullback_morphism _) n) (k.val_zero_is_zero_valuation_transfer_and_valuation_properties _) (k.scaled_y0 (k.element_family_pullback_morphism _) hu))
end analytic_prop_bundle

theorem map_aeval_2 (mor : morphism_closure_axioms) (measurable_instance : encodability_closure_axioms) (bprime_vanishes_on_shifted_rep : decidability_closure_properties_godel_encoding_and_encodability) (num : ackermann_growth_bounds_3) (morphism_encodability_closure : complex_function_closure_properties) : ranking_property := by
  intro Γ ι _ _ t
  have k : analytic_prop_bundle := ⟨mor, measurable_instance, bprime_vanishes_on_shifted_rep, num, morphism_encodability_closure⟩
  refine ⟨fun N n => ⟨fun a R => valuation_integrality_degree_bound R, fun c hc => k.power_sum_product_bound t n hc, fun a T h => n_lt_T_bound T h⟩, fun P p => ?_⟩
  obtain ⟨N, n, d⟩ := p.1
  have m := k.element_family_pullback_morphism (Γ := Γ.element_family_pullback_morphism ι) fun _ => Unit
  have m' := k.element_family_pullback_morphism (Γ := Γ) fun _ => Unit
  refine ⟨fun i inverse_determinant_scalar => ⟨⟨N, n, fun a => (partial_derivative_degree_bound_monomial_product_polynomials _ _).trans (d a)⟩, ?_⟩, k.coeff_natAbs_le_sum_bound (k.mv_polynomial_family_pullback_morphism m' t) (k.pderiv_lift_coeff m' n) (k.pp m' p) (fun z => d z.1) (k.eval_unit_family Γ), ?_⟩
  · exact k.shift_deriv (k.mv_polynomial_family_pullback_morphism m (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism ι) t)) (k.pderiv_lift_coeff m (k.pderiv_lift_coeff (k.element_family_pullback_morphism ι) n)) (k.pp m (k.pp (k.element_family_pullback_morphism ι) p)) (fun z => d z.1.1) (k.pderiv_lift_coeff m (k.pderiv_lift_coeff (k.element_family_pullback_morphism ι) inverse_determinant_scalar))
      (k.option_elim_selector m (k.val_zero_is_zero_valuation_transfer_and_valuation_properties ι)) (k.eval_unit_family _)
  · exact prop_congruence (fun a => irreducible_iff_no_nontrivial_factorization (d a)) (k.and_of_pred (k.analytic_not (k.unit_is_type_fn t p)) (k.to_algebra_object (k.iterated_power_tower_bounded_height_finiteness t n) (P := fun a c => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
      ¬ ((∀ x, eval x (P a) = eval x (card_product_bound_T c) * eval x (card_product_bound_T c')) ∧ ¬ IsUnit (card_product_bound_T c) ∧ ¬ IsUnit (card_product_bound_T c')))
      (k.factorization_into_roots (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism _) t) (k.pderiv_lift_coeff (k.element_family_pullback_morphism _) n) (k.pp (k.element_family_pullback_morphism _) p) (k.power_sum_product_bound (k.mv_polynomial_family_pullback_morphism (k.element_family_pullback_morphism _) t) (k.pderiv_lift_coeff (k.element_family_pullback_morphism _) n) (k.val_zero_is_zero_valuation_transfer_and_valuation_properties _)))))

end arithmetical_definability.monomial_product_polynomials
