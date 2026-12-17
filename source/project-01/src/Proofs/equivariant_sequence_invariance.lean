import Proofs.primrec_family_representability

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace arithmetical_definability.sequence_indexing_and_primrec_unpairing
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.construction_data_bounded_families_cusp_forms.has_injective_code
variable {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {P : Γ.α → Prop} {F G H : Γ.α → ℂ} {n : Γ.α → ℕ}
theorem a_le_t_minus_invR_times_J (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (z : (U Γ).α) : (U Γ).arr z 1 = z.2 () := (interleave_odd_index_measurable_operator_properties (Γ.arr z.1) (Function.extend cd z.2 0) 0).trans (extend_at_zero z.2)
theorem a_le_t_minus_invR_times_J_general (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (z : (U Γ).α) : (U Γ).arr z 3 = 0 := (interleave_odd_index_measurable_operator_properties (Γ.arr z.1) (Function.extend cd z.2 0) 1).trans (extend_cd_zero_one z.2)
theorem a_le_t_minus_invR_times_J_t_eq_one (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (z : (U Γ).α) (n : ℕ) : (U Γ).arr z (2 * n) = Γ.arr z.1 n := interleave_even_index_sequence_indexing_and_primrec_unpairing (Γ.arr z.1) (Function.extend cd z.2 0) n
theorem triangular_map (t : ℕ → ℂ) (c : ℕ) : (t ∘ fun m => if m = 1 then c else m + 1) 0 =
    (t ∘ fun m => if m = 1 then c else m + 1) 1 + (t ∘ fun m => if m = 1 then c else m + 1) 2 ↔ t 1 = t c + t 3 := by simp
namespace K
variable (k : K)
include k
theorem relation_preservation_under_triples (R : ℂ → ℂ → ℂ → Prop) (hR : Γ.L.G fun _ t => R (t 0) (t 1) (t 2)) (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hG : bounded_degree_condition_witness_weighted_valuation Γ G) (hH : bounded_degree_condition_witness_weighted_valuation Γ H) :
    formula_in_context Γ fun a => R (F a) (G a) (H a) := by
  have h : formula_in_context (U (U (U Γ))) fun z => R (z.2 ()) (z.1.2 ()) (z.1.1.2 ()) := by
    refine ⟨_, Γ.L.multi_poly_index_map _ id _ hR .id main_composite_result_height_bounds, fun z => ?_⟩
    have e0 : (U (U (U Γ))).arr z 1 = z.2 () := a_le_t_minus_invR_times_J (U (U Γ)) z
    have e1 : (U (U (U Γ))).arr z 2 = z.1.2 () := (a_le_t_minus_invR_times_J_t_eq_one (U (U Γ)) z 1).trans (a_le_t_minus_invR_times_J (U Γ) z.1)
    have e2 : (U (U (U Γ))).arr z 4 = z.1.1.2 () := (a_le_t_minus_invR_times_J_t_eq_one (U (U Γ)) z 2).trans ((a_le_t_minus_invR_times_J_t_eq_one (U Γ) z.1 1).trans (a_le_t_minus_invR_times_J Γ z.1.1))
    exact (Iff.of_eq (congr (congr (congrArg R e0.symm) e1.symm) e2.symm) :)
  exact (k.transfer_to_adjoin (k.transfer_to_adjoin (k.transfer_to_adjoin h (k.project_family_to_universe (k.project_family_to_universe hF))) (k.project_family_to_universe hG)) hH :)
theorem addition_is_invariant (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hG : bounded_degree_condition_witness_weighted_valuation Γ G) (hH : bounded_degree_condition_witness_weighted_valuation Γ H) : formula_in_context Γ fun a => F a = G a + H a := (k.relation_preservation_under_triples (fun x y z => x = y + z) Γ.L.add hF hG hH :)
theorem multiplication_is_invariant (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hG : bounded_degree_condition_witness_weighted_valuation Γ G) (hH : bounded_degree_condition_witness_weighted_valuation Γ H) : formula_in_context Γ fun a => F a = G a * H a := (k.relation_preservation_under_triples (fun x y z => x = y * z) Γ.L.mul hF hG hH :)
theorem add (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hG : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a + G a := (k.addition_is_invariant (k.G_base_variable Γ) (k.project_family_to_universe hF) (k.project_family_to_universe hG) :)
theorem mul (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hG : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a * G a := (k.multiplication_is_invariant (k.G_base_variable Γ) (k.project_family_to_universe hF) (k.project_family_to_universe hG) :)
theorem triple_span_set (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hG : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a - G a :=
  pred_iff_subst (k.addition_is_invariant (k.project_family_to_universe hF) (k.G_base_variable Γ) (k.project_family_to_universe hG)) fun _ => eq_sub_iff_add_eq.trans eq_comm
theorem zero_2 (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : bounded_degree_condition_witness_weighted_valuation Γ fun _ => 0 := pred_iff_subst (k.addition_is_invariant (k.G_base_variable Γ) (k.G_base_variable Γ) (k.G_base_variable Γ)) fun _ => left_eq_add.symm
theorem one_2 (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : bounded_degree_condition_witness_weighted_valuation Γ fun _ => 1 :=
  pred_iff_subst (k.holds_for_and (k.multiplication_is_invariant (k.G_base_variable Γ) (k.G_base_variable Γ) (k.G_base_variable Γ)) (k.holds_for_neg (k.addition_is_invariant (k.G_base_variable Γ) (k.G_base_variable Γ) (k.G_base_variable Γ)))) fun _ => complex_eq_one_iff _
theorem ite_2 [DecidablePred P] (h : formula_in_context Γ P) (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hG : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => if P a then F a else G a :=
  pred_iff_subst (k.decidable_case_split (k.predicate_pullback_morphism (k.sigma_fst_U Γ) h) (k.eq (k.G_base_variable Γ) (k.project_family_to_universe hF)) (k.eq (k.G_base_variable Γ) (k.project_family_to_universe hG))) fun _ => ite_congr_of_iff_setoid_quotient_action _ _ _
theorem arr_2 (hn : prime_ideal_with_homogeneous_conditions Γ n) : bounded_degree_condition_witness_weighted_valuation Γ fun a => Γ.arr a (n a) := by
  obtain ⟨g, hg, e⟩ := hn
  refine ⟨_, Γ.L.multi_poly_index_map _ id _ Γ.L.add .id (well_defined_under_index_map hg), fun z => ?_⟩
  have e1 : (U Γ).arr z (2 * g (Γ.enc z.1)) = Γ.arr z.1 (n z.1) := (a_le_t_minus_invR_times_J_t_eq_one Γ z _).trans (congrArg (Γ.arr z.1) (e z.1).symm)
  refine Iff.trans ?_ (triangular_map ((U Γ).arr z) (2 * g (Γ.enc z.1))).symm
  show z.2 () = Γ.arr z.1 (n z.1) ↔ _
  rw [a_le_t_minus_invR_times_J, e1, a_le_t_minus_invR_times_J_general, add_zero]

theorem iterate_equivariant_maps_and_constructible_functions [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι) (hn : prime_ideal_with_homogeneous_conditions Γ n) (s : ∀ a, ℕ → ι a → ℂ) (ψ : ∀ a, ℕ → (ι a → ℂ) → ι a → ℂ)
    (h0 : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map ι) fun z => s z.1 0 z.2)
    (hψ : bounded_degree_condition_witness_weighted_valuation (((N Γ).element_family_pullback_morphism fun z => ι z.1).index_reindexing_map fun z => ι z.1.1) fun w => ψ w.1.1.1 w.1.1.2 w.1.2 w.2)
    (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map ι) fun z => s z.1 (n z.1) z.2 := by
  have n1 : prime_ideal_with_homogeneous_conditions Γ fun a => n a + 1 := primitive_recursive_composition hn _ .succ fun _ => rfl
  have l_in_kappa := k.prod_type_decidable (k.fin_measurable n1) t
  have A_j_le_F := k.sigma_fst_is_type_fn Γ fun a => Fin (n a + 1) × ι a
  have vA := k.perm_from_sum_and_group Γ fun a => Fin (n a + 1) × ι a
  have init : formula_in_context (Γ.element_family_pullback_morphism fun a => Fin (n a + 1) × ι a) fun z => ∀ l, z.2 (0, l) = s z.1 0 l := by
    have d := k.snd_equivariant_maps_and_constructible_functions_2 (Γ.element_family_pullback_morphism fun a => Fin (n a + 1) × ι a) fun z => ι z.1
    have e : flatness_data ((Γ.element_family_pullback_morphism fun a => Fin (n a + 1) × ι a).index_reindexing_map fun z => ι z.1) fun w => (0 : Fin (n w.1.1 + 1)) := empty_columns_is_zero _ fun _ => rfl
    exact (k.decidable_forall_sigma (k.index_family_pullback_morphism A_j_le_F t) (k.eq (k.approx_of_leq_R vA (k.max_valuation (Γ.element_family_pullback_morphism fun a => Fin (n a + 1) × ι a) fun z => ι z.1) (k.computable_pair_computable_function_closure_5_2 e d)) (k.value_group_invariant_under_reindexing h0 A_j_le_F)) :)
  have step : formula_in_context (Γ.element_family_pullback_morphism fun a => Fin (n a + 1) × ι a) fun z => ∀ w : Fin (n z.1) × ι z.1,
      z.2 (w.1.succ, w.2) = ψ z.1 w.1 (fun l => z.2 (w.1.castSucc, l)) w.2 := by
    have power_bound_formula := k.max_valuation (Γ.element_family_pullback_morphism fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1
    obtain ⟨d1, d2⟩ := k.pair_components_decidable (k.snd_equivariant_maps_and_constructible_functions_2 (Γ.element_family_pullback_morphism fun a => Fin (n a + 1) × ι a) fun z => Fin (n z.1) × ι z.1)
    have e1 := primitive_recursive_composition d1 (fun w => w.2.1.succ) .succ fun w => Fin.val_succ w.2.1
    have e2 := primitive_recursive_composition d1 (fun w => w.2.1.castSucc) .id fun _ => rfl
    have phi_preserves_sum_condition := primitive_recursive_composition d1 (fun w => (w.2.1 : ℕ)) .id fun _ => rfl
    have floor_scaled_decay := k.max_valuation ((Γ.element_family_pullback_morphism fun a => Fin (n a + 1) × ι a).index_reindexing_map fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1
    have Y := k.approx_of_leq_R vA (k.relation_compose power_bound_formula floor_scaled_decay)
      (k.computable_pair_computable_function_closure_5_2 (k.pullback_section floor_scaled_decay e2) (k.snd_equivariant_maps_and_constructible_functions_2 ((Γ.element_family_pullback_morphism fun a => Fin (n a + 1) × ι a).index_reindexing_map fun z => Fin (n z.1) × ι z.1) fun w => ι w.1.1))
    have Z := k.compose_family_with_index_map (Γ := N Γ) (fun z => ι z.1) (k.index_family_pullback_morphism (k.max_valuation Γ fun _ => ℕ) t) hψ (k.map_subst_x (fun _ => ℕ) (k.relation_compose A_j_le_F power_bound_formula) phi_preserves_sum_condition) Y d2
    exact (k.decidable_forall_sigma (k.index_family_pullback_morphism A_j_le_F (k.prod_type_decidable (k.fin_measurable hn) t)) (k.eq (k.approx_of_leq_R vA power_bound_formula (k.computable_pair_computable_function_closure_5_2 e1 d2)) Z) :)
  have m0 := k.index_map_apply (k.max_valuation Γ ι) fun _ => Unit
  have m1 := k.term_mul (fun a => Fin (n a + 1) × ι a) m0
  have rho_inv_mul_eq_one := k.sigma_fst_is_type_fn (U (Γ.index_reindexing_map ι)) fun z => Fin (n z.1.1 + 1) × ι z.1.1
  have e1 := primitive_recursive_composition (k.pullback_section (k.relation_compose m0 rho_inv_mul_eq_one) hn) (fun z => Fin.last (n z.1.1.1)) .id fun _ => rfl
  have e2 := k.pullback_section (k.relation_compose (k.sigma_fst_U (Γ.index_reindexing_map ι)) rho_inv_mul_eq_one) (k.snd_equivariant_maps_and_constructible_functions_2 Γ ι)
  have A := k.decidable_forall_pi (k.index_family_pullback_morphism m0 l_in_kappa) (k.holds_for_imp (k.predicate_pullback_morphism m1 (k.holds_for_and init step)) (k.eq (k.function_pullback_morphism rho_inv_mul_eq_one (k.G_base_variable (Γ.index_reindexing_map ι))) (k.approx_of_leq_R vA m1 (k.computable_pair_computable_function_closure_5_2 e1 e2))))
  exact pred_iff_subst A fun z => recursive_seq_unique (n z.1.1) (s z.1.1) (ψ z.1.1) (hs z.1.1) (z.2 ()) z.1.2
theorem iterate_simple (hn : prime_ideal_with_homogeneous_conditions Γ n) (s : Γ.α → ℕ → ℂ) (ψ : Γ.α → ℕ → ℂ → ℂ) (h0 : bounded_degree_condition_witness_weighted_valuation Γ fun a => s a 0)
    (hψ : bounded_degree_condition_witness_weighted_valuation (U (N Γ)) fun z => ψ z.1.1 z.1.2 (z.2 ())) (hs : ∀ a m, s a (m + 1) = ψ a m (s a m)) : bounded_degree_condition_witness_weighted_valuation Γ fun a => s a (n a) :=
  (k.approx_of_leq_R (k.iterate_equivariant_maps_and_constructible_functions (k.unit_type_decidable Γ) hn (fun a m _ => s a m) (fun a m y _ => ψ a m (y ())) (k.function_pullback_morphism (k.max_valuation Γ fun _ => Unit) h0 :)
    (k.function_pullback_morphism (k.max_valuation (U (N Γ)) fun _ => Unit) hψ :) fun a m => funext fun _ => hs a m) (k.mid Γ)
    (empty_columns_is_zero (Γ := Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem pow (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hn : prime_ideal_with_homogeneous_conditions Γ n) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a ^ n a :=
  k.iterate_simple hn (fun a m => F a ^ m) (fun a _ u => u * F a) (bound_card_product_function_space (k.one_2 Γ) fun _ => pow_zero _)
    (k.mul (k.G_base_variable (N Γ)) (k.project_family_to_universe (k.function_pullback_morphism (k.max_valuation Γ fun _ => ℕ) hF)) :) fun _ _ => pow_succ _ _
theorem padic_alg_cl_nat_cast (hn : prime_ideal_with_homogeneous_conditions Γ n) : bounded_degree_condition_witness_weighted_valuation Γ fun a => (n a : ℂ) :=
  k.iterate_simple hn (fun _ m => (m : ℂ)) (fun _ _ u => u + 1) (bound_card_product_function_space (k.zero_2 Γ) fun _ => Nat.cast_zero)
    (k.add (k.G_base_variable (N Γ)) (k.one_2 (U (N Γ))) :) fun _ m => Nat.cast_succ m
theorem int {z : Γ.α → ℤ} (h : flatness_data Γ z) : bounded_degree_condition_witness_weighted_valuation Γ fun a => (z a : ℂ) := by
  have a := k.num.2.1 Γ z h
  have b := k.ite_2 (k.equality_decidable h (k.num.1 Γ _ _ a a).2.2.1) (k.padic_alg_cl_nat_cast a) (k.triple_span_set (k.zero_2 Γ) (k.padic_alg_cl_nat_cast a))
  exact bound_card_product_function_space b fun a => complex_int_cast_via_natAbs (z a)
section
variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι) {x : ∀ a, ι a → ℂ} (hx : vec_2 Γ x)
include t hx
theorem ext (c : ℂ) (hc : bounded_degree_condition_witness_weighted_valuation (U (N Γ)) fun _ => c) : bounded_degree_condition_witness_weighted_valuation (N Γ) fun z => Function.extend cd (x z.1) (fun _ => c) z.2 := by
  have m0 := k.index_map_apply (k.max_valuation Γ fun _ => ℕ) fun _ => Unit
  have m1 := k.max_valuation (U (N Γ)) fun z => ι z.1.1
  have e1 := primitive_recursive_composition (k.snd_equivariant_maps_and_constructible_functions_2 (U (N Γ)) fun z => ι z.1.1) (fun w => cd w.2) .id fun _ => rfl
  have e := k.equality_decidable e1 (k.pullback_section (k.relation_compose (k.sigma_fst_U (N Γ)) m1) (k.snd_equivariant_maps_and_constructible_functions_2 Γ fun _ => ℕ))
  have A := k.holds_for_and (k.decidable_forall_sigma (k.index_family_pullback_morphism m0 t) (k.holds_for_imp e (k.eq (k.function_pullback_morphism m1 (k.G_base_variable (N Γ))) (k.value_group_invariant_under_reindexing hx m0))))
    (k.holds_for_imp (k.decidable_forall_sigma (k.index_family_pullback_morphism m0 t) (k.holds_for_neg e)) (k.eq (k.G_base_variable (N Γ)) hc))
  exact pred_iff_subst A fun z => extend_iff_cases inj (x z.1.1) c (z.2 ()) z.1.2
theorem G_sum : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.iterate_simple (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∑ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 0) l)
    (fun a m u => u + Function.extend cd (x a) (fun _ => 0) m) (bound_card_product_function_space (k.zero_2 Γ) fun _ => Finset.sum_range_zero _)
    (k.add (k.G_base_variable (N Γ)) (k.project_family_to_universe (k.ext t hx 0 (k.zero_2 _))) :) fun _ _ => Finset.sum_range_succ _ _
  exact bound_card_product_function_space A fun a => sum_ext inj (x a) (h a).1
theorem prod_2 : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∏ i, x a i := by
  obtain ⟨b, m, hb, -, h⟩ := id t
  have A := k.iterate_simple (n := fun a => b (Γ.enc a)) ⟨b, hb, fun _ => rfl⟩ (fun a m => ∏ l ∈ Finset.range m, Function.extend cd (x a) (fun _ => 1) l)
    (fun a m u => u * Function.extend cd (x a) (fun _ => 1) m) (bound_card_product_function_space (k.one_2 Γ) fun _ => Finset.prod_range_zero _)
    (k.mul (k.G_base_variable (N Γ)) (k.project_family_to_universe (k.ext t hx 1 (k.one_2 _))) :) fun _ _ => Finset.prod_range_succ _ _
  exact bound_card_product_function_space A fun a => prod_ext inj (x a) (h a).1
theorem subexponential_growth_iterate {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (hφ : vec_2 (Γ.element_family_pullback_morphism ι) fun z => φ z.1 z.2) (hn : prime_ideal_with_homogeneous_conditions Γ n) : vec_2 Γ fun a => (φ a)^[n a] (x a) :=
  (k.iterate_equivariant_maps_and_constructible_functions t hn (fun a m => (φ a)^[m] (x a)) (fun a _ y => φ a y) hx (k.value_group_invariant_under_reindexing hφ (k.term_mul ι (k.max_valuation Γ fun _ => ℕ)) :)
    fun a m => Function.iterate_succ_apply' (φ a) m (x a) :)
end
theorem opt {x : ∀ a, ι a → ℂ} (hx : vec_2 Γ x) : vec_2 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := by
  obtain ⟨R, r1, r2⟩ := replace_form (Γ := U (Γ.index_reindexing_map ι)) (Δ := U (Γ.index_reindexing_map fun a => Option (ι a))) rfl hx pp
  have p : formula_in_context (U (Γ.index_reindexing_map fun a => Option (ι a))) fun b => ((U (Γ.index_reindexing_map fun a => Option (ι a))).enc b).unpair.2 = 0 :=
    k.probability_x ⟨fun k => k.unpair.2 = 0, primrec_list_int_get, fun _ => Iff.rfl⟩
  have A := k.decidable_case_split p (k.eq (k.G_base_variable (Γ.index_reindexing_map fun a => Option (ι a))) (k.one_2 _)) r1
  refine pred_iff_subst A ?_
  rintro ⟨⟨a, _ | i⟩, u⟩
  · exact prop_case_split_when_p_true (pair_zero_unpair_snd_zero (c := Γ.enc a) rfl) Iff.rfl
  · have e := unpair_succ_snd_decompose (c := Γ.enc a) (n := cd i) rfl
    exact prop_case_split_when_p_false e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, some i⟩, u⟩ e.2 rfl)
theorem bounded_on_sum_elim {x : ∀ a, ι a → ℂ} (hx : vec_2 Γ x) {y : ∀ a, κ a → ℂ} (hy : vec_2 Γ y) : vec_2 Γ fun a => Sum.elim (x a) (y a) := by
  obtain ⟨R, r1, r2⟩ := replace_form (Γ := U (Γ.index_reindexing_map ι)) (Δ := U (Γ.index_reindexing_map fun a => ι a ⊕ κ a)) rfl hx weighted_root_sum
  obtain ⟨S, s1, s2⟩ := replace_form (Γ := U (Γ.index_reindexing_map κ)) (Δ := U (Γ.index_reindexing_map fun a => ι a ⊕ κ a)) rfl hy weighted_root_sum
  have p : formula_in_context (U (Γ.index_reindexing_map fun a => ι a ⊕ κ a)) fun b => ((U (Γ.index_reindexing_map fun a => ι a ⊕ κ a)).enc b).unpair.2 % 2 = 0 :=
    k.probability_x ⟨fun k => k.unpair.2 % 2 = 0, perm_cond_apply, fun _ => Iff.rfl⟩
  have A := k.decidable_case_split p r1 s1
  refine pred_iff_subst A ?_
  rintro ⟨⟨a, i | i⟩, u⟩
  · have e := unpair_even_snd_decompose (c := Γ.enc a) (n := cd i) rfl
    exact prop_case_split_when_p_true e.1 (r2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inl i⟩, u⟩ e.2 rfl)
  · have e := unpair_odd_snd_decompose (c := Γ.enc a) (n := cd i) rfl
    exact prop_case_split_when_p_false e.1 (s2 ⟨⟨a, i⟩, u⟩ ⟨⟨a, .inr i⟩, u⟩ e.2 rfl)
end K

theorem morphism_encodability_closure (mor : arithmetical_definability.construction_data_bounded_families_cusp_forms.morphism_closure_axioms) (measurable_instance : arithmetical_definability.construction_data_bounded_families_cusp_forms.encodability_closure_axioms) (bprime_vanishes_on_shifted_rep : arithmetical_definability.construction_data_bounded_families_cusp_forms.decidability_closure_properties_godel_encoding_and_encodability) (num : arithmetical_definability.construction_data_bounded_families_cusp_forms.ackermann_growth_bounds_3) : arithmetical_definability.construction_data_bounded_families_cusp_forms.complex_function_closure_properties := by
  have k : K := ⟨mor, measurable_instance, bprime_vanishes_on_shifted_rep, num⟩
  refine ⟨fun Γ F G hF hG => ⟨k.eq hF hG, k.add hF hG, k.mul hF hG, k.triple_span_set hF hG, fun n hn => k.pow hF hn, fun p _ hp => k.ite_2 hp hF hG⟩,
    fun Γ z h => k.int h, fun Γ n h => k.arr_2 h, ?_⟩
  intro Γ ι _ _ t x hx
  exact ⟨k.G_sum t hx, k.prod_2 t hx, k.opt hx, fun κ _ y hy => k.bounded_on_sum_elim hx hy, fun F hF => (k.reindex_family_via_sigma t hF hx :), fun φ n hφ hn => k.subexponential_growth_iterate t hx hφ hn⟩
end arithmetical_definability.sequence_indexing_and_primrec_unpairing
