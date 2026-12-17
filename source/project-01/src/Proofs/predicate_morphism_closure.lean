import Proofs.injective_encoding_instances

set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.analytic_predicate_morphism_closure
open arithmetical_definability.construction_data_bounded_families_cusp_forms MvPolynomial
variable (K : full_closure_structure) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {P Q : Γ.α → Prop} {F G : Γ.α → ℂ} {n n' : Γ.α → ℕ}
  {x y : ∀ a, ι a → ℂ} {v : ∀ a, ι a} {A B : ∀ a, MvPolynomial (ι a) ℂ}

theorem pred_iff_subst (h : formula_in_context Γ P) (e : ∀ a, Q a ↔ P a) : formula_in_context Γ Q := (funext fun a => propext (e a) : Q = P) ▸ h
theorem vanishing_property_congruence (h : bounded_degree_condition_witness_weighted_valuation Γ F) (e : ∀ a, G a = F a) : bounded_degree_condition_witness_weighted_valuation Γ G := (funext e : G = F) ▸ h
theorem commutator_N_d (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {T : Type} [has_injective_code T] (c : T) : flatness_data Γ (ι := fun _ => T) fun _ => c := ⟨fun _ => has_injective_code.cd c, Primrec.const _, fun _ => rfl⟩
include K
variable (Γ ι) in
theorem left_projection_relation : homogeneous_injective_system Γ (Γ.index_reindexing_map ι) Sigma.fst := (K.mor Γ ι).2.1
variable (Γ ι) in
theorem index_map_apply : homogeneous_injective_system Γ (Γ.element_family_pullback_morphism ι) Sigma.fst := (K.mor Γ ι).2.2.1
variable (Γ ι) in
theorem snd_on_left_injection : flatness_data (Γ.index_reindexing_map ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
variable (Γ ι) in
theorem val_zero_is_zero_valuation_transfer_and_valuation_properties : vec_2 (Γ.element_family_pullback_morphism ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
section
variable {σ : Δ.α → Γ.α} (m : homogeneous_injective_system Γ Δ σ)
include m
theorem relation_compose {Θ : low_rank_decomposition_circuit_complexity_encoding_3} {τ : Θ.α → Δ.α} (m' : homogeneous_injective_system Δ Θ τ) : homogeneous_injective_system Γ Θ (σ ∘ τ) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem predicate_pullback_along_sigma (h : formula_in_context Γ P) : formula_in_context Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem prime_ideal (h : bounded_degree_condition_witness_weighted_valuation Γ F) : bounded_degree_condition_witness_weighted_valuation Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem indexed_family_pullback_along_sigma (h : adic_completion_fundamentals Γ ι) : adic_completion_fundamentals Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem value_function_pullback_along_sigma (h : flatness_data Γ v) : flatness_data Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem analytic_shift (h : transcendence_period_bounds Γ A) : transcendence_period_bounds Δ fun b => A (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem analytic_apply_shift (h : vec_2 Γ x) {v : ∀ b, ι (σ b)} (ratio_le_sum_cross : flatness_data Δ v) : bounded_degree_condition_witness_weighted_valuation Δ fun b => x (σ b) (v b) := (prime_ideal K (((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v ratio_le_sum_cross) h :)
theorem analytic_shift_preservation (h : vec_2 Γ x) : vec_2 Δ fun b => x (σ b) := (analytic_apply_shift K (relation_compose K m (left_projection_relation K Δ fun b => ι (σ b))) h (snd_on_left_injection K Δ fun b => ι (σ b)) :)
theorem pS {S : ∀ a, Set (ι a → ℂ)} (h : valuation_compatible_data Γ S) : valuation_compatible_data Δ fun b => S (σ b) := (predicate_pullback_along_sigma K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h :)
end
theorem approx_of_leq_R (h : vec_2 Γ x) (ratio_le_sum_cross : flatness_data Γ v) : bounded_degree_condition_witness_weighted_valuation Γ fun a => x a (v a) := (analytic_apply_shift K (K.mor Γ ι).1 h ratio_le_sum_cross :)
theorem analytic_not (h : formula_in_context Γ P) : formula_in_context Γ fun a => ¬ P a := (K.measurable_instance.1 Γ P P h).1
theorem and_of_pred (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a ∧ Q a := (K.measurable_instance.1 Γ P Q h).2 h'
theorem implies_of_pred (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a → Q a := pred_iff_subst (analytic_not K (and_of_pred K h (analytic_not K h'))) fun _ => by tauto
theorem analytic_or (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a ∨ Q a := pred_iff_subst (implies_of_pred K (analytic_not K h) h') fun _ => by tauto
theorem analytic_iff (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a ↔ Q a := pred_iff_subst (and_of_pred K (implies_of_pred K h h') (implies_of_pred K h' h)) fun _ => iff_def
theorem eq (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : bounded_degree_condition_witness_weighted_valuation Γ G) : formula_in_context Γ fun a => F a = G a := (K.morphism_encodability_closure.1 Γ F G h h').1
theorem ad (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a + G a := (K.morphism_encodability_closure.1 Γ F G h h').2.1
theorem sigma_fst_U (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a * G a := (K.morphism_encodability_closure.1 Γ F G h h').2.2.1
theorem coeff_map_sum (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a - G a := (K.morphism_encodability_closure.1 Γ F G h h').2.2.2.1
theorem power_sum_product_bound (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : prime_ideal_with_homogeneous_conditions Γ n) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a ^ n a := (K.morphism_encodability_closure.1 Γ F F h h).2.2.2.2.1 n h'
theorem constant_bound_in_T (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : bounded_degree_condition_witness_weighted_valuation Γ fun _ => 0 := vanishing_property_congruence (K.morphism_encodability_closure.2.1 Γ _ (commutator_N_d Γ (0 : ℤ))) fun _ => Int.cast_zero.symm
theorem analytic_one (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : bounded_degree_condition_witness_weighted_valuation Γ fun _ => 1 := vanishing_property_congruence (K.morphism_encodability_closure.2.1 Γ _ (commutator_N_d Γ (1 : ℤ))) fun _ => Int.cast_one.symm
theorem nat_val_add (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ n') : prime_ideal_with_homogeneous_conditions Γ fun a => n a + n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_add
theorem nat_val_sub (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ n') : prime_ideal_with_homogeneous_conditions Γ fun a => n a - n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_sub
theorem nat_val_mul (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ n') : prime_ideal_with_homogeneous_conditions Γ fun a => n a * n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_mul
theorem nat_val_le_is_prop (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ n') : formula_in_context Γ fun a => n a ≤ n' a := K.measurable_instance.2.1 Γ _ ((K.num.1 Γ n n' h h').2.2.2 _ Primrec.nat_le)
theorem unit_is_type_valued (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : adic_completion_fundamentals Γ fun _ => Unit := (K.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem filtered_measure (h : prime_ideal_with_homogeneous_conditions Γ n) : adic_completion_fundamentals Γ fun a => Fin (n a) := (K.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem fin_two_is_type_valued (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : adic_completion_fundamentals Γ fun _ => Fin 2 := filtered_measure K (commutator_N_d Γ 2)
theorem fin_suffix (h : adic_completion_fundamentals Γ ι) (h' : adic_completion_fundamentals Γ κ) : adic_completion_fundamentals Γ fun a => ι a × κ a := (((K.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem vec_val_pair {w : ∀ a, κ a} (h : flatness_data Γ v) (h' : flatness_data Γ w) : flatness_data Γ fun a => (v a, w a) := ((K.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.2.2.1 _).2 ⟨h, h'⟩
theorem vec_val_fin_to_nat_valued {v : ∀ a, Fin (n a)} (h : flatness_data Γ v) : prime_ideal_with_homogeneous_conditions Γ fun a => (v a).1 := ((K.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v).1 h
theorem vec_val_eq_is_prop {w : ∀ a, ι a} (h : flatness_data Γ v) (h' : flatness_data Γ w) : formula_in_context Γ fun a => v a = w a :=
  K.measurable_instance.2.1 Γ _ (((K.bprime_vanishes_on_shifted_rep Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v h).2.2.2.1 w h')
theorem computable_binary_composition_computable_function_closure_5 (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : bounded_degree_condition_witness_weighted_valuation Γ G) : vec_2 Γ fun a => ![F a, G a] :=
  vanishing_property_congruence ((K.morphism_encodability_closure.1 _ _ _ (prime_ideal K (left_projection_relation K Γ fun _ => Fin 2) h) (prime_ideal K (left_projection_relation K Γ fun _ => Fin 2) h')).2.2.2.2.2 (fun z => z.2 = 0)
    (vec_val_eq_is_prop K (snd_on_left_injection K Γ fun _ => Fin 2) (commutator_N_d _ 0))) (by rintro ⟨a, i⟩; fin_cases i <;> rfl)
theorem mat_mul (h : transcendence_period_bounds Γ A) (h' : transcendence_period_bounds Γ B) : transcendence_period_bounds Γ fun a => A a * B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, nat_val_add K n n', fun a => (totalDegree_mul _ _).trans (add_le_add (h a) (h' a))⟩, vanishing_property_congruence (sigma_fst_U K t t') fun _ => map_mul _ _ _⟩
theorem mat_sub (h : transcendence_period_bounds Γ A) (h' : transcendence_period_bounds Γ B) : transcendence_period_bounds Γ fun a => A a - B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, nat_val_add K n n', fun a => (totalDegree_sub _ _).trans (max_le ((h a).trans le_self_add) ((h' a).trans le_add_self))⟩,
    vanishing_property_congruence (coeff_map_sum K t t') fun _ => map_sub _ _ _⟩
variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι)
include t
theorem prop_val_forall_sigma_left {P : (Σ a, ι a) → Prop} (h : formula_in_context (Γ.index_reindexing_map ι) P) : formula_in_context Γ fun a => ∀ i, P ⟨a, i⟩ := (K.measurable_instance.2.2 Γ ι t).1 (fun a i => P ⟨a, i⟩) h
theorem prop_val_forall_sigma_complex_left {P : (Σ a, ι a → ℂ) → Prop} (h : formula_in_context (Γ.element_family_pullback_morphism ι) P) : formula_in_context Γ fun a => ∀ i, P ⟨a, i⟩ := ((K.measurable_instance.2.2 Γ ι t).2 (fun a i => P ⟨a, i⟩) h).1
theorem measurable_sigma_exists_fiber {P : (Σ a, ι a) → Prop} (h : formula_in_context (Γ.index_reindexing_map ι) P) : formula_in_context Γ fun a => ∃ i, P ⟨a, i⟩ := pred_iff_subst (analytic_not K (prop_val_forall_sigma_left K t (analytic_not K h))) fun _ => not_forall_not.symm
theorem fin4_to_finsupp {P : (Σ a, ι a → ℂ) → Prop} (h : formula_in_context (Γ.element_family_pullback_morphism ι) P) : formula_in_context Γ fun a => ∃ i, P ⟨a, i⟩ := pred_iff_subst (analytic_not K (prop_val_forall_sigma_complex_left K t (analytic_not K h))) fun _ => not_forall_not.symm
theorem mem_2 {S : ∀ a, Set (ι a → ℂ)} (h : valuation_compatible_data Γ S) (h' : vec_2 Γ x) : formula_in_context Γ fun a => x a ∈ S a := ((K.measurable_instance.2.2 Γ ι t).2 (fun a i => i ∈ S a) h).2 x h'
theorem measurable_pointwise_eq (h : vec_2 Γ x) (h' : vec_2 Γ y) : formula_in_context Γ fun a => x a = y a := pred_iff_subst (prop_val_forall_sigma_left K t (eq K h h')) fun _ => funext_iff
theorem sum_is_type_fn {F : (Σ a, ι a) → ℂ} (h : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map ι) F) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, F ⟨a, i⟩ := (K.morphism_encodability_closure.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).1
theorem probability_x {F : (Σ a, ι a) → ℂ} (h : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map ι) F) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∏ i, F ⟨a, i⟩ := (K.morphism_encodability_closure.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).2.1
theorem approx_eq_base_case (h : transcendence_period_bounds Γ A) (h' : vec_2 Γ x) : bounded_degree_condition_witness_weighted_valuation Γ fun a => eval (x a) (A a) := (K.morphism_encodability_closure.2.2.2 Γ ι t x h').2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem measurable_pderiv_polynomial (h : transcendence_period_bounds Γ A) (h' : flatness_data Γ v) : transcendence_period_bounds Γ fun a => pderiv (v a) (A a) := ((K.map_aeval_2 Γ ι t).2 A h).1 v h'
end arithmetical_definability.analytic_predicate_morphism_closure
