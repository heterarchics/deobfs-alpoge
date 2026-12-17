import Proofs.predicate_morphism_closure

set_option autoImplicit false
noncomputable section
namespace derivation_frame_existence.primcodable_structure.measurability_and_transfer
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure

variable (K : full_closure_structure) {Γ Δ Θ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)]
  {n n' : Γ.α → ℕ} {x : ∀ a, ι a → ℂ} {F : Γ.α → ℂ}

theorem const_nat_is_pred (c : ℕ) : prime_ideal_with_homogeneous_conditions Γ fun _ => c := commutator_N_d Γ c
include K
theorem morphism_composition_predicate_morphism_family_closure (m : homogeneous_injective_system Γ Δ σ) (m' : homogeneous_injective_system Δ Θ τ) : homogeneous_injective_system Γ Θ fun c => σ (τ c) := relation_compose K m m'
theorem natural_transform_pullback_morphism (m : homogeneous_injective_system Γ Δ σ) (h : prime_ideal_with_homogeneous_conditions Γ n) : prime_ideal_with_homogeneous_conditions Δ fun b => n (σ b) := (value_function_pullback_along_sigma K m h :)
theorem sup_over_finset (h : adic_completion_fundamentals Γ ι) (h' : adic_completion_fundamentals Γ κ) : adic_completion_fundamentals Γ fun a => ι a ⊕ κ a := (((K.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem measurable_option_wrap (h : adic_completion_fundamentals Γ ι) : adic_completion_fundamentals Γ fun a => Option (ι a) := ((K.bprime_vanishes_on_shifted_rep Γ ι ι fun _ => 0).2.2.1 h).1
theorem morphism_to_option_family (t : adic_completion_fundamentals Γ ι) (hn : prime_ideal_with_homogeneous_conditions Γ n) : adic_completion_fundamentals Γ fun a => Fin (n a) → ι a := ((K.bprime_vanishes_on_shifted_rep Γ ι ι n).2.2.1 t).2.1 hn
theorem measurable_pair_projections {v : ∀ a, ι a × κ a} (h : flatness_data Γ v) : (flatness_data Γ fun a => (v a).1) ∧ flatness_data Γ fun a => (v a).2 :=
  ((K.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.2.2.1 _).1 h
theorem measurable_apply_x {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (hw : flatness_data Γ w) (hi : flatness_data Γ i) : flatness_data Γ fun a => w a (i a) :=
  (K.bprime_vanishes_on_shifted_rep Γ ι (fun _ => Unit) n).2.2.2.2.2.1 w i hw hi
theorem measurable_dependent_composition_criterion (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → bounded_degree_condition_witness_weighted_valuation Δ fun b => x (σ b) (i b)) : vec_2 Γ x :=
  h _ _ (left_projection_relation K Γ ι) _ (snd_on_left_injection K Γ ι)
theorem measurable_partial_application {p : ∀ a, κ a × ι a → ℂ} {r : ∀ a, κ a} (hp : vec_2 Γ p) (hr : flatness_data Γ r) : vec_2 Γ fun a k => p a (r a, k) :=
  measurable_dependent_composition_criterion K fun _ _ m _ hi => analytic_apply_shift K m hp (vec_val_pair K (value_function_pullback_along_sigma K m hr) hi)
theorem term_nat_zero (h : bounded_degree_condition_witness_weighted_valuation Γ F) : formula_in_context Γ fun a => F a ≠ 0 := analytic_not K (eq K h (constant_bound_in_T K Γ))
theorem nat_pow_of_nat_seq (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ n') : prime_ideal_with_homogeneous_conditions Γ fun a => n a ^ n' a := (K.num.1 Γ n n' h h').2.1
theorem matrix_power (h : prime_ideal_with_homogeneous_conditions Γ n) : bounded_degree_condition_witness_weighted_valuation Γ fun a => (n a : ℂ) :=
  vanishing_property_congruence (K.morphism_encodability_closure.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1) fun a => (Int.cast_natCast (n a)).symm
theorem eval_unit_family (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : bounded_degree_condition_witness_weighted_valuation (Γ.element_family_pullback_morphism fun _ => Unit) fun z => z.2 () :=
  (approx_of_leq_R K (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ fun _ => Unit) (commutator_N_d (Γ.element_family_pullback_morphism fun _ => Unit) ()) :)
theorem bounded_nat_quantifier_transfer (hn : prime_ideal_with_homogeneous_conditions Γ n) {Φ : Γ.α → ℕ → Prop}
    (h : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ m : Δ.α → ℕ, prime_ideal_with_homogeneous_conditions Δ m → formula_in_context Δ fun b => Φ (σ b) (m b)) :
    formula_in_context Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ (fun _ => Unit) (unit_is_type_valued K Γ) n hn).1 Φ
    (h (Γ.index_reindexing_map fun _ => ℕ) Sigma.fst (left_projection_relation K Γ fun _ => ℕ) (fun z => z.2) (snd_on_left_injection K Γ fun _ => ℕ))
theorem witt_index_inr_inr_inr_inl {Φ : Γ.α → ℂ → Prop}
    (h : ∀ (Δ : low_rank_decomposition_circuit_complexity_encoding_3) (σ : Δ.α → Γ.α), homogeneous_injective_system Γ Δ σ → ∀ c : Δ.α → ℂ, bounded_degree_condition_witness_weighted_valuation Δ c → formula_in_context Δ fun b => Φ (σ b) (c b)) :
    formula_in_context Γ fun a => ∃ c, Φ a c :=
  pred_iff_subst (fin4_to_finsupp K (unit_is_type_valued K Γ) (P := fun z => Φ z.1 (z.2 ()))
    (h (Γ.element_family_pullback_morphism fun _ => Unit) Sigma.fst (index_map_apply K Γ fun _ => Unit) (fun z => z.2 ()) (eval_unit_family K Γ)))
    fun _ => ⟨fun ⟨c, h⟩ => ⟨fun _ => c, h⟩, fun ⟨x, h⟩ => ⟨x (), h⟩⟩

variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι)
include t
theorem to_algebra_object {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, vec_2 Δ x → formula_in_context Δ fun b => Φ (σ b) (x b)) :
    formula_in_context Γ fun a => ∀ x, Φ a x :=
  prop_val_forall_sigma_complex_left K t (P := fun z => Φ z.1 z.2) (h _ _ (index_map_apply K Γ ι) _ (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ ι))
theorem a2_2 {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, vec_2 Δ x → formula_in_context Δ fun b => Φ (σ b) (x b)) :
    formula_in_context Γ fun a => ∃ x, Φ a x :=
  fin4_to_finsupp K t (P := fun z => Φ z.1 z.2) (h _ _ (index_map_apply K Γ ι) _ (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ ι))
theorem forall_measurable {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → formula_in_context Δ fun b => Φ (σ b) (i b)) :
    formula_in_context Γ fun a => ∀ i, Φ a i :=
  prop_val_forall_sigma_left K t (P := fun z => Φ z.1 z.2) (h _ _ (left_projection_relation K Γ ι) _ (snd_on_left_injection K Γ ι))
theorem tuple_l_a_P_Q_R {z : ∀ a, κ a → ℂ} (hx : vec_2 Γ x) (hz : vec_2 Γ z) : vec_2 Γ fun a => Sum.elim (x a) (z a) :=
  (K.morphism_encodability_closure.2.2.2 Γ ι t x hx).2.2.2.1 κ z hz
theorem option_elim_one_base (hx : vec_2 Γ x) : vec_2 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.morphism_encodability_closure.2.2.2 Γ ι t x hx).2.2.1
theorem option_elim_general_base (hx : vec_2 Γ x) (hu : bounded_degree_condition_witness_weighted_valuation Γ F) : vec_2 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  have s := ad K (option_elim_one_base K t hx) (sigma_fst_U K (prime_ideal K (left_projection_relation K Γ fun a => Option (ι a)) (coeff_map_sum K hu (analytic_one K Γ)))
    (option_elim_one_base K t (x := fun _ _ => 0) (constant_bound_in_T K _)))
  exact vanishing_property_congruence s (by rintro ⟨a, _ | i⟩ <;> simp)

end derivation_frame_existence.primcodable_structure.measurability_and_transfer
