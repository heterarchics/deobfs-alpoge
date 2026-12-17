import Proofs.injective_encoding_instances
set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.predicate_morphism_family_closure
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms
variable {Γ Δ Θ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {P Q : Γ.α → Prop} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {N : Γ.α → ℕ}
theorem pred_iff_subst (h : formula_in_context Γ P) (e : ∀ a, P a ↔ Q a) : formula_in_context Γ Q := h.imp fun _ k => ⟨k.1, fun a => (e a).symm.trans (k.2 a)⟩
theorem const_nat_is_pred (c : ℕ) : prime_ideal_with_homogeneous_conditions Γ fun _ => c := ⟨fun _ => c, Primrec.const c, fun _ => rfl⟩
theorem succ_of_pred (h : prime_ideal_with_homogeneous_conditions Γ N) : prime_ideal_with_homogeneous_conditions Γ fun a => N a + 1 := h.elim fun g k => ⟨fun x => g x + 1, Primrec.succ.comp k.1, fun a => congrArg (· + 1) (k.2 a)⟩
variable (K : full_closure_structure)
include K
theorem not_of_pred (h : formula_in_context Γ P) : formula_in_context Γ fun a => ¬ P a := (K.measurable_instance.1 Γ P P h).1
theorem and_of_pred (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a ∧ Q a := (K.measurable_instance.1 Γ P Q h).2 h'
theorem implies_of_pred (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a → Q a := pred_iff_subst (not_of_pred K (and_of_pred K h (not_of_pred K h'))) fun _ => by tauto
theorem le {M : Γ.α → ℕ} (h : prime_ideal_with_homogeneous_conditions Γ N) (h' : prime_ideal_with_homogeneous_conditions Γ M) : formula_in_context Γ fun a => N a ≤ M a := K.measurable_instance.2.1 _ _ ((K.num.1 Γ N M h h').2.2.2 _ Primrec.nat_le)
theorem unit_is_type_fn : adic_completion_fundamentals Γ fun _ => Unit := (K.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem fin_succ_is_type_fn (h : prime_ideal_with_homogeneous_conditions Γ N) : adic_completion_fundamentals Γ fun a => Fin (N a + 1) := (K.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) _).2.1 (succ_of_pred h)
theorem sum_is_type_fn (h : adic_completion_fundamentals Γ ι) (h' : adic_completion_fundamentals Γ κ) : adic_completion_fundamentals Γ fun a => ι a ⊕ κ a := (((K.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem sigma_fst_is_nat_fn : homogeneous_injective_system Γ (Γ.index_reindexing_map ι) Sigma.fst := (K.mor Γ ι).2.1
theorem sigma_fst_is_type_fn : homogeneous_injective_system Γ (Γ.element_family_pullback_morphism ι) Sigma.fst := (K.mor Γ ι).2.2.1
theorem second_projection_is_family : vec_2 (Γ.element_family_pullback_morphism ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
theorem morphism_composition_predicate_morphism_family_closure (m : homogeneous_injective_system Γ Δ σ) (m' : homogeneous_injective_system Δ Θ τ) : homogeneous_injective_system Γ Θ fun c => σ (τ c) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem predicate_pullback_morphism (m : homogeneous_injective_system Γ Δ σ) (h : formula_in_context Γ P) : formula_in_context Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem function_pullback_morphism (m : homogeneous_injective_system Γ Δ σ) {F : Γ.α → ℂ} (h : bounded_degree_condition_witness_weighted_valuation Γ F) : bounded_degree_condition_witness_weighted_valuation Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem index_family_pullback_morphism (m : homogeneous_injective_system Γ Δ σ) (h : adic_completion_fundamentals Γ ι) : adic_completion_fundamentals Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem natural_transform_pullback_morphism (m : homogeneous_injective_system Γ Δ σ) (h : prime_ideal_with_homogeneous_conditions Γ N) : prime_ideal_with_homogeneous_conditions Δ fun b => N (σ b) := ((K.mor Γ fun _ => ℕ).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 N h
theorem mv_polynomial_family_pullback_morphism (m : homogeneous_injective_system Γ Δ σ) {A : ∀ a, MvPolynomial (ι a) ℂ} (h : transcendence_period_bounds Γ A) : transcendence_period_bounds Δ fun b => A (σ b) :=
  ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem index_reindexing_map (m : homogeneous_injective_system Γ Δ σ) {v : ∀ b, ι (σ b)} (h : flatness_data Δ v) : homogeneous_injective_system (Γ.index_reindexing_map ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v h
variable {S T : ∀ a, Set (ι a → ℂ)} {x y : ∀ a, ι a → ℂ}
theorem succ_from_bound (m : homogeneous_injective_system Γ Δ σ) (h : valuation_compatible_data Γ S) : valuation_compatible_data Δ fun b => S (σ b) := predicate_pullback_morphism K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h
theorem element_family_pullback_morphism (m : homogeneous_injective_system Γ Δ σ) (h : vec_2 Γ x) : vec_2 Δ fun b => x (σ b) :=
  function_pullback_morphism K (index_reindexing_map K (morphism_composition_predicate_morphism_family_closure K m (sigma_fst_is_nat_fn K (ι := fun b => ι (σ b)))) (K.mor Δ fun b => ι (σ b)).2.2.2.1) h
theorem family_restrict_to_inl {p : ∀ a, ι a ⊕ κ a → ℂ} (h : vec_2 Γ p) : vec_2 Γ fun a => p a ∘ .inl :=
  function_pullback_morphism K (index_reindexing_map K (ι := fun a => ι a ⊕ κ a) (sigma_fst_is_nat_fn K (ι := ι))
    ((K.bprime_vanishes_on_shifted_rep (Γ.index_reindexing_map ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ ι).2.2.2.1).2.1) h
theorem family_restrict_to_inr {p : ∀ a, ι a ⊕ κ a → ℂ} (h : vec_2 Γ p) : vec_2 Γ fun a => p a ∘ .inr :=
  function_pullback_morphism K (index_reindexing_map K (ι := fun a => ι a ⊕ κ a) (sigma_fst_is_nat_fn K (ι := κ))
    ((K.bprime_vanishes_on_shifted_rep (Γ.index_reindexing_map κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ κ).2.2.2.1).2.2.1) h
theorem poly_size_bound {F : Γ.α → ℂ} (h : bounded_degree_condition_witness_weighted_valuation Γ F) : formula_in_context Γ fun a => F a = 0 :=
  pred_iff_subst (K.morphism_encodability_closure.1 Γ _ _ h (K.morphism_encodability_closure.1 Γ F F h h).2.2.2.1).1 fun _ => by rw [sub_self]
variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι)
include t
theorem forall_from_sigma_predicate {R : ∀ a, (ι a → ℂ) → Prop} (h : formula_in_context (Γ.element_family_pullback_morphism ι) fun z => R z.1 z.2) : formula_in_context Γ fun a => ∀ x, R a x := ((K.measurable_instance.2.2 Γ ι t).2 R h).1
theorem ex {R : ∀ a, (ι a → ℂ) → Prop} (h : formula_in_context (Γ.element_family_pullback_morphism ι) fun z => R z.1 z.2) : formula_in_context Γ fun a => ∃ x, R a x :=
  pred_iff_subst (not_of_pred K (forall_from_sigma_predicate K t (R := fun a x => ¬ R a x) (not_of_pred K h))) fun _ => not_forall_not
theorem membership_predicate_from_set_family (h : valuation_compatible_data Γ S) (v : vec_2 Γ x) : formula_in_context Γ fun a => x a ∈ S a := ((K.measurable_instance.2.2 Γ ι t).2 (fun a x => x ∈ S a) h).2 x v
theorem pointwise_eq_of_family_eq (h : vec_2 Γ x) (h' : vec_2 Γ y) : formula_in_context Γ fun a => x a = y a :=
  pred_iff_subst ((K.measurable_instance.2.2 Γ ι t).1 (fun a i => x a i = y a i) (K.morphism_encodability_closure.1 _ _ _ h h').1) fun _ => funext_iff.symm
theorem nz : valuation_compatible_data Γ fun a => {x : ι a → ℂ | x ≠ 0} :=
  not_of_pred K (pred_iff_subst ((K.measurable_instance.2.2 (Γ.element_family_pullback_morphism ι) _ (index_family_pullback_morphism K (sigma_fst_is_type_fn K) t)).1 (fun z i => z.2 i = 0) (poly_size_bound K (second_projection_is_family K))) fun _ => funext_iff.symm)
theorem pointwise_subset_of_family_eq (h : valuation_compatible_data Γ S) (h' : valuation_compatible_data Γ T) : formula_in_context Γ fun a => S a ⊆ T a := forall_from_sigma_predicate K t (R := fun a x => x ∈ S a → x ∈ T a) (implies_of_pred K h h')
theorem pointwise_eq_of_set_family (h : valuation_compatible_data Γ S) (h' : valuation_compatible_data Γ T) : formula_in_context Γ fun a => S a = T a := pred_iff_subst (and_of_pred K (pointwise_subset_of_family_eq K t h h') (pointwise_subset_of_family_eq K t h' h)) fun _ => Set.Subset.antisymm_iff.symm
theorem sum_elim_preserves_family {z : ∀ a, κ a → ℂ} (h : vec_2 Γ x) (h' : vec_2 Γ z) : vec_2 Γ fun a => Sum.elim (x a) (z a) := (K.morphism_encodability_closure.2.2.2 Γ ι t x h).2.2.2.1 κ z h'
theorem image_preserves_family [∀ a, Fintype (κ a)] (t' : adic_completion_fundamentals Γ κ) {φ : ∀ a, (ι a → ℂ) → κ a → ℂ} (h : valuation_compatible_data Γ S) (v : vec_2 (Γ.element_family_pullback_morphism ι) fun z => φ z.1 z.2) :
    valuation_compatible_data Γ fun a => φ a '' S a :=
  ex K (Γ := Γ.element_family_pullback_morphism κ) (index_family_pullback_morphism K (sigma_fst_is_type_fn K) t) (R := fun z x => x ∈ S z.1 ∧ φ z.1 x = z.2) (and_of_pred K (succ_from_bound K (sigma_fst_is_type_fn K) h)
    (pointwise_eq_of_family_eq K (index_family_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K (sigma_fst_is_type_fn K) (sigma_fst_is_type_fn K)) t') (element_family_pullback_morphism K ((K.mor Γ ι).2.2.2.2.2 (Γ.element_family_pullback_morphism κ) _ (sigma_fst_is_type_fn K)).2.2.1 v) (element_family_pullback_morphism K (sigma_fst_is_type_fn K) (second_projection_is_family K))))
end arithmetical_definability.predicate_morphism_family_closure
