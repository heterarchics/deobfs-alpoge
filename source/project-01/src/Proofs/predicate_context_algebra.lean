import Proofs.injective_encoding_instances
set_option autoImplicit false
noncomputable section
namespace derivation_frame_existence.primcodable_structure.parametric_vanishing_property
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
end derivation_frame_existence.primcodable_structure.parametric_vanishing_property

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace derivation_frame_existence.primcodable_structure.parametric_vanishing_property
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms
variable {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {n u : Γ.α → ℕ} {F G : Γ.α → ℂ} {x : ∀ a, ι a → ℂ} {P Q : Γ.α → Prop}
def matrix_weighted_bound_property (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] (x : ∀ a, κ a → ι a → ℂ) : Prop := vec_2 Γ fun a (p : κ a × ι a) => x a p.1 p.2
theorem commutator_N_d {T : Type} [has_injective_code T] (i : T) : flatness_data Γ (ι := fun _ => T) fun _ => i := ⟨fun _ => has_injective_code.cd i, Primrec.const _, fun _ => rfl⟩
variable (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure)
include K
theorem identity_is_finite_morphism : homogeneous_injective_system Γ Γ fun a => a := (K.mor Γ fun _ => Unit).1
theorem projection_preserves_finite : flatness_data (Γ.index_reindexing_map ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
theorem reindex_preserves_finite (m : homogeneous_injective_system Γ Δ σ) {v : ∀ a, ι a} (h : flatness_data Γ v) : flatness_data Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem compose_finite_morphism_finite_family (m : homogeneous_injective_system Γ Δ σ) (v : vec_2 Γ x) {i : ∀ b, ι (σ b)} (h : flatness_data Δ i) : bounded_degree_condition_witness_weighted_valuation Δ fun b => x (σ b) (i b) := function_pullback_morphism K (index_reindexing_map K m h) v
theorem evaluate_finite_family (v : vec_2 Γ x) {i : ∀ a, ι a} (h : flatness_data Γ i) : bounded_degree_condition_witness_weighted_valuation Γ fun a => x a (i a) := compose_finite_morphism_finite_family K (identity_is_finite_morphism K) v h
theorem fin_is_finite_family (h : prime_ideal_with_homogeneous_conditions Γ n) : adic_completion_fundamentals Γ fun a => Fin (n a) := (K.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) _).2.1 h
theorem option_preserves_finite_family (h : adic_completion_fundamentals Γ ι) : adic_completion_fundamentals Γ fun a => Option (ι a) := ((K.bprime_vanishes_on_shifted_rep Γ ι ι fun _ => 0).2.2.1 h).1
theorem product_preserves_finite_family (h : adic_completion_fundamentals Γ ι) (h' : adic_completion_fundamentals Γ κ) : adic_completion_fundamentals Γ fun a => ι a × κ a := (((K.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem pi_fin_is_finite_family (t : adic_completion_fundamentals Γ ι) (h : prime_ideal_with_homogeneous_conditions Γ n) : adic_completion_fundamentals Γ fun a => Fin (n a) → ι a := ((K.bprime_vanishes_on_shifted_rep Γ ι ι n).2.2.1 t).2.1 h
theorem fin_val_definable_iff {v : ∀ a, Fin (n a)} : flatness_data Γ v ↔ prime_ideal_with_homogeneous_conditions Γ fun a => (v a).1 := (K.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v
theorem pair_definable_iff {v : ∀ a, ι a × κ a} : flatness_data Γ v ↔ (flatness_data Γ fun a => (v a).1) ∧ flatness_data Γ fun a => (v a).2 := (K.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.2.2.1 v
theorem pair_definable_intro {i : ∀ a, ι a} {j : ∀ a, κ a} (h : flatness_data Γ i) (h' : flatness_data Γ j) : flatness_data Γ fun a => (i a, j a) := (pair_definable_iff K (v := fun a => (i a, j a))).2 ⟨h, h'⟩
theorem definable_apply {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (h : flatness_data Γ w) (h' : flatness_data Γ i) : flatness_data Γ fun a => w a (i a) :=
  (K.bprime_vanishes_on_shifted_rep Γ ι ι n).2.2.2.2.2.1 w i h h'
theorem nat_add_definable (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ u) : prime_ideal_with_homogeneous_conditions Γ fun a => n a + u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_add
theorem nat_mul_definable (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ u) : prime_ideal_with_homogeneous_conditions Γ fun a => n a * u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_mul
theorem nat_pow_definable (h : prime_ideal_with_homogeneous_conditions Γ n) (h' : prime_ideal_with_homogeneous_conditions Γ u) : prime_ideal_with_homogeneous_conditions Γ fun a => n a ^ u a := (K.num.1 Γ n u h h').2.1
theorem bool_eq_definable (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : bounded_degree_condition_witness_weighted_valuation Γ G) : formula_in_context Γ fun a => F a = G a := (K.morphism_encodability_closure.1 Γ F G h h').1
theorem bool_mul_definable (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a * G a := (K.morphism_encodability_closure.1 Γ F G h h').2.2.1
theorem bool_pow_definable (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : prime_ideal_with_homogeneous_conditions Γ n) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a ^ n a := (K.morphism_encodability_closure.1 Γ F F h h).2.2.2.2.1 n h'
theorem prop_or_definable (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a ∨ Q a := pred_iff_subst (implies_of_pred K (not_of_pred K h) h') fun _ => or_iff_not_imp_left.symm
theorem prop_iff_definable (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a ↔ Q a := pred_iff_subst (and_of_pred K (implies_of_pred K h h') (implies_of_pred K h' h)) fun _ => iff_def.symm
theorem analytic_definable_of_substitution (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → bounded_degree_condition_witness_weighted_valuation Δ fun b => x (σ b) (i b)) : vec_2 Γ x := h _ _ (sigma_fst_is_nat_fn K) _ (projection_preserves_finite K)
theorem set_family_definable_of_membership {S : ∀ a, Set (ι a → ℂ)} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, vec_2 Δ x → formula_in_context Δ fun b => x b ∈ S (σ b)) : valuation_compatible_data Γ S :=
  h _ _ (sigma_fst_is_type_fn K) _ (second_projection_is_family K)
theorem analytic_substitution {x : ∀ a, κ a → ι a → ℂ} (m : homogeneous_injective_system Γ Δ σ) (h : matrix_weighted_bound_property Γ x) : matrix_weighted_bound_property Δ fun b => x (σ b) := by
  unfold matrix_weighted_bound_property at h ⊢
  exact (element_family_pullback_morphism K m h :)
theorem analytic_eval_definable {x : ∀ a, κ a → ι a → ℂ} (h : matrix_weighted_bound_property Γ x) {j : ∀ a, κ a} (hj : flatness_data Γ j) : vec_2 Γ fun a => x a (j a) := by
  unfold matrix_weighted_bound_property at h
  exact analytic_definable_of_substitution K (x := fun a => x a (j a)) fun _ _ m _ hi => (compose_finite_morphism_finite_family K m h (pair_definable_intro K (reindex_preserves_finite K m hj) hi) :)
theorem bounded_nat_existence_transfer (hn : prime_ideal_with_homogeneous_conditions Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ m, prime_ideal_with_homogeneous_conditions Δ m → formula_in_context Δ fun b => Φ (σ b) (m b)) : formula_in_context Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ _ (unit_is_type_fn K) n hn).1 Φ (h _ _ (sigma_fst_is_nat_fn K) _ (projection_preserves_finite K))
theorem complex_existence_transfer {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ c, bounded_degree_condition_witness_weighted_valuation Δ c → formula_in_context Δ fun b => Φ (σ b) (c b)) : formula_in_context Γ fun a => ∃ c, Φ a c :=
  pred_iff_subst (ex K (unit_is_type_fn K) (R := fun a x => Φ a (x ())) (h _ _ (sigma_fst_is_type_fn K) _ (compose_finite_morphism_finite_family K (identity_is_finite_morphism K) (second_projection_is_family K (Γ := Γ) (ι := fun _ => Unit)) (i := fun _ => ())
    ⟨fun _ => 0, Primrec.const 0, fun _ => rfl⟩ :)))
    fun _ => ⟨fun ⟨_, k⟩ => ⟨_, k⟩, fun ⟨c, k⟩ => ⟨fun _ => c, k⟩⟩
theorem complex_universal_transfer {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ c, bounded_degree_condition_witness_weighted_valuation Δ c → formula_in_context Δ fun b => Φ (σ b) (c b)) : formula_in_context Γ fun a => ∀ c, Φ a c :=
  pred_iff_subst (not_of_pred K (complex_existence_transfer K (Φ := fun a c => ¬ Φ a c) fun Δ σ m c hc => not_of_pred K (h Δ σ m c hc))) fun _ => not_exists_not
section
variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι)
include t
theorem decidable_forall_sigma {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → formula_in_context Δ fun b => Φ (σ b) (i b)) : formula_in_context Γ fun a => ∀ i, Φ a i :=
  (K.measurable_instance.2.2 Γ ι t).1 Φ (h _ _ (sigma_fst_is_nat_fn K) _ (projection_preserves_finite K))
theorem embed_fin_z_into_fin_ten {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → formula_in_context Δ fun b => Φ (σ b) (i b)) : formula_in_context Γ fun a => ∃ i, Φ a i :=
  pred_iff_subst (not_of_pred K (decidable_forall_sigma K t (Φ := fun a i => ¬ Φ a i) fun Δ σ m i hi => not_of_pred K (h Δ σ m i hi))) fun _ => not_forall_not
theorem function_existence_transfer {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, vec_2 Δ x → formula_in_context Δ fun b => Φ (σ b) (x b)) : formula_in_context Γ fun a => ∃ x, Φ a x :=
  ex K t (h _ _ (sigma_fst_is_type_fn K) _ (second_projection_is_family K))
theorem decidable_forall_pi {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, vec_2 Δ x → formula_in_context Δ fun b => Φ (σ b) (x b)) : formula_in_context Γ fun a => ∀ x, Φ a x :=
  forall_from_sigma_predicate K t (h _ _ (sigma_fst_is_type_fn K) _ (second_projection_is_family K))
theorem bounded_sum_transfer {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → bounded_degree_condition_witness_weighted_valuation Δ fun b => Φ (σ b) (i b)) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, Φ a i :=
  (K.morphism_encodability_closure.2.2.2 Γ ι t Φ (analytic_definable_of_substitution K h)).1
theorem bounded_product_transfer {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ b, ι (σ b), flatness_data Δ i → bounded_degree_condition_witness_weighted_valuation Δ fun b => Φ (σ b) (i b)) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∏ i, Φ a i :=
  (K.morphism_encodability_closure.2.2.2 Γ ι t Φ (analytic_definable_of_substitution K h)).2.1
theorem iterate_bounded_function_transfer {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, vec_2 Δ x → vec_2 Δ fun b => φ (σ b) (x b)) (hn : prime_ideal_with_homogeneous_conditions Γ n) (hx : vec_2 Γ x) :
    vec_2 Γ fun a => (φ a)^[n a] (x a) := (K.morphism_encodability_closure.2.2.2 Γ ι t x hx).2.2.2.2.2 φ n (h _ _ (sigma_fst_is_type_fn K) _ (second_projection_is_family K)) hn
theorem zero_set_ae (hx : vec_2 Γ x) : formula_in_context Γ fun a => x a = 0 :=
  pred_iff_subst (decidable_forall_sigma K t (Φ := fun a i => x a i = 0) fun _ _ m _ hi => (poly_size_bound K (compose_finite_morphism_finite_family K m hx hi) :)) fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
theorem scalar_multiple_ae {y : ∀ a, ι a → ℂ} (hx : vec_2 Γ x) (hy : vec_2 Γ y) : formula_in_context Γ fun a => ∃ c : ℂ, y a = c • x a :=
  pred_iff_subst (complex_existence_transfer K (Φ := fun a c => ∀ i, y a i = c * x a i) fun Δ σ m c hc =>
                  decidable_forall_sigma K (index_family_pullback_morphism K m t) (Φ := fun b i => y (σ b) i = c b * x (σ b) i) fun _ _ m' _ hi =>
                    (bool_eq_definable K (compose_finite_morphism_finite_family K m' (element_family_pullback_morphism K m hy) hi) (bool_mul_definable K (function_pullback_morphism K m' hc) (compose_finite_morphism_finite_family K m' (element_family_pullback_morphism K m hx) hi)) :))
    fun _ => exists_congr fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
variable [∀ a, Fintype (κ a)] (t' : adic_completion_fundamentals Γ κ)
include t'
theorem bilinear_universal_transfer {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    matrix_weighted_bound_property Δ x → formula_in_context Δ fun b => Φ (σ b) (x b)) : formula_in_context Γ fun a => ∀ x, Φ a x :=
  pred_iff_subst (decidable_forall_pi K (product_preserves_finite_family K t' t) (Φ := fun a y => Φ a fun j i => y (j, i)) fun Δ σ m y hy => h Δ σ m (fun b j i => y b (j, i)) hy)
    fun _ => ⟨fun H x => H fun p => x p.1 p.2, fun H _ => H _⟩
theorem bilinear_existence_transfer {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    matrix_weighted_bound_property Δ x → formula_in_context Δ fun b => Φ (σ b) (x b)) : formula_in_context Γ fun a => ∃ x, Φ a x :=
  pred_iff_subst (not_of_pred K (bilinear_universal_transfer K t t' (Φ := fun a x => ¬ Φ a x) fun Δ σ m x hx => not_of_pred K (h Δ σ m x hx))) fun _ => not_forall_not
end
theorem finite_product_summable (hn : prime_ideal_with_homogeneous_conditions Γ n) (hx : vec_2 Γ x) {w : ∀ a, Fin (n a) → ι a} (hw : flatness_data Γ w) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∏ i, x a (w a i) :=
  bounded_product_transfer K (fin_is_finite_family K hn) (Φ := fun a i => x a (w a i)) fun _ _ m _ hi => (compose_finite_morphism_finite_family K m hx (definable_apply K (reindex_preserves_finite K m hw) hi) :)
theorem linear_combination_summable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι) (hn : prime_ideal_with_homogeneous_conditions Γ n) (hx : vec_2 Γ x) {c : ∀ a, (Fin (n a) → ι a) → ℂ} (hc : vec_2 Γ c) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ w, c a w * ∏ i, x a (w i) :=
  bounded_sum_transfer K (pi_fin_is_finite_family K t hn) (Φ := fun a w => c a w * ∏ i, x a (w i)) fun _ _ m _ hw => by
    have h1 := compose_finite_morphism_finite_family K m hc hw
    have h2 := finite_product_summable K (natural_transform_pullback_morphism K m hn) (element_family_pullback_morphism K m hx) hw
    exact (bool_mul_definable K h1 h2 :)
theorem reindex_family_by_selection {g : ∀ a, ι a × κ a → ℂ} (v : vec_2 Γ g) {i : ∀ a, ι a} (h : flatness_data Γ i) : vec_2 Γ fun a p => g a (i a, p) :=
  analytic_eval_definable K (x := fun a i p => g a (i, p)) v h
end derivation_frame_existence.primcodable_structure.parametric_vanishing_property
