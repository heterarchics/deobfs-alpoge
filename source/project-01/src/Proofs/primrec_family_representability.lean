import Proofs.injective_encoding_instances
import Proofs.primrec_unpairing

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace arithmetical_definability.sequence_indexing_and_primrec_unpairing
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.construction_data_bounded_families_cusp_forms.has_injective_code

structure K : Prop where
  mor : morphism_closure_axioms
  measurable_instance : encodability_closure_axioms
  bprime_vanishes_on_shifted_rep : decidability_closure_properties_godel_encoding_and_encodability
  num : ackermann_growth_bounds_3
abbrev U (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : low_rank_decomposition_circuit_complexity_encoding_3 := Γ.element_family_pullback_morphism fun _ => Unit
abbrev N (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : low_rank_decomposition_circuit_complexity_encoding_3 := Γ.index_reindexing_map fun _ => ℕ
variable {Γ Δ Θ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {P Q : Γ.α → Prop} {F G H : Γ.α → ℂ}
theorem pred_iff_subst (h : formula_in_context Γ P) (e : ∀ a, Q a ↔ P a) : formula_in_context Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem bound_card_product_function_space (h : bounded_degree_condition_witness_weighted_valuation Γ F) (e : ∀ a, G a = F a) : bounded_degree_condition_witness_weighted_valuation Γ G := by rw [show G = F from funext e]; exact h
theorem primitive_recursive_composition {v : ∀ a, ι a} (h : flatness_data Γ v) (v' : ∀ a, κ a) {g : ℕ → ℕ} (hg : Primrec g) (e : ∀ a, cd (v' a) = g (cd (v a))) : flatness_data Γ v' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨fun n => g (f n), hg.comp h1, fun a => (e a).trans (congrArg g (h2 a))⟩
theorem empty_columns_is_zero (v : ∀ a, ι a) (e : ∀ a, cd (v a) = 0) : flatness_data Γ v := ⟨fun _ => 0, .const 0, e⟩
theorem replace_form (hL : Δ.L = Γ.L) (h : formula_in_context Γ P) {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ R, formula_in_context Δ R ∧ ∀ a b, g (Δ.enc b) = Γ.enc a → Δ.arr b = Γ.arr a → (P a ↔ R b) := by
  obtain ⟨P', h1, h2⟩ := h
  refine ⟨fun b => P' (g (Δ.enc b)) (Δ.arr b), ⟨fun k t => P' (g k) t, ?_, fun _ => Iff.rfl⟩, fun a b e1 e2 => by simp only [h2, e1, e2]⟩
  rw [hL]
  exact Γ.L.multi_poly_index_map P' g (fun _ n => n) h1 hg Primrec₂.right
theorem interleave_even_index_sequence_indexing_and_primrec_unpairing (t u : ℕ → ℂ) (n : ℕ) : matrix_patch t u (2 * n) = t n := by simp [matrix_patch]
theorem interleave_odd_index_measurable_operator_properties (t u : ℕ → ℂ) (n : ℕ) : matrix_patch t u (2 * n + 1) = u n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [matrix_patch, this]
theorem extend_at_zero (z : Unit → ℂ) : Function.extend cd z 0 0 = z () := (inj (T := Unit)).extend_apply z 0 ()
theorem extend_cd_zero_one (z : Unit → ℂ) : Function.extend cd z 0 1 = 0 := Function.extend_apply' _ _ _ fun ⟨_, h⟩ => Nat.zero_ne_one h

namespace K
variable (k : K)
include k
theorem mid (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : homogeneous_injective_system Γ Γ id := (k.mor Γ fun _ => Unit).1
theorem max_valuation (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] : homogeneous_injective_system Γ (Γ.index_reindexing_map ι) Sigma.fst := (k.mor Γ ι).2.1
theorem sigma_fst_is_type_fn (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] : homogeneous_injective_system Γ (Γ.element_family_pullback_morphism ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem sigma_fst_U (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : homogeneous_injective_system Γ (U Γ) Sigma.fst := k.sigma_fst_is_type_fn Γ _
theorem snd_equivariant_maps_and_constructible_functions_2 (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] : flatness_data (Γ.index_reindexing_map ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem perm_from_sum_and_group (Γ : low_rank_decomposition_circuit_complexity_encoding_3) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] : vec_2 (Γ.element_family_pullback_morphism ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem relation_compose (h : homogeneous_injective_system Γ Δ σ) {τ : Θ.α → Δ.α} (h' : homogeneous_injective_system Δ Θ τ) : homogeneous_injective_system Γ Θ fun c => σ (τ c) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).1 Θ τ h'
theorem map_subst_x (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] (h : homogeneous_injective_system Γ Δ σ) {v : ∀ b, ι (σ b)} (ratio_le_sum_cross : flatness_data Δ v) : homogeneous_injective_system (Γ.index_reindexing_map ι) Δ fun b => ⟨σ b, v b⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v ratio_le_sum_cross
theorem term_mul (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)] (h : homogeneous_injective_system Γ Δ σ) : homogeneous_injective_system (Γ.element_family_pullback_morphism ι) (Δ.element_family_pullback_morphism fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.1
theorem predicate_pullback_morphism (h : homogeneous_injective_system Γ Δ σ) (hP : formula_in_context Γ P) : formula_in_context Δ fun b => P (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.1 P hP
theorem function_pullback_morphism (h : homogeneous_injective_system Γ Δ σ) (hF : bounded_degree_condition_witness_weighted_valuation Γ F) : bounded_degree_condition_witness_weighted_valuation Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F hF
theorem index_family_pullback_morphism (h : homogeneous_injective_system Γ Δ σ) (t : adic_completion_fundamentals Γ ι) : adic_completion_fundamentals Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem pullback_section (h : homogeneous_injective_system Γ Δ σ) {v : ∀ a, ι a} (ratio_le_sum_cross : flatness_data Γ v) : flatness_data Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v ratio_le_sum_cross
theorem relation_to_sigma_equivariant_maps_and_constructible_functions_2 (h : homogeneous_injective_system Γ Δ σ) (μ : Δ.α → Type) [∀ a, has_injective_code (μ a)] : homogeneous_injective_system Γ (Δ.index_reindexing_map μ) fun z => σ z.1 := (k.relation_compose h (k.max_valuation Δ μ) :)
theorem index_map_apply (h : homogeneous_injective_system Γ Δ σ) (μ : Δ.α → Type) [∀ a, has_injective_code (μ a)] : homogeneous_injective_system Γ (Δ.element_family_pullback_morphism μ) fun z => σ z.1 := (k.relation_compose h (k.sigma_fst_is_type_fn Δ μ) :)
theorem approx_of_leq_R {X : (Γ.index_reindexing_map ι).α → ℂ} (hx : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map ι) X) (h : homogeneous_injective_system Γ Δ σ) {v : ∀ b, ι (σ b)} (ratio_le_sum_cross : flatness_data Δ v) : bounded_degree_condition_witness_weighted_valuation Δ fun b => X ⟨σ b, v b⟩ :=
  (k.function_pullback_morphism (k.map_subst_x ι h ratio_le_sum_cross) hx :)
theorem value_group_invariant_under_reindexing {X : (Γ.index_reindexing_map ι).α → ℂ} (hx : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map ι) X) (h : homogeneous_injective_system Γ Δ σ) : bounded_degree_condition_witness_weighted_valuation (Δ.index_reindexing_map fun b => ι (σ b)) fun z => X ⟨σ z.1, z.2⟩ :=
  (k.approx_of_leq_R hx (k.relation_to_sigma_equivariant_maps_and_constructible_functions_2 h fun b => ι (σ b)) (k.snd_equivariant_maps_and_constructible_functions_2 Δ fun b => ι (σ b)) :)
theorem holds_for_neg (h : formula_in_context Γ P) : formula_in_context Γ fun a => ¬ P a := (k.measurable_instance.1 Γ P P h).1
theorem holds_for_and (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a ∧ Q a := (k.measurable_instance.1 Γ P Q h).2 h'
theorem holds_for_imp (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) : formula_in_context Γ fun a => P a → Q a := pred_iff_subst (k.holds_for_neg (k.holds_for_and h (k.holds_for_neg h'))) fun _ => by tauto
theorem decidable_case_split {R : Γ.α → Prop} (h : formula_in_context Γ P) (h' : formula_in_context Γ Q) (h'' : formula_in_context Γ R) : formula_in_context Γ fun a => (P a → Q a) ∧ (¬ P a → R a) :=
  (k.holds_for_and (k.holds_for_imp h h') (k.holds_for_imp (k.holds_for_neg h) h'') :)
theorem probability_x (h : homogeneous_prime_annihilator Γ P) : formula_in_context Γ P := k.measurable_instance.2.1 Γ P h
theorem unit_type_decidable (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : adic_completion_fundamentals Γ fun _ => Unit := (k.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem fin_measurable {n : Γ.α → ℕ} (hn : prime_ideal_with_homogeneous_conditions Γ n) : adic_completion_fundamentals Γ fun a => Fin (n a) := (k.bprime_vanishes_on_shifted_rep Γ (fun _ => Unit) (fun _ => Unit) n).2.1 hn
theorem prod_type_decidable (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) : adic_completion_fundamentals Γ fun a => ι a × κ a := (((k.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.1 t).2.2 t').1
theorem computable_pair_computable_function_closure_5_2 {v : ∀ a, ι a} {w : ∀ a, κ a} (ratio_le_sum_cross : flatness_data Γ v) (hw : flatness_data Γ w) : flatness_data Γ fun a => (v a, w a) :=
  ((k.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.2.2.1 fun a => (v a, w a)).2 ⟨ratio_le_sum_cross, hw⟩
theorem pair_components_decidable {v : ∀ a, ι a × κ a} (ratio_le_sum_cross : flatness_data Γ v) : (flatness_data Γ fun a => (v a).1) ∧ flatness_data Γ fun a => (v a).2 := ((k.bprime_vanishes_on_shifted_rep Γ ι κ fun _ => 0).2.2.2.2.1 v).1 ratio_le_sum_cross
theorem equality_decidable {v w : ∀ a, ι a} (ratio_le_sum_cross : flatness_data Γ v) (hw : flatness_data Γ w) : formula_in_context Γ fun a => v a = w a :=
  k.probability_x (((k.bprime_vanishes_on_shifted_rep Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v ratio_le_sum_cross).2.2.2.1 w hw)
section
variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι)
include t
theorem decidable_forall_sigma {R : (Γ.index_reindexing_map ι).α → Prop} (h : formula_in_context (Γ.index_reindexing_map ι) R) : formula_in_context Γ fun a => ∀ i, R ⟨a, i⟩ := (k.measurable_instance.2.2 Γ ι t).1 (fun a i => R ⟨a, i⟩) h
theorem decidable_forall_pi {R : (Γ.element_family_pullback_morphism ι).α → Prop} (h : formula_in_context (Γ.element_family_pullback_morphism ι) R) : formula_in_context Γ fun a => ∀ x, R ⟨a, x⟩ := ((k.measurable_instance.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).1
theorem sub_2 {R : (Γ.element_family_pullback_morphism ι).α → Prop} (h : formula_in_context (Γ.element_family_pullback_morphism ι) R) {X : (Γ.index_reindexing_map ι).α → ℂ} (hx : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map ι) X) : formula_in_context Γ fun a => R ⟨a, fun i => X ⟨a, i⟩⟩ :=
  ((k.measurable_instance.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).2 (fun a i => X ⟨a, i⟩) hx
end
theorem transfer_to_adjoin {R : (U Γ).α → Prop} (h : formula_in_context (U Γ) R) (hF : bounded_degree_condition_witness_weighted_valuation Γ F) : formula_in_context Γ fun a => R ⟨a, fun _ => F a⟩ :=
  (k.sub_2 (k.unit_type_decidable Γ) h (k.function_pullback_morphism (k.max_valuation Γ fun _ => Unit) hF) :)
theorem G_base_variable (Γ : low_rank_decomposition_circuit_complexity_encoding_3) : bounded_degree_condition_witness_weighted_valuation (U Γ) fun z => z.2 () :=
  (k.approx_of_leq_R (k.perm_from_sum_and_group Γ fun _ => Unit) (k.mid (U Γ)) (empty_columns_is_zero (Γ := U Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem project_family_to_universe (h : bounded_degree_condition_witness_weighted_valuation Γ F) : bounded_degree_condition_witness_weighted_valuation (U Γ) fun z => F z.1 := (k.function_pullback_morphism (k.sigma_fst_U Γ) h :)
theorem eq (hF : bounded_degree_condition_witness_weighted_valuation Γ F) (hG : bounded_degree_condition_witness_weighted_valuation Γ G) : formula_in_context Γ fun a => F a = G a := (k.transfer_to_adjoin (R := fun z => z.2 () = G z.1) hG hF :)
theorem reindex_family_via_sigma [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι) {E : (Γ.element_family_pullback_morphism ι).α → ℂ} (hE : bounded_degree_condition_witness_weighted_valuation (Γ.element_family_pullback_morphism ι) E) {X : (Γ.index_reindexing_map ι).α → ℂ} (hx : bounded_degree_condition_witness_weighted_valuation (Γ.index_reindexing_map ι) X) :
    bounded_degree_condition_witness_weighted_valuation Γ fun a => E ⟨a, fun i => X ⟨a, i⟩⟩ :=
  (k.sub_2 (k.index_family_pullback_morphism (k.sigma_fst_U Γ) t) (k.eq (k.function_pullback_morphism (k.sigma_fst_is_type_fn (U Γ) fun z => ι z.1) (k.G_base_variable Γ)) (k.function_pullback_morphism (k.term_mul ι (k.sigma_fst_U Γ)) hE)) (k.value_group_invariant_under_reindexing hx (k.sigma_fst_U Γ)) :)
theorem compose_family_with_index_map (κ : Γ.α → Type) [∀ a, has_injective_code (κ a)] [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι) {φ : ((Γ.element_family_pullback_morphism ι).index_reindexing_map fun z => κ z.1).α → ℂ}
    (hφ : bounded_degree_condition_witness_weighted_valuation ((Γ.element_family_pullback_morphism ι).index_reindexing_map fun z => κ z.1) φ) (h : homogeneous_injective_system Γ Δ σ) {Y : (Δ.index_reindexing_map fun b => ι (σ b)).α → ℂ} (hY : bounded_degree_condition_witness_weighted_valuation (Δ.index_reindexing_map fun b => ι (σ b)) Y)
    {i : ∀ b, κ (σ b)} (hi : flatness_data Δ i) : bounded_degree_condition_witness_weighted_valuation Δ fun b => φ ⟨⟨σ b, fun l => Y ⟨b, l⟩⟩, i b⟩ :=
  (k.reindex_family_via_sigma (k.index_family_pullback_morphism h t) (k.approx_of_leq_R hφ (k.term_mul ι h) (k.pullback_section (k.sigma_fst_is_type_fn Δ fun b => ι (σ b)) hi)) hY :)
end K
end arithmetical_definability.sequence_indexing_and_primrec_unpairing
