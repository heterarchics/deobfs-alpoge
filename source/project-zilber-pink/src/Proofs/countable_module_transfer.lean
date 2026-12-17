import Proofs.special_set_lift
import Proofs.alg_closure_adjoin_properties
import Proofs.product_multilinear_transfer
import Proofs.group_action_composition
import Proofs.coprod_block_matrix
import Proofs.countable_cover_galois
import Proofs.stack_matrix_action
import Proofs.block_matrix_posdef

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.B
open almost_complex_lattice_automorphic hiding jet_universe_contains_special_set
open automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure Function
open matrix_quadratic_form_bounds.F (theta_specialization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r j M M' : ℕ} {B : augmented_filter_structure g} {κ κ' : Type} [Fintype κ] [Fintype κ'] {θ : vec_2 B.D.n ℝ → κ → ℂ} {l : B.L r} {x z w : B.P r}

theorem submodule_countability (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Surjective.countable (show Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem countable_set_B_L : Countable (B.L r) :=
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := submodule_countability (matrix_quadratic_form_bounds.matrix_over (g + r) ℚ)
  have : Countable (matrix_quadratic_form_bounds.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := submodule_countability (vec_2 B.E.n ℚ)
  inferInstance
theorem countable_span_singleton (x : B.P r) : (jet_universe_contains_special_set M {x}).Countable := by
  have : Countable (sq_matrix B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (gl_int B.D.n) := Units.val_injective.countable
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℤ) := inferInstanceAs (Countable (matrix_quadratic_form_bounds.fin_g_coproduct (g + r) → matrix_quadratic_form_bounds.fin_g_coproduct (g + r) → ℤ))
  have : Countable (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)) := Subtype.countable
  refine (Set.countable_range fun c : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n => map_submodule_by_linear c.1 c.2 x).mono ?_
  rintro _ ⟨γ, -, δ, -, _, rfl, rfl⟩
  exact ⟨(γ, δ), rfl⟩
theorem witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds (⊥ : theta_series_lie_algebra.Sub r) := fun _ u => (Submodule.mem_bot ℚ).1 u ▸ Matrix.isSymm_zero
theorem bottom_le_lie_ideal (𝔩 : matrix_quadratic_form_bounds.Lie (g + r)) : theta_series_lie_algebra.pair_well_formed g ⊥ ≤ 𝔩 :=
  LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h])
open transfer_structure_congruence.subspace_data_structure fast_growing_bounds_algebraic.U in
theorem diagonal_product_factorization (lv : F.theta_abelian_variety_heights) (D : data_bundle_almost_complex_lattice_automorphic) : ∀ j (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin j × Fin D.n ≃ Fin E.n), matrix_eigenvalue_lattice.product_dimension_structure e → ∀ δ : Fin j → gl_int D.n,
    (∀ i, δ i ∈ D.tag_of 3) → ∃ η ∈ E.tag_of 3, ∀ p, multiplicative_action_instance η (matrix_eigenvalue_lattice.reindex_family_via_equiv_structure_transfer_via_reindexing e p) = matrix_eigenvalue_lattice.reindex_family_via_equiv_structure_transfer_via_reindexing e fun i => multiplicative_action_instance (δ i) (p i)
  | 0, _, e, _, _, _ => ⟨1, one_mem _, fun _ => funext fun k => (e.symm k).1.elim0⟩
  | j + 1, E', e', h', δ, m => by
    obtain ⟨E, e, h⟩ := matrix_eigenvalue_lattice.nat_poly_bound_growth_bound_predicates D j
    obtain ⟨η, u, v⟩ := diagonal_product_factorization lv D j E e h (Fin.tail δ) fun _ => m _
    refine ⟨_, (mem_special_subset_iff_pair (h.prod_card_bound.2 h') lv dvd_rfl _).2 ⟨_, m 0, η, u, rfl⟩, fun p => ?_⟩
    rw [matrix_eigenvalue_lattice.reindex_cons_decomposition e, matrix_eigenvalue_lattice.reindex_cons_decomposition e, action_pair_decompose, v]; rfl

variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (t : local_contractibility) (l1 : dimension_and_lattice_properties)
include a
theorem block_diagonal_lift_linear_algebra_transfer : ∀ j (γ : Fin j → matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)), (∀ i, theta_series_lie_algebra.fixes_low_vectors (γ i)) → ∃ η : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g * j + r * j), theta_series_lie_algebra.fixes_low_vectors η ∧
    ∀ p, (∀ i, p i ∈ theta_series_lie_algebra.extended_siegel_domain g r) → matrix_quadratic_form_bounds.multiplicative_action_instance η.1 (theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j p) = theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j fun i => matrix_quadratic_form_bounds.multiplicative_action_instance (γ i).1 (p i)
  | 0, _, _ => ⟨1, theta_series_lie_algebra.bounded_element_satisfies_condition (M := 1) a.l (one_mem _), fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, m => by
    obtain ⟨η, u, v⟩ := block_diagonal_lift_linear_algebra_transfer j (Fin.init γ) fun _ => m _
    obtain ⟨δ, s, -, q⟩ := (a.l.pair_product_compat (g * j) (r * j) g r).2.1 η _ u (m (Fin.last j))
    exact ⟨δ, s, fun p h => (q _ (theta_series_lie_algebra.lie_ideal_dimension_bounds.block_matrix_symm_posdef j (Fin.init p) fun _ => h _) _ (h _)).trans
      (congrArg (theta_series_lie_algebra.combine_integrals · _) (v _ fun _ => h _))⟩
theorem span_singleton_transitivity (h : x ∈ B.X r) (u : z ∈ jet_universe_contains_special_set M {x}) : x ∈ jet_universe_contains_special_set M {z} := by
  obtain ⟨_, rfl, v, -⟩ := hull_pairwise_connection a (Set.singleton_subset_iff.2 h) u
  exact v
theorem span_singleton_transitive_subset {W} (h : W ⊆ B.X r) (u : z ∈ jet_universe_contains_special_set M W) (v : w ∈ jet_universe_contains_special_set M {z}) : w ∈ jet_universe_contains_special_set M W :=
  hull_idempotent_subset a h (orbit_map_monotone (Set.singleton_subset_iff.2 u) v)
theorem bottom_singleton (h : x ∈ B.X r) : shifted_set (theta_series_lie_algebra.pair_well_formed g ⊥, ⊥) x = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨theta_series_lie_algebra.y_in _ h.1, L.maps_into_E_X h, by simp⟩, fun z u => Prod.ext ?_ ?_⟩
  · refine theta_series_lie_algebra.analytic_coordinate_subalgebra.inj_on (a.l.complex_conjugation_axioms_2 g r _ u.1.1).1 (a.l.complex_conjugation_axioms_2 g r _ h.1).1 (sub_eq_zero.1 ((Submodule.span_le (p := ⊥)).2 ?_ u.1.2))
    rintro _ ⟨A, v, rfl⟩
    rw [(LieSubalgebra.mem_bot A).1 (bottom_le_lie_ideal ⊥ v)]
    exact Matrix.map_zero _ Rat.cast_zero
  · exact (L.cross_projection_vanishes _ _).symm.trans ((congrArg (· ∘ (B.e ∘ Sum.inr)) (sub_eq_zero.1 (L.orbit_closure_of_bot.le u.2.2))).trans (L.cross_projection_vanishes _ _))
include l1
omit a in
theorem relation_holds_linear_algebra_transfer (h : x ∈ B.X r) : good_sequence_properties (combined_lie_algebra ⊥ x) x := ((l1 g r B).1 ⊥ witt_trunc_lift x h).1
omit a in
theorem implies_properties (h : good_sequence_properties l x) : compatible_tau_lie l x ∧ x ∈ shifted_set l x ∧ shifted_set l x ⊆ B.X r ∧ shifted_set l x = {z | good_sequence_properties l z} :=
  have u := ((l1 g r B).2 l x).1 h
  have v := ((l1 g r B).2 l x).2 u.1
  ⟨u.1, v.1, v.2.1, Set.ext u.2⟩
theorem monotone_linear_algebra_transfer (h : good_sequence_properties l x) : shifted_set (combined_lie_algebra ⊥ x) x ⊆ shifted_set l x := fun _ u =>
  have s := level_bound_propagation a h (bottom_le_lie_ideal _)
  ⟨⟨u.1.1, theta_series_lie_algebra.orthogonal_antitone s.1 u.1.2⟩, L.lie_ideal_kernel_subset s.2 u.2⟩
variable (L : lifting_condition_integrality_embedding_bounded B r M θ)
include L
theorem span_singleton_dim_zero (h : x ∈ B.X r) : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M {x}) ∧
    matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M {x}) = 0 := by
  obtain ⟨-, n, e, -⟩ := (l1 g r B).1 ⊥ witt_trunc_lift x h
  have := L.alg _ _ n
  rwa [bottom_singleton a h, e, finrank_bot] at this
theorem span_singleton_in_BX (h : x ∈ B.X r) (u : z ∈ jet_universe_contains_special_set M {x}) : z ∈ B.X r := theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x (span_singleton_dim_zero a l1 L h).1.1 u
theorem theta_image_set {W} (c : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) W) (h : x ∈ W) (u : z ∈ jet_universe_contains_special_set M {x}) : z ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  have m := span_singleton_in_BX a l1 L h.1 u
  exact ⟨m, fun f v => (theta_series_lie_algebra.relation_at_zero (s v) ((L.sep x h.1 z m).2 u)).2 (h.2 f v)⟩
theorem exists_point_in_ball_containing_set {W P} (s : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) W) (h : P ⊆ B.X r) (c : W ⊆ jet_universe_contains_special_set M P) :
    ∃ z ∈ P, W ⊆ closure_transfer_across_spans M ⊥ z := by
  obtain ⟨𝒯, monomial_to_poly⟩ := L.mod
  have := countable_set_B_L (B := B) (r := r)
  obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := bounded_lattice_approximation.symmetric_matrix_counting_union a.G.f.lie_adjoint_bilinear_forms monomial_to_poly (𝒞 := closure_transfer_across_spans M ⊥ '' P) s
    ((Set.countable_range fun l : B.L r => jet_universe_contains_special_set M {z | good_sequence_properties l z}).mono (by
      rintro _ ⟨z, u, rfl⟩
      exact ⟨_, congrArg _ (implies_properties l1 (relation_holds_linear_algebra_transfer l1 (h u))).2.2.2.symm⟩))
    (by rintro _ ⟨z, u, rfl⟩; exact (L.alg _ _ (implies_properties l1 (relation_holds_linear_algebra_transfer l1 (h u))).1).1.1) fun w m => by
      obtain ⟨z, u, -, v⟩ := hull_pairwise_connection a h (c m)
      exact ⟨_, ⟨z, u, rfl⟩, orbit_map_monotone (Set.singleton_subset_iff.2 (implies_properties l1 (relation_holds_linear_algebra_transfer l1 (h u))).2.1) v⟩
  exact ⟨z, u, v⟩
include y t
theorem is_least_closed_set_containing_point (h : x ∈ B.X r) : IsLeast {S | is_toric_image_set M ⊥ S ∧ x ∈ S} (closure_transfer_across_spans M ⊥ x) := by
  refine ⟨⟨⟨_, _, relation_holds_linear_algebra_transfer l1 h, bottom_le_lie_ideal _, rfl⟩, element_in_closure (implies_properties l1 (relation_holds_linear_algebra_transfer l1 h)).2.1⟩, ?_⟩
  rintro _ ⟨⟨l, z, o, -, rfl⟩, γ, u, δ, v, w, m, rfl⟩
  obtain ⟨-, -, s, e⟩ := implies_properties l1 o
  refine (orbit_map_monotone fun p q => ?_).trans (hull_idempotent_subset a s)
  obtain ⟨p', q', rfl⟩ := (transport_preserves_fiber_and_metric t l1 witt_trunc_lift (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) (set_antitone_in_M y.lv _ L.tag_of.2.1 v) (s m)).2.1.ge q
  exact ⟨γ, u, δ, v, p', e.ge ((implies_properties l1 (e.le m)).2.2.2.le (monotone_linear_algebra_transfer a l1 (e.le m) q')), rfl⟩
end diophantine_approximation_bounds_7.B
