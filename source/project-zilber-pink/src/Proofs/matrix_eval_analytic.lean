import Proofs.special_set_lift
import Proofs.pair_map_analyticity
import Proofs.product_property_integrality
import Proofs.triangulation_transfer
import Proofs.product_multilinear_transfer

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.T
open MvPolynomial Filter Topology Set Function almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.T automorphic_transfer_framework.M fast_growing_bounds_algebraic.U
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (ring_like_structure_on_relation theta_specialization relation_structure proportional_entries_from)
open theta_series_lie_algebra (co extended_siegel_domain fixes_low_vectors main_structural_conditions_theta_series_lie_algebra)
open automorphic_transfer_framework.teichmuller_lifting_and_ramification (frac_ring_poly_relation_is_symmetric relation_trans_bounded_dependence_structure theta_ratio_equality nonzero_equivalence)
variable {g r j M : ℕ}

theorem nondegenerate_implies_pure (x : full_theorem_hypotheses) {D : data_bundle_almost_complex_lattice_automorphic} (ad_J_is_idempotent_cubed : 3 ∣ M) (j : ℕ) : ∀ (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin j × Fin D.n ≃ Fin E.n), matrix_eigenvalue_lattice.product_dimension_structure e →
    (∀ w (f : Fin j → vec_2 D.n ℝ → ℂ), (∀ i, D.symplectic_change_of_basis M w (f i)) → ∃ F, E.symplectic_change_of_basis M w F ∧ ∀ p, F (matrix_eigenvalue_lattice.reindex_family_via_equiv_structure_transfer_via_reindexing e p) = ∏ i, f i (p i)) ∧
    ∀ δ : Fin j → gl_int D.n, (∀ i, δ i ∈ D.tag_of M) → ∃ η ∈ E.tag_of M, ∀ p, multiplicative_action_instance η (matrix_eigenvalue_lattice.reindex_family_via_equiv_structure_transfer_via_reindexing e p) = matrix_eigenvalue_lattice.reindex_family_via_equiv_structure_transfer_via_reindexing e fun i => multiplicative_action_instance (δ i) (p i) := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨fun w f _ => ⟨1, ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition E).one_mem, fun γ _ y _ => by simp [data_bundle_almost_complex_lattice_automorphic.twisted_determinant]⟩, fun _ => rfl⟩,
      fun _ _ => ⟨1, one_mem _, fun _ => Subsingleton.elim _ _⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := matrix_eigenvalue_lattice.nat_poly_bound_growth_bound_predicates D j
    obtain ⟨a, b⟩ := ih E e h
    have h := h.prod_card_bound.2 h'
    refine ⟨fun w f u => ?_, fun δ u => ?_⟩
    · obtain ⟨F, v, q⟩ := a w (Fin.tail f) fun i => u _
      refine ⟨fun z => f 0 (fun i => z (((matrix_eigenvalue_lattice.cons_bit e).trans e') (.inl i))) * F fun i => z (((matrix_eigenvalue_lattice.cons_bit e).trans e') (.inr i)),
        ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition E').mul_mem (left_inclusion_preserves_class h x.ch (u 0).1) (right_inclusion_preserves_class h x.ch v.1)) fun _ _ => rfl, fun γ k z m => ?_⟩,
        fun p => ?_⟩
      · obtain ⟨α, s, β, t, rfl⟩ := (mem_special_subset_iff_pair h x.lv ad_J_is_idempotent_cubed γ).1 k
        obtain ⟨y, y', rfl⟩ := sumElimReindex_surjective ((matrix_eigenvalue_lattice.cons_bit e).trans e') z
        obtain ⟨c, c'⟩ := (product_domain_iff h y y').1 m
        beta_reduce
        rw [action_pair_decompose, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, unit_pair_map_cast, product_map_multiplicative h x.ch c c', (u 0).2 α s y c, v.2 β t y' c']
        ring
      · beta_reduce
        rw [matrix_eigenvalue_lattice.reindex_cons_decomposition e, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, q, Fin.prod_univ_succ]; rfl
    · obtain ⟨η, v, q⟩ := b (Fin.tail δ) fun i => u _
      exact ⟨_, (mem_special_subset_iff_pair h x.lv ad_J_is_idempotent_cubed _).2 ⟨_, u 0, η, v, rfl⟩, fun p => by rw [matrix_eigenvalue_lattice.reindex_cons_decomposition e, matrix_eigenvalue_lattice.reindex_cons_decomposition e, action_pair_decompose, q]; rfl⟩

theorem continuity_of_matrix_construction : ∀ j, Continuous (theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing (g := g) (r := r) j)
  | 0 => continuous_const
  | j + 1 => (((continuity_of_matrix_construction j).comp (continuous_pi fun i => continuous_apply i.castSucc)).matrix_fromBlocks continuous_const continuous_const
      (continuous_apply (Fin.last j))).matrix_reindex (theta_series_lie_algebra.box_add_rearrangement _ _ g r) (theta_series_lie_algebra.box_add_rearrangement _ _ g r)
theorem block_matrix_symm_posdef (sign_form : theta_series_lie_algebra.lie_ideal_dimension_bounds.prop_forall_lambda_zero) (j) (T : Fin j → triplet_structure (g + r)) (h : ∀ i, T i ∈ extended_siegel_domain g r) : theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j T ∈ extended_siegel_domain (g * j) (r * j) :=
  ((sign_form g r j 0).1.choose_spec T h).1
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (sign_form : theta_series_lie_algebra.lie_ideal_dimension_bounds.prop_forall_lambda_zero)
include a
include sign_form in
theorem existence_of_evaluation_homomorphism : ∀ j (γ : Fin j → matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)), (∀ i, fixes_low_vectors (γ i)) → ∃ β : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g * j + r * j), fixes_low_vectors β ∧
    ∀ T, (∀ i, T i ∈ extended_siegel_domain g r) → matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j T) = theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j fun i => matrix_quadratic_form_bounds.multiplicative_action_instance (γ i).1 (T i)
  | 0, _, _ => ⟨1, fun _ => Matrix.one_mulVec _, fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, u => by
    obtain ⟨β, v, q⟩ := existence_of_evaluation_homomorphism j (Fin.init γ) fun _ => u _
    obtain ⟨δ, w, -, k⟩ := (a.l.pair_product_compat (g * j) (r * j) g r).2.1 β _ v (u (Fin.last j))
    exact ⟨δ, w, fun T m => (k _ (block_matrix_symm_posdef sign_form j _ fun _ => m _) _ (m _)).trans (congrArg (theta_series_lie_algebra.combine_integrals · _) (q _ fun _ => m _))⟩
variable (m0 : 0 < M) (double_poly_map : 2 ∣ M)
include m0 double_poly_map
theorem nonzero_coordinate_exists_symplectic_block_embedding {T : triplet_structure (g + r)} (m : T ∈ extended_siegel_domain g r) : ∃ c, co M T (none, c) ≠ 0 := by
  obtain ⟨c, u⟩ := ne_iff.1 ((a.b.relation_degree_field g M m0 double_poly_map (theta_series_lie_algebra.delta_i T) m.2).1 ((theta_series_lie_algebra.abs_ev T).mulVec fun j => theta_series_lie_algebra.fin_enum_to_poly_ring none j))
  refine ⟨c, ?_⟩
  rw [(((a.b.hB1 g r).1 T m).2.2.2 M (none, c)).1, matrix_quadratic_form_bounds.ex]
  exact mul_ne_zero u (Complex.exp_ne_zero _)
include sign_form in
theorem coefficient_factorization_through_matrix : ∀ j (T₀ : Fin j → triplet_structure (g + r)), (∀ i, T₀ i ∈ extended_siegel_domain g r) → ∀ i, ∃ μ : (Fin j → triplet_structure (g + r)) → ℂ, μ T₀ ≠ 0 ∧
    ∀ k, ∃ k', ∀ T, (∀ i, T i ∈ extended_siegel_domain g r) → co M (theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j T) k' = μ T * co M (T i) k
  | 0, _, _, i => i.elim0
  | j + 1, T₀, u, i => by
    obtain ⟨π₁, π₂, h1, h2⟩ := (a.b.hB1 g r).2 (g * j) (r * j) M
    have h : ∀ T : Fin (j + 1) → triplet_structure (g + r), (∀ i, T i ∈ extended_siegel_domain g r) → ∀ k, co M (theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing (j + 1) T) k =
      co M (theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j (Fin.init T)) (π₁ k) * co M (T (Fin.last j)) (π₂ k) := fun T m => h1 _ (block_matrix_symm_posdef sign_form j _ fun _ => m _) _ (m _)
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨c, v⟩ := nonzero_coordinate_exists_symplectic_block_embedding a m0 double_poly_map (block_matrix_symm_posdef sign_form j (Fin.init T₀) fun _ => u _)
      exact ⟨fun T => co M (theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j (Fin.init T)) (none, c), v, fun k => (h2 (none, c) k (.inl rfl)).imp fun k' w T m => by
        rw [h T m, w.1, w.2]⟩
    | cast i =>
      obtain ⟨c, v⟩ := nonzero_coordinate_exists_symplectic_block_embedding a m0 double_poly_map (u (Fin.last j))
      obtain ⟨μ, n, q⟩ := coefficient_factorization_through_matrix j (Fin.init T₀) (fun _ => u _) i
      refine ⟨fun T => μ (Fin.init T) * co M (T (Fin.last j)) (none, c), mul_ne_zero n v, fun k => ?_⟩
      obtain ⟨k₁, q⟩ := q k
      exact (h2 k₁ (none, c) (.inr rfl)).imp fun k' w T m => by rw [h T m, w.1, w.2, q (Fin.init T) fun _ => m _, mul_right_comm]; rfl
omit double_poly_map

variable (x : full_theorem_hypotheses) {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {𝒮 : Finset (Finset (matrix_quadratic_form_bounds.separating_model_data g M))}
  (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒮) (b : B.D.Base M θ 𝒯)
include x
omit m0 in
theorem matvec_mem_S {N γ δ} (u : fixes_low_vectors γ) (v : δ ∈ B.D.tag_of N) {p} (h : p ∈ B.X r) : map_submodule_by_linear γ δ p ∈ B.X r :=
  ⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l u h.1, good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset x.lv v h.2⟩
include graded_alg_hom_iterated b
omit m0 in
theorem def_witt_product_neg_z {γ δ} (u : fixes_low_vectors γ) (v : δ ∈ B.D.tag_of 1) : relation_structure (B.X r) (theta_specialization (augmented_filter_structure.slice_by_index (co M) θ)) fun p z => p ∈ B.X r ∧ z = map_submodule_by_linear γ δ p := by
  have fwd : ∀ {γ δ}, fixes_low_vectors γ → δ ∈ B.D.tag_of 1 → ∀ f ∈ theta_specialization (augmented_filter_structure.slice_by_index (co M) θ), ∃ f' ∈ theta_specialization (augmented_filter_structure.slice_by_index (co M) θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (map_submodule_by_linear γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨e, e0, m⟩ := graded_alg_hom_iterated.mono
    obtain ⟨π, ζ, h1, -, h3⟩ := m γ u
    obtain ⟨G, g1, g2⟩ := linear_combination_of_evaluations x b v
    refine ⟨_, ⟨_, bind₁ (fun i => C (ζ i.1)⁻¹ * rename ((i.1.1, π i.1.1 i.1.2), ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    obtain ⟨s, -, hs⟩ := h3 _ w.1
    have h : valid_params_probabilistic_independence_bounds (co M p.1) fun i => (ζ i)⁻¹ * co M (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 p.1) (i.1, π i.1 i.2) :=
      ⟨s, fun z => theta_series_lie_algebra.C.complement_level_set_sup graded_alg_hom_iterated (theta_series_lie_algebra.group_action_preserves_subset a.G a.l u w.1) (funext fun i => by simpa [z] using hs (i.1, (π i.1).symm i.2)),
        funext fun i => by
          rw [inv_mul_eq_iff_eq_mul₀ fun z => by simpa [z, e0.ne'] using h1 i, hs, Pi.smul_apply, smul_eq_mul]; ring⟩
    refine (trivial_parameters hP (pairwise_product_proportional_integrality_embedding_bounded h (g2 _ w.2))).symm.trans (Eq.congr_left ((theta_series_lie_algebra.eval_bind_eval _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, top_level_sigma_equals_base, mul_assoc]
    exact congrArg _ ((eval_rename_row_scaling (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  have u' := theta_series_lie_algebra.units_inv a.l u
  exact ⟨fun p z h => ⟨h.1, h.2 ▸ matvec_mem_S a x u v h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, matvec_mem_S a x u' (inv_mem v) h, by
    simpa only [inv_inv] using (inverse_cancels a u' δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y => ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩,
    fun f h => (fwd u' (inv_mem v) f h).imp fun f' y => ⟨y.1, fun p z h => by rw [h.2, y.2 _ (matvec_mem_S a x u v h.1), inverse_cancels a u δ h.1]⟩⟩
theorem admissible_under_W_action {W : Set (B.P r)} (c : ring_like_structure_on_relation (B.X r) (theta_specialization (augmented_filter_structure.slice_by_index (co M) θ)) W) :
    {Y | ∃ γ, fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 1, Y = map_submodule_by_linear γ δ '' W}.Finite := by
  obtain ⟨G, hG⟩ := graded_alg_hom_iterated.fin
  have := ((x.idx B.D).1 M m0).2
  have s := (separation_iff_pointwise.1 c).1
  have k : ∀ {γ γ' δ δ'}, fixes_low_vectors γ' → γ'⁻¹ * γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M → δ'⁻¹ * δ ∈ B.D.tag_of M → map_submodule_by_linear γ δ '' W ⊆ map_submodule_by_linear γ' δ' '' W := by
    rintro γ γ' δ δ' u v w _ ⟨p, m, rfl⟩
    have o := matvec_mem_S a x (theta_series_lie_algebra.bounded_element_satisfies_condition a.l v) w (s m)
    exact ⟨_, membership_propagation c m o ((automorphic_transfer_framework.teichmuller_lifting_and_ramification.inst_mem_setOf graded_alg_hom_iterated b (s m) o).2 ⟨_, v, _, w, p, rfl, rfl⟩), by
      rw [← transitivity_of a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l v) u _ _ (s m), mul_inv_cancel_left, mul_inv_cancel_left]⟩
  refine ((G.finite_toSet.prod (finite_univ (α := B.D.tag_of 1 ⧸ (B.D.tag_of M).subgroupOf (B.D.tag_of 1)))).image
    fun t => map_submodule_by_linear t.1 t.2.out.1 '' W).subset ?_
  rintro _ ⟨γ, u, δ, v, rfl⟩
  obtain ⟨γ', m, u', w⟩ := (hG γ u).2
  have w' := QuotientGroup.out_eq' (s := (B.D.tag_of M).subgroupOf (B.D.tag_of 1)) (QuotientGroup.mk ⟨δ, v⟩)
  have w_of_EE_identity := QuotientGroup.eq.1 w'
  have w_of_WEx_identity := QuotientGroup.eq.1 w'.symm
  exact ⟨(γ', QuotientGroup.mk ⟨δ, v⟩), ⟨m, trivial⟩, (k u (by simpa using inv_mem w) w_of_WEx_identity).antisymm (k u' w w_of_EE_identity)⟩

omit m0 graded_alg_hom_iterated b
omit a x in
theorem derivative_of_product_at_update {A ι : Type} {φ : A → ι → ℂ} {p : Fin j → A} {c : Fin j → ι} (h : ∏ i, φ (p i) (c i) ≠ 0) (i t) :
    proportional_entries_from (fun (p : Fin j → A) (c : Fin j → ι) => ∏ i, φ (p i) (c i)) c p (update c i t) = proportional_entries_from φ (c i) (p i) t := by
  have := matrix_eigenvalue_lattice.product_update_split (fun i => φ (p i)) c i (c i)
  rw [update_eq_self] at this
  rw [proportional_entries_from, matrix_eigenvalue_lattice.product_update_split fun i => φ (p i), this]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul (this ▸ h))

end diophantine_approximation_bounds_7.T
