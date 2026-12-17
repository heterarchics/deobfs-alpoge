import Proofs.theta_covering_conditions
import Proofs.span_invariants_embedding
import Proofs.galois_descent_modular

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q.quotient_decomposition_finiteness
open Set Pointwise fast_growing_bounds_algebraic.B.separating_model_data
section
variable {G A : Type} [Group G] [MulAction G A] {Λ Γ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
  {K K' K'' : ℕ → Set A → Prop} {V W y : Set A}
theorem invariance_under_quotient (q : equivariance_data Λ T j C C' S S' K K') (v : C' V) (a : nat_le_mul_class C y) : growth_bound_structure C' S' V (galois_span Λ y) ↔ growth_bound_structure C S V y :=
  ⟨fun o => ⟨a, subset_group_action_span.trans o.2.1, fun _ b c d => q.codim_relative_least_subspace a ▸ q.codim_relative_least_subspace b ▸ o.2.2 _ (q.sbo b) (q.lower_tail_sup b a.1 c) ((orbit_monotone_connected_decomposition_group_action d).trans (q.inv v))⟩,
    fun o => ⟨q.sbo a, (orbit_monotone_connected_decomposition_group_action o.2.1).trans (q.inv v), fun Y c d e => by
      obtain ⟨u, u1, rfl⟩ := q.swap_sum_components c
      obtain ⟨t, m, l⟩ := q.ite_choice a u1.1 (subset_group_action_span.trans d.1)
      have s := q.C_compact_preserved_under_action (q.t t m) u1
      rw [← orbit_invariant (W := u) (q.t t m)] at d e ⊢
      rw [q.codim_relative_least_subspace a, q.codim_relative_least_subspace s]
      exact o.2.2 _ s ⟨l, fun z => d.2 (orbit_monotone_connected_decomposition_group_action z)⟩ (subset_group_action_span.trans e)⟩⟩
theorem iterate_R_ge_two (q : equivariance_data Γ T j C C' S S' K K') (q' : equivariance_data Λ T' j' C C'' S S'' K K'') (l : Λ ≤ Γ) (v : C' V) :
    C'' V ∧ ∀ W, growth_bound_structure C' S' V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, growth_bound_structure C'' S'' V W₀) ∧ W = Set.sUnion 𝒲 := by
  have m : ∀ Y : Set A, galois_span Λ Y ⊆ galois_span Γ Y := fun _ _ ⟨γ, g, z⟩ => ⟨γ, l g, z⟩
  have v' : C'' V := ((m V).trans (q.inv v)).antisymm subset_group_action_span ▸ q'.co (q.unit_conjugate v)
  refine ⟨v', fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := q.swap_sum_components o.1
  refine ⟨(fun γ => galois_span Λ (γ • y)) '' (Γ : Set G), ?_, Subset.antisymm ?_ (sUnion_subset ?_)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (invariance_under_quotient q' v' (q.C_compact_preserved_under_action g a)).2 ((invariance_under_quotient q v (q.C_compact_preserved_under_action g a)).1 ((orbit_invariant (W := y) g).symm ▸ o))
  · rintro _ ⟨γ, g, x, b, rfl⟩
    exact ⟨_, ⟨γ, g, rfl⟩, subset_group_action_span (smul_mem_smul_set b)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (m _).trans_eq (orbit_invariant g)
end
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.galois_descent_modular_forms diophantine_approximation_bounds_7.truncation_cone_approximation
open automorphic_forms.complex_factorization (filter_set_subset_of_base dim_gamma_image_equals_dim dim_invariant_under_gamma_closure star_filter_monotone exists_preimage_under_gamma)

theorem decomposition_via_subalgebra (aut : automorphic_transfer_framework.structural_axioms) (sp : gamma_space_is_eigenspace) (col_dot_symm : galois_descent_property_galois_descent_modular_forms) {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀} (p : μ₀ ∈ automorphic_transfer_framework.special_mu_set D) {Λ Γ V} (l : Λ ≤ Γ)
    (a : automorphic_transfer_framework.galois_scheme_definitions D μ₀ Λ) (b : automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ) (v : theta_series_lie_algebra.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) V) :
    theta_series_lie_algebra.ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Λ) V ∧ ∀ W, good_pair_relation D μ₀ Γ V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, good_pair_relation D μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲 := by
  have c : analytic_path_structure.bound_predicate D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => linear_map_determinant_properties.complex_solution_decomposition aut p, fun _ _ _ => linear_map_determinant_properties.existence_of_invertible_change_of_basis aut p⟩
  have i : ∀ {Γ}, automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ → ∃ i, witt_eval2_map_commute D μ₀ Γ i := fun ⟨x, T, f, t⟩ =>
    ⟨_, x, f.toFinset, le_rfl, fun γ g => (t γ g).imp fun _ z => ⟨f.mem_toFinset.2 z.1, z.2⟩⟩
  obtain ⟨N, n1, shift_two, degree_triple⟩ := (aut _ D μ₀ p).2.2 Γ Λ b a
  obtain ⟨_, i0⟩ := i shift_two
  obtain ⟨_, i_two_ge_one⟩ := i b
  obtain ⟨_, inv_gamma_mul_eq_one⟩ := i a
  obtain ⟨P, -, u⟩ := finite_tiling_existence c degree_triple aut sp col_dot_symm p i0 i_two_ge_one (n1.trans inf_le_left)
  obtain ⟨Q, -, q⟩ := finite_tiling_existence c degree_triple aut sp col_dot_symm p i0 inv_gamma_mul_eq_one (n1.trans inf_le_right)
  let := admissible_from_relation n
  exact iterate_R_ge_two u q l v

theorem opt (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) (mul_e2_eq_self : divisibility_base_property) (l1 : dimension_and_lattice_properties) (emb : embedding_existence_automorphic_transfer_framework) (h_dim_eval : weight_inclusion) (local_analytic_chart_existence_holds : local_analytic_chart_existence_automorphic_transfer_framework) (aut : automorphic_transfer_framework.structural_axioms) (embed_to_r_vector : separation_and_eigenvalue_conditions) (grp : ring_structure_axiom)
    (measurable_set_inclusion_from_theta_theta_operator_algebra_3 : theta_function_space_inclusion) (weight_ker_subgroup : gamma_function_space_inclusion) (main_existence_with_rank : gamma_space_is_eigenspace) (mod : property_existence_and_separation) (alg : property_dimension_bound) (weighted_matrix_sum : rank_comparison_and_fiber_condition) : minimal_prime_finite := fun n D μ₀ p Λ' Γ V le a'' a' v => by
  have c := analytic_path_structure.cast_to_complex local_analytic_chart_existence_holds aut p
  have n1 := a.G.f.height_bound_implies_2
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := dimension_shift_under_extension a from_a mul_e2_eq_self l1 emb h_dim_eval embed_to_r_vector grp measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup mod alg weighted_matrix_sum p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := good_tuple_structure_polynomial_representation_and_determinant_solvers.diophantine_union aut embed_to_r_vector p a₀ b (l.trans inf_le_right) nm
  have c₁' := good_tuple_structure_polynomial_representation_and_determinant_solvers.diophantine_union aut embed_to_r_vector p a' b (l.trans inf_le_left) nm
  have c₀ := good_tuple_structure_polynomial_representation_and_determinant_solvers.diophantine_union (D := D.bot_2) aut embed_to_r_vector p a₀ b (l.trans inf_le_right) nm
  have c_prime := good_tuple_structure_polynomial_representation_and_determinant_solvers.diophantine_union (D := D.bot_2) aut embed_to_r_vector p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.bdd_above_implies n₁.wf n₁.bdd
  have orthogonal_pair_l := c₀.bdd_above_implies n₀.wf n₀.bdd
  have st := c.vanishing_set_iff_equiv_invariant a'
  have op : ∀ W, good_pair_relation D μ₀ Γ V W → good_pair_relation D.bot_2 μ₀ Γ V W := fun W o => order_isomorphism_preservation (X := automorphic_transfer_framework.affine_set D μ₀) (𝓕 := automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ)
    (𝓖 := automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) (multiplicative_submultiplicative := automorphic_transfer_framework.schneider_transcendence_height D.bot_2 μ₀ Γ) (neighborhood_structure := automorphic_transfer_framework.schneider_transcendence_height D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => trivial_equiv c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := exists_preimage_under_gamma c₁'.cl n1 o₁ c₁'.act c₁'.box_projection_property w
      have y0_in_domain_X := trivial_equiv c b y
      exact ⟨(dim_gamma_image_equals_dim c_prime.cl n1 orthogonal_pair_l c_prime.act c_prime.box_projection_property y0_in_domain_X).trans ((dim_gamma_image_equals_dim c₀.cl n1 orthogonal_pair_l c₀.act c₀.box_projection_property y0_in_domain_X).symm.trans
        ((du _ (c₁.sub_2 y).1 (c₀.sub_2 y0_in_domain_X)).trans (congrArg (· + k) ((dim_gamma_image_equals_dim c₁.cl n1 o₁ c₁.act c₁.box_projection_property y).trans
          (dim_gamma_image_equals_dim c₁'.cl n1 o₁ c₁'.act c₁'.box_projection_property y).symm)))), orthogonal_pair_l.bdd.mono ((dim_invariant_under_gamma_closure c_prime.cl n1 orthogonal_pair_l c_prime.act c_prime.box_projection_property
            (automorphic_forms.complex_factorization.orbit_closure_idempotent_orbit_closure_filter c_prime.act (filter_set_subset_of_base y.1)).subset).subset.trans (star_filter_monotone (filter_set_subset_of_base w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, top_level_sigma_equals_base.ge (mem_connectedComponentIn p)⟩, by
      rw [top_level_sigma_equals_base, ((st (automorphic_transfer_framework.affine_set D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨integral_extension_property_analytic_subring_integrality aut p s, main_existence_with_rank _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => condition_full_equiv aut p a' s (good_tuple_structure_polynomial_representation_and_determinant_solvers.fixed_implies_stability ((st W).1 w.1).2) m (filter_set_subset_of_base w.1 m) l) v o
  have h := decomposition_via_subalgebra aut main_existence_with_rank (galois_descent_under_hypotheses a.b.sym_sub_nonempty mul_e2_eq_self emb grp weight_ker_subgroup aut embed_to_r_vector) (D := D.bot_2) p le a'' a' ((st V).1 v).1
  exact ⟨h.1, fun W o => h.2 W (op W o)⟩

end diophantine_approximation_bounds_7.Q.quotient_decomposition_finiteness
