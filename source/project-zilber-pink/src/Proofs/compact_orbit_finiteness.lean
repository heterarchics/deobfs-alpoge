import Proofs.coprod_block_matrix
import Proofs.block_diagonal_reindex
import Proofs.antisymmetric_lie_algebra
import Proofs.lie_algebra_height_control

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_coordinate_subalgebra
open Matrix almost_complex_lattice_automorphic Filter Topology automorphic_transfer_framework.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
section
open matrix_quadratic_form_bounds (triplet_structure multiplicative_submultiplicative compatible_data omega_is_good hermite_reduction_conditions)
open theta_series_lie_algebra
variable {K : Set (triplet_structure (g + r))} (s : K ⊆ extended_siegel_domain g r) (k : IsCompact K)
include s k
theorem finite_set_with_lie_condition (N : ℕ) : {𝔨 | spectral_gap_data 𝔨 N ∧ ∃ T ∈ K, good_sequence_properties 𝔨 T}.Finite := by
  obtain ⟨c, G, c0, hG⟩ := (a.G.f.pair_data_approx g).2.2.2.1 (delta_i '' K) (Set.image_subset_iff.2 fun T m => (s m).2)
    (k.image (continuous_id.matrix_submatrix _ _))
  obtain ⟨𝒩, f, h⟩ := (a.l.approx_eigen_valuation g r).2.1 c N c0
  refine k.induction_on (p := fun K => {𝔨 | spectral_gap_data 𝔨 N ∧ ∃ T ∈ K, good_sequence_properties 𝔨 T}.Finite) (by simp)
    (fun _ _ u v => v.subset fun _ ⟨i, T, m, j⟩ => ⟨i, T, u m, j⟩)
    (fun _ _ u v => (u.union v).subset fun _ ⟨i, T, m, j⟩ => m.imp (fun m => ⟨i, T, m, j⟩) fun m => ⟨i, T, m, j⟩) fun T₀ m => ?_
  choose δ hδ h_delta_prime_bound using fun γ => pade_approximation_main.Z_satisfies_relation a.G.f.gram_det_bounds a.l.seminorm_axioms_2 a.l.symplectic_embedding_axioms_2 a.l.orbit_decomposition_axioms_2 γ (s m)
  refine ⟨_, (((G.eventually_all.2 fun γ _ => h_delta_prime_bound γ).filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin),
    (G.finite_toSet.biUnion fun γ _ => f.biUnion (t := fun 𝔫 => {𝔨 | compatible_data (omega_is_good (δ γ).1) 𝔨 𝔫}) fun 𝔫 _ => Set.Subsingleton.finite
      fun 𝔨 h h_finite_sub h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm).subset fun 𝔨 ⟨i, T, ⟨u, v⟩, j⟩ => ?_⟩
  obtain ⟨γ, g1, g2⟩ := hG _ ⟨T, v, rfl⟩
  obtain ⟨𝔫, e⟩ := exists_equivariant_conjugate a.G (δ γ) 𝔨
  obtain ⟨t, -, t'⟩ := approx_trace_zero a.G a.l (hδ γ) e
  exact Set.mem_biUnion g1 (Set.mem_biUnion ((h 𝔫 _ (u γ g1 c g2) (t N i)).1 ((t' T j.1).2.1 j)) e)
theorem finite_orbit_intersection {𝔩 : matrix_quadratic_form_bounds.Lie (g + r)} {T : triplet_structure (g + r)} (n : compatible_tau_lie 𝔩 T) :
    {Z | (∃ γ, fixes_low_vectors γ ∧ Z = matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 '' shifted_set 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite := by
  obtain ⟨bound_iterated, k_leq_R_bound, -, card_le_two_pow_T⟩ := a.l.pair_product_compat g r g r
  obtain ⟨𝔭, p, q⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  have m := (q T n.1).1.weight_meets_normalizer a.l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  obtain ⟨𝔥, h⟩ := card_le_two_pow_T _ 𝔩 _ m.2.1 le inf_le_right le_rfl
  obtain ⟨N, z⟩ := (a.l.approx_eigen_valuation _ _).1 𝔥
  have h' : ∀ X ∈ shifted_set 𝔩 T, good_sequence_properties 𝔥 (combine_integrals T X) := fun X u => (h _).2 ⟨T, X, rfl, m, m.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le T u), u⟩
  refine ((finite_set_with_lie_condition a (K := combine_integrals T '' K) (Set.image_subset_iff.2 fun X u => (bound_iterated T X).1.2 ⟨n.1, s u⟩) (k.image
    ((continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id).matrix_reindex _ _)) N).image
      fun 𝔪 => {X | good_sequence_properties 𝔪 (combine_integrals T X)}).subset ?_
  rintro _ ⟨⟨γ, u, rfl⟩, X, v, v'⟩
  obtain ⟨δ, d, -, d'⟩ := k_leq_R_bound 1 γ (fun _ => one_mulVec _) u
  simp only [gl_rep_one] at d'
  obtain ⟨𝔪, e⟩ := exists_equivariant_conjugate a.G δ 𝔥
  obtain ⟨t, -, t'⟩ := approx_trace_zero a.G a.l d e
  have w : ∀ X ∈ matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 '' shifted_set 𝔩 T, good_sequence_properties 𝔪 (combine_integrals T X) := Set.forall_mem_image.2 fun X u =>
    d' T n.1 X u.1 ▸ (t' _ (h' X u).1).2.1 (h' X u)
  refine ⟨𝔪, ⟨t N z, _, ⟨X, v', rfl⟩, w X v⟩, Set.ext fun X => ⟨fun u => ?_, w X⟩⟩
  have i := h' T (y_in 𝔩 n.1)
  obtain ⟨Y, j, e⟩ := (t' _ i.1).2.2.1.ge (((t' _ i.1).2.1 i).kernel_membership_iff_stability.2 u)
  obtain ⟨T₁, T₂, rfl, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := (h _).1 (i.kernel_membership_iff_stability.1 j)
  rw [d' _ delta_x_expansion_sum.1 _ delta_eq_difference.1] at e
  obtain ⟨rfl, -, -, rfl⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨_, h_main_implication, rfl⟩
end
open augmented_filter_structure
theorem continuous_on_map (B : augmented_filter_structure g) : ContinuousOn B.shifted_value (B.X r) := by
  obtain ⟨b, -, s⟩ := transfer_structure_congruence.def_family_of_subgroups.good_config_implies_basis B.pi_single_one_degree_bound
  obtain ⟨l, hl⟩ := (transfer_structure_congruence.def_family_of_subgroups.threshold_count ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 s.tolie_algebra_basis_structure.coord_injective)
  refine (transfer_structure_congruence.subspace_data_structure.matrix_sum_linear_map ℝ B.e).continuous_of_finiteDimensional.comp_continuousOn (.prodMk (.congr
    (((2 : ℝ)⁻¹ • l).continuous_of_finiteDimensional.comp_continuousOn ((a.G.f.complexification_tensor_lift g).2.2.1.comp (f := fun z : B.P r => theta_series_lie_algebra.delta_i z.1)
      (continuous_fst.matrix_submatrix _ _).continuousOn fun z m => m.1.2)) fun z m => ?_) continuousOn_snd)
  simp [s.cast_to_complex (theta_series_lie_algebra.delta_i z.1) m.1.2, ← LinearMap.comp_apply l, hl]

theorem compact_intersection_finiteness_instance (y : full_theorem_hypotheses) (t : local_contractibility) : compact_intersection_finiteness := fun g r B M l x _ n K s k => by
  have c := (continuous_on_map a B).mono s
  refine ⟨((finite_orbit_intersection a (K := Prod.fst '' K) (Set.image_subset_iff.2 fun z m => (s m).1) (k.image continuous_fst) n.1).image2
    (fun Z Z' => {z | z.1 ∈ Z ∧ B.shifted_value z ∈ Z'}) ((y.derive_property_bounded_lattice_approximation_2 _ _ _ n.2).1 _ (Set.image_subset_iff.2 fun z m => maps_into_E_X (s m))
      (k.image_of_continuousOn c))).subset ?_, ?_⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, z, w, w'⟩
    replace u := theta_series_lie_algebra.bounded_element_satisfies_condition a.l u
    replace v := (((y.lv _ M).1 δ).1 v).1
    obtain ⟨η, e1, -, e2, -⟩ := (t g r B).1 γ u 1 (one_mem _)
    have i : ∀ (D : data_bundle_almost_complex_lattice_automorphic) γ, γ ∈ D.tag_of 1 ↔ almost_complex_lattice_automorphic.preserves_structure D.L D.y₀ γ := fun D γ => ((y.lv D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
    have g_inverse_lipschitz := (i _ _).1 (mul_mem ((i _ _).2 ((transfer_structure_congruence.subspace_data_structure.isometry_pair_iff B.prod_card_bound 1 δ).2 ⟨(i _ _).1 (one_mem _), v⟩)) ((i _ _).2 e1))
    have o : ∀ {n} (u : vec_2 n ℝ), multiplicative_action_instance 1 u = u := fun u => (congrArg (· *ᵥ u) almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_one).trans (one_mulVec u)
    have mu : ∀ γ δ (u : vec_2 B.E.n ℝ), multiplicative_action_instance (γ * δ) u = multiplicative_action_instance γ (multiplicative_action_instance δ u) := fun γ δ u =>
      (congrArg (· *ᵥ u) (almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
    have eventually_property_c_at_top : ∀ z ∈ B.X r, B.shifted_value (map_submodule_by_linear γ δ z) = multiplicative_action_instance (transfer_structure_congruence.subspace_data_structure.pair_height_add B.e 1 δ * η) (B.shifted_value z) := fun z m => by
      rw [mu, ← (e2 z m).2]
      exact ((transfer_structure_congruence.subspace_data_structure.action_pair_decompose 1 δ _ _).trans (congrArg₂ _ (o _) (congrArg _ (o _)))).symm
    generalize transfer_structure_congruence.subspace_data_structure.pair_height_add B.e 1 δ * η = η at g_inverse_lipschitz eventually_property_c_at_top
    have j : ∀ z ∈ map_submodule_by_linear γ δ '' shifted_set l x, z.1 ∈ matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set l.1 x.1 ∧ B.shifted_value z ∈ multiplicative_action_instance η '' B.E.shifted_set l.2 (B.shifted_value x) :=
      Set.forall_mem_image.2 fun z m => ⟨⟨_, m.1, rfl⟩, _, m.2, (eventually_property_c_at_top z (membership_X_r_iff m.1.1 m.2.1)).symm⟩
    refine ⟨_, ⟨⟨γ, u, rfl⟩, _, (j z w).1, z, w', rfl⟩, _, ⟨⟨η, g_inverse_lipschitz, rfl⟩, _, (j z w).2, z, w', rfl⟩,
      Set.ext fun z => ⟨fun ⟨⟨T, p, e⟩, q, p', e'⟩ => ?_, j z⟩⟩
    obtain ⟨b, m, f⟩ := v.2.ge ((B.prod_card_bound.2.1 _ _).1 (e'.subst (motive := (· ∈ B.E.X)) (g_inverse_lipschitz.2.le ⟨q, p'.1, rfl⟩))).2
    obtain rfl : map_submodule_by_linear γ δ (T, b) = z := Prod.ext e f
    replace e' := congrArg (multiplicative_action_instance η⁻¹) (e'.trans (eventually_property_c_at_top _ ⟨p.1, m⟩))
    rw [← mu, ← mu, inv_mul_cancel, o, o] at e'
    exact ⟨_, ⟨p, e' ▸ p'⟩, rfl⟩
  · convert (isClosed_closure.preimage continuous_fst (t := closure (theta_series_lie_algebra.shifted_set l.1 x.1))).inter
      ((c.sub (continuousOn_const (c := B.shifted_value x))).preimage_isClosed_of_isClosed k.isClosed (real_span_lie l.2).closed_of_finiteDimensional) using 1
    exact Set.ext fun z => ⟨fun u => ⟨subset_closure u.1.1, u.2, u.1.2.2⟩,
      fun u => ⟨⟨(a.l.orbit_topology g r _ _ n.1).2.2.1 _ (s u.2.1).1 u.1, maps_into_E_X (s u.2.1), u.2.2⟩, u.2.1⟩⟩
end automorphic_transfer_framework.analytic_coordinate_subalgebra
