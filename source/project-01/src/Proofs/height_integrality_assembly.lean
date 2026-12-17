import Proofs.theta_abelian_heights_2
import Proofs.hom_sub_matrix_factorization
import Proofs.exponential_lattice_bound
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module Additive NumberField
open bounded_height_framework_2.gaussian_theta_transformations (proper_integral_group_scheme)

theorem main_assembly_of_height_and_integrality_bounds (implies_3_2 : theta_abelian_variety_heights.growth_rate_inequalities_theta_abelian_variety_heights) (main_opaque_result_with_14_hypotheses : theta_abelian_variety_heights.integrality_and_height_lower_bound) (mod : theta_abelian_variety_heights.exists_reduction_family) (orbit_set_is_closed : theta_abelian_variety_heights.transcendence_conditions) (existence_of_theta_with_polarization_theta_height_main_proofs : theta_abelian_variety_heights.existence_of_theta_with_polarization_theta_abelian_variety_heights) (proper_subgroup_existence : theta_abelian_variety_heights.exists_torsion_bound) (inv : theta_abelian_variety_heights.main_invariance_theorem)
    (iso : theta_abelian_variety_heights.lattice_pair_bound) (independence_preservation_under_ring_equivalence : theta_abelian_variety_heights.independence_preservation_under_equiv) (matrix_factorization_consequence : theta_abelian_variety_heights.transcendence_basis_extension_main) (galois_equivariance_under_specialization : theta_abelian_variety_heights.subgroup_closure_property) (main_result_3_2 : theta_abelian_variety_heights.good_height_property) (eigenvector_derivation : theta_abelian_variety_heights.morphism_compatibility_theta_abelian_variety_heights) (ind : theta_abelian_variety_heights.class_induction_statement) (pushforward_lattice_stability_instance : theta_abelian_variety_heights.pushforward_lattice_stability)
    (base_iteration_existence_corollary : theta_abelian_variety_heights.base_iteration_existence) (rat : theta_abelian_variety_heights.homomorphism_height_bound) : theta_abelian_variety_heights.sublevel_set_bound_property := by
  intro K _ A m c s hA t ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := matrix_factorization_consequence _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum
  have ex_mem_degree_sum := base_iteration_existence_corollary K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩ := eigenvector_derivation K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, shifted_cl_index⟩ := (main_result_3_2 K A m c).2.2 s.y s.emb.main_result_3_2
  obtain ⟨L', G, eq, approx_zero_diophantine_approximation_main_3, -⟩ := mod _ T _ s.k _ _ x _ τ ex_mem_degree_sum
  obtain ⟨u1, primrec_snd_unpair⟩ := orbit_set_is_closed _ T x L' eq.box_set
  obtain ⟨Λ, u, H, ϑ, galois_descent_from_polynomial_parametrization, bounded_function_finset, compact_set_of_matrices⟩ := existence_of_theta_with_polarization_theta_height_main_proofs _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum T x τ ρ pt
  obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := inv _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum T x τ ρ pt
  have integral_operator_analytic : s.l ≠ 0 := s.un.iso.ne
  have sp := galois_equivariance_under_specialization _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := exponential_bound_lattice_map.exponential_bound_inequality_exponential_bound_lattice_map _ _ _ _ _ _ _ finrank_pos s.fd.2 (ack_pos _ _) ((implies_3_2 _).1 (Nat.pos_of_ne_zero hA)).1
    (ack_le_ack (Nat.le_succ 10) le_rfl) t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨term_one_x, total_scale⟩, term_neg_x, ad, sum_is_type_fn⟩ := subgroup_closure_and_power_inequalities.subgroup_closure_under_ops s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨subgroup_closure_and_power_inequalities.sub_2 s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : growth_bound_schwarz (8 * A.dim) (8 * A.dim), (good_intermediate_field s.W s.W C y ∧ ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, y l ∈ growth_condition_transcendence_degree_bounds_6 _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(bounded_rational_projection_from_linear_map C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : growth_bound_schwarz (8 * A.dim) (8 * A.dim)) (P : theta_abelian_variety_heights.ratio_in_submodule A),
    (good_intermediate_field s.W s.W C y ∧ ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, y l ∈ growth_condition_transcendence_degree_bounds_6 _) ∧ c.callahan_height P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨Set.ofPred _, fun _ => Iff.rfl⟩
  obtain ⟨Γ, hΓ⟩ := u1 (AddSubgroup.closure S)
  have nat_index_eq : ∀ P, c.callahan_height P ≤ t → ∀ y ∈ AddSubgroup.closure {y' | good_intermediate_field s.W s.W C y' ∧ ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, y' l ∈ growth_condition_transcendence_degree_bounds_6 _},
      y ∘ₗ ψ 4 ∈ s.Hom ∧ F (y ∘ₗ ψ 4) (up A P) ∈ AddSubgroup.closure S := fun P hP y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact ⟨hY y hy, AddSubgroup.subset_closure ((hS _).2 ⟨y, P, hy, hP, rfl⟩)⟩
    | zero => rw [LinearMap.zero_comp, total_scale]; exact ⟨term_one_x, zero_mem _⟩
    | add a b _ _ ha hb => rw [LinearMap.add_comp, (ad _ ha.1 _ hb.1).2]; exact ⟨(ad _ ha.1 _ hb.1).1, add_mem ha.2 hb.2⟩
    | neg a _ ha => rw [LinearMap.neg_comp, (term_neg_x _ ha.1).2]; exact ⟨(term_neg_x _ ha.1).1, neg_mem ha.2⟩
  have pair_two_eq_add : ∀ i, ∀ R ∈ theta_abelian_variety_heights.module {P | c.callahan_height P ≤ t}, F (s.l • ψ i) (up A R) ∈ AddSubgroup.closure S := fun i R hR => by
    refine (AddSubgroup.closure_le (AddSubgroup.comap ((F (s.l • ψ i)).comp (up A)) (AddSubgroup.closure S))).2 ?_ hR
    rintro _ ⟨P, hP, f, hf, rfl⟩
    obtain ⟨a, y, -, a2, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := bounded_height_and_index_main_implication f i hf
    obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := nat_index_eq P hP y (sp y parameter_y_at_least_one y2)
    have def_delta_weighted_term : y ∘ₗ ψ 4 = (s.l • ψ i) ∘ₗ a := h_zero_set_cover
    rw [def_delta_weighted_term] at field_extension_valuation_closure existence_of_t_and_pi
    rw [(hF _ (sum_is_type_fn _ (e1 i).1 _).1).2.2.2.2.2 f a hf field_extension_valuation_closure a2, ← (pushforward_lattice_stability_instance K A m c s f hf).2.2.1] at existence_of_t_and_pi
    exact existence_of_t_and_pi
  have pair_four_eq_neg : ∀ b, τ b ∈ Γ := fun b => by
    rw [e2 b, map_sum]
    refine sum_mem fun i _ => ?_
    have h1 := sum_is_type_fn _ (sum_is_type_fn _ (e1 i).1 s.l).1 n
    obtain ⟨w, hw⟩ := subgroup_closure_and_power_inequalities.map_div_2 (ψ i) n0 integral_operator_analytic (s.φ i b)
    have h2 := ((independence_preservation_under_ring_equivalence (main_structure_unitary_approximation_setup A) _ _ s.y (x ∘ F (n • s.l • ψ i)) (RingEquiv.refl Q) (AddEquiv.refl _)
      (fun a => ⟨c1 a, (ex_mem_degree_sum.ext L hL).ne _⟩) c2 (hF _ h1.1).2.1 fun a => ⟨1, one_ne_zero, (one_smul Q (s.y a)).symm⟩).1 _).1
      (shifted_cl_index {R | n • R ∈ theta_abelian_variety_heights.module {P | c.callahan_height P ≤ t}} ge (s.π w))
    rw [← hw, ← (hF _ h1.1).2.2.1]
    refine hΓ.ge fun e p hp => h2 e p ?_
    rintro _ ⟨R, hR, rfl⟩
    refine hp _ (show F (n • s.l • ψ i) (up A R) ∈ AddSubgroup.closure S from ?_)
    rw [h1.2, AddMonoidHom.nsmul_apply, ← map_nsmul, ← map_nsmul]
    exact pair_two_eq_add i _ hR
  have C0 : (0 : ℝ) ≤ 16 * C + 1 := by positivity
  have pair_five_eq_inv : ∀ b ∈ S, CompatibleResidueMapClass s.k (x b) ∧ quadratic_limit_function (ht ∘ x) b ≤ (16 * C + 1) * max t 0 := fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (bounded_rational_projection_from_linear_map C y hy.1) P
    exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩
  have bounded_isotropic_set_cardinality : ∀ b, b ∈ epsilon_closure x (AddSubgroup.closure S) := fun b e p hp => ex_mem_degree_sum.dense b e p (by
    rintro _ ⟨a, rfl⟩
    exact hΓ.le (pair_four_eq_neg a) e p hp)
  have ackermann_7_realization : ∀ b ∈ AddSubgroup.closure S, CompatibleResidueMapClass s.k (x b) := fun b hb => by
    induction hb using AddSubgroup.closure_induction with
    | mem b hb => exact (pair_five_eq_inv b hb).1
    | zero => exact approx_zero_diophantine_approximation_main_3
    | add a b _ _ ha hb => exact (primrec_snd_unpair s.k eq.closure_under_ops_3 a b ha hb).1
    | neg a _ ha => rw [← zero_sub]; exact (primrec_snd_unpair s.k eq.closure_under_ops_3 0 a approx_zero_diophantine_approximation_main_3 ha).2
  have coeff_map_sum : ∀ z, ∃ b, affine_transform s.W b = z := fun z => s.ex_mem_degree_sum.sg.lift_equiv_from_images.elim fun P hP => hP ▸ P.surjective z
  have ackermann_8_realization : valuation_compatible_data Λ u (AddSubgroup.closure S) := fun N hN => exponential_bound_lattice_map.stab_u galois_descent_from_polynomial_parametrization.base.ker.1 N.mulVecLin.toAddMonoidHom hN fun b hb => by
    obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
    obtain ⟨y', parameter_y_at_least_one, y2⟩ := exponential_bound_lattice_map.bounded_nat_existence_transfer (W := s.W) (N := N) fun a ha => by
      obtain ⟨a', e⟩ := coeff_map_sum (N *ᵥ affine_transform s.W a)
      exact ⟨a', (bounded_function_finset.lattice_span a').1 (by rw [e]; exact hN _ ((bounded_function_finset.lattice_span a).2 ha)), e⟩
    obtain ⟨N₀, h₀, -⟩ := hy.1
    obtain ⟨N₁, h₁⟩ := (hY y hy).1
    obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := nat_index_eq P hP (y' ∘ₗ y) (sp _ ⟨N * N₀, fun a => (parameter_y_at_least_one (y a)).trans (by rw [h₀, mulVec_mulVec])⟩
      fun l hl => y2 _ (hy.2 l hl))
    obtain ⟨z, hz⟩ := s.emb.base.mvpoly_eq_sum_monomials_from_support (up A P)
    obtain ⟨v, ratio_le_sum_cross⟩ := coeff_map_sum (N₁ *ᵥ z)
    obtain ⟨v', hv'⟩ := coeff_map_sum (N *ᵥ affine_transform s.W v)
    refine ⟨affine_transform s.W v, _, existence_of_t_and_pi, (bounded_function_finset.subring_of_pairs _ _).2 ((hF _ (hY y hy)).1 N₁ h₁ z _ v hz ratio_le_sum_cross), ?_⟩
    have := (bounded_function_finset.subring_of_pairs _ _).2 ((hF _ field_extension_valuation_closure).1 (N * N₁) (fun a => (parameter_y_at_least_one ((y ∘ₗ ψ 4) a)).trans (by rw [h₁, mulVec_mulVec])) z _ v' hz
      (by rw [hv', ratio_le_sum_cross, mulVec_mulVec]))
    rw [hv'] at this
    exact this
  obtain ⟨r1, r2⟩ := main_opaque_result_with_14_hypotheses _ T _ s.k _ _ x _ τ ex_mem_degree_sum _ S ((16 * C + 1) * max t 0) s.fd.2 (mul_nonneg C0 (le_max_right _ _))
    ((proper_subgroup_existence _ _ _ s.e Λ u H ϑ x galois_descent_from_polynomial_parametrization).1 _ (exponential_bound_lattice_map.ack_lower_bound_double_g 5 _ le_rfl)) pair_five_eq_inv bounded_isotropic_set_cardinality fun σ =>
      iso _ T _ s.k _ _ x _ τ ex_mem_degree_sum s.e _ Λ u H ϑ s.W ρ J _ σ galois_descent_from_polynomial_parametrization bounded_function_finset compact_set_of_matrices aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay ackermann_7_realization bounded_isotropic_set_cardinality ackermann_8_realization
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end theta_abelian_variety_heights.P
