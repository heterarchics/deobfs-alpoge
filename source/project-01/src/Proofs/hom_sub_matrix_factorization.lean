import Proofs.abelian_variety_heights_2
import Proofs.subgroup_closure_inequality
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module Additive NumberField
open bounded_height_framework_2.gaussian_theta_transformations (proper_integral_group_scheme)

theorem subgroup_closure_and_power_inequalities.sub_2 {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {m : ℕ} {c : cover_data_theta_abelian_variety_heights A m} (s : extended_period_data c) {a b : growth_bound_schwarz A.dim (8 * A.dim)}
    (ha : a ∈ s.Hom) (hb : b ∈ s.Hom) : a - b ∈ s.Hom := by
  obtain ⟨⟨N, h1⟩, h2⟩ := ha
  obtain ⟨⟨N', h3⟩, h4⟩ := hb
  refine ⟨⟨N - N', fun v => ?_⟩, fun v ratio_le_sum_cross => sub_mem (h2 v ratio_le_sum_cross) (h4 v ratio_le_sum_cross)⟩
  obtain ⟨P, hP⟩ := s.ex_mem_degree_sum.sg.lift_equiv_from_images
  have r : ∀ p q : pair_of_rational_vectors (Fin (8 * A.dim)), replace_form (p - q) = replace_form p - replace_form q := fun p q => by ext <;> simp [replace_form]
  rw [sub_mulVec, ← h1, ← h3, LinearMap.sub_apply, r, ← hP, map_sub]

theorem den (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (pair_finset : theta_abelian_variety_heights.ackermann_growth_bound_theta_abelian_variety_heights) (reverse_zero_set_lift : theta_abelian_variety_heights.ultrafilter_limit_structure_probabilistic_independence_bounds_2) (independence_preservation_under_ring_equivalence : theta_abelian_variety_heights.independence_preservation_under_equiv) (matrix_factorization_consequence : theta_abelian_variety_heights.transcendence_basis_extension_main) (galois_equivariance_under_specialization : theta_abelian_variety_heights.subgroup_closure_property) (main_result_3_2 : theta_abelian_variety_heights.good_height_property)
    (eigenvector_derivation : theta_abelian_variety_heights.morphism_compatibility_theta_abelian_variety_heights) (ind : theta_abelian_variety_heights.class_induction_statement) (pushforward_lattice_stability_instance : theta_abelian_variety_heights.pushforward_lattice_stability) (base_iteration_existence_corollary : theta_abelian_variety_heights.base_iteration_existence) (rat : theta_abelian_variety_heights.homomorphism_height_bound) : theta_abelian_variety_heights.valuation_span_membership := by
  intro K _ A m c s hA B t lw ⟨n, n0, ge⟩
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := matrix_factorization_consequence _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum
  have ex_mem_degree_sum := base_iteration_existence_corollary K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, e2, -, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩ := eigenvector_derivation K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨c1, c2, -, -, shifted_cl_index⟩ := (main_result_3_2 K A m c).2.2 s.y s.emb.main_result_3_2
  obtain ⟨u1, primrec_snd_unpair⟩ := reverse_zero_set_lift _ T _ s.k _ _ x _ τ ex_mem_degree_sum
  have integral_operator_analytic : s.l ≠ 0 := s.un.iso.ne
  have sp := galois_equivariance_under_specialization _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum s.k s.fd.1 fun γ N n0 => (s.law γ N n0).imp fun U u => ⟨u.1, u.2.1, trivial⟩
  have fin := subgroup_closure_and_power_inequalities.real_power_inequality_with_max B _ _ _ _ _ _ _ finrank_pos s.fd.2 (growack_function_properties_holds.1 4 5 _ _ (Nat.le_succ 4) le_rfl)
    (le_trans (le_add_left (Nat.succ_pos 65535)) (growack_function_properties_holds.2.1 5 _)) (pair_finset _ (Nat.pos_of_ne_zero hA)).1 t
  generalize (2 * finrank ℚ s.k) ^ ack 7 (8 * A.dim) = C at sp fin
  obtain ⟨⟨term_one_x, total_scale⟩, term_neg_x, ad, sum_is_type_fn⟩ := subgroup_closure_and_power_inequalities.subgroup_closure_under_ops s.Hom F ⟨_, (e1 4).1⟩ fun a ha b hb =>
    ⟨subgroup_closure_and_power_inequalities.sub_2 s ha hb, (hF a ha).2.2.2.2.1 b hb⟩
  have hY : ∀ y : growth_bound_schwarz (8 * A.dim) (8 * A.dim), (good_intermediate_field s.W s.W C y ∧ ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, y l ∈ growth_condition_transcendence_degree_bounds_6 _) → y ∘ₗ ψ 4 ∈ s.Hom := fun y hy =>
    ⟨(bounded_rational_projection_from_linear_map C y hy.1).imp fun N h => h.1, fun a ha => hy.2 _ ((e1 4).1.2 a ha)⟩
  obtain ⟨S, hS⟩ : ∃ S : Set T, ∀ b, b ∈ S ↔ ∃ (y : growth_bound_schwarz (8 * A.dim) (8 * A.dim)) (P : theta_abelian_variety_heights.ratio_in_submodule A),
    (good_intermediate_field s.W s.W C y ∧ ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, y l ∈ growth_condition_transcendence_degree_bounds_6 _) ∧ c.callahan_height P ≤ t ∧ b = F (y ∘ₗ ψ 4) (up A P) := ⟨setOf _, fun _ => Iff.rfl⟩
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
  obtain ⟨r1, r2⟩ := primrec_snd_unpair _ B S ((16 * C + 1) * max t 0) s.fd.2 lw (mul_nonneg C0 (le_max_right _ _)) (fun b hb => by
      obtain ⟨y, P, hy, hP, rfl⟩ := (hS b).1 hb
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt _ (hY y hy) _ C (hF _ (hY y hy)).1 (bounded_rational_projection_from_linear_map C y hy.1) P
      exact ⟨r1, r2.trans (mul_le_mul_of_nonneg_left (hP.trans (le_max_left _ _)) C0)⟩)
    fun b e p hp => ex_mem_degree_sum.dense b e p (by
      rintro _ ⟨a, rfl⟩
      exact hΓ.le (pair_four_eq_neg a) e p hp)
  exact ⟨r1.trans (fin r1), fun n a => (r2 n a).trans (fin r1)⟩

end theta_abelian_variety_heights.P
