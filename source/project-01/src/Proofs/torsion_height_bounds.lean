import Proofs.theta_abelian_heights_2
import Proofs.homogeneous_monomial_decomposition
import Proofs.dot_product_height_bounds
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.dot_product_height_exponential_bounds
theorem zero_2 : induction_scheme_height_bound_dynamical_systems fun {_ _ A _ _} _ => A.dim = 0 → ∀ a : main_structure_unitary_approximation_setup A, a = 0 := fun K _ A m c s z a => by
  have : IsEmpty (Fin A.dim) := ⟨fun i => (Nat.not_lt_zero _ (i.2.trans_eq z)).elim⟩
  obtain ⟨w, h⟩ := s.emb.base.mvpoly_eq_sum_monomials_from_support a
  rw [Subsingleton.elim w 0] at h
  exact s.emb.base.ker.2 a h
theorem gen {K : intermediate_field_Q_abelian_variety_classification} {A : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme K} {S : Set (ratio_in_submodule A)} {P : ratio_in_submodule A} (m : P ∈ S)
    (d : ∀ O : A.toOver.left.Opens, Nonempty O → ∃ R ∈ (AddSubgroup.zmultiples P : Set (ratio_in_submodule A)), divisibility_condition_construction_data R O) : is_denominator S :=
  ⟨1, one_ne_zero, fun O o => by
    obtain ⟨_, ⟨j, rfl⟩, w⟩ := d O o
    have k : P ∈ module S := AddSubgroup.subset_closure ⟨P, m, CategoryTheory.CategoryStruct.id _, inferInstance,
      (CategoryTheory.Category.comp_id _).symm⟩
    refine ⟨_, ?_, w⟩
    rw [one_nsmul]
    exact zsmul_mem k j⟩
theorem distance_p1X_2L (hk : tensor_extension_with_matrix_compatibility) (orbit_set_is_closed : transcendence_conditions) (mod : exists_reduction_family) (main_theorem_duality : extended_data_nonempty) (can : height_function_property) (implies_4 : torus_fourier_theta_series) (fin : exists_torsion_bound) (var : equivalence_of_conditions) (main_assembly_of_height_and_integrality_bounds : sublevel_set_bound_property) :
    induction_on_setup fun {_ T _} _ _ _ k _ _ x _ => ∀ (h : ℕ) (a : T), {b : T | 2 • b = 0}.encard = (4 ^ h : ℕ) → a ≠ 0 → (∀ m : ℤ, CompatibleResidueMapClass k (x (m • a))) →
      (∀ p q, divisibility_at_point (fun m : ℤ => x (m • a)) (p * q) → divisibility_at_point (fun m : ℤ => x (m • a)) p ∨ divisibility_at_point (fun m : ℤ => x (m • a)) q) →
      ∃ g ≤ h, 1 ≤ (2 * Module.finrank ℚ k : ℝ) ^ ack 11 g * quadratic_limit_function (ht ∘ x) a := by
  intro ι T D _ _ _ k R β x ξ τ M h a two a0 fiber_over_set ir
  obtain ⟨L, G, eq, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨Γ, hΓ⟩ := (orbit_set_is_closed ι T x L eq.box_set).1 (AddSubgroup.zmultiples a)
  have := Fintype.card_pos_iff.1 (two_pos.trans_le M.le.2.2)
  obtain ⟨m0, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := sub_2 (fun e R h => (main_arithmetic_geometry_results.homogeneous_polynomial_coefficient_decomposition_monomial_homogeneous_equiv Q (Equiv.refl ι) h).imp fun _ o => o.2) M.cut (implies_4 ι T D k R β x ξ τ M) fiber_over_set ir hΓ
  have := M.fd
  have : NumberField k := ⟨⟩
  obtain ⟨A, c, θ, σ, v1, v2, v3⟩ := var k ι Γ (fun b => x b) L ⟨fun a => eq.box_set.ne a, fun a b => eq.box_set.add a b⟩ eq.closure_under_ops_3
    (fun a b o => Subtype.ext (M.inj _ _ o)) s1 s2 main_theorem_chain_2_main_implication_chains
  obtain ⟨P, hP⟩ := v2 ⟨a, m0⟩ (by simpa only [one_smul] using fiber_over_set 1)
  obtain ⟨s⟩ := main_theorem_duality k A _ c
  have z : A.dim ≠ 0 := fun o => a0 (congrArg Subtype.val (hP.symm.trans ((congrArg θ (zero_2 k A _ c s o _)).trans (map_zero θ))))
  have e : c.callahan_height P = quadratic_limit_function (ht ∘ x) a := by
    have w : ∀ j : ℕ, (ht ∘ s.y) (j • up A P) = (ht ∘ x) (j • a) := fun j => (height_of_unit_vector hk σ (v1 _ s.emb.main_result_3_2 _)).trans (by
      rw [map_nsmul, hP]
      rfl)
    rw [(can k A _ c s).2]
    unfold quadratic_limit_function
    simp only [w]
  refine ⟨A.dim, ?_, ?_⟩
  · obtain ⟨H, ϑ, t1, -, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion⟩ := s.emb.coefficient_true_branch
    have o := Set.encard_le_encard_of_injOn (f := fun b : main_structure_unitary_approximation_setup A => (θ b).1) (s := {b | 2 • b = 0}) (t := {b | 2 • b = 0})
      (fun b o => congrArg Subtype.val ((map_nsmul θ 2 b).symm.trans ((congrArg θ o).trans (map_zero θ))))
      (Subtype.val_injective.comp θ.injective).injOn
    rw [two, (fin _ _ _ _ _ _ H ϑ _ ⟨s.emb.base, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion⟩).2] at o
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1 (Nat.cast_le.1 o)
  · refine (main_assembly_of_height_and_integrality_bounds k A _ c s z _ (gen (P := P) e.le (v3 _ fun b n q w => hΓ.le b.2 n q ?_))).1
    rintro _ ⟨j, rfl⟩
    exact w (j • ⟨a, m0⟩) ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, by rw [← hP, ← map_zsmul, ← map_zsmul]⟩
end theta_abelian_variety_heights.P.dot_product_height_exponential_bounds

open theta_abelian_variety_heights.P.dot_product_height_exponential_bounds in
theorem theta_abelian_variety_heights.P.main_torsion_result_under_height_axioms (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (ql : theta_abelian_variety_heights.frobenius_degree_bound) (orbit_set_is_closed : theta_abelian_variety_heights.transcendence_conditions) (mod : theta_abelian_variety_heights.exists_reduction_family) (matrix_factorization_consequence : theta_abelian_variety_heights.transcendence_basis_extension_main) (main_result_3_2 : theta_abelian_variety_heights.good_height_property) (main_theorem_duality : theta_abelian_variety_heights.extended_data_nonempty) (eigenvector_derivation : theta_abelian_variety_heights.morphism_compatibility_theta_abelian_variety_heights)
    (ind : theta_abelian_variety_heights.class_induction_statement) (base_iteration_existence_corollary : theta_abelian_variety_heights.base_iteration_existence) (can : theta_abelian_variety_heights.height_function_property) (rat : theta_abelian_variety_heights.homomorphism_height_bound) (implies_4 : theta_abelian_variety_heights.torus_fourier_theta_series) (existence_of_theta_with_polarization_theta_height_main_proofs : theta_abelian_variety_heights.existence_of_theta_with_polarization_theta_abelian_variety_heights) (fin : theta_abelian_variety_heights.exists_torsion_bound) (var : theta_abelian_variety_heights.equivalence_of_conditions) (main_assembly_of_height_and_integrality_bounds : theta_abelian_variety_heights.sublevel_set_bound_property)
    (tor : theta_abelian_variety_heights.dimension_one_membership) (main_theorem_from_growth_and_height_hypotheses : theta_abelian_variety_heights.prime_divisibility_property) (implies_3_2 : theta_abelian_variety_heights.growth_rate_inequalities_theta_abelian_variety_heights) : theta_abelian_variety_heights.small_height_element_count_bound := by
  intro cg K _ A m c
  obtain ⟨s⟩ := main_theorem_duality K A m c
  have inj := (main_result_3_2 K A m c).2.1
  have d0 := Module.finrank_pos (R := ℚ) (M := K)
  rcases eq_or_ne A.dim 0 with z | z
  · exact (Set.encard_le_one_iff.2 fun a b _ _ => inj ((zero_2 K A m c s z _).trans (zero_2 K A m c s z _).symm)).trans
      (Nat.one_le_cast.2 (pow_pos (mul_pos two_pos d0) _))
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := matrix_factorization_consequence _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum
  obtain ⟨ψ, h1, -, h3, -⟩ := eigenvector_derivation K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ p
  obtain ⟨f1, -, -, pair_four_eq_and, -⟩ := hF _ (h1 4).1
  have r := rat K A m c s T x τ ρ p _ (h1 4).1 _ 1 f1 (h1 4).2
  have M := base_iteration_existence_corollary K A m c s T x τ ρ p z
  obtain ⟨Λ, u, H, ϑ, galois_descent_from_polynomial_parametrization, -⟩ := existence_of_theta_with_polarization_theta_height_main_proofs _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum T x τ ρ p
  obtain ⟨proper_subgroup_existence, two⟩ := fin _ _ T _ Λ u H ϑ x galois_descent_from_polynomial_parametrization
  obtain ⟨box_power, box_scalar_multiple, -⟩ := (implies_3_2 A.dim).1 (Nat.pos_of_ne_zero z)
  have n := poly_g_bound d0 s.fd.2 (ack_le_ack (by decide : 7 ≤ 8) le_rfl) box_power (ack_le_ack (by decide : 10 ≤ 13) le_rfl)
  refine ((Set.encard_le_encard_of_injOn (f := fun P => F (ψ 4) (theta_abelian_variety_heights.up A P)) (fun P hP => ?_) ((pair_four_eq_and h3).comp inj).injOn).trans
    (tor cg _ T _ s.k _ _ x _ τ M (proper_subgroup_existence _ (iterated_double_bound_ackermann_five _)))).trans (Nat.cast_le.2 n)
  refine ⟨(r P).1, by_contra fun natural_transform_pullback_morphism => ?_⟩
  obtain ⟨n, n0, hn, ir⟩ := main_theorem_from_growth_and_height_hypotheses cg K A m c s T x τ ρ p z _ (h1 4).1 _ 1 f1 (h1 4).2 P
  obtain ⟨g, le, o⟩ := distance_p1X_2L hk orbit_set_is_closed mod main_theorem_duality can implies_4 fin var main_assembly_of_height_and_integrality_bounds _ T _ s.k _ _ x _ τ M _ _ two
    (fun o => natural_transform_pullback_morphism (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0, o⟩)) (fun j => by
      have o := (r (j • n • P)).1
      rwa [map_zsmul, map_nsmul, map_zsmul, map_nsmul] at o) ir
  have q := (can K A m c s).1.2
  have e : c.callahan_height (n • P) = ((n : ℤ) : ℝ) ^ 2 * c.callahan_height P := by
    rw [← natCast_zsmul]
    exact (ql _ _ q).1 n P
  have w := (r (n • P)).2
  rw [e, map_nsmul, map_nsmul] at w
  exact real_combined_power_bound d0 s.fd.2 (ack_le_ack le_rfl le) (ack_pos _ _) box_scalar_multiple hn o w hP (q.1 P)
