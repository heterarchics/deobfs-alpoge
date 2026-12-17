import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism
import Proofs.quotient_periodicity_scaled
import Proofs.hermitian_theta_modular
import Proofs.gauss_sum_covering

namespace matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec CategoryTheory AlgebraicGeometry Matrix

open private scaled_theta_satisfaction from Proofs.hermitian_theta_modular

variable {K : field_structure_def} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {m k : ℕ} {c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)}
  {U : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))}

omit [NumberField K] in
theorem cover_satisfies_algebraic_condition (hu : schematization_data (U := U) t u) (Z : abelian_cover_data c u k) : lattice_reindexing_linear_maps.finite_cover_structure.periodicity_data_structure (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) Z.Ω Z.cover :=
  ⟨rfl, Z.symm_implies, ⟨fun a z => group_action_lifting.T.mem_lattice_iff_exists_index.2 (Z.kernel a z), k, Z.ne_zero, fun _ hl =>
    (group_action_lifting.T.mem_lattice_iff_exists_index.1 hl).elim fun l' h => h ▸ Z.exponent l'⟩, U, t, u, Z.linear, ⟨hu.1, hu.2, hu.3, hu.4⟩,
    Z.det_ne_zero, Z.opens_range_cover⟩

omit [NumberField K] in
theorem alt_preserves_relation (Z : abelian_cover_data c u k)
    {φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)))} (ga : generic_point_structure.J.galois_module_structure_galois_lattice_decomposition Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component) (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) :
    ∃ F, structure_differentiable_at_zero Z.Ω 1 F ∧ (∀ l, Z.cover l = 0 → sqrt_eight_lambda_eta 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A))) (d : ℂ), ∀ a, Z.cover (n • a) = 0 →
        φ σ (Z.cover a) = Z.cover (U a) ∧ σ.1 (relation_data_fast_growing_bounds_algebraic Z.Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, Z.cover (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have G_composition : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨B, F, int, c_prime_is_valid, law⟩ := generic_point_structure.J.galois_orbit_integer_forms.conj ga G_composition
  have pr := generic_point_structure.J.galois_orbit_integer_forms.integer_form_implies_compatible G_composition int fun n n₀ => (law n n₀).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩
  obtain ⟨w, hw, period, conj⟩ := finsupp_agree_on_finset Z ga mor G_composition
  have pair := scaled_theta_satisfaction ga G_composition hw period conj
  obtain rfl := generic_point_structure.J.galois_orbit_integer_forms.compatible_form_unique ga G_composition pr pair
  have eq (a b) : group_action_lifting.T.polarization_lattice_span.pointwise_subset_of_family_eq (dim A) a b = 16 * sym a b := rfl
  refine ⟨F, (c_prime_is_valid eq).1, (c_prime_is_valid eq).2, fun n n₀ => (law n n₀).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem finite_ball_covering (hu : schematization_data (U := U) t u) (Z : abelian_cover_data c u k) :
    ∃ X : abelian_variety_data (dim A) k (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (stabilizer_of_fixed_point (e '' K)), X.Ω = Z.Ω ∧ X.map = Z.cover ∧
      ∀ σ P, (X.action σ P).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component := by
  obtain ⟨φ, ga, mor, -⟩ := galois_representative_exists (cover_satisfies_algebraic_condition hu Z)
  have equiv_centers : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) = galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) := by ext; rfl
  let f := (MulEquiv.subgroupCongr equiv_centers).toMonoidHom
  let X : abelian_variety_data (dim A) k (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)) :=
    { Ω := Z.Ω
      map := Z.cover
      action := φ.comp f
      symm_implies := Z.symm_implies
      ne_zero := Z.ne_zero
      surjective := (cover_satisfies_algebraic_condition hu Z).mvpoly_eq_sum_monomials_from_support
      integral := Z.kernel
      exponent := Z.exponent
      conjugate := fun σ => alt_preserves_relation Z ga mor (f σ) }
  exact ⟨X, rfl, rfl, fun σ P => mor (f σ) P⟩

end matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map
