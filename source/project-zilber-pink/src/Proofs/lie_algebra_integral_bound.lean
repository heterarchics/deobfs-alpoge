import Proofs.theta_covering_conditions
import Proofs.bounded_degree_approximation_2
import Proofs.ackermann_growth_bound_2
import Proofs.diophantine_approx_bound_4
import Proofs.sc_iterate_growth

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q.lie_algebra_integral_bounds
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework
open approximation_growth_bounds (le_one_of_le_enum E)
open fast_growing_bounds_algebraic.B (bounded_monotone_monotonicity_growth_bounds bounded_mul_monotonicity_growth_bounds theorem_height_additivity)
open direct_sum_decomposition.bounded_rational_matrix_shadowing_orbit_matrix_bounds (span_element_scaling relation_implies_opaque_property)
open approximation_and_span_properties (c_vertex_element)
open fast_growing_bounds_algebraic.K (sc_from_growth count_in_set sc_reaches_class)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r R N : ℕ}
theorem scaled_sum_in_span {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {T : Set (vec_2 n ℚ)} (φ : vec_2 n ℚ →ₗ[ℚ] V) (b : ℕ)
    (h : ∀ y ∈ T, (b.factorial : ℚ) • φ y ∈ S) {x : vec_2 n ℚ} (u : x ∈ Submodule.span ℚ T) : φ x ∈ Submodule.span ℚ S :=
  (Submodule.span_le (p := (Submodule.span ℚ S).comap φ)).2 (fun y v => by
    have := (Submodule.span ℚ S).smul_mem (b.factorial : ℚ)⁻¹ (Submodule.subset_span (h y v))
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero)] at this) u
theorem dot_product_integral_bound {k : ℕ} {y z : vec_2 n ℚ} (h_block_diag_support : approximation_growth_bounds.growth_param_conditions R) (l : n ≤ R) (h : rational_bounded_by R y) (h' : ∀ i, fast_growing_bounds_algebraic.rational_bounded_by (E k R) (z i)) :
    fast_growing_bounds_algebraic.rational_bounded_by (E (k + 1) R) (∑ i, y i * z i) :=
  bounded_monotone_monotonicity_growth_bounds (theorem_height_additivity (B := R * E k R) _ fun i => bounded_mul_monotonicity_growth_bounds (h i) (h' i)) (approximation_growth_bounds.approximate_function h_block_diag_support (.pow (.add (.mul (.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound k R)) (.le_of_le_R le_rfl))
    (.mul (.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound k R)) (.le_of_le_R le_rfl))) (.le_of_le_R ((Finset.card_fin n).trans_le (approximation_growth_bounds.le_R_implies_le_E k l)))))

variable {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲} {U : nat_le_mul_class n}
theorem has_poly_coeff_bound_one (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (s : good_parameters_condition e R) (lie : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (sp : U ≤ Submodule.span ℚ {x ∈ U | rational_bounded_by R x})
    (l : (E 1 R).factorial * E 1 R ≤ N) : theta_series_lie_algebra.spectral_gap_data (e.lie_subalgebra_from_embedding U).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, u, rfl⟩ : A ∈ U.map e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩; exact ⟨_, lie x u y v, (e.commutator_x x).2.2 y⟩⟩)).2 (fun _ v => v) h
  refine scaled_sum_in_span e.ρ (E 1 R) (fun y v => ?_) (sp u)
  obtain ⟨k, hk⟩ := span_element_scaling (f := fun u : _ × _ => e.ρ y u.1 u.2) (b := E 1 R) fun u => by
    have := dot_product_integral_bound (k := 0) s.2.2.1.1.1 s.1.1 v.2 fun i => relation_implies_opaque_property bounded_complex_number_property_holds_root_norm_and_integrality (s.2.2.2.2.1 i u.1 u.2)
    rwa [c_vertex_element e.ρ y, Matrix.sum_apply]
  refine ⟨(e.lie_subalgebra_from_embedding U).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, v.1, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : matrix_quadratic_form_bounds.omega_is_good (1 : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem top_component_in_algebra (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (li : fast_growing_bounds_algebraic.B.bounded_coefficient_growth) (s : good_parameters_condition e R) (sp : U ≤ Submodule.span ℚ {x ∈ U | rational_bounded_by R x}) :
    transfer_structure_congruence.bounded_rational_submodule (e.lie_subalgebra_from_embedding U).2 (E 5 R) := by
  have h_block_diag_support : approximation_growth_bounds.growth_param_conditions R := s.2.2.1.1.1
  have seq_E6_toM : g ≤ R := le_self_add.trans s.2.1
  have cd : Fintype.card (matrix_quadratic_form_bounds.fin_g_coproduct g × matrix_quadratic_form_bounds.fin_g_coproduct g) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact le_one_of_le_enum h_block_diag_support (.mul (.add (.le_of_le_R seq_E6_toM) (.le_of_le_R seq_E6_toM)) (.add (.le_of_le_R seq_E6_toM) (.le_of_le_R seq_E6_toM)))
  obtain ⟨G, hG, ht⟩ := li _ _ _ (of fun p i => B.ρ (Pi.single i 1) p.1 p.2) (h_block_diag_support.E 1) cd
    ((Fintype.card_fin _).trans_le (approximation_growth_bounds.le_R_implies_le_E 1 s.2.2.1.2.1.2.1.1)) fun p j => bounded_monotone_monotonicity_growth_bounds (relation_implies_opaque_property bounded_complex_number_property_holds_root_norm_and_integrality (s.2.2.1.2.2.2 j p.1 p.2)) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R)
  generalize hP : (of fun (p : matrix_quadratic_form_bounds.fin_g_coproduct g × matrix_quadratic_form_bounds.fin_g_coproduct g) i => B.ρ (Pi.single i 1) p.1 p.2) = P at hG
  have ev : ∀ x u v, B.ρ x u v = (P *ᵥ x) (u, v) := fun x u v => by
    rw [c_vertex_element, ← hP]; simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  choose c hc using fun i => (B.pi_single_one_degree_bound.2.1 _).1 (automorphic_transfer_framework.L.implies_projection a (e.commutator_x (Pi.single i 1)).1)
  have h : ∀ i j, fast_growing_bounds_algebraic.rational_bounded_by (E 3 R) (transfer_structure_congruence.probability_x B.e (c i) (e.α *ᵥ Pi.single i 1) j) := fun i j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp only [transfer_structure_congruence.probability_x, Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [show c i = G *ᵥ (P *ᵥ c i) from B.pi_single_one_degree_bound.1 (Matrix.ext fun u v => by rw [ev, ev, mulVec_mulVec, mulVec_mulVec, hG])]
      refine bounded_monotone_monotonicity_growth_bounds (theorem_height_additivity (B := E 2 R * R) _ fun p => bounded_mul_monotonicity_growth_bounds (approximation_growth_bounds.E_add_cancel 1 1 R ▸ ht j p) ?_) (approximation_growth_bounds.approximate_function (k := 2) h_block_diag_support (.pow (.add
        (.mul (.le_of_le_R le_rfl) (.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 2 R))) (.mul (.le_of_le_R le_rfl) (.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 2 R)))) (.le_of_le_R (approximation_growth_bounds.up cd))))
      rw [← ev _ p.1 p.2, hc]
      exact relation_implies_opaque_property bounded_complex_number_property_holds_root_norm_and_integrality (s.2.2.2.2.1 i _ _)
    · simpa using bounded_monotone_monotonicity_growth_bounds (relation_implies_opaque_property bounded_complex_number_property_holds_root_norm_and_integrality (s.2.2.2.1 j i)) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 3 R)
  have matrix_right_inverse : ∀ x : vec_2 n ℚ, B.ρ (∑ i, x i • c i) = theta_series_lie_algebra.submatrix_top_left_sum_type (e.ρ x) := fun x => by
    rw [map_sum, c_vertex_element e.ρ x]
    ext p q; simp [hc, theta_series_lie_algebra.submatrix_top_left_sum_type, Matrix.sum_apply]
  have matrix_left_inverse : ∀ x : vec_2 n ℚ, Fintype.linearCombination ℚ (fun i => transfer_structure_congruence.probability_x B.e (c i) (e.α *ᵥ Pi.single i 1)) x =
      transfer_structure_congruence.probability_x B.e (∑ i, x i • c i) (e.α *ᵥ x) := fun x => funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [Fintype.linearCombination_apply, transfer_structure_congruence.probability_x, mulVec, dotProduct, mul_comm, Pi.single_apply]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, w, y, u, rfl⟩
  rw [show y = ∑ i, x i • c i from B.pi_single_one_degree_bound.1 (u.trans (matrix_right_inverse x).symm), ← matrix_left_inverse]
  refine scaled_sum_in_span _ (E 4 R) (fun y v => ?_) (sp w)
  obtain ⟨k, hk⟩ := span_element_scaling fun j => dot_product_integral_bound h_block_diag_support s.1.1 v.2 fun i => h i j
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, v.1, _, matrix_right_inverse y, matrix_left_inverse y⟩), k, funext fun j => by
    rw [Pi.smul_apply, Fintype.linearCombination_apply, Finset.sum_apply]; exact (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (approximation_growth_bounds.approximate_function (k := 4) h_block_diag_support (.mul (.le_factorial (.le_of_le_R le_rfl)) (.le_of_le_R le_rfl))))⟩

theorem growth_bound_from_function (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (l1 : dimension_and_lattice_properties) (h_dim_eval : weight_inclusion) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (li : fast_growing_bounds_algebraic.B.bounded_coefficient_growth) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) {F : ℕ → ℕ} (G : fast_growing_bounds_algebraic.fast_growing_structure F) :
    lie_ideal_nilpotent_extension (fast_growing_bounds_algebraic.iterate_99 F) := by
  rintro n D μ₀ p g r B 𝔲 e R U property_embedding_monotone_in_R lie sp ⟨μ, m⟩
  have h_block_diag_support : fast_growing_bounds_algebraic.growth_param_conditions R := property_embedding_monotone_in_R.2.2.1.1.1
  have no := (((l1 g r B).2 _ _).1 ((h_dim_eval n D μ₀ p g r B 𝔲 e).2.2.1 U lie μ m).1).1
  have norm_estimate_quadratic_remainder := property_embedding_monotone_in_R.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := submatrix_2 B.E R h_block_diag_support ⟨norm_estimate_quadratic_remainder.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (norm_estimate_quadratic_remainder.2.1.2 i j k))⟩
  obtain ⟨N, height_bound_implications, N2⟩ := (hc _ _ (top_component_in_algebra a bounded_complex_number_property_holds_root_norm_and_integrality li property_embedding_monotone_in_R sp)).1 _ no.2
  have : sc_reaches_class (sc_from_growth G h_block_diag_support) (E 1 R) 1 := ⟨iterate_bound_step_diophantine_approximation_bounds_8 G (m := 0) h_block_diag_support le_rfl⟩
  have : sc_reaches_class (sc_from_growth G h_block_diag_support) (E 5 R) 1 := ⟨iterate_bound_step_diophantine_approximation_bounds_8 G (m := 0) h_block_diag_support le_rfl⟩
  have : sc_reaches_class (sc_from_growth G h_block_diag_support) c 4 := ⟨cl.trans (fast_growing_bounds_algebraic.K.infl_bound_via_A G (n := 4) (by norm_num) R)⟩
  exact ⟨has_poly_coeff_bound_one bounded_complex_number_property_holds_root_norm_and_integrality property_embedding_monotone_in_R lie sp (count_in_set (sc_from_growth G h_block_diag_support) _ 99), N, height_bound_implications.trans (count_in_set (sc_from_growth G h_block_diag_support) _ 99), N2⟩
end diophantine_approximation_bounds_7.Q.lie_algebra_integral_bounds
