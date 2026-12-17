import Proofs.lie_algebra_group_action_2
import Proofs.gauge_map_span_decomposition
import Proofs.coprod_block_matrix

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.approximation_and_span_properties
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework Set MvPolynomial
open theta_series_lie_algebra.siegel_parabolic_covering (v_subset_x F_equivalence_transfer frac_ring_poly_reflexive lead_from_matrix)
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix Le le_one_of_le_enum E)
open good_triples_height.A (inter_polynomial_degree_bounds_2 fiber_card_bound_and_dim_bound linear_relation_at_power_level ceil_t_pow has_relatively_compact_range)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
open ackermann_dominating_class (restrict_field_and_universe)
open fast_growing_bounds_algebraic.B (bounded_monotone_monotonicity_growth_bounds bounded_mul_monotonicity_growth_bounds theorem_height_additivity)
open direct_sum_decomposition.bounded_rational_matrix_shadowing_orbit_matrix_bounds (span_element_scaling relation_implies_opaque_property)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {P κ : Type} {X W Y : Set P} {θ : P → κ → ℂ} {ω δ : ℕ}
theorem separating_extension (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → ∃ Q, complex_structure_matrix univ δ Q ∧ eval (θ p) Q ≠ 0 ∧ ∀ q ∈ W, eval (θ q) Q = 0) :
    definable_set_via_polynomials X θ univ δ W := ⟨{Q | complex_structure_matrix univ δ Q ∧ ∀ q ∈ W, eval (θ q) Q = 0}, fun _ h => h.1, Set.ext fun p =>
  ⟨fun m => ⟨s m, fun _ u => u.2 p m⟩, fun m => by_contra fun n => let ⟨Q, a, b, c⟩ := h p m.1 n; b (m.2 Q ⟨a, c⟩)⟩⟩
theorem box_sum_over_finite_set [Fintype κ] (fx : approximation_growth_bounds.symplectic_structure) {𝒯} (product_height : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) (hX : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) X) (l : Fintype.card κ + 2 ≤ ω)
    (dX : good_triples_height.parametric_algebraic_dependence θ (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) X) ω X) (c : definable_set_via_polynomials X θ univ δ W) (l1 : ω ^ ceil_t_pow (Fintype.card κ) + 1 ≤ δ)
    (choice_q_H_pi_bound : Fintype.card κ + 2 ≤ δ) (s : Y ⊆ W) (t : ∀ z ∈ W, ∃ y ∈ Y, valid_params_probabilistic_independence_bounds (θ y) (θ z)) :
    fast_growing_bounds_algebraic.B.approximation_structure_probabilistic_independence_bounds Y θ (δ ^ ceil_t_pow (Fintype.card κ)) := fun U F Q h q => by
  classical
  obtain ⟨-, shift_two, degree_triple, -⟩ := fx.height_bound_implies_2 _ _ _ (fx.dimension_equals_height _ _ _ _ _ product_height).1
  have param_bound : definable_set_via_polynomials X θ univ δ {z ∈ X | θ z ∈ U} := separating_extension (fun _ u => u.1) fun p u n => by
    obtain ⟨f, f1, f2⟩ := not_forall₂.1 fun v => n ⟨u, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 v⟩
    have ev : ∀ v, eval v (∑ i, C (f fun j => if i = j then 1 else 0) * MvPolynomial.X i) = f v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]; simp [mul_comm]
    exact ⟨_, ⟨⟨1, by omega, IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, (ev _).trans_ne f2,
      fun z v => (ev _).trans ((Submodule.mem_dualAnnihilator f).1 f1 _ v.2)⟩
  have base_exp_two_b_pow_b := inter_polynomial_degree_bounds_2 c param_bound
  have approximation_step_ten : Y ⊆ X := s.trans (v_subset_x (restrict_field_and_universe c))
  refine ((ncard_coe_finset Q).ge.trans (ncard_le_ncard_of_injOn (fun x => {z ∈ X | valid_params_probabilistic_independence_bounds (θ x) (θ z)}) (fun x m => ?_)
    (fun x m x' m' e => (q x m).2.2 x' m' (e.ge ⟨approximation_step_ten (q x' m').1, frac_ring_poly_reflexive _⟩).2) (shift_two _ (restrict_field_and_universe base_exp_two_b_pow_b)).1)).trans
    (fiber_card_bound_and_dim_bound fx product_height (linear_relation_at_power_level fx product_height hX l dX) l1 choice_q_H_pi_bound base_exp_two_b_pow_b).1
  have u := approximation_step_ten (q x m).1
  have o : x ∈ {z ∈ X | valid_params_probabilistic_independence_bounds (θ x) (θ z)} := ⟨u, frac_ring_poly_reflexive _⟩
  have k : ∀ {Z}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) Z → x ∈ Z → {z ∈ X | valid_params_probabilistic_independence_bounds (θ x) (θ z)} ⊆ Z := fun z v w i => (F_equivalence_transfer z u i.1 i.2).2 v
  refine ⟨⟨⟨lead_from_matrix product_height.ne u, ⟨x, o⟩, fun Z Z' z z' v => (v o).imp (k z) (k z')⟩, k (restrict_field_and_universe base_exp_two_b_pow_b) ⟨s (q x m).1, u, (q x m).2.1⟩⟩,
    fun Z z v => ?_⟩
  obtain ⟨_, ⟨y, one_le_y_x, rfl⟩, y2⟩ := (degree_triple ((fun y => {z ∈ X | valid_params_probabilistic_independence_bounds (θ y) (θ z)}) '' {y ∈ (F : Set P) | y ∈ Y})
    ((F.finite_toSet.subset (sep_subset _ _)).image _) (forall_mem_image.2 fun y i => lead_from_matrix product_height.ne (approximation_step_ten i.2))).2 Z z.1 fun w i => by
      obtain ⟨y, one_le_y_x, y2⟩ := t w (z.2 i).1
      obtain ⟨y', a, b, d⟩ := h y one_le_y_x ((F_equivalence_transfer (restrict_field_and_universe param_bound) (approximation_step_ten one_le_y_x) (z.2 i).2.1 y2).1 (z.2 i).2).2
      exact ⟨_, ⟨y', ⟨a, b⟩, rfl⟩, (F_equivalence_transfer (lead_from_matrix product_height.ne (approximation_step_ten b)) (approximation_step_ten one_le_y_x) (z.2 i).2.1 y2).2 ⟨approximation_step_ten one_le_y_x, d⟩⟩
  exact fun w i => (F_equivalence_transfer (lead_from_matrix product_height.ne u) (approximation_step_ten one_le_y_x.2) (y2 i).1 (y2 i).2).2 ((F_equivalence_transfer (lead_from_matrix product_height.ne u) (approximation_step_ten one_le_y_x.2) u (y2 (v o)).2).1 o)
end

theorem scaled_sum_in_span {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {S : Set V} {z : ι → V} {b : ℕ}
    (h : ∀ i, (b.factorial : ℚ) • z i ∈ S) (x : ι → ℚ) : ∑ i, x i • z i ∈ Submodule.span ℚ S := sum_mem fun i _ => by
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero : (b.factorial : ℚ) ≠ 0) (z i)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (h i)))
theorem c_vertex_element {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (φ : vec_2 n ℚ →ₗ[ℚ] V) (x : vec_2 n ℚ) : φ x = ∑ i, x i • φ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  simp only [map_smul]

variable {n g r R N : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲}
theorem has_poly_coeff_bound_one (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (s : good_parameters_condition e R) (l : R.factorial * R ≤ N) : theta_series_lie_algebra.spectral_gap_data (e.lie_subalgebra_from_embedding ⊤).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, rfl⟩ : A ∈ LinearMap.range e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨LinearMap.range e.ρ, by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (e.commutator_x x).2.2 y⟩⟩)).2 (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩) h
  rw [c_vertex_element]
  refine scaled_sum_in_span (b := R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := span_element_scaling fun u : _ × _ => relation_implies_opaque_property bounded_complex_number_property_holds_root_norm_and_integrality (s.2.2.2.2.1 i u.1 u.2)
  refine ⟨(e.lie_subalgebra_from_embedding ⊤).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, trivial, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : matrix_quadratic_form_bounds.omega_is_good (1 : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem top_component_in_algebra (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (li : fast_growing_bounds_algebraic.B.bounded_coefficient_growth) (s : good_parameters_condition e R) : transfer_structure_congruence.bounded_rational_submodule (e.lie_subalgebra_from_embedding ⊤).2 (E 4 R) := by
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
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, -, y, u, rfl⟩
  obtain rfl : y = ∑ i, x i • c i := B.pi_single_one_degree_bound.1 (by
    rw [u, map_sum, c_vertex_element e.ρ x]
    ext p q; simp [hc, theta_series_lie_algebra.submatrix_top_left_sum_type, Matrix.sum_apply])
  rw [show transfer_structure_congruence.probability_x B.e (∑ i, x i • c i) (e.α *ᵥ x) = ∑ i, x i • transfer_structure_congruence.probability_x B.e (c i) (e.α *ᵥ Pi.single i 1) from funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [transfer_structure_congruence.probability_x, mulVec, dotProduct, mul_comm, Pi.single_apply]]
  refine scaled_sum_in_span (b := E 3 R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := span_element_scaling (h i)
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, hc i, rfl⟩), k, funext fun j => (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (approximation_growth_bounds.approximate_function (k := 3) h_block_diag_support (.mul (.le_factorial (.le_of_le_R le_rfl)) (.le_of_le_R le_rfl))))⟩
end diophantine_approximation_bounds_7.approximation_and_span_properties
