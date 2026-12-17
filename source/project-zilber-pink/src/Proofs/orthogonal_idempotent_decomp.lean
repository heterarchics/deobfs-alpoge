import Proofs.eigenprojection_rational_lift

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.auxiliary_structure_parametric_polynomial_construction_3
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.N.special_point_condition Matrix K
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (s : bounded_integral_element_bounded_integrality D R) {w : vec_2 D.n ℝ} {G : sq_matrix D.n ℤ}
include s
open matrix_entrywise_analytic_complex_structure_analytic_matrices.G in
theorem braid_vector (t : auxiliary_element_data D w) (g : multiplicative_submultiplicative R G (N.A.ev w 2)) : ∃ π : Fin 5 → sq_matrix D.n ℚ, (∀ i, neighborhood_structure (A 60 R) (π i)) ∧
    (∀ u, int_to_rat_coe u ∈ N.A.ev w 2 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.matroid_isomorphism D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  obtain ⟨x, -, t, -⟩ := t
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_ack_two s.1
  have : diophantine_approx_class (sc_from_ack_two s.1) D 0 := ⟨s⟩
  have : ∀ i j, sc_reaches_class (sc_from_ack_two s.1) (G i j).natAbs 0 := fun i j => .implies_X (g.1 i j)
  have W : ∀ u, u ∈ p_adic_condition D.L ((2 : ℝ)⁻¹ • w) 1 ↔ u ∈ N.A.ev w 2 := fun u => by
    rw [mem_wt_iff_eigenvalue, N.A.J_mem_ev_J, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, one_smul, inv_smul_eq_iff₀ two_ne_zero]; rfl
  generalize (2 : ℝ)⁻¹ • w = h at t W
  obtain ⟨u, hu⟩ : ∃ u : Fin D.n → vec_2 D.n ℚ, u = fun j i => (G i j : ℚ) := ⟨_, rfl⟩
  have : K.algebraic_element ℚ (sc_from_ack_two s.1) u 9 := ⟨hu ▸ K.cons_bit (sc_from_ack_two s.1) 9⟩
  have u1 : ∀ v, int_matrix_to_real_matrix_quadratic_form_bounds G *ᵥ v = ∑ j, v j • int_to_rat_coe (u j) := fun v => funext fun i => by
    simp [hu, int_matrix_to_real_matrix_quadratic_form_bounds, int_to_rat_coe, mulVec, dotProduct, mul_comm]
  have double_submodule_via_product : ∀ j, int_to_rat_coe (u j) ∈ p_adic_condition D.L h 1 := fun j => (W _).2 ((g.2 _).2 ⟨Pi.single j 1, by simp [u1, Pi.single_apply]⟩)
  have k : ∀ z : Fin D.n × Fin D.n → ℚ, (∀ p : Fin D.n × Fin D.n, (fun q : Fin D.n × Fin D.n => (ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) ⬝ᵥ z +
      u p.1 p.2 = 0) ↔ ∀ j, ad D.L ℚ (u j) *ᵥ ∑ i, ad D.L ℚ (u i) *ᵥ (fun l => z (i, l)) = -u j := fun z => by
    simp only [funext_iff, Prod.forall, mulVec_sum, mulVec_mulVec]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.neg_apply, add_eq_zero_iff_eq_neg]
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  obtain ⟨p, hp, m, -, -, e1⟩ := t.threshold_count
  obtain ⟨v, rfl⟩ := (g.2 p).1 ((W p).1 hp)
  have m1 : ∀ p q : Fin D.n × Fin D.n, vanishing_ideal_cone_geometry (A 28 R) ((ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) := fun p q => property_z_monotone_in_R (sc_from_ack_two s.1) 28
  have double_poly_map : ∀ p : Fin D.n × Fin D.n, vanishing_ideal_cone_geometry (A 28 R) (u p.1 p.2) := fun p => property_z_monotone_in_R (sc_from_ack_two s.1) 28
  obtain ⟨z, integer_matrix_one, total_scale⟩ := unique_solution_bound (gl_scaling_invariance.tower_one_lower_bound (j := 28) s.1) (count_in_set (sc_from_ack_two s.1) _ 28) m1 double_poly_map (z := fun q => φ (2 * v q.1 * m q.2)) ((k _).2 fun j => by
      have a : φ ∘ h = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => φ (2 * v i * m l) := by
        rw [e1, u1, ad_finset_sum, sum_mulVec, Finset.smul_sum]
        refine (map_sum (φ.compLeft _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_smul, ← mulVec_smul, ad_real_commutes_with_coe]
        exact qlinear_map_matrix_vecMul_commute φ _ _
      rw [← a, ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, mem_wt_iff_eigenvalue.1 (double_submodule_via_product j), one_smul]
      exact congrArg _ (funext fun i => LinearMap.congr_fun e _))
  rw [k] at integer_matrix_one
  have : K.algebraic_element ℚ (sc_from_ack_two s.1) z 29 := ⟨fun q => tower_exp_and_integral_bounds.denominator_monotone (total_scale q.1) gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => z (i, l) := ⟨_, rfl⟩
  have : K.algebraic_element ℚ (sc_from_ack_two s.1) X 39 := ⟨hX ▸ K.cons_bit (sc_from_ack_two s.1) 39⟩
  obtain ⟨π, a, b, c⟩ := rational_idempotent_decomposition t (X := X) (by
    rw [hX, show int_to_rat_coe _ = _ from map_sum ((Algebra.linearMap ℚ ℝ).compLeft _) _ _]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, double_submodule_via_product i, _, (ad_real_mulVec_coe _ _).symm⟩) fun y m => by
      obtain ⟨v, rfl⟩ := (g.2 y).1 ((W y).1 m)
      rw [u1, mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, ad_real_mulVec_coe, ad_antisymmetric_simultaneous_diagonalization_lie, hX, integer_matrix_one, neg_neg]
  have : ∀ i, K.algebraic_element ℚ (sc_from_ack_two s.1) (Q_to_B i) 9 := fun i => ⟨by unfold Q_to_B; exact K.cons_bit (sc_from_ack_two s.1) 9⟩
  have d : derivation_eval_structure (A 55 R) fun E : Fin 5 → sq_matrix D.n ℝ => ∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (int_to_rat_coe X) * E i = (Q_to_B i : ℝ) • E i := bounded_equivalence_monotone (sc_from_ack_two s.1) 55
  replace d := ((cardinality_bound_real (gl_scaling_invariance.tower_one_lower_bound s.1) (count_in_set (sc_from_ack_two s.1) _ 55) d ((a _).2 rfl)).2
    (Set.Subsingleton.countable fun _ p _ q => ((a _).1 p).trans ((a _).1 q).symm)).1
  exact ⟨π, fun i p q => proportional_entries_from (d (i, p, q, ())), fun y m => b y ((W _).2 m), c⟩

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.auxiliary_structure_parametric_polynomial_construction_3
