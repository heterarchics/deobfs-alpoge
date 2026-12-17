import Proofs.fixed_set_eigenspace
import Proofs.monic_polynomial_bounds
import Proofs.galois_span_factorization
import Proofs.norm_equivalence_nullstellensatz
import Proofs.group_action_transform
import Proofs.matrix_exponential_convergence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
open MvPolynomial hiding funext
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.galois_descent_framework.K
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R lie_algebra_property_instance lie_instance field_property_instance)
open almost_complex_lattice_automorphic.transfer_structure_congruence (set_antitone_in_M action_inv_right)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property uniformly_expressible_family)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition action_composition_group_action_height_bounds_2)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.galois_descent_framework (fiber_set_bounded_dependence_structure)
open almost_complex_lattice_automorphic.W (embedding_data_automorphic_transfer_framework)
open matrix_quadratic_form_bounds.F (theta_specialization proportional_entries_from affine_substitution)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M w r Δ k : ℕ} {x y : vec_2 D.n ℝ} {V : nat_le_mul_class D.n} {z : vec_2 D.n ℝ → Fin r → ℂ} {f F : vec_2 D.n ℝ → ℂ} {g : sq_matrix D.n ℝ}
  {B : Set (vec_2 D.n ℝ)} {β β' γ : gl_int D.n}

theorem gen_well_defined (h : D.field_data B x) (g : γ ∈ D.tag_of 3) (b : β ∈ D.tag_of 3) (m : multiplicative_action_instance γ x ∈ multiplicative_action_instance β '' B) : multiplicative_action_instance β '' B = multiplicative_action_instance γ '' B := by
  obtain ⟨y, n, e⟩ := m
  rw [← mul_inv_cancel_left β γ, L.action_composition_group_action_height_bounds_2, h.2 _ (mul_mem (inv_mem b) g) (by rwa [action_composition_group_action_height_bounds_2, ← e, action_inv_right])]
theorem fiber_is_closed : IsClosed (D.shifted_set V y) := (lie_algebra_property_instance _ _ _ D.mem).2.2.2.1.inter
  ((real_span_lie V).closed_of_finiteDimensional.preimage (continuous_sub_right y))
theorem zeta_one_nonzero (E : embedding_data_automorphic_transfer_framework D 3 w z Δ) (m : y ∈ D.X) : z y ≠ 0 := fun e => (E.uniform_bound_product_norm y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
theorem uniform_bound_on_scaled_sum (E : embedding_data_automorphic_transfer_framework D 3 w z Δ) (M0 : 0 < M) (h : D.symplectic_change_of_basis M (w * k) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k :=
  let ⟨_, a, b, c⟩ := E.int M k f M0 h
  (monic_homogeneous_norm_bound a fun m => (b m).1).imp fun _ e => ⟨e.1, fun y m => e.2 _ _ (zeta_one_nonzero E m) (c y m)⟩
theorem unit_avoidance_subset (derive_transcendence_axioms_from_chain : almost_complex_lattice_automorphic.F.axiom_compact_finiteness) (h : D.compatible_tau_lie V y) (ge : D.field_data (D.shifted_set V y) x) :
    ∀ᶠ x' in 𝓝 x, x' ∈ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set V y) → x' ∈ D.shifted_set V y := by
  have fin := ((derive_transcendence_axioms_from_chain D V y h).1 _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right
    (lie_algebra_property_instance _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y => IsClosed Y ∧ x ∉ Y)
  filter_upwards [closedBall_mem_nhds x one_pos, (eventually_all_finite fin).2 fun Y m =>
    m.2.1.isOpen_compl.eventually_mem m.2.2] with _ a b ⟨γ, u, x', m, e⟩
  by_contra n
  obtain ⟨U, -, c⟩ := iterated_power_tower_bounded_height_finiteness u h
  refine b (multiplicative_action_instance γ '' D.shifted_set V y) ⟨⟨⟨γ, (((field_property_instance D 3).1 γ).1 u).1, rfl⟩, _, ⟨x', m, e.symm⟩, a, e ▸ scaled_sum_in_lattice u m.1⟩,
    c ▸ fiber_is_closed, fun s => n ?_⟩ ⟨x', m, e.symm⟩
  exact ((gen_well_defined ge (one_mem _) u (by rwa [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one])).trans (L.gl_rep_one _)).le ⟨x', m, e.symm⟩
theorem character_existence_on_fiber (red : self_referential_property) (twist_map : almost_complex_lattice_automorphic.F.axiom_finite_level_set) (box_projection_property : almost_complex_lattice_automorphic.F.local_orbit_stability) (galois_gl_finite_fiber_3 : almost_complex_lattice_automorphic.F.galois_gl_finite_fiber) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (h : D.compatible_tau_lie V y) :
    ∃ j, ∃ χ ∈ F_S_inverse D (D.tag_of 3) j, (∃ x ∈ D.shifted_set V y, χ x ≠ 0) ∧ ∀ x ∈ D.shifted_set V y, χ x ≠ 0 → D.field_data (D.shifted_set V y) x := by
  obtain ⟨y₀, -, ge⟩ := box_projection_property D V y _ h isOpen_univ ⟨y, trivial, element_in_universe_set h.1⟩
  obtain ⟨c, PP, c0, red⟩ := red D
  have fin := (PP.finite_toSet.biUnion fun P _ => twist_map D P c V y c0 h).subset
    (Set.sep_subset _ fun Y => ∃ β ∈ D.tag_of 3, Y = multiplicative_action_instance β '' D.shifted_set V y)
  obtain ⟨j, χ, a, b, e⟩ := exists_close_index (to_onnf_abbrev D (D.tag_of 3)) (y := y₀) (((fin.prod fin).subset (Set.sep_subset _ fun p => p.1 ≠ p.2 ∧
      (p.1 ∩ p.2).Nonempty)).image fun p => jet_universe_contains_special_set (D.tag_of 3) (p.1 ∩ p.2)) (by
    rintro _ ⟨⟨_, _⟩, ⟨⟨⟨-, β, u, rfl⟩, -, β', u', rfl⟩, ne, x, m, m'⟩, rfl⟩
    have n : y₀ ∉ jet_universe_contains_special_set (D.tag_of 3) (multiplicative_action_instance β '' D.shifted_set V y ∩ multiplicative_action_instance β' '' D.shifted_set V y) := fun ⟨γ, v, x', s, e⟩ => ne
      ((gen_well_defined ge (inv_mem v) u (by rw [e, action_inv_right]; exact s.1)).trans
        (gen_well_defined ge (inv_mem v) u' (by rw [e, action_inv_right]; exact s.2)).symm)
    obtain ⟨U, a, e⟩ := iterated_power_tower_bounded_height_finiteness u h
    obtain ⟨U', a', e'⟩ := iterated_power_tower_bounded_height_finiteness u' h
    dsimp only at m m' ⊢
    rw [e] at m
    rw [e'] at m'
    rw [e, e', ← bounded_lattice_approximation.equivalence_of_members m.2, ← bounded_lattice_approximation.equivalence_of_members m'.2, show D.shifted_set U x ∩ D.shifted_set U' x = D.shifted_set (U ⊓ U') x from Set.ext fun s => by
      simp only [data_bundle_almost_complex_lattice_automorphic.shifted_set, L.real_span_inf, Set.mem_inter_iff, Set.mem_setOf_eq, Submodule.mem_inf]; tauto] at n ⊢
    exact exists_function_vanishing_on_support mul_e2_eq_self al three_pos dvd_rfl (L.inter_simultaneous_diagonalization_lie ((galois_gl_finite_fiber_3 D _ _ a).1 x m).1 ((galois_gl_finite_fiber_3 D _ _ a').1 x m').1) ge.1.1 n)
  refine ⟨j, χ, a, ⟨y₀, ge.1, e⟩, fun x m n => ⟨m, fun γ u s => by_contra fun ne => n (b x ?_)⟩⟩
  obtain ⟨β, v, P, p, q⟩ := red x m.1
  have k : ∀ β' ∈ D.tag_of 3, multiplicative_action_instance β x ∈ multiplicative_action_instance β' '' D.shifted_set V y → multiplicative_action_instance β' '' D.shifted_set V y ∈ {Y ∈ ⋃ P ∈ (PP : Set (gl_int D.n)),
      D.orbit_intersect_set (D.shifted_set V y) {x | D.approximable_by_witness P c x} | ∃ β ∈ D.tag_of 3, Y = multiplicative_action_instance β '' D.shifted_set V y} := fun β' v' t =>
    ⟨Set.mem_biUnion p ⟨⟨β', (((field_property_instance D 3).1 β').1 v').1, rfl⟩, _, t, q⟩, β', v', rfl⟩
  have t : multiplicative_action_instance β x ∈ multiplicative_action_instance (β * γ⁻¹) '' D.shifted_set V y := ⟨_, s, by rw [action_composition_group_action_height_bounds_2, action_inv_right]⟩
  refine ⟨_, ⟨(_, _), ⟨⟨k β v ⟨x, m, rfl⟩, k _ (mul_mem v (inv_mem u)) t⟩, fun e => ne ?_, _, ⟨x, m, rfl⟩, t⟩, rfl⟩,
    β⁻¹, inv_mem v, _, ⟨⟨x, m, rfl⟩, t⟩, (action_inv_right β x).symm⟩
  have : multiplicative_action_instance (γ * β⁻¹) '' (multiplicative_action_instance β '' D.shifted_set V y) = multiplicative_action_instance (γ * β⁻¹) '' (multiplicative_action_instance (β * γ⁻¹) '' D.shifted_set V y) := congrArg _ e
  rwa [← L.action_composition_group_action_height_bounds_2, ← L.action_composition_group_action_height_bounds_2, inv_mul_cancel_right, show γ * β⁻¹ * (β * γ⁻¹) = 1 by group, L.gl_rep_one] at this

theorem uniform_norm_bound_on_set (cn : image_density_property) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family) (c : chart_data_structure D) (E : embedding_data_automorphic_transfer_framework D 3 w z Δ) (M0 : 0 < M) (a : D.cone_data_approximation_admissibility) (submonoid_element_is_nonsingular : uniformly_expressible_family D g)
    (fx : ∀ j, g *ᵥ int_to_rat_coe (cast_vec_int_to_rat (a.N j)) = int_to_rat_coe (cast_vec_int_to_rat (a.N j))) {k' f'} (kappa_injective : 0 < k') (h' : D.symplectic_change_of_basis M k' f') (lo : matrix_entrywise_analytic_complex_structure_analytic_matrices.main_arithmetic_geometry_results a k' f')
    (h : D.symplectic_change_of_basis M (w * k) f) : ∃ C : ℝ, ∀ x ∈ a.set, ‖fiber_set_bounded_dependence_structure D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k := by
  have large_bound_formula := a.annihilator_is_zero.1.image (continuous_const.matrix_mulVec continuous_id : Continuous (g *ᵥ ·))
  have kX : (g *ᵥ ·) '' a.K ⊆ D.X := Set.image_subset_iff.2 fun x m => submonoid_element_is_nonsingular.2 x (a.annihilator_is_zero.2 m)
  obtain ⟨η, eta_pos, O, -, eval_bound, -, ext⟩ := block_embed D M a _ M0 large_bound_formula kX
  obtain ⟨Θ, analytic, e, -⟩ := ext _ f h
  obtain ⟨C₁, h1⟩ := ((isCompact_closedBall 0 1).prod (large_bound_formula.image_of_continuousOn (((L.arc_relation_property_instance D).1 _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).1.mono kX))
    ).exists_bound_of_continuousOn (analytic.continuousOn.mono (Set.prod_mono (closedBall_subset_ball
      (Real.one_lt_exp_iff.2 (by positivity))) eval_bound))
  obtain ⟨C₂, h2⟩ := a.annihilator_is_zero.1.exists_bound_of_continuousOn (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_implies_continuous_galois_analytic_approximation c (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn (g.map ofReal)).1).mono
    a.annihilator_is_zero.2).inv₀ fun x m => (cocycle_property cn submonoid_element_is_nonsingular (a.annihilator_is_zero.2 m)).1)
  obtain ⟨C₃, abs_le_one_cases, h3⟩ := uniform_bound_on_scaled_sum E M0 (mul_comm k' w ▸ power_of_bounded_function_q_submodule_and_formal_series h' w)
  obtain ⟨ε, ε0, lo⟩ := lo
  refine ⟨C₁ * (C₂ ^ (w * k) * (C₃ / ε ^ w + 1) ^ k), ?_⟩
  rintro x ⟨t, t0, x₀, m, tr⟩
  have m0 := a.annihilator_is_zero.2 m
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  have a_E_j_commute := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_is_unit L.eventual_algebraicity_holds a fun j => I * t j
  have aG := Z.ultraproduct_germs_and_hyperfilter.map_ofReal_preserves submonoid_element_is_nonsingular.1
  have cm : g.map ofReal * D.e2 (a.cone_vector fun j => I * t j) = D.e2 (a.cone_vector fun j => I * t j) * g.map ofReal := by
    have := Z.ultraproduct_germs_and_hyperfilter.e2_conjugation_identity aG (mul_nonsing_inv _ aG.1) (a.cone_vector fun j => I * t j)
    rw [show g.map ofReal *ᵥ a.cone_vector (fun j => I * t j) = a.cone_vector fun j => I * t j by
      rw [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, show (fun i => (a.N j i : ℂ)) = unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat (a.N j))) from funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat],
        ← L.mat_vec_mul_commutes_real_embedding, fx]] at this
    exact (nonsing_inv_mul_cancel_right _ _ aG.1).symm.trans (congrArg (· * _) ((mul_assoc _ _ _).trans this.symm))
  have t1 := (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.hom_composition_action L.eventual_algebraicity_holds m0 a_E_j_commute tr aG).1 (Z.ultraproduct_germs_and_hyperfilter.map_ofReal_preserves_action submonoid_element_is_nonsingular tr.1)
  have delta_x_expansion_sum := ((cn D).1 _ a_E_j_commute _ m0 _ tr).2.1 (g.map ofReal)
  rw [cm] at t1 delta_x_expansion_sum
  rw [(cocycle_property cn submonoid_element_is_nonsingular m0).2] at delta_x_expansion_sum
  have e1 := e _ (submonoid_element_is_nonsingular.2 _ m0) (eval_bound ⟨_, ⟨x₀, m, rfl⟩, rfl⟩) _ _ (fun j => (neg_lt_zero.2 eta_pos).trans_le (im j))
    ((matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.hom_composition_action L.eventual_algebraicity_holds m0 aG (Z.ultraproduct_germs_and_hyperfilter.map_ofReal_preserves_action submonoid_element_is_nonsingular m0) a_E_j_commute).2 t1)
  have bound_iterated := h1 (fun j => matrix_quadratic_form_bounds.ex (I * t j / (2 * M)), D.co D.y₀ (g *ᵥ x₀)) ⟨mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (Z.covering_condition_weight_decomposition_proximity.complex_exponential_norm_formula M (t j)).trans_le (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by have := t0 j; positivity)))), _, ⟨x₀, m, rfl⟩, rfl⟩
  have card_le_two_pow_T := (pow_le_pow_left₀ (by positivity) (lo x₀ m _ x im tr) w).trans ((norm_pow _ _).ge.trans (h3 x tr.1))
  have block_matrix_assembly : ‖D.twisted_determinant (D.e2 (a.cone_vector fun j => I * t j)) x₀‖ ^ w ≤ (C₃ / ε ^ w + 1) * ‖z x‖ := by
    have p : 0 ≤ C₃ / ε ^ w := by positivity
    refine le_of_pow_le_pow_left₀ kappa_injective.ne' (by positivity) ?_
    rw [mul_pow, ← le_div_iff₀' (by positivity), pow_right_comm, mul_div_right_comm] at card_le_two_pow_T
    rw [mul_pow]
    exact card_le_two_pow_T.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_left p) kappa_injective.ne')) (by positivity))
  unfold fiber_set_bounded_dependence_structure
  rw [← e1, mul_div_assoc, ← div_pow, (div_eq_div_iff (cocycle_property cn submonoid_element_is_nonsingular tr.1).1 (cocycle_property cn submonoid_element_is_nonsingular m0).1).2 (delta_x_expansion_sum.trans (mul_comm _ _)),
    div_eq_inv_mul, norm_mul, norm_pow, norm_mul, mul_pow, mul_assoc, mul_assoc, ← mul_pow (C₃ / ε ^ w + 1), pow_mul ‖D.twisted_determinant _ x₀‖]
  exact mul_le_mul bound_iterated (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h2 x₀ m) _) (pow_le_pow_left₀ (by positivity) block_matrix_assembly k)
    (by positivity) (pow_nonneg ((norm_nonneg _).trans (h2 x₀ m)) _)) (by positivity) ((norm_nonneg _).trans bound_iterated)

def presentation_data_closed_sub_lattice_presentation (M w k : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ) (B : Set (vec_2 D.n ℝ)) (F : vec_2 D.n ℝ → ℂ) : Prop := F ∈ D.tempered_analytic_functions ∧
  (∀ γ ∈ D.tag_of M, multiplicative_action_instance γ '' B = B → ∀ y ∈ D.X, F (multiplicative_action_instance γ y) = D.twisted_determinant (γ.1.map Int.cast) y ^ (w * k) * F y) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, D.field_data B x → ‖F x‖ ≤ C * ‖z x‖ ^ k
theorem product_sum_eval (cn : image_density_property) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family) (wronskian_growth_bound : matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.finite_cover_property_analytic_inverse_branch) (trace_zero_sl2_subalgebra : matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic) (c : chart_data_structure D) (E : embedding_data_automorphic_transfer_framework D 3 w z Δ) (M0 : 0 < M) (block_matrix_type : 3 ∣ M)
    (n : D.compatible_tau_lie V y) (submonoid_element_is_nonsingular : uniformly_expressible_family D g) (fx : ∀ v ∈ real_span_lie V, g *ᵥ v = v)
    (cm : ∀ γ ∈ D.tag_of 3, multiplicative_action_instance γ '' D.shifted_set V y = D.shifted_set V y → g * gl_int_to_matrix_R ℝ γ = gl_int_to_matrix_R ℝ γ * g) (h : D.symplectic_change_of_basis M (w * k) f) :
    presentation_data_closed_sub_lattice_presentation M w k z (D.shifted_set V y) (fiber_set_bounded_dependence_structure D g (w * k) f) := by
  have law := fun γ (u : γ ∈ D.tag_of M) s x (m : x ∈ D.X) => transform_function_equivariance cn submonoid_element_is_nonsingular submonoid_element_is_nonsingular u (cm γ (set_antitone_in_M block_matrix_type u) s) (h.2 γ u) m
  obtain ⟨𝒞, fin, block_to_move_alt, lo⟩ := wronskian_growth_bound D M V y M0 n
  choose! C hC using fun a (m : a ∈ 𝒞) => show ∃ C : ℝ, ∀ x ∈ a.set, ‖fiber_set_bounded_dependence_structure D g (w * k) f x‖ ≤ C * ‖z x‖ ^ k from
    let ⟨_, b, _, _, kappa_injective, h', l⟩ := lo a m; uniform_norm_bound_on_set cn block_embed c E M0 a submonoid_element_is_nonsingular (fun j => fx _ (L.coe_mem_real_span (b j))) kappa_injective h' l h
  obtain ⟨C₀, h0⟩ := (fin.image C).bddAbove
  refine ⟨preserves_function_space cn lie_algebra_property_instance lie_instance c submonoid_element_is_nonsingular h.1, law, max C₀ 0, le_max_right _ _, fun x ge => ?_⟩
  obtain ⟨γ, u, a, m, s⟩ := block_to_move_alt x ge.1
  have b := (hC a m _ s).trans (mul_le_mul_of_nonneg_right ((h0 ⟨a, m, rfl⟩).trans (le_max_left _ 0)) (by positivity))
  obtain ⟨t, -, x₀, m0, tr⟩ := s
  obtain ⟨_, _, -, -, trace_zero_sl2_subalgebra, -⟩ := trace_zero_sl2_subalgebra D a V y n (lo a m).2.1
  rw [law γ u (ge.2 γ (set_antitone_in_M block_matrix_type u) (trace_zero_sl2_subalgebra _ _ _ ((lo a m).1 m0) tr)) x ge.1.1, show z (multiplicative_action_instance γ x) = D.twisted_determinant (γ.1.map Int.cast) x ^ w • z x from
    funext fun i => (E.theta_specialization i).2 γ (set_antitone_in_M block_matrix_type u) x ge.1.1, norm_mul, norm_smul, mul_pow, pow_mul, norm_pow, mul_left_comm] at b
  exact le_of_mul_le_mul_left b (pow_pos (norm_pos_iff.2 (pow_ne_zero _
    (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (((field_property_instance D M).1 γ).1 u).1 ge.1.1).1)) k)

theorem rational_integral_if_all_padic_norms_bounded (product_height : group_action_analytic_solution.m_property) (p_lifts_to_ring : Z.strong_lift_property) (ry : Z.rational_function_representation_zariski_closure_and_analytic_foundations) (ib : Z.integral_dependence_bounded_ratio) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (derive_transcendence_axioms_from_chain : almost_complex_lattice_automorphic.F.axiom_compact_finiteness)
    (c : chart_data_structure D) (E : embedding_data_automorphic_transfer_framework D 3 w z Δ) (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (n : D.compatible_tau_lie V y) (ir : integral_domain_on_Z (F_S_inverse D (D.tag_of M)) (D.shifted_set V y)) {j χ y₀}
    (c1 : χ ∈ F_S_inverse D (D.tag_of M) j) (y0_in_domain_X : y₀ ∈ D.shifted_set V y) (c2 : χ y₀ ≠ 0) (abs_le_one_cases : ∀ x ∈ D.shifted_set V y, χ x ≠ 0 → D.field_data (D.shifted_set V y) x)
    (h : presentation_data_closed_sub_lattice_presentation M w k z (D.shifted_set V y) F) : ∃ j, ∃ H ∈ F_S_inverse D (D.tag_of M) j, ∃ G ∈ F_S_inverse D (D.tag_of M) (j + w * k), (∃ x ∈ D.shifted_set V y, H x ≠ 0) ∧
      ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ x ∈ D.shifted_set V y, H x ≠ 0 → G x = F x * H x ∧
        ∀ t : ℂ, P.eval₂ (eval (t • z x)) (t ^ k * F x) = 0 := by
  obtain ⟨_, θ, 𝒯, b⟩ := mul_e2_eq_self D M M0 block_matrix_type
  obtain ⟨K, G⟩ := existence_of_k_zero_for_base b
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.product_height.2.1.ne'
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D c
  obtain ⟨hF, law, C, C0, extract_witness_from_existential_bounded_field_degree_framework⟩ := h
  have left_gap_positive_part_langlands_T_sequence_bounds : D.shifted_set V y ⊆ D.X := fun _ a => a.1
  have lc := fun x => unit_avoidance_subset (x := x) derive_transcendence_axioms_from_chain n
  have e2_matrix_product := (al D M _ θ 𝒯 M0 block_matrix_type b V y n).1
  generalize D.shifted_set V y = B at *
  have vector_x : ∀ i, (z · i) ∈ F_S_inverse D (D.tag_of M) w := fun i => subset_reverses_with_subgroup_order (set_antitone_in_M block_matrix_type) (E.theta_specialization i)
  have list_to_fin_function := G.product_height.2.2
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 (b.model.ne _ (left_gap_positive_part_langlands_T_sequence_bounds y0_in_domain_X))
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (zeta_one_nonzero E (left_gap_positive_part_langlands_T_sequence_bounds y0_in_domain_X))
  obtain ⟨T, hT, shift_two⟩ := b.model.Z_F_family _ (left_gap_positive_part_langlands_T_sequence_bounds y0_in_domain_X)
  obtain ⟨⟨pr, hz, -⟩, matrix_left_inverse⟩ := ((matrix_left_inverse _ _ _ θ 𝒯 b.model).2 c₀).imp (fun a => a _ e2_matrix_product ⟨y₀, element_in_closure y0_in_domain_X, n0⟩) fun a =>
    (a (affine_substitution θ c₀ (jet_universe_contains_special_set (D.tag_of M) B)) (vanishingIdeal_anti_mono (Set.image_mono fun x m => ⟨(separation_property_iff.1 e2_matrix_product.1).1 m.1, m.2⟩))).1
  rw [hz] at matrix_left_inverse
  have zeta_eval_triple : ∀ x ∈ B, θ x c₀ ≠ 0 → proportional_entries_from θ c₀ x ∈ zeroLocus ℂ (affine_substitution θ c₀ (jet_universe_contains_special_set (D.tag_of M) B)) := fun x m a p q =>
    q _ ⟨x, ⟨element_in_closure m, a⟩, rfl⟩
  have toP : ∀ j, ∀ f ∈ F_S_inverse D (D.tag_of M) ((K + 1) * j), ∃ p : MvPolynomial _ ℂ, p.IsHomogeneous j ∧
      ∀ x ∈ D.X, eval (proportional_entries_from θ c₀ x) p = (θ x c₀)⁻¹ ^ j * f x := fun j f a =>
    (G.full j f a).imp fun p q => ⟨q.1, fun x m => by rw [inverse_smul, homogeneous_eval_scalar_mul q.1, q.2 x m]⟩
  obtain ⟨p, -, hp⟩ := toP j _ (mul_comm j (K + 1) ▸ nat_poly_bound_growth_bound_predicates G.to_onnf_abbrev c1 (K + 1))
  choose A a1 a2 using fun i => toP w _ (mul G.to_onnf_abbrev (nat_poly_bound_growth_bound_predicates G.to_onnf_abbrev (vector_x i₀) K) (vector_x i) (by ring))
  obtain ⟨l, hl⟩ : ∃ l : vec_2 D.n ℝ → ℂ, ∀ x, l x = (θ x c₀)⁻¹ ^ w * z x i₀ ^ K := ⟨_, fun _ => rfl⟩
  replace a2 : ∀ x ∈ D.X, (fun i => eval (proportional_entries_from θ c₀ x) (A i)) = l x • z x := fun x m => funext fun i => by
    rw [a2 i x m, ← mul_assoc, ← hl]; rfl
  have special_mu_set : ∀ u ∈ zeroLocus ℂ (affine_substitution θ c₀ (jet_universe_contains_special_set (D.tag_of M) B)), eval u (p * ∏ i ∈ T, MvPolynomial.X i) ≠ 0 →
      ∃ x, D.field_data B x ∧ θ x c₀ ≠ 0 ∧ proportional_entries_from θ c₀ x = u := fun u m a => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at a
    obtain ⟨_, ⟨γ, v, x, s, rfl⟩, e, rfl⟩ := matrix_left_inverse u m ⟨T, hT, a.2⟩
    have q := theta_proportional_under_action b v (left_gap_positive_part_langlands_T_sequence_bounds s)
    rw [theta_ratio_equality q, hp x (left_gap_positive_part_langlands_T_sequence_bounds s)] at a
    exact ⟨x, abs_le_one_cases x s (ne_zero_pow K.succ_ne_zero (right_ne_zero_of_mul a.1)), (nonzero_equivalence q c₀).1 e, (theta_ratio_equality q).symm⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → ℂ, ∀ x, D.field_data B x → θ x c₀ ≠ 0 → ∀ x' ∈ B, θ x' c₀ ≠ 0 → proportional_entries_from θ c₀ x' = proportional_entries_from θ c₀ x →
      Φ (proportional_entries_from θ c₀ x) = l x' ^ k * F x' := by
    choose! σ s1 s2 cancellation_mod_three using fun u (h : ∃ x, D.field_data B x ∧ θ x c₀ ≠ 0 ∧ proportional_entries_from θ c₀ x = u) => h
    refine ⟨fun u => l (σ u) ^ k * F (σ u), fun x a a' x' m m' e => ?_⟩
    have t1 := s1 _ ⟨x, a, a', rfl⟩
    obtain ⟨γ, v, rfl⟩ := (b.sep _ (left_gap_positive_part_langlands_T_sequence_bounds t1.1) _ (left_gap_positive_part_langlands_T_sequence_bounds m)).1 (rel_from_commuting_products (s2 _ ⟨x, a, a', rfl⟩) m'
      (congrFun (e.trans (cancellation_mod_three _ ⟨x, a, a', rfl⟩).symm)))
    beta_reduce
    generalize σ (proportional_entries_from θ c₀ x) = s at *
    have e1 : θ (multiplicative_action_instance γ s) c₀ = _ * θ s c₀ := (list_to_fin_function c₀).2 γ v s (left_gap_positive_part_langlands_T_sequence_bounds t1.1)
    have e2 : z (multiplicative_action_instance γ s) i₀ = _ * z s i₀ := (vector_x i₀).2 γ v s (left_gap_positive_part_langlands_T_sequence_bounds t1.1)
    have eisenstein_lambert_series := ne_zero_pow K.succ_ne_zero (left_ne_zero_of_mul (e1.symm.trans_ne m'))
    rw [law γ v (t1.2 γ (set_antitone_in_M block_matrix_type v) m) s (left_gap_positive_part_langlands_T_sequence_bounds t1.1), ← mul_assoc, pow_mul, ← mul_pow, hl, hl, e1, e2]
    generalize D.twisted_determinant (γ.1.map Int.cast) s = J at eisenstein_lambert_series
    congr 2
    rw [mul_inv, mul_pow, mul_pow, inv_pow (J ^ (K + 1)), pow_right_comm J (K + 1), pow_succ (J ^ w)]
    have := pow_ne_zero w eisenstein_lambert_series
    generalize J ^ w = J' at this
    field_simp
  have compact_uniform_bound_adjoint_nilpotent_bilinear : ∀ x, D.field_data B x → θ x c₀ ≠ 0 → ‖Φ (proportional_entries_from θ c₀ x)‖ ≤ C * ‖fun i => eval (proportional_entries_from θ c₀ x) (A i)‖ ^ k := fun x a a' => by
    rw [hΦ x a a' x a.1 a' rfl, a2 x (left_gap_positive_part_langlands_T_sequence_bounds a.1), norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (extract_witness_from_existential_bounded_field_degree_framework x a) (by positivity)
  obtain ⟨C', hC'⟩ := homogeneous_polynomial_norm_bound a1
  obtain ⟨α, β, h_beta_3, hβ⟩ := ry _ _ (p * ∏ i ∈ T, MvPolynomial.X i) Φ (w * k) (C * C' ^ k) pr (fun q => by
      have : eval (proportional_entries_from θ c₀ y₀) (p * ∏ i ∈ T, MvPolynomial.X i) = 0 := zeta_eval_triple y₀ y0_in_domain_X n0 _ q
      simp only [map_mul, map_prod, eval_X, hp _ (left_gap_positive_part_langlands_T_sequence_bounds y0_in_domain_X)] at this
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero n0)) (pow_ne_zero _ c2)) (Finset.prod_ne_zero_iff.2 fun i s =>
        div_ne_zero (Finset.prod_ne_zero_iff.1 shift_two i s) n0) this) fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := special_mu_set u m a
    refine ⟨(compact_uniform_bound_adjoint_nilpotent_bilinear x s1 s2).trans (by
      rw [mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC' _) k) C0), ?_⟩
    obtain ⟨v, mv, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x (left_gap_positive_part_langlands_T_sequence_bounds s1.1)).1, (c.bij.2 x (left_gap_positive_part_langlands_T_sequence_bounds s1.1)).2.1⟩
    obtain ⟨ψ, p1, p2, two_pow_le_ack_three⟩ := p_lifts_to_ring D M _ θ 𝒯 M0 block_matrix_type b c c₀ v mv s2
    have analytic := fun f (o : D.smooth_decay_condition f) => (jet_implies f).1 o v mv
    have t := p1.continuousAt.tendsto
    rw [p2.self_of_nhds] at t
    refine ⟨fun u => l (c.pt (ψ u)) ^ k * F (c.pt (ψ u)), AnalyticAt.comp_of_eq (g := fun v => l (c.pt v) ^ k * F (c.pt v))
      (by simp only [hl]; exact (((((analytic _ (list_to_fin_function c₀).1.1).inv s2).pow w).mul ((analytic _ (vector_x i₀).1.1).pow K)).pow k).mul (analytic _ hF.1))
      p1 p2.self_of_nhds, ?_⟩
    filter_upwards [two_pow_le_ack_three, (continuous_eval _).continuousAt.eventually_ne a, t.eventually (c.op.1.eventually_mem mv),
      t.eventually ((analytic _ (list_to_fin_function c₀).1.1).continuousAt.eventually_ne s2),
      ((c.analytic.1 v mv).continuousAt.tendsto.comp t).eventually (lc _ s1)] with u q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure pointwise_has_witness
    obtain ⟨x, r1, r2, rfl⟩ := special_mu_set u pointwise_has_witness pm_identity
    have e := q_bracket_bound ⟨x, left_gap_positive_part_langlands_T_sequence_bounds r1.1, r2, rfl⟩
    obtain ⟨γ, o, e'⟩ := (b.sep _ (left_gap_positive_part_langlands_T_sequence_bounds r1.1) _ (c.bij.1 _ ev_negation_identity).1).1 (rel_from_commuting_products r2 four_arg_typed_product (congrFun e))
    exact hΦ x r1 r2 _ (field_extension_rational_function_closure ⟨γ, set_antitone_in_M block_matrix_type o, x, r1.1, e'⟩) four_arg_typed_product e
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := valuation_implies (a := α) (k := k) ib pr h_beta_3 A C0 fun u m a => by
    obtain ⟨x, s1, s2, rfl⟩ := special_mu_set u m (hβ u m a).1
    exact (hβ _ m a).2 ▸ compact_uniform_bound_adjoint_nilpotent_bilinear x s1 s2
  obtain ⟨transfer_property_hensel_lift_isometry_admissibility, fa, bound_iterated, k_leq_R_bound⟩ := filter_eval_clear_denominator G.to_onnf_abbrev list_to_fin_function c₀ α
  obtain ⟨sc_reaches_class, fb, card_le_two_pow_T, block_matrix_assembly⟩ := filter_eval_clear_denominator G.to_onnf_abbrev list_to_fin_function c₀ β
  have hH := mul G.to_onnf_abbrev (nat_poly_bound_growth_bound_predicates G.to_onnf_abbrev (list_to_fin_function c₀) (transfer_property_hensel_lift_isometry_admissibility + 1)) (nat_poly_bound_growth_bound_predicates G.to_onnf_abbrev (vector_x i₀) (K * k + 1)) rfl
  refine ⟨_, _, mul G.to_onnf_abbrev card_le_two_pow_T hH rfl, _, mul G.to_onnf_abbrev bound_iterated (mul G.to_onnf_abbrev (nat_poly_bound_growth_bound_predicates G.to_onnf_abbrev (list_to_fin_function c₀) (sc_reaches_class + 1 + w * k)) (vector_x i₀) rfl) (by ring),
    by_contra fun s => (ir.2 _ _ _ card_le_two_pow_T _ hH fun x m => by_contra fun e => s ⟨x, m, e⟩).elim (fun e => h_beta_3 ?_)
      fun e => mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ n1) (e y₀ y0_in_domain_X), Q, q_bracket_bound, fun x m a => ?_⟩
  · rintro _ ⟨x, ⟨m, a⟩, rfl⟩
    exact (mul_eq_zero.1 ((block_matrix_assembly x a).symm.trans (vanishing_extends_to_saturation card_le_two_pow_T left_gap_positive_part_langlands_T_sequence_bounds e x m))).resolve_left (pow_ne_zero _ a)
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := (mul_ne_zero_iff.1 a).imp_right mul_ne_zero_iff.1
  replace one_le_two_pow_nat := ne_zero_pow (Nat.succ_ne_zero _) one_le_two_pow_nat
  replace positive_definite_preserved_by := ne_zero_pow (Nat.succ_ne_zero _) positive_definite_preserved_by
  replace one_le_I_one := right_ne_zero_of_mul ((block_matrix_assembly x one_le_two_pow_nat).symm.trans_ne one_le_I_one)
  obtain ⟨height_zero_real, e⟩ := hβ _ (zeta_eval_triple x m one_le_two_pow_nat) one_le_I_one
  obtain ⟨x', r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := special_mu_set _ (zeta_eval_triple x m one_le_two_pow_nat) height_zero_real
  replace e := ((hΦ x' r1 r2 x m one_le_two_pow_nat minimum_exponential_sum_implies_zero_derivative.symm).symm.trans (congrArg Φ minimum_exponential_sum_implies_zero_derivative)).trans e
  have p_adic_prime_nonzero : l x ≠ 0 := (hl x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero one_le_two_pow_nat)) (pow_ne_zero _ positive_definite_preserved_by))
  refine ⟨?_, fun t => ?_⟩
  · beta_reduce
    rw [k_leq_R_bound x one_le_two_pow_nat, block_matrix_assembly x one_le_two_pow_nat, ← (eq_div_iff one_le_I_one).1 e, hl, mul_pow, ← pow_mul, ← pow_mul, inv_pow, pow_add _ _ (w * k)]
    have := pow_ne_zero (w * k) one_le_two_pow_nat
    generalize θ x c₀ ^ (w * k) = s at this
    field_simp
    ring
  · have := pm_identity _ (zeta_eval_triple x m one_le_two_pow_nat) one_le_I_one (t / l x)
    rwa [← e, a2 x (left_gap_positive_part_langlands_T_sequence_bounds m), smul_smul, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ p_adic_prime_nonzero] at this

theorem trace_nonneg_from_posdef (cn : image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (product_height : group_action_analytic_solution.m_property) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family) (wronskian_growth_bound : matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.finite_cover_property_analytic_inverse_branch) (trace_zero_sl2_subalgebra : matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic) (red : self_referential_property) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms)
    (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : almost_complex_lattice_automorphic.F.galois_gl_finite_fiber) (field_descent_valuation_3 : almost_complex_lattice_automorphic.F.field_descent_valuation) (c2 : almost_complex_lattice_automorphic.F.main_rank_bound) (twist_map : almost_complex_lattice_automorphic.F.axiom_finite_level_set) (derive_transcendence_axioms_from_chain : almost_complex_lattice_automorphic.F.axiom_compact_finiteness) (box_projection_property : almost_complex_lattice_automorphic.F.local_orbit_stability) (ex : transfer_structure_congruence.orbit_characterization_via_exponential) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy)
    (p_lifts_to_ring : Z.strong_lift_property) (ry : Z.rational_function_representation_zariski_closure_and_analytic_foundations) (ib : Z.integral_dependence_bounded_ratio) (dg : cocycle_vanishing) (ind : interpolation_property) : local_contractibility := by
  intro D w r z Δ M V y y₁ d E M0 block_matrix_type n m dl
  classical
  obtain ⟨c, -⟩ := ch D
  have z0 : ∀ Y ∈ real_span_lie (D.exists_commute V), ∀ v ∈ real_span_lie V, ad D.L ℝ Y *ᵥ v = 0 := fun Y a v b => by
    rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, L.mem_span_iff_ad_zero.1 a v b, neg_zero]
  have e0 : ∀ v ∈ real_span_lie V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v := fun v b => sub_eq_zero.1 (by
    rw [← sub_mulVec, ← L.ad_subtractive_simultaneous_diagonalization_lie, z0 _ m.2 v b])
  have n1 : D.compatible_tau_lie V y₁ := ⟨m.1, n.2.1, fun x a => by rw [e0 _ (L.coe_mem_real_span a)]; exact n.2.2 x a⟩
  have kappa_injective : ∀ {y y₁}, D.compatible_tau_lie V y → (∀ v ∈ real_span_lie V, ad D.L ℝ y₁ *ᵥ v = ad D.L ℝ y *ᵥ v) → real_span_lie V ⊓ D.pp y ≤ real_span_lie V ⊓ D.pp y₁ :=
    fun n e v a => ⟨a.1, neg_mem_iff.1 ⟨_, (e _ (L.ad_real_span_closure n.2.2 v a.1)).trans (L.ad_y_squared_neg_one n.1 a.2)⟩⟩
  have em : D.product_height V y = D.product_height V y₁ := by rw [data_bundle_almost_complex_lattice_automorphic.product_height, data_bundle_almost_complex_lattice_automorphic.product_height, (kappa_injective n e0).antisymm (kappa_injective n1 fun v b => (e0 v b).symm)]
  obtain ⟨Y, eigenvalue_condition_pullback, homogeneous_valuation_norm_bounds⟩ := (ex D _ y₁ ((galois_gl_finite_fiber_3 D _ y (le_H_plus_one_times_pi D V y n).2.2.2.1).1 y₁ m).1 y).1 ⟨n.1, by
    rw [← neg_sub]; exact neg_mem m.2⟩
  have submonoid_element_is_nonsingular : uniformly_expressible_family D (NormedSpace.exp (ad D.L ℝ Y)) := L.exp_ad_preserves_data_structure D Y
  have fx : ∀ v ∈ real_span_lie V, NormedSpace.exp (ad D.L ℝ Y) *ᵥ v = v := fun v b => by
    rw [(N.matrix_exponential_convergence.matrix_exp_properties_hold.1 _ _).1 0 v ((z0 Y eigenvalue_condition_pullback v b).trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  have cm : ∀ γ ∈ D.tag_of 3, multiplicative_action_instance γ '' D.shifted_set V y₁ = D.shifted_set V y₁ →
      NormedSpace.exp (ad D.L ℝ Y) * gl_int_to_matrix_R ℝ γ = gl_int_to_matrix_R ℝ γ * NormedSpace.exp (ad D.L ℝ Y) := fun γ u s => by
    obtain ⟨V₀, le, t, e⟩ := (field_descent_valuation_3 D V y₁).1 n1
    have a := L.ad_int_equivariance (((field_property_instance D 3).1 γ).1 u).1 Y
    rw [show gl_int_to_matrix_R ℝ γ *ᵥ Y = Y from (L.real_span_le_iff (W := LinearMap.eqLocus (gl_int_to_matrix_R ℝ γ).mulVecLin .id)).2 (fun v b =>
      (congrArg (· *ᵥ int_to_rat_coe v) (linear_action_on_integer_vector_matches_real_embedding γ)).symm.trans ((L.coe_matrix_vecMul_commute _ v).trans (congrArg int_to_rat_coe ((c2 D V₀ y₁ γ u t (by rwa [e])).2 v
        (L.mem_iff_ad_zero.2 fun x q => L.mem_iff_ad_zero.1 b x (le q)))))) eigenvalue_condition_pullback] at a
    exact (Commute.exp_right a).symm
  generalize NormedSpace.exp (ad D.L ℝ Y) = g at homogeneous_valuation_norm_bounds submonoid_element_is_nonsingular fx cm
  have ir := (le_H_plus_one_times_pi D V y₁ n1).2.2.2.2.2.2.2.1
  have mapped_mul_equiv : integral_domain_on_Z (F_S_inverse D (D.tag_of M)) _ := from_nonempty ir ⟨_, element_in_universe_set m.1⟩
  obtain ⟨j, χ, c1, ⟨y₀, y0_in_domain_X, abs_le_one_cases⟩, main_result_step_three⟩ := character_existence_on_fiber red twist_map box_projection_property galois_gl_finite_fiber_3 mul_e2_eq_self al n1
  obtain ⟨δ, -, le, -, -, last⟩ := auxiliary_diophantine_approximation_main dg ind le_H_plus_one_times_pi E ⟨M0, block_matrix_type, le_rfl, set_antitone_in_M block_matrix_type⟩ n1 dl
  obtain ⟨-, -, -, w_is_grade_zero, wd⟩ := E.pos
  refine fun k => separates_monotone (separates_scale_down (to_onnf_abbrev D _) (from_nonempty (le_H_plus_one_times_pi D V y n).2.2.2.2.2.2.2.1 ⟨_, element_in_universe_set n.1⟩) w_is_grade_zero
    (m := δ * (k + 1) ^ D.product_height V y₁) fun f hf => ?_) subset_rfl subset_rfl (em ▸ Nat.mul_le_mul_right _ (le.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))))
  have product_sum_eval := fun i => product_sum_eval cn block_embed wronskian_growth_bound trace_zero_sl2_subalgebra c E M0 block_matrix_type n1 submonoid_element_is_nonsingular fx cm (hf i)
  choose j H h1 G h2 h3 P h4 h5 using fun i => rational_integral_if_all_padic_norms_bounded product_height p_lifts_to_ring ry ib matrix_left_inverse mul_e2_eq_self al derive_transcendence_axioms_from_chain c E M0 block_matrix_type n1 mapped_mul_equiv (subset_reverses_with_subgroup_order (set_antitone_in_M block_matrix_type) c1) y0_in_domain_X abs_le_one_cases main_result_step_three (product_sum_eval i)
  have hH := height_prod_le (to_onnf_abbrev D _) Finset.univ fun i _ => h1 i
  have H0 : ∀ s : Finset _, ¬ ∀ x ∈ D.shifted_set V y₁, ∏ i ∈ s, H i x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun a => one_ne_zero (a y₀ y0_in_domain_X)
    | insert i s b ih =>
      simp only [Finset.prod_insert b]
      exact fun a => (mapped_mul_equiv.2 _ _ _ (h1 i) _ (height_prod_le (to_onnf_abbrev D _) s fun i _ => h1 i) a).elim
        (fun a => (h3 i).elim fun x q => q.2 (a x q.1)) ih
  have e1 : ∀ i, ∀ x ∈ D.shifted_set V y₁, ∏ i, H i x ≠ 0 → G i x * ∏ l ∈ Finset.univ.erase i, H l x =
      fiber_set_bounded_dependence_structure D g (w * k) (f i) x * ∏ i, H i x := fun i x q a => by
    rw [(h5 i x q (Finset.prod_ne_zero_iff.1 a i (Finset.mem_univ _))).1, mul_assoc,
      Finset.mul_prod_erase _ (fun l => H l x) (Finset.mem_univ i)]
  obtain ⟨a, a0, ha⟩ := last k _ (fun i x => G i x * ∏ l ∈ Finset.univ.erase i, H l x) _ hH
    (by_contra fun s => H0 _ fun x q => by_contra fun e => s ⟨x, q, e⟩) fun i => ⟨mul (to_onnf_abbrev D _) (h2 i)
      (height_prod_le (to_onnf_abbrev D _) _ fun l _ => h1 l) (by rw [add_right_comm, Finset.add_sum_erase _ j (Finset.mem_univ i)]), P i, h4 i,
      fun x q t s => by
        beta_reduce
        rw [e1 i x q s, ← mul_assoc, mul_div_cancel_right₀ _ s]
        exact (h5 i x q (Finset.prod_ne_zero_iff.1 s i (Finset.mem_univ _))).2 t⟩
  have e2 := (ir _ _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.sum_preserves_S Finset.univ fun i => (symplectic_family_condition D).smul_mem (product_sum_eval i).1 (a i)).1 hH.1.1 fun x q =>
    (eq_or_ne (∏ i, H i x) 0).elim (mul_eq_zero_of_right _) fun s => (Finset.sum_mul _ _ _).trans
      ((Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).trans (congrArg _ (e1 i x q s).symm)).trans (ha x q))).resolve_right (H0 _)
  refine ⟨a, a0, fun x q => ?_⟩
  have u := submonoid_element_is_nonsingular.1.1
  have q_bracket_bound := ((cn D).2.1 g submonoid_element_is_nonsingular).1.2 x q.1
  have g_inverse_lipschitz : g *ᵥ g⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have := e2 (g⁻¹ *ᵥ x) ⟨q_bracket_bound, by
    rw [mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (show g *ᵥ (g⁻¹ *ᵥ x - y₁) = g *ᵥ (x - y) by
      rw [fx _ q.2, mulVec_sub, g_inverse_lipschitz, ← homogeneous_valuation_norm_bounds])]
    exact q.2⟩
  simp only [Pi.smul_apply, smul_eq_mul, fiber_set_bounded_dependence_structure, g_inverse_lipschitz, mul_div_assoc', ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (cocycle_property cn submonoid_element_is_nonsingular q_bracket_bound).1)

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
