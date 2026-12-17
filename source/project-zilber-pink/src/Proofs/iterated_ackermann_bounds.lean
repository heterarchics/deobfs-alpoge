import Proofs.definable_set_parametrization
import Proofs.iterated_tower_bounds
import Proofs.automorphic_form_orbit
import Proofs.growth_function_iteration

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F.iterated_tower_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2

theorem co_exp_ad_eq_xi {n r M R k : ℕ} {L : structure_alt_jac n} {J J' : Fin n → ℝ} (m : J' ∈ affine_set L J) {θ' : Fin r → period_domain_seminorm_axiom_bundle L J' → ℂ} {ζ C c} (a : presentation_data_descent_data_frobenius_lifting L J' θ' M R ζ)
    (b : height_bounded_by L J' θ' M ζ C k) (d : subgroup_congruence_condition L J' θ' M c) : ∃ θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ, presentation_data_descent_data_frobenius_lifting L J θ M R ζ ∧ height_bounded_by L J θ M ζ C k ∧ subgroup_congruence_condition L J θ M c := by
  have h := orbit_set_invariance L m
  have h' := dimension_invariance_orbit L m
  obtain ⟨θ, p, q⟩ : ∃ θ, good_condition_for_theta L (affine_set L J) (good_dim L J) (tag_of L J) θ M R ζ ∧
      orbit_set_of_theta L (affine_set L J) (good_dim L J) θ = orbit_set_of_theta L (affine_set L J') (good_dim L J') θ' := by
    rw [← h, ← h', ← indep_J_ackermann_dominated_approximation_5 h]
    exact ⟨θ', (iff_good_condition L).1 a, rfl⟩
  refine ⟨θ, (iff_good_condition L).2 p, ?_⟩
  unfold height_bounded_by bounded_separated_set_def polynomially_defined_subset subgroup_congruence_condition polynomially_definable_set at *
  rw [show span_membership_set L J θ = span_membership_set L J' θ' from q, ← h, ← indep_J_ackermann_dominated_approximation_5 h, ← vanishing_locus_orbit_invariance h h', ← maximal_irreducible_component_invariance h h', ← indep_J_ackermann_dominated_approximation_3 h h',
    ← quotient_set_condition_independent_of_J h, ← indep_J_ackermann_dominated_approximation_4 h]
  exact ⟨b, d⟩
theorem real_inner_product_compatibility {F : ℕ → ℕ} (g : fast_growing_structure F) (h : ∀ R, growth_param_conditions R → F R ≤ ack 18 R) (s : ℕ) : F (F (F (s + 65536))) ≤ entropy_bound_function s := by
  have b : growth_param_conditions (s + 65536) := le_add_self
  have bound_iterated : growth_param_conditions (F (s + 65536)) := b.trans (fast_growing_bounds_algebraic.J.infl_le_one_step g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := fast_growing_bounds_algebraic.J.power_99_le_ack_succ (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (h _ (bound_iterated.trans (fast_growing_bounds_algebraic.J.infl_le_one_step g _))).trans ((k ((h _ bound_iterated).trans (k ((h _ b).trans (k u))))).trans (fast_growing_bounds_algebraic.J.abs_bound 20 (by omega)))
theorem conjunction_of_six_properties_iterated_tower_bounds : Q.goal_g := fun sp fr cm F ok weight_div_mul_left eq => by
  intro n L J M s m submatrix_2 M0 block_matrix_type l
  have g := ok.to_onnf_abbrev.1.tofast_growing_structure
  have b : growth_param_conditions (s + 65536) := le_add_self
  have r := fast_growing_bounds_algebraic.J.infl_le_one_step g
  have subspace_rank_closure : ∀ {x}, s ≤ x → choice_admissibility L x := fun o => ⟨submatrix_2.1.trans o, fun a j k => (submatrix_2.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', delta_x_expansion_sum, delta_eq_difference⟩ := ok.y0_in_domain_X n L _ b (subspace_rank_closure le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ delta_x_expansion_sum⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : bounded_integral_element_bounded_integrality D (F (s + 65536)) := ⟨b.trans (r _), subspace_rank_closure (le_self_add.trans (r _)), delta_eq_difference⟩
  have l : OpSubgroupStructure M (F (s + 65536)) := ⟨M0, block_matrix_type, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, implies_E⟩ := universal_constructible_structure_exists ok.product_height
  obtain ⟨a, a1, q, θ, ζ, z, monomial_to_poly, t, cast_vec_int_to_rat⟩ := weight_div_mul_left D _ M _ sd (implies_E D) l
  have k := iterate_f_bound g ok.to_onnf_abbrev.2 s
  have k' := s_leq_bound_function (entropy_bound_function s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := co_exp_ad_eq_xi delta_x_expansion_sum (monotone_iterated_tower_bounds_2 (b := entropy_bound_function s) monomial_to_poly (by omega)) (fin sp fr M0 block_matrix_type z monomial_to_poly t (ok.exists_decomposition D _ M _ sd (implies_E D) l)
    (ok.cast_to_complex D _ M _ sd (implies_E D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.to_onnf_abbrev.1.f_i_nonzero _)) (k.trans k') (by omega))
    (c := fun ω => entropy_bound_function (ω + s)) fun Γ u v T => ⟨fun ω ⟨B, c, d⟩ => by
      have o : F (s + 65536) ≤ F (ω + s + 65536) := g.mono (by omega)
      have o' : ω ≤ F (ω + s + 65536) := le_trans (by omega) (r _)
      obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := cast_vec_int_to_rat _ T (b'.trans (g.mono o)) (eq D _ M _ (basis_existence_decomposition.diag_bound_mono o sd) (implies_E D) ⟨M0, block_matrix_type, l.2.2.trans o⟩ Γ u v T
        ⟨B, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d⟩)
      have e := (g.le _).trans (real_inner_product_compatibility g ok.to_onnf_abbrev.2 (ω + s))
      have z : ∀ {σ} {P : MvPolynomial σ ℤ}, spectral_gap_data _ P → spectral_gap_data _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
      exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩, cm D M Γ M0 u v T⟩
  exact ⟨q, θ', ζ, u⟩

end fast_growing_bounds_algebraic.F.iterated_tower_bounds
