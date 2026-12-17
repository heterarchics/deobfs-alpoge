import Proofs.power_series_lifting
import Proofs.bounded_field_degree_2
import Proofs.level_three_lifting_property
import Proofs.inductive_relation_sieve
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
section
variable {n l p : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : sq_matrix n A}
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p}
theorem sieve_level_four_to_five_transition (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) hensel_lift_structure) (power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations : power_series_ring_properties) (combined_p_adic_implicit_function_existence : power_series_lift_step4) : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) extended_solution_structure := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X.sieve_level_predicate.up ( (k.tower_le_prod ((sieve_bound combined_p_adic_implicit_function_existence).tower_le_prod (sieve_bound (opaque_theorem_12 power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, power_series_ring_properties_hold_teichmuller_lift_and_adic_derivations, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.w_is s).2.2 1 _ _ _ _ r.nat_poly_bound_growth_bound_predicates.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩)
variable {L L' N d : ℕ} {r : PerfectoidData e.toLoc} {𝔞 : local_data_structure_p_adic_valuation_galois_2 r N} {P P' Q Q' : triplet_structure e}
namespace extended_solution_structure
variable (κ : extended_solution_structure e)
include κ
section
variable {a : refined_local_solution_data e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)} {f : a.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W}
include ha
end
variable {a a' c : refined_local_solution_data e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem coprime_composition_transfer (congruence_transfer_under_global_hypotheses : prop_at_level_sieve_and_relation_foundation (rfl : level_9_transfer_property = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.is_pull_family (e.ι.comp x'') Q.y E) (s : 𝔞.matrix_reduction_relation a a' x (x''.comp η) P Q) : 𝔞.matrix_reduction_relation a c x x'' P Q := by
  obtain ⟨ha, ha', action_end, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have m_divisible_by_three := dvd_mul_right 3 L
  have wn := map_preservation_p_adic_approximation_main_3 (κ.trivial_implication_to r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have ackermann_13 := G_property_under_ring_hom F' constantCoeff (local_ring_hom_commutes_with_constant_coeff r)
  rw [e'] at ackermann_13 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.bounded_iff_threshold (r := r) hc wn ((κ.equiv_composition_iff hc κ.w_is κ.lift_p_exists ha' c1 positive_d o).2 ackermann_13)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.bounded_iff_threshold ha' wn ackermann_13).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.forward_direction hc κ.pS (κ.phi_one_is_lift r) ha' c1 positive_d o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (unit_mul_inv_right _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.prime_span_is_prime r.local_ring_lift_condition.1
  obtain ⟨z, m, rfl⟩ := κ.congruence_lifting hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.unique_transition_matrix hc pd m
  obtain rfl := κ.unique_group_congruence_and_maximal_ideal ha' pd (t (.id _)).1 (κ.equiv_transform_under_composition hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.exists_unit_factor_decomposition ha T.1 hs
  refine ⟨ha, hc, action_end, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ over_inverse_preserves κ.p_gt_three m_divisible_by_three m_divisible_by_three o w W'⟩, z, Y₁, t₁,
    congruence_transfer_under_global_hypotheses L cp a ha _ _ _ (local_ring_lift_condition r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.probability_x hc w pd m) ?_⟩
  convert ψ using 1
  have i := unit_mul_inv_left (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (unit_mul_inv_right (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end extended_solution_structure
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
