import Proofs.cyclotomic_height_bounds
import Proofs.determinant_height_divisibility
import Proofs.polynomial_vanishing_transfer
import Proofs.zero_locus_orbit_invariance

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H gl_scaling_invariance
open almost_complex_lattice_automorphic.transcendence_flatness_framework hiding vanishing_ideal_cone_geometry
open fast_growing_bounds_algebraic.H (Le)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (monic_bounded_coeff_condition eval_ring_hom_transcendence_valuation_bounds_3)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)

def bounded_growth_monotone_predicate_growth_bounds (b : ℕ) (f : ℕ → ℕ) : Prop := ∀ q, f q ≤ (q + 2) ^ b
section
variable {R j k : ℕ} {f g : ℕ → ℕ}
theorem constant_function_bounded_growth {a : ℕ} (h : a ≤ A j R) : bounded_growth_monotone_predicate_growth_bounds (A j R) fun _ => a := fun q =>
  h.trans (Nat.lt_pow_self (by omega)).le
theorem identity_bounded_growth (B : growth_param_conditions R) : bounded_growth_monotone_predicate_growth_bounds (A j R) fun q => q := fun q =>
  (Nat.le_add_right q 2).trans (Nat.le_self_pow (by have := gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (j := j) B (show 1 ≤ 65536 by norm_num); omega) _)
theorem bounded_growth_monotone_exponent (h : bounded_growth_monotone_predicate_growth_bounds (A j R) f) (e : j ≤ k) : bounded_growth_monotone_predicate_growth_bounds (A k R) f := fun q =>
  (h q).trans (Nat.pow_le_pow_right (by omega) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds e))
theorem bounded_growth_mul_monotone_predicate_growth_bounds (B : growth_param_conditions R) (h : bounded_growth_monotone_predicate_growth_bounds (A j R) f) (h' : bounded_growth_monotone_predicate_growth_bounds (A j R) g) : bounded_growth_monotone_predicate_growth_bounds (A (j + 1) R) fun q => f q * g q := fun q =>
  (Nat.mul_le_mul (h q) (h' q)).trans ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (gl_scaling_invariance.ad B le_rfl le_rfl)))
theorem bounded_growth_pow_monotone_predicate_growth_bounds (B : growth_param_conditions R) (h : bounded_growth_monotone_predicate_growth_bounds (A j R) f) (m : ℕ) (hm : m ≤ A j R) : bounded_growth_monotone_predicate_growth_bounds (A (j + 1) R) fun q => f q ^ m := fun q =>
  (Nat.pow_le_pow_left (h q) m).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (gl_scaling_invariance.filter_mul_step B le_rfl hm)))
theorem additive_property_preserved_under_sum (B : growth_param_conditions R) (h : bounded_growth_monotone_predicate_growth_bounds (A j R) f) (h' : bounded_growth_monotone_predicate_growth_bounds (A j R) g) : bounded_growth_monotone_predicate_growth_bounds (A (j + 1) R) fun q => f q + g q := fun q =>
  (Nat.add_le_add (h q) (h' q)).trans ((by rw [pow_succ', ← two_mul]; exact Nat.mul_le_mul_right _ (by omega) :
    (q + 2) ^ A j R + (q + 2) ^ A j R ≤ (q + 2) ^ (A j R + 1)).trans
      (Nat.pow_le_pow_right (by omega) (gl_scaling_invariance.ad B le_rfl (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by norm_num)))))
end

theorem property_monotone_in_radius_monotone_predicate_growth_bounds {z : ℂ} {R R' : ℕ} (l : R ≤ R') (h : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R z) : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem generic_property_monotone_in_radius {α : Type} [derivation_basis_structure ℂ α] {R R' : ℕ} {S : α → Prop} (l : R ≤ R') (h : complex_invariance R S) : complex_invariance R' S :=
  fun w a w' a' e => h w a w' a' fun P Q p q =>
    e P Q ⟨p.1.trans l, fun m => property_monotone_in_radius_monotone_predicate_growth_bounds l (p.2 m)⟩ ⟨q.1.trans l, fun m => property_monotone_in_radius_monotone_predicate_growth_bounds l (q.2 m)⟩

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem homogeneous_map_scaling {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem eval2_homogeneous_scaling_monotone_predicate_growth_bounds {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : homogeneous_scaling_property j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [homogeneous_map_scaling Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem main_result_monotone_predicate_growth_bounds (ch : almost_complex_lattice_automorphic.N.arc_relation_property) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (good_dim : almost_complex_lattice_automorphic.F.bounded_linear_independence_cardinality_center_axioms_and_special_points) (h_algebra_closure_prop : almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (cn : almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property)
    (cos : almost_complex_lattice_automorphic.transcendence_flatness_framework.prop_group_element_decomposition) (sym : almost_complex_lattice_automorphic.transcendence_flatness_framework.monic_polynomial_separation) (main_result_diagonalization_polynomial_relations : almost_complex_lattice_automorphic.transcendence_flatness_framework.measurable_bounded_measurable_bounded_integrals) (eval2_hom_from_subring : fast_growing_bounds_algebraic.transcendence_flatness_framework.integral_domain_embedding_with_height_bound) (rel : fast_growing_bounds_algebraic.transcendence_flatness_framework.definable_lattice_transfer) (flat_vanishing_result_flat_vanishing_divisibility : fast_growing_bounds_algebraic.transcendence_flatness_framework.flatness_vanishing_criterion)
    (rank_condition_gives_homomorphism : fast_growing_bounds_algebraic.transcendence_flatness_framework.integral_lift_result) : fast_growing_bounds_algebraic.transcendence_flatness_framework.main_claim_60_from := fun D C c k wt R ζ z y α left_kernel_of_one_minus_eps col_dot_symm => by
  classical
  have B : growth_param_conditions R := left_kernel_of_one_minus_eps.sd.1.1
  have hn : D.n ≤ A 0 R := left_kernel_of_one_minus_eps.sd.1.2.1.1
  have hr : c.N + k + C.r 3 ≤ R := left_kernel_of_one_minus_eps.sd.2.2.2
  obtain ⟨Ω, _, _, normalized_valuation_ratio_diophantine_approximation_and_valuation, τ, e, K, c₀, t, dom, loc, e0, ⟨val_D_L, hc₀⟩, poly_size_bound, tt, ⟨I, hI⟩, sz⟩ := eval2_hom_from_subring D C c k wt R ζ z y α left_kernel_of_one_minus_eps
  replace main_result_diagonalization_polynomial_relations := fun q g (h : diophantine_approx_class D q g) => main_result_diagonalization_polynomial_relations D C c k wt g h.1.1
  have h1 : c.N + 1 ≤ A 1 R := gl_scaling_invariance.ad (j := 0) B (show c.N ≤ R by omega) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by norm_num))
  have hk : k ≤ A 1 R := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (show k ≤ R by omega)
  have hr1 : C.r 3 ≤ A 1 R := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (show C.r 3 ≤ R by omega)
  have h_j_lt_bound : (c.N + 1) * k + 1 ≤ A 3 R := gl_scaling_invariance.ad B (gl_scaling_invariance.filter_mul_step B h1 hk) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by norm_num))
  have hIR : Fintype.card (separating_model_data C c) ≤ A 3 R := by
    simp only [separating_model_data, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B hr1 h1) (gl_scaling_invariance.filter_mul_step B h1 hr1)
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  rw [hj] at h_j_lt_bound
  simp only [hj] at sz main_result_diagonalization_polynomial_relations ⊢
  generalize sign_form C c k = β at sz main_result_diagonalization_polynomial_relations ⊢
  have theta_specialization : ∀ i, D.symplectic_change_of_basis 3 (k * 1) (coefficient_true_branch C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : vec_2 D.n ℝ → symplectic_family_condition D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (symplectic_family_condition D).val.toRingHom
  have trace_sequence : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* Ω) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  have cone : differential_matrix_data (theta_span_condition_cyclotomic_field_height_bounds D (C.θ 3)) := fun p ⟨x, m, s, s0, hp⟩ s' h_divisibility_2 =>
    ⟨x, m, s' * s, mul_ne_zero h_divisibility_2 s0, by rw [hp, smul_smul]⟩
  obtain ⟨c₁, hc₁, ord⟩ := flat_vanishing_result_flat_vanishing_divisibility Ω _ normalized_valuation_ratio_diophantine_approximation_and_valuation dom loc _ (fun i => e * τ (t i)) I (A 21 R) (gl_scaling_invariance.tower_one_lower_bound B)
      (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by simp only [Fintype.card_fin]; omega)) hI fun a => by
    obtain ⟨P, p0, v⟩ := transfer_structure_congruence.polynomial_vanishing_transfer.rel h_algebra_closure_prop good_dim three_pos dvd_rfl (matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.eval_top_equals_cN ch le_H_plus_one_times_pi c)
      (G := fun o => coefficient_true_branch C (o.elim a I)) fun o => theta_specialization _
    obtain ⟨e', coroot_commutes_with_other_e, Q, q0, h, w⟩ := rel (Fin (C.r 3)) (Option (Fin (c.N + 1))) (theta_span_condition_cyclotomic_field_height_bounds D (C.θ 3)) (Option.elim · a I) (A 1 R)
      (gl_scaling_invariance.tower_one_lower_bound B) (le_trans (by simp only [Fintype.card_fin, Fintype.card_option]; omega)
        (gl_scaling_invariance.ad (j := 0) B (le_refl R) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (show 2 ≤ 65536 by norm_num))))
      (generic_property_monotone_in_radius (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (j := 1) le_rfl) col_dot_symm) cone ⟨P, p0, by rintro _ ⟨x, m, s, -, rfl⟩; exact v x m s⟩
    exact ⟨e', coroot_commutes_with_other_e.trans_eq gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence, Q, q0, h, (homogeneous_map_scaling _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((poly_size_bound _).2 fun x m =>
      (DFunLike.congr_fun (trace_sequence (Option.elim · a I) x) Q).trans (w _ ⟨x, m, 1, one_ne_zero, (one_smul ℂ _).symm⟩)))⟩
  obtain ⟨c₂, hc₂, rank_condition_gives_homomorphism⟩ := rank_condition_gives_homomorphism (A 250 R) K (C.r 3) (gl_scaling_invariance.tower_one_lower_bound B) val_D_L (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by omega))
  have tag_minus_scaled_lt_c : c₁ ≤ A 51 R := hc₁.trans_eq gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence
  have h_c_bound_4 : c₂ ≤ A 280 R := hc₂.trans_eq gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence
  have unit_shift_lemma : bounded_growth_monotone_predicate_growth_bounds (A 282 R) fun q => 3 * q ^ 3 :=
    bounded_growth_mul_monotone_predicate_growth_bounds B (constant_function_bounded_growth (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by norm_num))) (bounded_growth_pow_monotone_predicate_growth_bounds B (identity_bounded_growth B) 3 (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by norm_num)))
  have g1 : bounded_growth_monotone_predicate_growth_bounds (A 284 R) fun q => (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (separating_model_data C c) :=
    bounded_growth_mul_monotone_predicate_growth_bounds B (bounded_growth_pow_monotone_predicate_growth_bounds B unit_shift_lemma _ (gl_scaling_invariance.up (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B hn (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by norm_num))))) (constant_function_bounded_growth (gl_scaling_invariance.up hIR))
  have g2 : bounded_growth_monotone_predicate_growth_bounds (A 288 R) fun q => c₁ * (j * (c₂ * ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (separating_model_data C c))) *
      ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (separating_model_data C c))) :=
    bounded_growth_mul_monotone_predicate_growth_bounds B (constant_function_bounded_growth (gl_scaling_invariance.up tag_minus_scaled_lt_c)) (bounded_growth_mul_monotone_predicate_growth_bounds B (bounded_growth_mul_monotone_predicate_growth_bounds B (constant_function_bounded_growth (gl_scaling_invariance.up h_j_lt_bound)) (bounded_growth_mul_monotone_predicate_growth_bounds B (constant_function_bounded_growth (gl_scaling_invariance.up h_c_bound_4)) g1))
      (bounded_growth_monotone_exponent g1 (by norm_num)))
  have eta2_over_eta3_cubed := bounded_growth_pow_monotone_predicate_growth_bounds (j := 295) B (additive_property_preserved_under_sum (j := 294) B (additive_property_preserved_under_sum (j := 293) B (additive_property_preserved_under_sum (j := 292) B
    (additive_property_preserved_under_sum (j := 291) B (bounded_growth_monotone_exponent g2 (by norm_num)) (bounded_growth_pow_monotone_predicate_growth_bounds (j := 290) B (additive_property_preserved_under_sum (j := 289) B
      (additive_property_preserved_under_sum (j := 288) B g2 (identity_bounded_growth B)) (constant_function_bounded_growth (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by norm_num)) : bounded_growth_monotone_predicate_growth_bounds (A 289 R) fun _ => 2)) c₀ (gl_scaling_invariance.up hc₀)))
    (constant_function_bounded_growth (gl_scaling_invariance.up h_j_lt_bound) : bounded_growth_monotone_predicate_growth_bounds (A 292 R) fun _ => j)) (bounded_growth_monotone_exponent g1 (by norm_num)))
    (constant_function_bounded_growth (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by norm_num)) : bounded_growth_monotone_predicate_growth_bounds (A 294 R) fun _ => 2)) c₂ (gl_scaling_invariance.up h_c_bound_4)
  refine ⟨A 296 R, gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by norm_num), fun q q0 => ?_⟩
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := cos D q q0
  let b : ∀ g, diophantine_approx_class D q g → separating_model_data C c → symplectic_family_condition D := fun g h a => ⟨z • β g a, (symplectic_family_condition D).smul_mem (main_result_diagonalization_polynomial_relations q g h a).1 z⟩
  obtain ⟨S, s0, nonconstant_ideal⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (separating_model_data C c) ∧
      ∀ f, f ∈ S ↔ ∃ g h a, f = D.X.restrict (b g h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (sum_bounded_by_next_growth _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((main_result_diagonalization_polynomial_relations q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  have num := eta2_over_eta3_cubed q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (separating_model_data C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) (b α h a).1 x = (b _ ((sum_bounded_by_next_growth α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((main_result_diagonalization_polynomial_relations q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (nonconstant_ideal f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (nonconstant_ideal _).2 ⟨_, (sum_bounded_by_next_growth α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := rank_condition_gives_homomorphism Ω _ normalized_valuation_ratio_diophantine_approximation_and_valuation ({g // diophantine_approx_class D q g ∧ (map_submodule_by_linear D g y = y ∧ cyclic_vector_property_cartan_subalgebra_spectral (cyclotomic_field_class R) q α g)} × separating_model_data C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) two_pow_le_ack_three fun f =>
    (eval2_homogeneous_scaling_monotone_predicate_growth_bounds _ _ (hC id) (hX id) two_pow_le_ack_three _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
      ((poly_size_bound _).2 fun x m => (Polynomial.hom_eval₂ p _ (ev x) _).trans ((congrArg (p.eval₂ · _) (trace_sequence id x)).trans
        ((pow_four_le_two_pow ⟨x, m⟩ _).trans (Finset.prod_eq_zero ((nonconstant_ideal _).2 ⟨_, f.1.2.1, f.2, rfl⟩) (sub_self _)))))))
  refine ⟨n, p', n0, ⟨s1.1, s1.2.1.trans num, fun i => (s1.2.2 i).mono num (pow_le_pow_right₀ one_le_two num)⟩,
    cancellation_mod_three, fun g h fx a x₀ m₀ => by_contra fun ne => ?_⟩
  let F : symplectic_family_condition D → symplectic_family_condition D := fun f => p'.eval₂ (eval₂Hom (Int.castRingHom _) t) (n * f)
  have lift_upper_half_plane : ∀ f x, (F f).1 x = p'.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 x)) (n * f.1 x) := fun f x => (Polynomial.hom_eval₂ p' _ (ev x) _).trans
    (congrArg₂ p'.eval₂ (ringHom_ext' (RingHom.ext_int _ _) fun i => (congrArg (ev x) (eval₂Hom_X' _ _ i)).trans
      ((congrFun (tt i) x).trans (aeval_X _ i).symm)) (by rw [map_mul, map_natCast]; rfl))
  obtain ⟨S', iterated_ack_right_bound, card_le_2⟩ : ∃ S' : Finset (D.X → ℂ), S'.card ≤ S.card ∧
      ∀ f, f ∈ S' ↔ f ≠ 0 ∧ ∃ α h a, f = D.X.restrict (F (b α h a)).1 :=
    ⟨(S.image fun f (x : D.X) => p'.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 x)) (n * f x)).erase 0, Finset.card_erase_le.trans Finset.card_image_le,
      fun f => Finset.mem_erase.trans (and_congr_right' (Finset.mem_image.trans ⟨fun ⟨u, m, e⟩ =>
        let ⟨α, h, a, k⟩ := (nonconstant_ideal u).1 m; ⟨α, h, a, e.symm.trans (k ▸ funext fun x => (lift_upper_half_plane _ _).symm)⟩,
        fun ⟨α, h, a, e⟩ => ⟨_, (nonconstant_ideal _).2 ⟨α, h, a, rfl⟩, (e.trans (funext fun x => lift_upper_half_plane _ _)).symm⟩⟩))⟩
  obtain ⟨P, -, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, least_value_vanishing⟩ := sym D 3 k (j * p'.natDegree) _ _ S' wt fun f m => by
    obtain ⟨f_i_nonzero, α, h, a, rfl⟩ := (card_le_2 f).1 m
    refine ⟨_, (F _).2, rfl, fun γ g => ?_⟩
    have J : ∀ x ∈ D.X, D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) x ≠ 0 := fun x m => (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (transfer_structure_congruence.bounded_finite_fiber_structure.gamma_in_level3_implies_L_property g) m).1
    refine (card_le_2 _).2 ⟨fun k => f_i_nonzero (funext fun x => ?_), _, (sum_bounded_by_next_growth α h).2 γ g, a, funext fun x => ?_⟩
    · obtain ⟨w, m, e⟩ := (transfer_structure_congruence.bounded_finite_fiber_structure.gamma_in_level3_implies_L_property g).2.ge x.2
      exact (congrArg _ e.symm).trans ((div_eq_zero_iff.1 (congrFun k ⟨w, m⟩)).resolve_right (pow_ne_zero _ (J w m)))
    refine (div_eq_iff (pow_ne_zero _ (J x x.2))).2 ?_
    change _ = (F (b (α * int_vec_to_rat γ) ((sum_bounded_by_next_growth α h).2 γ g) a)).1 x * _
    rw [lift_upper_half_plane, lift_upper_half_plane, (div_eq_iff (pow_ne_zero _ (J x x.2))).1 (sl α h a γ g x x.2), pow_mul, pow_mul _ k,
      ← mul_assoc, mul_comm, mul_comm (p'.eval₂ _ _)]
    exact eval2_homogeneous_scaling_monotone_predicate_growth_bounds _ _ (RingHom.ext_int _ _) (fun i => by simpa [eval_ring_hom_transcendence_valuation_bounds_3, coefficient_true_branch, matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level] using (theta_specialization i).2 γ g x x.2) cancellation_mod_three _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : symplectic_family_condition D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((card_le_2 f).1 m).2; ⟨_, e⟩
  have m := (card_le_2 _).2 ⟨fun k => ne ((lift_upper_half_plane _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have cartan_element_bracket_action : ∀ f f' : symplectic_family_condition D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((poly_size_bound _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← lie_adjoint_and_bilinear_forms]
    refine (homogeneous_map_scaling _ _ (hC id) (hX id) (gaussian_sum_period_domain 0)).trans (congrArg _ ((cartan_element_bracket_action _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (trace_sequence id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((least_value_vanishing ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : normalized_valuation_ratio_diophantine_approximation_and_valuation.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := existence_bound_nat_param (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : Ω), eval2_homogeneous_scaling_monotone_predicate_growth_bounds (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o))
      (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (e := e) (RingHom.ext_int _ _) (by simp) cancellation_mod_three,
    show p'.eval₂ (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (n * τ (b g h a)) = τ (F (b g h a)) from
      .symm ((Polynomial.hom_eval₂ p' _ τ.toRingHom _).trans (by rw [map_mul, map_natCast]; rfl)),
    cartan_element_bracket_action (F (b g h a)) (G (D.X.restrict (F (b g h a)).1)) fun x k => congrFun (hG _ m) ⟨x, k⟩] at fl
  obtain ⟨f, f1, f2⟩ := Finset.prod_eq_zero_iff.1 (E.symm.trans (ord _ _ (gaussian_sum_period_domain 0) fun w l => by
    rw [E, ← Finset.mul_prod_erase _ _ m, mul_neg, neg_mul_comm]
    exact flat_vanishing_divisibility.flat_mul_right fl _ w (l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s2)
      (lie_adjoint_and_bilinear_forms.trans_le (iterated_ack_right_bound.trans s0)))))))
  exact ((card_le_2 f).1 f1).1 ((hG f f1).trans (funext fun x => (poly_size_bound _).1 (neg_eq_zero.1
    ((mul_eq_zero.1 f2).resolve_left (pow_ne_zero _ e0))) x x.2))


end fast_growing_bounds_algebraic.transcendence_flatness_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
