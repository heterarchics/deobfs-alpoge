import Proofs.algebraic_lift_morphism
import Proofs.commutator_pigeonhole

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition K A MvPowerSeries
open matrix_degree_bounded (refined_local_solution_data)
section
variable {n l p : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : sq_matrix n A}
theorem isometry_composition (h : commutes_with_all_tovs φ G G' k) (h' : commutes_with_all_tovs φ G' G'' k') : commutes_with_all_tovs φ G G'' (k' * k) := by
  rw [commutes_with_all_tovs, ← mul_assoc, h', mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem isometry_inverse (h : commutes_with_all_tovs φ G G' k) (u : IsUnit k.det) : commutes_with_all_tovs φ G' G k⁻¹ := by
  rw [commutes_with_all_tovs, ← mul_nonsing_inv_cancel_right _ G' u, h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem membership_relaxation {Λ} {S : Subring A} (h : k ∈ algebraic_group_decomposition.G H Λ S) : k ∈ algebraic_group_decomposition.G H ⊤ ⊤ := (sup_le (algebraic_group_decomposition.t_upper_bound fun ν _ _ _ => algebraic_group_decomposition.torus_in_group_G
  (algebraic_group_decomposition.unit_action_in_T ν trivial trivial)) (algebraic_group_decomposition.upper_monotone_in_level fun _ a _ _ _ => algebraic_group_decomposition.root_elem_in_group_G (Λ := ⊤) (A := ⊤) a trivial trivial) : algebraic_group_decomposition.T H S ⊔ algebraic_group_decomposition.U H S Λ ≤ algebraic_group_decomposition.G H ⊤ ⊤) h
theorem adjoint_mul_scalar (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {ϖ : Aˣ} (h : ϖ.1 = p) : H.nat_poly_bound_growth_bound_predicates μ ϖ * weight_condition_commute_frobenius p H μ A = (p : A) • 1 ∧
    weight_condition_commute_frobenius p H μ A * H.nat_poly_bound_growth_bound_predicates μ ϖ = (p : A) • 1 := by
  rw [weight_condition_commute_frobenius, frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, (commute_diagonal _ _).eq, and_self, diagonal_mul_diagonal, smul_one_eq_diagonal]
  refine congrArg _ (funext fun i => ?_)
  rw [← h, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add,
    Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (w i)).2), sub_add_cancel, _root_.zpow_one]
theorem col_dot_symm {R : Type} [CommRing R] (h : p_adic_complete_regular p R) (f : Lift p φ) (s : Function.Surjective φ) (ι : A →+* R) (d : jacobian_criterion_structure R) (x : A) :
    d (ι x) = 0 := krull_intersection_zero h.2 fun k => by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨x, rfl⟩ := s x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f x)
    rw [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, map_add, ← nsmul_eq_mul, map_nsmul, Derivation.leibniz_pow,
      ← nsmul_add, nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (add_mem (ih y) (Ideal.mul_mem_left _ _ (ih x)))
theorem constraint_relaxation {Λ} (h : weight_condition_and_lattice_diff H Λ k) : weight_condition_and_lattice_diff H ⊤ k := ⟨h.1, fun _ _ _ => trivial⟩
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q : triplet_structure e} {η : sq_matrix D.n (contraction_like_map p)} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l}
  {c c' : refined_local_solution_data e.w C e.s 3} {h h' b b' g : sq_matrix e.s.N e.K} {k k' : sq_matrix e.s.N ℂ} {G G' j : sq_matrix e.s.N e.W} {Y : sq_matrix e.s.N e.w.V}
variable (e) in
abbrev matrix_map_K_to_C : sq_matrix e.s.N e.K →+* sq_matrix e.s.N ℂ := e.K.subtype.mapMatrix
variable (e) in
abbrev matrix_to_complex : sq_matrix e.s.N e.W →+* sq_matrix e.s.N e.K := e.W.subtype.mapMatrix
variable (e) in
abbrev sc_from_ack : sq_matrix e.s.N e.K →+* sq_matrix e.s.N e.K := (e.σ : e.K →+* e.K).mapMatrix
theorem map_injective_matrix : Function.Injective (matrix_map_K_to_C e) := Matrix.map_injective Subtype.val_injective
theorem relation_construction {x x'} (r : approximable_by_witness P Q) (u : shift_le_x P c x (k * matrix_map_subtype e Y)) (v : shift_le_x Q c x' k) (t : T e.toLoc (prod_pow_units c) x x' Y) : approx_pair_polynomial_approximation_bounds_2 P Q :=
  let ⟨π, s, y⟩ := t; ⟨r, c, x, x', k, _, π, Y, u, v, s, y⟩
theorem relation_decomposition_hensel_lift_isometry_admissibility (n : approx_pair_polynomial_approximation_bounds_2 P Q) : ∃ c x x' k Y, shift_le_x P c x (k * matrix_map_subtype e Y) ∧ shift_le_x Q c x' k ∧ T e.toLoc (prod_pow_units c) x x' Y :=
  let ⟨_, c, x, x', k, _, π, Y, u, v, s, y⟩ := n; ⟨c, x, x', k, Y, u, v, π, s, taylor_eval_irrelevant_extra_data y _ _⟩
theorem equivariant_scaling {x} (u : shift_le_x P c x k) (g) : shift_le_x (P.apply_group_element_at_index g) c x (matrix_map_K_to_C e g * k) :=
  let ⟨_, _, _, w, k, o⟩ := relation_backward_direction u; relation_forward_direction u.1 (by rw [Matrix.mul_assoc]; exact eq_field_map_congruence w g) k o
theorem theta_scaling_by_root_of_unity (r : approximable_by_witness P Q) (g) : approximable_by_witness P (Q.apply_group_element_at_index g) ∧ approximable_by_witness (P.apply_group_element_at_index g) (Q.apply_group_element_at_index g) :=
  let ⟨P', Q', u, v, w⟩ := r; ⟨⟨P', Q'.apply_group_element_at_index g, u, eq_field_map_congruence v g, w⟩, P'.apply_group_element_at_index g, Q'.apply_group_element_at_index g, eq_field_map_congruence u g, eq_field_map_congruence v g, w⟩
theorem rel_implies {S : triplet_structure e} (r : approximable_by_witness P Q) (u : Eq Q S) : approximable_by_witness P S := let ⟨P', Q', s, v, w⟩ := r; ⟨P', Q', s, eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds u) v, w⟩
theorem eq_substitution {S : triplet_structure e} (n : approx_pair_polynomial_approximation_bounds_2 P Q) (u : Eq Q S) : approx_pair_polynomial_approximation_bounds_2 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := relation_decomposition_hensel_lift_isometry_admissibility n; relation_construction (rel_implies n.1 u) a (unique_representation_of_bounded_integer_structure b u) t
theorem epsilon_ratio_multiplicative (q : b * sc_from_ack e h * matrix_to_complex e G = (p : e.K) • h) (u : commutes_with_all_tovs e.sigma_on_W G' G j) :
    b * sc_from_ack e (h * matrix_to_complex e j) * matrix_to_complex e G' = (p : e.K) • (h * matrix_to_complex e j) := by
  rw [map_mul, ← smul_mul_assoc, ← q, mul_assoc _ (matrix_to_complex e G), ← map_mul (matrix_to_complex e), u, map_mul, ← mul_assoc, ← mul_assoc]
  rfl
theorem element_p_is_regular : IsRegular (p : e.K) := e.hϖ ▸ e.ϖ.isUnit.isRegular
variable (P h b c G) in
def admissibility_condition_hensel_lift_isometry_admissibility (x : c.R →+* e.W) : Prop := h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ shift_le_x P c (e.ι.comp x) (matrix_map_K_to_C e h) ∧ is_eisenstein_conjugate p e.H (prod_pow_units c) e.sigma_on_W x G ∧
  b * sc_from_ack e h * matrix_to_complex e G = (p : e.K) • h
theorem admissibility_condition_hensel_lift_isometry_admissibility.mk {x} (m : admissibility_condition_hensel_lift_isometry_admissibility P c h b G x) : structure_special_element_closure_congruence P h b := ⟨m.1, c, x, m.2.1, _, G, p_lifts_to_ring m.2.1.1, m.2.2⟩

variable (E : comprehensive_algebraic_structure e)
include E
theorem comprehensive_algebraic_structure.complement_wrt_subalgebra_sup (m : structure_special_element_closure_congruence P h b) : ∃ c G x, admissibility_condition_hensel_lift_isometry_admissibility P c h b G x :=
  let ⟨u, c, x, a, _, G, f, v, w⟩ := m; ⟨c, G, x, u, a, (E.lift_equiv a.1 f).1 v, w⟩
theorem comprehensive_algebraic_structure.gamma_in_level3_implies_L_property {R : Type} [CommRing R] (τ : e.W →+* R) {g : sq_matrix e.s.N R} (m : g ∈ algebraic_group_decomposition.G e.H Λ ⊤) : weight_condition_and_lattice_diff e.H Λ g ∧ g⁻¹ ∈ algebraic_group_decomposition.G e.H Λ ⊤ ∧
    ∀ {S : Type} [CommRing S] (φ : R →+* S), φ.mapMatrix g ∈ algebraic_group_decomposition.G e.H Λ ⊤ :=
  let ⟨_, a, u⟩ := E.G; have u := map_natCast τ _ ▸ u.map τ
  ⟨(a.aut u m).1, (a.aut u m).2, fun φ => algebraic_group_decomposition.map_matrix_preserves_group φ (a.two u) m⟩
theorem comprehensive_algebraic_structure.eqv_scaling : g ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring ↔ ∃ j ∈ algebraic_group_decomposition.G e.H Λ ⊤, matrix_to_complex e j = g :=
  let ⟨_, a, u⟩ := E.G; (algebraic_group_decomposition.G_map_subring_top (H := e.H) e.W.toSubring (a.two (R := e.W) u) Λ).symm ▸ Iff.rfl
theorem comprehensive_algebraic_structure.hensel_lemma_style (a : weight_condition_and_lattice_diff e.H ⊤ j) (m : matrix_map_K_to_C e (matrix_to_complex e j) ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) : j ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; b.desc (e.K.subtype.comp e.W.subtype) u a m
theorem comprehensive_algebraic_structure.Z_satisfies_relation {x x' : c.R →+* e.W} (m : c ∈ e.𝒜 3) (y : weight_decomposition_data e.H (prod_pow_units c) (Ideal.span {(p : e.W)}) x x' j) : j ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; let ⟨s, t, _⟩ := ((E.K ⊤).ty _ _ _ (integral_at_top m) _ _ _ _ _ E.prime_span_is_prime y.1).2 j y; b.Z_satisfies_relation u s (E.max_bound_bounded_arithmetic_instances_3_2 ▸ t)
theorem comprehensive_algebraic_structure.unit_inverse_product {R : Type} [CommRing R] {m} {a : matrix_inverse_data e.s.N m R} (o : a.base_change_data p e.H e.μ Λ) {x x'} (t : T e.toLoc a x x' Y) :
    k * matrix_map_subtype e Y⁻¹ * matrix_map_subtype e Y = k ∧ k * matrix_map_subtype e Y * matrix_map_subtype e Y⁻¹ = k := by
  have u := bounded_det_F (t.gamma_in_level3_implies_L_property E.v (E.K Λ) o).1
  simp only [mul_assoc, ← map_mul, nonsing_inv_mul _ u, mul_nonsing_inv _ u, map_one, mul_one, and_self]
theorem comprehensive_algebraic_structure.map_submodule_by_linear {u} (n : approx_pair_polynomial_approximation_bounds_2 P Q) (v : shift_le_x (Q.mul_preservation η) c' u k) : ∃ u' Y, shift_le_x (P.mul_preservation η) c' u' (k * matrix_map_subtype e Y) ∧ T e.toLoc (prod_pow_units c') u' u Y := by
  obtain ⟨c, x, x', h, Y, a, a', t⟩ := relation_decomposition_hensel_lift_isometry_admissibility n
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', rfl, rfl, q, r⟩ := E.commutator_x a' v
  obtain ⟨z', Z, rfl, s, q_bracket_bound⟩ := t.up E.v (E.K ⊤) (integral_at_top m) o.le_add_dup o.ul
  obtain ⟨Y', s', pm_identity⟩ := s.teichmuller_downward E.v (E.K ⊤) (integral_at_top v.1) o'.le_add_dup
  exact ⟨_, Y', r P z' _ _ n.1 ((valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 s.lower_tail_sup).close_rings_symm bounded_integer_matrix_independent_structure.identity_2) a (by
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, q_bracket_bound, pm_identity, map_mul, map_mul, ← mul_assoc, q, mul_assoc]), s'⟩
theorem comprehensive_algebraic_structure.local_transfer {u} (n : approx_pair_polynomial_approximation_bounds_2 P Q) (v : shift_le_x Q c' u k) : ∃ u' Y, shift_le_x P c' u' (k * matrix_map_subtype e Y) ∧ T e.toLoc (prod_pow_units c') u' u Y :=
  from_membership P ▸ E.map_submodule_by_linear n ((from_membership Q).symm ▸ v)
theorem comprehensive_algebraic_structure.trans {S : triplet_structure e} (n : approx_pair_polynomial_approximation_bounds_2 P Q) (n' : approx_pair_polynomial_approximation_bounds_2 Q S) : approx_pair_polynomial_approximation_bounds_2 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := relation_decomposition_hensel_lift_isometry_admissibility n'; let ⟨_, _, a', t'⟩ := E.local_transfer n a
  relation_construction (equiv_transitive_idempotent_eigenvalue_bounds E.p_gt_three n.1 n'.1) (by rwa [map_mul, ← mul_assoc]) b (t'.trans E.v (E.K ⊤) (integral_at_top a.1) t)
theorem comprehensive_algebraic_structure.main_result_Q {x x'} (n : approx_pair_polynomial_approximation_bounds_2 P Q) (u : shift_le_x P c x k) (v : shift_le_x Q c x' k') (t : T e.toLoc (prod_pow_units c) x x' Y) : k = k' * matrix_map_subtype e Y := by
  obtain ⟨z, Z, a, s⟩ := E.local_transfer n v
  obtain ⟨rfl, rfl⟩ := E.unique_representation_of_bounded_integer_structure u a (((valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 t.lower_tail_sup).close_rings_symm bounded_integer_matrix_independent_structure.identity_2).close_rings_symm ((valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 s.lower_tail_sup).close_rings_symm bounded_integer_matrix_independent_structure.identity_2))
  rw [s.is_lift_unique E.v (E.K ⊤) (integral_at_top v.1) t]
theorem comprehensive_algebraic_structure.admissibility_local_extension {x u} (m : admissibility_condition_hensel_lift_isometry_admissibility P c h b G x) (i : η ∈ e.good_p_adic_elements) (v : shift_le_x (P.mul_preservation η) c' u k) :
    ∃ x' j G', u = e.ι.comp x' ∧ j ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ admissibility_condition_hensel_lift_isometry_admissibility (P.mul_preservation η) c' (h * matrix_to_complex e j) b G' x' := by
  obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := m
  obtain ⟨k₁, matrix_right_inverse, -, matrix_left_inverse⟩ := (E.hk P c _ _ double_poly_map η i).2 _ _ _ v
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', s, rfl, q, -⟩ := E.commutator_x double_poly_map v
  obtain ⟨w, rfl, rfl⟩ := E.factorization_through_phi m double_poly_map.1 o s
  obtain ⟨F, f1, -⟩ := (E.fb _ f m w).1
  obtain ⟨G', f2, -⟩ := (E.fb _ c' v.1 (w.comp φ')).1
  have a := map_weight_support_and_adic_conditions_3 o'.aut w
  obtain rfl : k = matrix_map_K_to_C e (h * matrix_to_complex e (Γ.map w * (Γ'.map w)⁻¹)) := by
    rw [map_mul, map_mul, map_mul, ← mul_assoc, show matrix_map_K_to_C e h * matrix_map_K_to_C e (matrix_to_complex e (Γ.map w)) = k * matrix_map_K_to_C e (matrix_to_complex e (Γ'.map w)) from q, mul_assoc,
      ← map_mul, ← map_mul, mul_nonsing_inv _ (bounded_det_F a), map_one, map_one, mul_one]
  rw [map_mul, mul_assoc] at matrix_left_inverse
  have j := E.hensel_lemma_style (bounded_mul_F (map_weight_support_and_adic_conditions_3 o.aut w) (action_inverse_id a)) (inv_eq_left_inv (((E.gamma_in_level3_implies_L_property e.W.subtype m1).1.1.1.map (matrix_map_K_to_C e)).mul_left_cancel
    (matrix_left_inverse.symm.trans (mul_one _).symm)) ▸ (E.gamma_in_level3_implies_L_property (e.K.subtype.comp e.W.subtype) (membership_relaxation matrix_right_inverse)).2.1)
  exact ⟨_, _, G', rfl, j, mul_mem m1 ((E.gamma_in_level3_implies_L_property (.id _) j).2.2 _), v, f2,
    epsilon_ratio_multiplicative galois_division_valuation (isometry_composition (isometry_inverse (o'.fb w F G' f1 f2) (bounded_det_F a)) (o.fb w F G f1 ad_J_is_idempotent_cubed))⟩
theorem comprehensive_algebraic_structure.holds_for_small_eta {x} (m : admissibility_condition_hensel_lift_isometry_admissibility P c h b G x) : ∃ j ∈ algebraic_group_decomposition.G e.H ⊤ ⊤, h⁻¹ * b * sc_from_ack e h = matrix_to_complex e j * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ := by
  obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := m
  obtain ⟨g, a, q⟩ := ((E.fb _ c double_poly_map.1 x).2 G ad_J_is_idempotent_cubed).1
  obtain ⟨Y, y, q'⟩ := ad_J_is_idempotent_cubed
  obtain ⟨g₀, g1, g2⟩ := e.full_system_cond.inr 3 c double_poly_map.1 _ (e.ι.comp x) (p_lifts_to_ring double_poly_map.1)
  obtain ⟨d1, d2⟩ := adjoint_mul_scalar (power_bounds e.toapprox_condition_A) e.hϖ
  have q_bracket_bound : matrix_to_complex e G = weight_condition_commute_frobenius p e.H e.μ e.K * matrix_to_complex e g := by rw [q, map_mul, ← map_weight_support_and_adic_conditions_4 e.W.subtype]; rfl
  have : matrix_map_K_to_C e (matrix_to_complex e g) = matrix_map_K_to_C e (e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ * matrix_to_complex e Y) * g₀ := regular_scalar_cancellation (.of_ne_zero (Nat.cast_ne_zero.2 (hasDerivAt_product_scaled (p := p)).ne_zero)) (by
    rw [← mul_smul_comm, ← g2, show (p : ℂ) • matrix_map_K_to_C e (matrix_to_complex e g) = matrix_map_K_to_C e ((p : e.K) • matrix_to_complex e g) from rfl, ← smul_one_mul, ← d1, mul_assoc,
      ← q_bracket_bound, q', map_mul (matrix_to_complex e), ← mul_assoc, map_mul]
    rfl)
  have j := E.hensel_lemma_style a (this ▸ mul_mem ((E.gamma_in_level3_implies_L_property e.W.subtype (mul_mem (algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T _ trivial trivial))
    ((E.gamma_in_level3_implies_L_property (.id _) (E.Z_satisfies_relation double_poly_map.1 y)).2.2 _))).2.2 _) g1)
  refine ⟨_, (E.gamma_in_level3_implies_L_property (.id _) j).2.1, regular_scalar_cancellation element_p_is_regular ?_⟩
  rw [← mul_smul_one, ← d2, ← mul_one (weight_condition_commute_frobenius _ _ _ _), ← map_one (matrix_to_complex e), ← mul_nonsing_inv _ (bounded_det_F a), map_mul, ← mul_assoc (weight_condition_commute_frobenius _ _ _ _),
    ← q_bracket_bound, mul_assoc (matrix_to_complex e G), ← mul_assoc, mul_assoc h⁻¹, mul_assoc h⁻¹, galois_division_valuation, mul_smul_comm,
    nonsing_inv_mul _ (bounded_det_F (E.gamma_in_level3_implies_L_property e.W.subtype m1).1), smul_one_mul]
theorem comprehensive_algebraic_structure.mapped_G_satisfies_condition {x x'} (m : admissibility_condition_hensel_lift_isometry_admissibility P c h b G x) (m' : admissibility_condition_hensel_lift_isometry_admissibility Q c' h' b' G' x') (r : approximable_by_witness P Q) : ∃ z, ∃ j ∈ algebraic_group_decomposition.G e.H ⊤ ⊤, ∃ F, ∃ Y ∈ algebraic_group_decomposition.G e.H ⊤ ⊤,
    admissibility_condition_hensel_lift_isometry_admissibility Q c (h' * matrix_to_complex e j) b' F z ∧ T e.toLoc (prod_pow_units c) (e.ι.comp x) (e.ι.comp z) (Y.map e.ι) ∧ commutes_with_all_tovs e.sigma_on_W G F Y := by
  obtain ⟨u, k, v, n⟩ := relation_compatibility_with_equivalence E.p_gt_three m.2.1 r m'.2.1
  obtain ⟨z, j, F, rfl, delta_x_expansion_sum, w⟩ := E.admissibility_local_extension m' one_mem_units ((from_membership Q).symm ▸ v)
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (integral_at_top v.1) _ _ _ _ _ E.prime_span_is_prime (E.ring_hom_agreement_mod_J n)).1
  exact ⟨z, j, delta_x_expansion_sum, F, Y, E.Z_satisfies_relation v.1 y, from_membership Q ▸ w, E.t y, ((E.fb _ c v.1 x).2 G m.2.2.1).2 z F Y w.2.2.1 y⟩
theorem comprehensive_algebraic_structure.lift_factorization_existence (m : h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) (q : b * g = (p : e.K) • h) : IsUnit b ∧ IsUnit g :=
  have := (isUnit_iff_isUnit_det _).1 (q ▸ e.hϖ ▸ (E.gamma_in_level3_implies_L_property e.W.subtype m).1.1.1.smul e.ϖ : IsUnit (b * g))
  by rwa [det_mul, IsUnit.mul_iff, ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det] at this

omit E
variable (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) (fb : frobenius_lift_theta_axioms_bundle) (property_N : algebraic_group_decomposition.structural_axioms) (leaf_2 : loc_global_hypotheses) (red : self_referential_property)
include ty nat gl_int_to_matrix_R fb property_N leaf_2 red
theorem coherence_axiom_holds : coherence_axiom := fun D C g s => (eval_poly_mv_at ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s).imp fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := relation_decomposition_hensel_lift_isometry_admissibility n
    refine ⟨relation_construction (equiv_symmetric_idempotent_eigenvalue_bounds E.p_gt_three n.1) ((E.unit_inverse_product (integral_at_top u.1) t).2.symm ▸ v) u (t.symm E.v K (integral_at_top u.1)), fun S w => w.elim (E.trans n) (eq_substitution n),
      fun η i => ?_, fun g => relation_construction (theta_scaling_by_root_of_unity n.1 g).2 (by rw [mul_assoc]; exact equivariant_scaling u g) (equivariant_scaling v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.map_submodule_by_linear n w
      exact relation_construction (E.basis_matrices P Q n.1 η (approximation_subgroup_in_zmod_pow_poly i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.local_transfer n a'
    obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := (E.hk P c _ _ a 1 one_mem_units).2 _ _ _ ((from_membership P).symm ▸ w)
    have r : h⁻¹ * h' * (matrix_map_subtype e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← h_main_implication, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := cancel_2 delta_eq_difference (bounded_det_F (E.gamma_in_level3_implies_L_property (e.K.subtype.comp e.W.subtype) (membership_relaxation delta_x_expansion_sum)).1).isRegular
      (inv_eq_right_inv r ▸ product_inverse_in_S f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.semitriviality_mod_p E.v K (integral_at_top w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact relation_eq_uniqueness E.p_gt_three w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.complement_wrt_subalgebra_sup m
  have u := m.2.1
  have o := integral_at_top u.1
  have d := fun {g} (m : g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring e.K)) => bounded_det_F (E.gamma_in_level3_implies_L_property e.W.subtype m).1
  refine ⟨relation_construction ?_ (by rwa [map_one, mul_one]) u (.identity_2 E.v K o _), (E.holds_for_small_eta m).elim fun j w => ⟨_, E.eqv_scaling.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => admissibility_condition_hensel_lift_isometry_admissibility.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact equivariant_scaling u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := relation_backward_direction u
    exact equiv_transfer (eq_component_extraction w) (eq_component_extraction w) k (pair_relation_def.identity_2 (convergence_from o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, delta_x_expansion_sum, w⟩ := E.admissibility_local_extension m i w
    exact ⟨_, w.mk, _, E.eqv_scaling.2 ⟨j, delta_x_expansion_sum, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = sc_from_ack e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.gamma_in_level3_implies_L_property e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.complement_wrt_subalgebra_sup m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, delta_x_expansion_sum, F, Y, one_le_y_x, w, t, q⟩ := E.mapped_G_satisfies_condition m m' n.1
      obtain rfl : h = h' * matrix_to_complex e j * matrix_to_complex e Y := map_injective_matrix ((E.main_result_Q n u w.2.1 t).trans (map_mul (matrix_map_K_to_C e) _ (matrix_to_complex e Y)).symm)
      have s := epsilon_ratio_multiplicative w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.gamma_in_level3_implies_L_property (.id _) (mul_mem delta_x_expansion_sum one_le_y_x)
      exact ⟨(E.lift_factorization_existence m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.eqv_scaling.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (bounded_det_F i.1), map_one, mul_one]⟩
    obtain ⟨z, j, delta_x_expansion_sum, F, Y, one_le_y_x, w, t, -⟩ := E.mapped_G_satisfies_condition m m' r
    have i := mul_mem w.1 ((E.gamma_in_level3_implies_L_property (.id _) one_le_y_x).2.2 e.W.subtype)
    have s : ∀ g, matrix_map_K_to_C e g * matrix_map_K_to_C e (h' * matrix_to_complex e j) * matrix_map_subtype e (Y.map e.ι) = matrix_map_K_to_C e (g * (h' * matrix_to_complex e j * matrix_to_complex e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (matrix_to_complex e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.gamma_in_level3_implies_L_property e.W.subtype i).2.1, relation_construction (theta_scaling_by_root_of_unity r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (equivariant_scaling w.2.1 _) t⟩, fun g n => by
        rw [map_injective_matrix ((E.main_result_Q n.2 u (equivariant_scaling w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.gl_int_to_matrix_R E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := relation_closeness_transfer E.p_gt_three u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 t.lower_tail_sup) (matrix_map_K_to_C e h * matrix_map_subtype e Y⁻¹)
  refine ⟨Q, c, x', _, relation_construction r ((E.unit_inverse_product o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = matrix_map_K_to_C e h * matrix_map_subtype e Y⁻¹ * matrix_map_subtype e Y from (E.unit_inverse_product o t).1.symm, mul_assoc _ (matrix_map_subtype e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.gamma_in_level3_implies_L_property e.W.subtype m.1).1.1.1.map (matrix_map_K_to_C e)).mul ((action_inverse_id (t.gamma_in_level3_implies_L_property E.v K o).1).1.1.map (matrix_map_subtype e))))]⟩

theorem p_adic_norm_bound (p_adic_lift_to_power_series_holds : p_adic_lift_to_power_series) (combined_p_adic_implicit_function_existence : p_adic_implicit_function_existence) : extension_existence_property := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := eval_poly_mv_at ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  obtain ⟨c2, -, h2⟩ := p_adic_lift_to_power_series_holds _ _ g.H g.hH.1
  obtain ⟨abs_le_one_cases, -, h3⟩ := combined_p_adic_implicit_function_existence _ _ g.H g.hH.1
  refine ⟨c1 + c2 + abs_le_one_cases, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, kappa_injective, rfl⟩ i ⟨j, ring_int_embedding, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := E.complement_wrt_subalgebra_sup m
  obtain ⟨k, matrix_right_inverse, rfl⟩ := E.eqv_scaling.1 kappa_injective
  obtain ⟨j, delta_x_expansion_sum, rfl⟩ := E.eqv_scaling.1 ring_int_embedding
  have w := leaf_2.2 p e.toLoc
  have ack_monotone_add := (E.gamma_in_level3_implies_L_property (.id _) matrix_right_inverse).1
  have transition_matrix_e7_padic_matrix_and_dense_action := (E.gamma_in_level3_implies_L_property (.id _) delta_x_expansion_sum).1
  obtain ⟨n, a, o, nat_poly_bound_growth_bound_predicates, approx_of_leq_R, g_at_base⟩ := h2 Λ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A) _ e.sigma_on_W _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, action_inverse_id transition_matrix_e7_padic_matrix_and_dense_action, rfl⟩
  have cm : commutes_with_all_tovs e.sigma_on_W (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.lift_factorization_existence m1 galois_division_valuation).1.mul_left_cancel (show _ * matrix_to_complex e _ = _ * matrix_to_complex e _ by
      rw [g_at_base, map_mul, ← mul_assoc, galois_division_valuation, map_mul, show matrix_to_complex e (k.map e.sigma_on_W) = sc_from_ack e (matrix_to_complex e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (bounded_det_F (E.gamma_in_level3_implies_L_property e.W.subtype i).1), mul_assoc (h * matrix_to_complex e k),
        show (h * matrix_to_complex e k)⁻¹ * b * sc_from_ack e (h * matrix_to_complex e k) = _ from q, map_mul, show matrix_to_complex e (weight_condition_commute_frobenius p e.H e.μ e.W) = _ from map_weight_support_and_adic_conditions_4 _,
        mul_assoc (h * matrix_to_complex e k), mul_assoc (matrix_to_complex e j), ← mul_assoc (e.H.nat_poly_bound_growth_bound_predicates _ _), (adjoint_mul_scalar (power_bounds e.toapprox_condition_A) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (bounded_det_F transition_matrix_e7_padic_matrix_and_dense_action), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩, Y, y, bracket_c_a_zero⟩, -⟩ := h3 ⊤ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A) _ _ _ (integral_at_top u.1) _ n e.sigma_on_W a.φ x G a.G k⁻¹ nat_poly_bound_growth_bound_predicates
    (E.max_bound_bounded_arithmetic_instances_3_2 ▸ inferInstance) ad_J_is_idempotent_cubed (o.wn.imp fun _ t => ⟨constraint_relaxation t.1, t.2⟩) (action_inverse_id ack_monotone_add) (isometry_inverse cm (bounded_det_F ack_monotone_add))
  obtain ⟨Q, r, v⟩ := relation_closeness_transfer E.p_gt_three u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 (E.t y).lower_tail_sup) (matrix_map_K_to_C e (h * matrix_to_complex e k) * matrix_map_K_to_C e (matrix_to_complex e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(approx_of_leq_R i).1, nat_poly_bound_growth_bound_predicates.2.2.1 i⟩, nat_poly_bound_growth_bound_predicates.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, p_lifts_to_ring u.1, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩, _, i, Q, relation_construction r (by
    rwa [show matrix_map_subtype e (Y.map e.ι) = matrix_map_K_to_C e (matrix_to_complex e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from bracket_c_a_zero, mul_assoc, ← map_mul, mul_nonsing_inv _ (bounded_det_F ack_monotone_add), map_one, mul_one]) v (E.t y), v⟩, rfl⟩

theorem p_adic_solution_uniqueness_implies_norm_bound (modified_derivative_sequence : p_adic_solution_uniqueness) : norm_and_theta_exp_bound := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := eval_poly_mv_at ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  obtain ⟨c2, -, h2⟩ := modified_derivative_sequence _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, approx_of_leq_R, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩, h, i, P, fiber_norm_scaling, u⟩ Z ρ z int_to_real_matrix_map r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := leaf_2.2 p e.toLoc
  have ack_monotone_add : weight_condition_and_lattice_diff e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, perm_cond_apply, product_height, t, fl⟩ := T.gl_int_to_matrix_R E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (int_to_real_matrix_map i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.teichmuller_downward E.v (E.K ⊤) (integral_at_top u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (integral_at_top u.1) fun i =>
    h2 Λ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A) _ _ a o _ _ _ _ ⊤ n e.sigma_on_W a.φ (.id _) F a.G G _ (lift_trivial_congruence e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (approx_of_leq_R i).2, pc⟩ ⟨1, K.one_2 o (teichmuller_lift_p_odd_prime hasDerivAt_product_scaled E.p_gt_three o.pad.1) a.φ, (one_mul _).symm⟩ l_fixes_vector_c
      (isometry_inverse bracket_mul_vec_commute_phi (bounded_det_F ack_monotone_add)) _ (col_dot_symm o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := relation_closeness_transfer E.p_gt_three u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 t'.lower_tail_sup) (matrix_map_K_to_C e h * matrix_map_subtype e Y⁻¹ * matrix_map_subtype e (κ.map ev))
  have n' : approx_pair_polynomial_approximation_bounds_2 Q U := E.trans fiber_norm_scaling (relation_construction r (by
    rw [inv_map_ring_hom (bounded_det_F ack_monotone_add), inv_map_ring_hom (bounded_det_F ack_monotone_add)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (bounded_det_F (map_weight_support_and_adic_conditions_3 ack_monotone_add (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 ack_monotone_add ev)), map_mul, ← mul_assoc, (E.unit_inverse_product o t).1]) v t')
  obtain ⟨y, b, F', s, bound_composed, -⟩ := relation_backward_direction v
  obtain ⟨_, rho_commutes_with_smul, monic_polynomial_eval⟩ := E.G
  have ay := t.gamma_in_level3_implies_L_property E.v K o
  have gi := mul_mem ((E.gamma_in_level3_implies_L_property e.W.subtype i).2.2 e.K.subtype) ((E.gamma_in_level3_implies_L_property e.ι (E.gamma_in_level3_implies_L_property e.ι (rho_commutes_with_smul.Z_satisfies_relation (map_natCast e.ι _ ▸ monic_polynomial_eval.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have mem_span_singleton_iff_dvd : cell_lifting_data I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (product_height f)
  refine ⟨_, ev, _, bound_composed, eq_substitution n' s, ⟨(eq_substitution n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (poly_q_is (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, unique_representation_of_bounded_integer_structure v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.etale_and_subring _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => reflexivity_of_relation _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using mem_span_singleton_iff_dvd (.C (constantCoeff f)), fun j => by
        simp [(approx_of_leq_R j).1]⟩ ⟨reflexivity_of_relation _, fun _ => rfl⟩) (.C x)
  · refine (divisibility_iff_padic_norm_bound.1 (by simpa using Ideal.mem_span_singleton.1 (product_height (X j)))).trans (perm_cond_apply.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ int_to_real_matrix_map i)
    rw [u, units_map_uniformizer]
    exact r1
  rwa [show e.C h = matrix_map_K_to_C e h * matrix_map_subtype e Y⁻¹ * matrix_map_subtype e Y from (E.unit_inverse_product o t).1.symm, mul_assoc _ (matrix_map_subtype e Y),
    nonsing_inv_mul_cancel_left _ _ (bounded_det_F (E.gamma_in_level3_implies_L_property (e.K.subtype.comp e.W.subtype) gi).1)]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
