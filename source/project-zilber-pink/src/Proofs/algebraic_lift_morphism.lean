import Proofs.p_adic_valuation_charts
import Proofs.lagrange_eq_equivalence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition K A
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d M M' M'' : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q : triplet_structure e} {α : sq_matrix D.n ℚ} {η : sq_matrix D.n (contraction_like_map p)}
  {a : refined_local_solution_data e.w C e.s M} {b : refined_local_solution_data e.w C e.s M'} {c c' : refined_local_solution_data e.w C e.s 3} {h h' : sq_matrix e.s.N ℂ} {φ : b.R →+* a.R} {Γ : sq_matrix e.s.N a.R}

variable (e) in
abbrev matrix_map_subtype : sq_matrix e.s.N e.w.V →+* sq_matrix e.s.N ℂ := e.w.V.subtype.mapMatrix
variable (a) in
def prod_pow_units : matrix_inverse_data e.s.N e.s.m a.R := e.prod_pow_units a (Classical.epsilon (matrix_degree_bounded.Lift a))
theorem p_lifts_to_ring (m : a ∈ e.𝒜 M) : matrix_degree_bounded.Lift a (Classical.epsilon (matrix_degree_bounded.Lift a)) := Classical.epsilon_spec (lift_existence_hensel_lift_isometry_admissibility_2 e m)
theorem integral_at_top (m : a ∈ e.𝒜 M) : (prod_pow_units a).base_change_data p e.H e.μ ⊤ := lift_trivial_congruence e m (p_lifts_to_ring m)
variable (e) in
structure comprehensive_algebraic_structure : Prop where
  K : ∀ Λ, hensel_lift_structure p e.H e.μ Λ
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ x, (∃! G, is_eisenstein_conjugate p e.H (prod_pow_units a) e.sigma_on_W x G) ∧ ∀ G, is_eisenstein_conjugate p e.H (prod_pow_units a) e.sigma_on_W x G → index_type_third_coproduct p e.H e.μ ⊤ G ∧
    ∀ x' G' Y, is_eisenstein_conjugate p e.H (prod_pow_units a) e.sigma_on_W x' G' → weight_decomposition_data e.H (prod_pow_units a) (Ideal.span {(p : e.W)}) x x' Y → commutes_with_all_tovs e.sigma_on_W G G' Y
  G : ∃ c, bounded_chart_structure e.H c ∧ IsUnit (c.factorial : e.W)
  leaf_2 : loc_global_hypotheses
  hk : ∀ (P : triplet_structure e) c x h, shift_le_x P c x h → ∀ η ∈ e.good_p_adic_elements, (∃ c' x' h', shift_le_x (P.mul_preservation η) c' x' h') ∧
    ∀ c' x' h', shift_le_x (P.mul_preservation η) c' x' h' → ∃ k ∈ algebraic_group_decomposition.G e.H ⊤ e.w.V.toSubring, strict_weight_vanishing e.H e.μ k ∧ h = h' * k
  basis_matrices : ∀ P Q : triplet_structure e, approximable_by_witness P Q → ∀ η ∈ transfer_structure_congruence D p, approximable_by_witness (P.mul_preservation η) (Q.mul_preservation η)
theorem eval_poly_mv_at (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) (fb : frobenius_lift_theta_axioms_bundle) (property_N : algebraic_group_decomposition.structural_axioms) (leaf_2 : loc_global_hypotheses) (red : self_referential_property) : uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => comprehensive_algebraic_structure e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := main_structure_holds ty nat gl_int_to_matrix_R _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨abs_le_one_cases, h3⟩ := rho_commutes_with_smul property_N g.hH.1
  obtain ⟨main_result_step_three, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := leaf_2.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A), fun M a m x => (h2 ⊤ p _ hasDerivAt_product_scaled (by omega) (power_bounds e.toapprox_condition_A) _ _ _ (integral_at_top m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨abs_le_one_cases, h3, factorial_is_unit_in_ring hasDerivAt_product_scaled (by omega) w.2.1⟩, leaf_2,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (a b φ Γ) in
structure morphism_compatibility_structure (α : sq_matrix D.n ℚ) : Prop where
  aut : weight_condition_and_lattice_diff e.H ⊤ Γ
  le_add_dup : transfer_property_hensel_lift_isometry_admissibility e.toLoc (prod_pow_units a) (prod_pow_units b) φ Γ
  ul : ultrametric_bounded_ultrametric_germ_davenport p φ
  fb : ∀ x G G', is_eisenstein_conjugate p e.H (prod_pow_units a) e.sigma_on_W x G → is_eisenstein_conjugate p e.H (prod_pow_units b) e.sigma_on_W (x.comp φ) G' → commutes_with_all_tovs e.sigma_on_W G G' (Γ.map x)
  on : ∀ x y E, a.is_pull_family x y E → ∃ E', b.is_pull_family (x.comp φ) (transpose_2 α y) E' ∧ E' * le_pow_base_bound α = matrix_map_subtype e (Γ.map x) * E
theorem eq_scaled_up {x x' y E E'} (u : a.is_pull_family x y E) (v : a.is_pull_family x' y E') (n : bounded_integer_matrix_independent_structure x x') : x = x' :=
  ((a.p_adic_norm_bound x y E u y).1 (approximation_from_convergence (convergence_from u))).unique ⟨⟨E, u⟩, bounded_integer_matrix_independent_structure.identity_2⟩ ⟨⟨E', v⟩, n⟩
theorem reduction_to {x x' : a.R →+* e.w.V} (n : bounded_integer_matrix_independent_structure x x') : ∃ π : e.w.V, e.v.ν π < 1 ∧ π ∣ p ∧ cell_lifting_data (Ideal.span {π}) x x' := by
  obtain ⟨f, hf, ht⟩ := a.etale_and_subring
  letI := f.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin e.s.m) (ZMod p)) (a.R ⧸ Ideal.span {(p : a.R)}) := hf
  obtain ⟨k, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := MvPolynomial (Fin e.s.m) (ZMod p))
    (S := a.R ⧸ Ideal.span {(p : a.R)})).1 inferInstance
  choose r hr using fun i => Ideal.Quotient.mk_surjective (g (.X i))
  obtain ⟨π, c, d, d'⟩ := max_bound_bounded_arithmetic_instances_3_2 (e := e.toLoc) p fun i => x' (Sum.elim a.t r i) - x (Sum.elim a.t r i)
  have z : ∀ y : a.R →+* e.w.V, ∀ s ∈ Ideal.span {(p : a.R)}, (Ideal.Quotient.mk (Ideal.span {π})).comp y s = 0 := fun y s m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.span_singleton_le_span_singleton.2 d (ideal_pp_map y (Ideal.mem_map_of_mem y m)))
  have q : ∀ i, Ideal.Quotient.lift _ _ (z x') (Ideal.Quotient.mk _ (Sum.elim a.t r i)) =
      Ideal.Quotient.lift _ _ (z x) (Ideal.Quotient.mk _ (Sum.elim a.t r i)) := fun i =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (d' i))
  have : Ideal.Quotient.lift _ _ (z x') = Ideal.Quotient.lift _ _ (z x) := (RingHom.cancel_right (f := g.toRingHom) hg).1
    (MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext' (RingHom.ext_zmod _ _) fun i => by
      have := q (.inl i)
      rwa [Sum.elim_inl, ← ht, show f (.X i) = g (.C (.X i)) from (g.commutes _).symm] at this) fun i => by
      have := q (.inr i)
      rwa [Sum.elim_inr, hr] at this)
  exact ⟨π, c.elim (fun u => by rw [u, units_map_uniformizer]; exact poly_q_is (e := e.toLoc)) fun ⟨i, u⟩ => u ▸ valuation_lt_one_iff_idempotent_eigenvalue_bounds.2 n _, d, fun s =>
    Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))⟩
theorem from_membership (P : triplet_structure e) : P.mul_preservation 1 = P := congrArg (triplet_structure.mk P.y · P.E) (mul_one _)
theorem one_mem_units : 1 ∈ e.good_p_adic_elements := ⟨1, 1, 1, one_in_modular_set, positive_d, by rw [map_preserves_one_p_adic_valuation_galois_2, mul_one], fun _ _ _ _ _ _ =>
  ⟨1, one_mem _, by rw [one_integral_extension_automorphism, Matrix.mul_one, Matrix.one_mul]⟩⟩
theorem approximation_subgroup_in_zmod_pow_poly (m : η ∈ e.good_p_adic_elements) : η ∈ transfer_structure_congruence D p := let ⟨_, _, _, k, u, v, _⟩ := m; v ▸ target_set_mul_closed (alpha_construction_in_target_set u) k.1
theorem conjugate_in_level3 (h3 : 3 < p) (u : multiplier_structure D D d α) (k : η ∈ unit_approximation_set D p (3 * (d * d))) : semiconj_map p α * (η * semiconj_map p α⁻¹) ∈ unit_approximation_set D p 3 := by
  have s : ∀ κ ∈ unit_approximation_set D p (3 * (d * d)), p_adic_approximation_p_adic_valuation_galois_2 3 (semiconj_map p α * (κ * semiconj_map p α⁻¹)) 1 := fun κ k => by
    have := rel_scaled_mul u.1 u.1 (fun _ => det_is_unit_in_completion u) (fun _ => det_is_unit_in_completion (inv_integral_extension_automorphism u)) k.2.1
    rwa [one_mul, det_mul_inv_eq_one u] at this
  refine ⟨target_set_mul_closed (alpha_construction_in_target_set u) (target_set_mul_closed k.1 (alpha_construction_in_target_set (inv_integral_extension_automorphism u))), s _ k, integral_iff_unit_everywhere.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, det_inv_eq_inv_det u, inv_eq_right_inv (inv_det_mul_det_eq_one u), mul_assoc]
  exact (equiv_iff_valuation.1 (s _ (inverse_in_level_set h3 k)) q).integral_of_close_and_integral (nat_le_pow_T q 3) rho_identity_quotient_lift_trivial

variable (E : comprehensive_algebraic_structure e)
include E
theorem comprehensive_algebraic_structure.p_gt_three : 3 < p := (E.K ⊤).hp.2
theorem comprehensive_algebraic_structure.v : p_adic_complete_regular p e.w.V := (E.leaf_2.2 p e.toLoc).2.2.1
theorem comprehensive_algebraic_structure.p_in_weight_set : p_adic_complete_regular p e.W := (E.leaf_2.2 p e.toLoc).2.1
theorem comprehensive_algebraic_structure.prime_span_is_prime : subspace_data_structure p (Ideal.span {(p : e.W)}) p := teichmuller_lift_p_odd_prime hasDerivAt_product_scaled E.p_gt_three E.p_in_weight_set
theorem comprehensive_algebraic_structure.max_bound_bounded_arithmetic_instances_3_2 : IsLocalRing.maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, h⟩ := (E.leaf_2.2 p e.toLoc).1.2; h.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem comprehensive_algebraic_structure.ring_hom_agreement_mod_J {R : Type} [CommRing R] {x x' : R →+* e.W} (n : bounded_integer_matrix_independent_structure (e.ι.comp x) (e.ι.comp x')) : cell_lifting_data (Ideal.span {(p : e.W)}) x x' :=
  fun f => E.max_bound_bounded_arithmetic_instances_3_2 ▸ fun u => (valuation_lt_one_iff_idempotent_eigenvalue_bounds.2 n f).not_ge ((map_one e.v.ν).ge.trans (divisibility_iff_padic_norm_bound.1 ((map_sub e.ι _ _ ▸ u.map e.ι :).dvd (a := 1))))
theorem comprehensive_algebraic_structure.t {R : Type} [CommRing R] {m : ℕ} {a : matrix_inverse_data e.s.N m R} {x x' : R →+* e.W} {Y} (y : weight_decomposition_data e.H a (Ideal.span {(p : e.W)}) x x' Y) :
    T e.toLoc a (e.ι.comp x) (e.ι.comp x') (Y.map e.ι) := ⟨p, prime_gt_three_satisfies_power_condition E.p_gt_three, ideal_relation_map _ y (ideal_pp_map _)⟩
theorem comprehensive_algebraic_structure.lift_equiv (m : a ∈ e.𝒜 M) {ψ} (f : matrix_degree_bounded.Lift a ψ) {x G} : is_eisenstein_conjugate p e.H (e.prod_pow_units a ψ) e.sigma_on_W x G ↔ is_eisenstein_conjugate p e.H (prod_pow_units a) e.sigma_on_W x G :=
  have l := (E.leaf_2.2 p e.toLoc).2.2.2.1
  ⟨lift_independence e (E.K ⊤) m f (p_lifts_to_ring m) E.p_in_weight_set l, lift_independence e (E.K ⊤) m (p_lifts_to_ring m) f E.p_in_weight_set l⟩
theorem comprehensive_algebraic_structure.matrix_compatibility_under_map (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (l : 3 ∣ M) {g} (c : d.Coprime p) (u : multiplier_structure D D d α) (o : matrix_degree_bounded.Over a b φ g α) :
    morphism_compatibility_structure a b φ g.1 α := by
  have property_N : weight_condition_and_lattice_diff e.H ⊤ g.1 := ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩
  have fl : ∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 e.H (prod_pow_units a) (prod_pow_units b) (a.d i) (RingHom.id _) φ g.1 := fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q
  have le_add_dup : transfer_property_hensel_lift_isometry_admissibility e.toLoc (prod_pow_units a) (prod_pow_units b) φ g.1 := fun A _ => (E.K ⊤).nat _ _ _ (integral_at_top m) A _ _ _ ⊤ φ _ (integral_at_top m') fl
  refine ⟨property_N, le_add_dup, fun A _ I π x y d => (E.K ⊤).congruence_lifting (integral_at_top m) d (integral_at_top m') property_N (fun i j t => o.2.1 i j (by
    have := e.hH.2.2 i; have := e.hH.2.2 j; rw [Fin.lt_def]; omega)) fl x y, fun x G G' f f' => ?_, fun x y F k => ?_⟩
  · obtain ⟨ψ, p1, p2, two_pow_le_ack_three⟩ := e.full_system_cond.nat M M' a m b m' φ g α d c u o _ (p_lifts_to_ring m')
    obtain ⟨Y, y, rfl⟩ := (E.lift_equiv m p1).2 f
    obtain ⟨Y', y', rfl⟩ := f'
    have := le_add_dup _ _ _ (x.comp ψ) (e.sigma_on_W.comp x) Y Y' E.prime_span_is_prime y.1 (taylor_eval_irrelevant_extra_data y _ _) (by
      rw [show (x.comp ψ).comp φ = _ from congrArg x.comp p2]; exact y')
    refine (mul_assoc _ _ _).trans ((congrArg (Y' * ·) ((map_mul x.mapMatrix _ _).symm.trans ((congrArg x.mapMatrix two_pow_le_ack_three).trans
      (map_mul _ _ _)))).trans ?_)
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) this).trans (mul_assoc _ _ _))
  · obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y F k
    rw [unique_idempotent_eigenvalue_bounds E.p_gt_three l u k, Nat.cast_one, one_smul] at w
    exact ⟨F', u', w⟩
theorem comprehensive_algebraic_structure.comp {c : refined_local_solution_data e.w C e.s M''} {φ' Γ'} (m : b ∈ e.𝒜 M') (o : morphism_compatibility_structure a b φ Γ 1) (o' : morphism_compatibility_structure b c φ' Γ' α) :
    morphism_compatibility_structure a c (φ.comp φ') (Γ'.map φ * Γ) α := by
  have q : ∀ {A : Type} [CommRing A] (x : a.R →+* A), (Γ'.map φ * Γ).map x = Γ'.map (x.comp φ) * Γ.map x := fun _ => Matrix.map_mul
  refine ⟨bounded_mul_F (map_weight_support_and_adic_conditions_3 o'.aut φ) o.aut, fun A _ I π x x' Y Y' d n y y' => ?_, fun A _ I π x y d n => ?_, fun x G G' f f' => ?_,
    fun x y F k => ?_⟩
  · obtain ⟨Z, z, -⟩ := ((E.K ⊤).ty _ _ _ (integral_at_top m) A I π (x.comp φ) (x'.comp φ) d fun f => n (φ f)).1
    rw [q, q, ← mul_assoc, o'.le_add_dup A I π _ _ Z Y' d (fun f => n (φ f)) z y', mul_assoc, o.le_add_dup A I π x x' Y Z d n y z, mul_assoc]
  · obtain ⟨z, integer_matrix_one, rfl⟩ := o'.ul A I π (x.comp φ) y d n
    obtain ⟨w, w_of_EE_identity, rfl⟩ := o.ul A I π x z d integer_matrix_one
    exact ⟨w, w_of_EE_identity, rfl⟩
  · obtain ⟨Z, z, -⟩ := (E.fb _ b m (x.comp φ)).1
    rw [commutes_with_all_tovs, q, ← mul_assoc, o'.fb _ Z G' z f', mul_assoc, o.fb x G Z f z, Matrix.map_mul, mul_assoc]
  · obtain ⟨F', u, w⟩ := o.on x y F k
    rw [hom_identity_action] at u
    obtain ⟨F'', u', w'⟩ := o'.on _ y F' u
    exact ⟨F'', u', by rw [w', q, map_mul, Matrix.mul_assoc, ← w, one_integral_extension_automorphism, Matrix.mul_one]⟩
theorem comprehensive_algebraic_structure.inj (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : morphism_compatibility_structure a b φ Γ α) {x x' : a.R →+* e.w.V} (n : bounded_integer_matrix_independent_structure x x')
    (z : x.comp φ = x'.comp φ) : x = x' :=
  let ⟨_, u, v, w⟩ := reduction_to n; modulus_exponent_shifted.inj E.v (E.K ⊤) (integral_at_top m) (integral_at_top m') o.ul u v w z
theorem comprehensive_algebraic_structure.factorization_through_phi (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : morphism_compatibility_structure a b φ Γ α) {z : a.R →+* e.w.V} {x} (u : z.comp φ = e.ι.comp x) :
    ∃ w, z = e.ι.comp w ∧ w.comp φ = x := by
  obtain ⟨y, n⟩ := exists_lift_etale_ring_hom E.leaf_2 etale_lift_kernel_control.fixed_point_neighborhood_convergence e.toLoc a.t ⟨a.list_to_fin_function, a.exists_compl_x⟩ a.etale_and_subring z
  obtain ⟨w, w_of_EE_identity, rfl⟩ := o.ul _ _ _ y x E.prime_span_is_prime (congruent_symm (E.ring_hom_agreement_mod_J (u ▸ fun f => n (φ f))))
  exact ⟨w, E.inj m m' o ((n.close_rings_symm bounded_integer_matrix_independent_structure.identity_2).close_rings_symm (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 (valuation_bound_from_congruence (prime_gt_three_satisfies_power_condition E.p_gt_three).lower_tail_sup fun f =>
    ideal_pp_map e.ι (map_sub e.ι _ _ ▸ Ideal.mem_map_of_mem e.ι (w_of_EE_identity f) :)))) u, rfl⟩
theorem comprehensive_algebraic_structure.unique_representation_of_bounded_integer_structure {x x'} (u : shift_le_x P c x h) (v : shift_le_x P c x' h') (n : bounded_integer_matrix_independent_structure x x') : x = x' ∧ h = h' := by
  obtain ⟨y, a, F, w, k, o⟩ := relation_backward_direction u
  obtain ⟨y', a', F', w', k', o'⟩ := relation_backward_direction v
  obtain ⟨d, cd, α, hk, t1, t2, sum_bounded_by_next_growth⟩ := eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds w) w'
  obtain ⟨γ, g, rfl⟩ := lift_to_set_member hk cd three_pos (abs_le_one_cases E.p_gt_three) (mul_mem_of_mem E.p_gt_three k ((show a' = _ from t2) ▸ k'))
  have one_le_two_pow_nat := congruence_group_action_mul g (show c.is_pull_family x' (multiplicative_action_instance γ y) F' from hom_group_action_equiv γ y ▸ (show y' = _ from t1) ▸ o')
  obtain rfl := eq_scaled_up o one_le_two_pow_nat n
  exact ⟨rfl, matrix_congruence_left_cancellation o (by
    rw [← show h' * (F' * le_pow_base_bound (int_vec_to_rat γ)) = h * F from (Matrix.mul_assoc _ _ _).symm.trans sum_bounded_by_next_growth, ← unique_idempotent_eigenvalue_bounds E.p_gt_three dvd_rfl o one_le_two_pow_nat])⟩
theorem comprehensive_algebraic_structure.commutator_x {x x'} (u : shift_le_x P c x h) (u' : shift_le_x (P.mul_preservation η) c' x' h') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z φ φ' Γ Γ' α, morphism_compatibility_structure a c φ Γ 1 ∧
    morphism_compatibility_structure a c' φ' Γ' α ∧ RingHom.comp z φ = x ∧ RingHom.comp z φ' = x' ∧ h * matrix_map_subtype e (Γ.map z) = h' * matrix_map_subtype e (Γ'.map z) ∧ ∀ Q z' k k', approximable_by_witness Q P →
      bounded_integer_matrix_independent_structure z z' → shift_le_x Q c (z'.comp φ) k → k * matrix_map_subtype e (Γ.map z') = k' * matrix_map_subtype e (Γ'.map z') → shift_le_x (Q.mul_preservation η) c' (z'.comp φ') k' := by
  have h3 := E.p_gt_three
  obtain ⟨y, a₀, F, w, kappa_injective, o⟩ := relation_backward_direction u
  obtain ⟨y', a', F', w', matrix_right_inverse, o'⟩ := relation_backward_direction u'
  obtain ⟨d, cd, β, hk, (rfl : y' = transpose_2 β y), (rfl : a' = semiconj_map p β * (a₀ * η)), (t : h' * F' * le_pow_base_bound β = h * F)⟩ :=
    eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds (eq_respects_sieve_and_relation_foundation w η)) w'
  have X := convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o)
  have c1 := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  obtain ⟨a, admissible_from_relation, ξ, φ, g, ⟨G, s⟩, rfl, v⟩ := e.full_system_cond.image_set_under_morphism 1 d β y c' u'.1 x' F' c1 cd hk X o'
  obtain ⟨b, graded_alg_hom_iterated, index_map_2, φ', g', ⟨G', s'⟩, rfl, v'⟩ := e.full_system_cond.image_set_under_morphism 1 d 1 y c u.1 x F c1 cd (norm_one_is_unit hk.1) X ((hom_identity_action y).symm ▸ o)
  obtain ⟨f, auxiliary_complex_matrix_G_result, ψ, ψ', j, j', z, r, r', rfl, rfl, G'', s''⟩ := e.full_system_cond.meet _ a admissible_from_relation b graded_alg_hom_iterated ξ index_map_2 y G G' s s'
  have one_le_I_one := E.comp graded_alg_hom_iterated (E.matrix_compatibility_under_map auxiliary_complex_matrix_G_result graded_alg_hom_iterated l c1 positive_d r') (E.matrix_compatibility_under_map graded_alg_hom_iterated u.1 l c1 positive_d v')
  have one_le_two_pow_nat := E.comp admissible_from_relation (E.matrix_compatibility_under_map auxiliary_complex_matrix_G_result admissible_from_relation l c1 positive_d r) (E.matrix_compatibility_under_map admissible_from_relation u'.1 l cd hk v)
  refine ⟨_, f, auxiliary_complex_matrix_G_result, z, _, _, _, _, β, one_le_I_one, one_le_two_pow_nat, rfl, rfl, ?_, fun Q z' k k' R n q t' => ?_⟩
  · obtain ⟨solve_linear_system, p1, q_bracket_bound⟩ := one_le_I_one.on z y _ s''
    obtain ⟨zmod_two, p2, pm_identity⟩ := one_le_two_pow_nat.on z y _ s''
    rw [hom_identity_action] at p1
    refine matrix_congruence_left_cancellation s'' ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← q_bracket_bound, ← pm_identity, one_integral_extension_automorphism, Matrix.mul_one, unique_idempotent_eigenvalue_bounds h3 dvd_rfl p1 o, unique_idempotent_eigenvalue_bounds h3 dvd_rfl p2 o',
      ← Matrix.mul_assoc, t]
  obtain ⟨y₁, a₁, F₁, w₁, k₁, o₁⟩ := relation_backward_direction q
  obtain ⟨γ, g, sp, cg⟩ := equiv_witness_relation h3 R (eq_component_extraction w₁) (eq_component_extraction w) k₁ kappa_injective (d ^ 2) (pow_pos hk.1 2) (cd.pow_left 2)
  obtain ⟨h_inductive_2, G₁, s₁, n'⟩ := existence_of_close_ring_hom s'' (approximation_symm sp)
  obtain ⟨solve_linear_system, p1, q_bracket_bound⟩ := one_le_I_one.on h_inductive_2 _ _ s₁
  obtain ⟨zmod_two, p2, pm_identity⟩ := one_le_two_pow_nat.on h_inductive_2 _ _ s₁
  rw [hom_identity_action] at p1
  obtain rfl := E.inj auxiliary_complex_matrix_G_result u.1 one_le_I_one (n'.close_rings_symm n) (eq_scaled_up p1 (congruence_inverse_group_action_mul g o₁) fun f => n'.close_rings_symm n _)
  have κ := modular_set_mul_closed (modular_set_mul_closed (unit_in_level_set h3 (gamma_construction_in_special_set g)) k₁) (inverse_in_level_set h3 kappa_injective)
  refine relation_forward_direction u'.1 (eq_trans_idempotent_eigenvalue_bounds (eq_respects_sieve_and_relation_foundation w₁ η) ⟨_, cd.mul_left c1, _, mul_integral_extension_automorphism_3 hk (unit_for g), by rw [hom_composition_action, hom_group_action_equiv]; rfl, ?_, ?_⟩)
    (modular_set_mul_closed (conjugate_in_level3 h3 hk ⟨κ.1, sq d ▸ right_inverse_in_units_set h3 kappa_injective.1 ▸ rel_mul_right (integral_iff_unit_everywhere.1 kappa_injective.2.2) cg, κ.2.2⟩) matrix_right_inverse) p2
  · change _ * _ = _ * (a₁ * η)
    simp only [map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc]
    rw [← mul_assoc _ (semiconj_map p β), inv_det_mul_det_eq_one hk, one_mul, ← mul_assoc _ a₀, left_inverse_in_units_set h3 kappa_injective.1, one_mul]
  · change k' * zmod_two * _ = k * F₁
    rw [mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, Matrix.mul_assoc k', pm_identity, ← Matrix.mul_assoc k', ← t', Matrix.mul_assoc k, ← q_bracket_bound, one_integral_extension_automorphism, Matrix.mul_one,
      unique_idempotent_eigenvalue_bounds h3 dvd_rfl p1 (congruence_inverse_group_action_mul g o₁), Matrix.mul_assoc, Matrix.mul_assoc, ← is_unit_inverse, norm_of_unit_mul_inv_eq_one (unit_for g), Matrix.mul_one]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
