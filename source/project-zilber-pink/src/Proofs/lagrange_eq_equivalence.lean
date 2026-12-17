import Proofs.p_adic_relation_props

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix data_bundle_almost_complex_lattice_automorphic K
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound multiplicative_submultiplicative has_good_index refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q T : triplet_structure e} {y y' : vec_2 D.n ℝ} {α : sq_matrix D.n ℚ}
  {a a' η : sq_matrix D.n (contraction_like_map p)} {c c' : refined_local_solution_data e.w C e.s 3} {h h' : sq_matrix e.s.N ℂ}
theorem eq_component_extraction (u : Eq P Q) : good_homomorphism_data P.y P.a Q.y Q.a := let ⟨d, c, α, a, b, b', _⟩ := u; ⟨d, α, c, a, b, b'⟩
theorem eq_construction (P : triplet_structure e) (c : d.Coprime p) (u : multiplier_structure D D d α) : Eq P ⟨transpose_2 α P.y, semiconj_map p α * P.a, P.E * le_pow_base_bound α⁻¹⟩ :=
  ⟨d, c, α, u, rfl, rfl, by rw [Matrix.mul_assoc, norm_of_unit_mul_inv_eq_one u, Matrix.mul_one]⟩
theorem eq_exists_right (u : good_homomorphism_data P.y P.a y a) : ∃ E, Eq P ⟨y, a, E⟩ := by
  obtain ⟨d, α, c, u, rfl, rfl⟩ := u
  exact ⟨_, eq_construction P c u⟩
theorem eq_exists_left (u : good_homomorphism_data y a P.y P.a) : ∃ E, Eq ⟨y, a, E⟩ P := let ⟨d, α, c, u, a, b⟩ := u; ⟨_, d, c, α, u, a, b, rfl⟩
theorem eq_refl_idempotent_eigenvalue_bounds : Eq P P := ⟨1, Nat.coprime_one_left p, 1, positive_d, (hom_identity_action _).symm, by rw [map_preserves_one_p_adic_valuation_galois_2, one_mul],
  by rw [one_integral_extension_automorphism, Matrix.mul_one]⟩
theorem eq_symm_idempotent_eigenvalue_bounds (u : Eq P Q) : Eq Q P := by
  obtain ⟨d, c, α, u, a, b, b'⟩ := u
  exact ⟨d, c, α⁻¹, inv_integral_extension_automorphism u, by rw [a, ← hom_composition_action, left_inv_2 u, hom_identity_action], by rw [b, ← mul_assoc, inv_det_mul_det_eq_one u, one_mul],
    by rw [← b', Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation u, Matrix.mul_one]⟩
theorem eq_trans_idempotent_eigenvalue_bounds (u : Eq P Q) (u' : Eq Q T) : Eq P T := by
  obtain ⟨d, c, α, u, a, b, f⟩ := u
  obtain ⟨d', c', β, u', a', b', f'⟩ := u'
  exact ⟨_, c'.mul_left c, _, mul_integral_extension_automorphism_3 u' u, by rw [a', a, hom_composition_action], by rw [b', b, map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc],
    by rw [mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, f', f]⟩
theorem eq_respects_sieve_and_relation_foundation (u : Eq P Q) (η) : Eq (P.mul_preservation η) (Q.mul_preservation η) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, (congrArg (· * η) b).trans (mul_assoc _ _ _), f⟩
theorem eq_field_map_congruence (u : Eq P Q) (g) : Eq (P.apply_group_element_at_index g) (Q.apply_group_element_at_index g) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, b, (Matrix.mul_assoc _ _ _).trans (congrArg (_ * ·) f)⟩
theorem eq_from_gamma_data {γ : gl_int D.n} (g : γ ∈ D.tag_of 3) (u : Q.y = multiplicative_action_instance γ P.y) (v : Q.a = semiconj_map p (int_vec_to_rat γ) * P.a) (w : Q.E * le_pow_base_bound (int_vec_to_rat γ) = P.E) :
    Eq P Q := ⟨1, Nat.coprime_one_left p, _, unit_for g, u.trans (hom_group_action_equiv _ _).symm, v, w⟩
theorem eq_preserves (u : Eq P Q) (o : P.base_change_data) : Q.base_change_data := ⟨(eq_component_extraction u).pair_relation_preserves_integrality o.1, (eq_component_extraction u).commutation_with o.2⟩
theorem relation_forward_direction {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (k : a ∈ unit_approximation_set D p 3) (o : c.is_pull_family x y E) : shift_le_x P c x h :=
  ⟨m, eq_preserves (eq_symm_idempotent_eigenvalue_bounds u) ⟨convergence_from o, k.1⟩, _, u, k, E, o, rfl⟩
theorem relation_backward_direction {x} (u : shift_le_x P c x h) : ∃ y a E, Eq P ⟨y, a, h * E⟩ ∧ a ∈ unit_approximation_set D p 3 ∧ c.is_pull_family x y E := by
  obtain ⟨-, -, ⟨y, a, F⟩, u, k, E, o, rfl⟩ := u
  exact ⟨y, a, E, u, k, o⟩
theorem unique_representation_of_bounded_integer_structure {x} (u : shift_le_x P c x h) (v : Eq P Q) : shift_le_x Q c x h :=
  let ⟨_, _, _, w, k, o⟩ := relation_backward_direction u; relation_forward_direction u.1 (eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds v) w) k o
theorem equiv_transfer (u : good_homomorphism_data P.y P.a y a) (v : good_homomorphism_data Q.y Q.a y' a') (k : a ∈ unit_approximation_set D p 3) (r : pair_relation_def e y a y' a') : approximable_by_witness P Q :=
  let ⟨_, u⟩ := eq_exists_right u; let ⟨_, v⟩ := eq_exists_right v; ⟨_, _, u, v, k, r⟩
theorem valuation_lt_one_iff_idempotent_eigenvalue_bounds {R : Type} [CommRing R] {x x' : R →+* e.w.V} : (∀ f, e.v.ν (x' f - x f).1 < 1) ↔ bounded_integer_matrix_independent_structure x x' :=
  forall_congr' fun f => e.toLoc.lower_tail_sup.symm.trans (by rw [Valuation.map_sub_swap]; rfl)
variable (D p) in
def height_bound_monomial_system : Prop := ∀ a ∈ transfer_structure_congruence D p, ∀ y, ∃ y' a', good_homomorphism_data y a y' a' ∧ a' ∈ unit_approximation_set D p 3
theorem lifting_property_sufficient_condition (g : ∀ a ∈ transfer_structure_congruence D p, (∃ N, unit_norm_condition_p_adic_valuation_galois_2 N a) ∧ ∃ d α, Nat.Coprime d p ∧ multiplier_structure D D d α ∧ (semiconj_map p α)⁻¹ * a ∈ unit_approximation_set D p 3) : height_bound_monomial_system D p :=
  fun a u _ => let ⟨d, _, c, v, w⟩ := (g a u).2; ⟨_, _, ⟨d, _, c, inv_integral_extension_automorphism v, rfl, rfl⟩, det_inv_eq_inv_det (p := p) v ▸ w⟩
theorem block_to_move_alt (i : has_good_index e.w C y) : ∃ c ∈ e.𝒜 3, ∃ x E, c.is_pull_family x y E := e.full_system_cond.cover 1 y (Nat.coprime_one_left p) i
variable (h3 : 3 < p)
include h3
theorem equiv_witness_relation (r : approximable_by_witness P Q) (u : good_homomorphism_data P.y P.a y a) (v : good_homomorphism_data Q.y Q.a y' a') (k : a ∈ unit_approximation_set D p 3) (k' : a' ∈ unit_approximation_set D p 3) :
    pair_relation_def e y a y' a' := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  exact pair_relation_def.mul_preservation h3 (η := 1) r j (by rw [mul_one]; exact (eq_component_extraction s).symm.trans u) (by rw [mul_one]; exact (eq_component_extraction t).symm.trans v) k k'
theorem equiv_symmetric_idempotent_eigenvalue_bounds (r : approximable_by_witness P Q) : approximable_by_witness Q P := let ⟨_, _, s, t, j, r⟩ := r; ⟨_, _, t, s, pair_relation_def.preserves_mem h3 r j, pair_relation_def.symm r⟩
theorem equiv_transitive_idempotent_eigenvalue_bounds (r : approximable_by_witness P Q) (r' : approximable_by_witness Q T) : approximable_by_witness P T := by
  obtain ⟨_, _, s, t, j, w⟩ := r'
  obtain ⟨_, _, s', -, j', -⟩ := id r
  exact ⟨_, _, s', t, j', (equiv_witness_relation h3 r (eq_component_extraction s') (eq_component_extraction s) j' j).trans w⟩
theorem equiv_preserved_under_transform (n : height_bound_monomial_system D p) (r : approximable_by_witness P Q) (g : η ∈ transfer_structure_congruence D p) : approximable_by_witness (P.mul_preservation η) (Q.mul_preservation η) := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  obtain ⟨_, _, u, k⟩ := n _ (target_set_mul_closed j.1 g) P'.y
  obtain ⟨_, _, v, k'⟩ := n _ (target_set_mul_closed (pair_relation_def.preserves_mem h3 r j).1 g) Q'.y
  exact equiv_transfer (((eq_component_extraction s).mul_preservation η).trans u) (((eq_component_extraction t).mul_preservation η).trans v) k (pair_relation_def.mul_preservation h3 r j u v k k')
theorem existence_of_valid_Q_relation_factorization_and_transfer_2 (n : height_bound_monomial_system D p) {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (g : a ∈ transfer_structure_congruence D p) (o : c.is_pull_family x y E) :
    ∃ c' x' h', shift_le_x P c' x' h' := by
  obtain ⟨_, _, ⟨d, α, cd, v, rfl, rfl⟩, k⟩ := n a g y
  obtain ⟨c', m', x', E', o'⟩ := block_to_move_alt (e.extract_witness_from_existential_bounded_field_degree_framework d α y v (convergence_from o))
  obtain ⟨j, -, -, w⟩ := (coprime_over_relation h3 m m' cd v o o').symm
  exact ⟨c', x', h * j.map _, relation_forward_direction m' (eq_trans_idempotent_eigenvalue_bounds u ⟨d, cd, α, v, rfl, rfl, by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w]⟩) k o'⟩
theorem relation_closeness_transfer {x x'} (u : shift_le_x P c x h) (n : bounded_integer_matrix_independent_structure x x') (h') : ∃ Q, approximable_by_witness P Q ∧ shift_le_x Q c x' h' := by
  obtain ⟨y, a, E, w, k, o⟩ := relation_backward_direction u
  obtain ⟨y', E', o'⟩ := e.full_system_cond.all c u.1 x'
  obtain ⟨a', r⟩ := exists_a_prime_for h3 (good_theta_instance o o' n) k
  exact ⟨⟨y', a', h' * E'⟩, equiv_transfer (eq_component_extraction w) good_homomorphism_data.identity_2 k r, relation_forward_direction u.1 eq_refl_idempotent_eigenvalue_bounds (r.preserves_mem h3 k) o'⟩
theorem relation_compatibility_with_equivalence {x x'} (u : shift_le_x P c x h) (r : approximable_by_witness P Q) (v : shift_le_x Q c' x' h') : ∃ x'' h'', shift_le_x Q c x'' h'' ∧ bounded_integer_matrix_independent_structure x x'' := by
  obtain ⟨y, a, E, w, k, o⟩ := relation_backward_direction u
  obtain ⟨y', a', E', w', k', o'⟩ := relation_backward_direction v
  obtain ⟨γ, g, s, -⟩ := equiv_witness_relation h3 r (eq_component_extraction w) (eq_component_extraction w') k k' 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨x'', E'', h_compat_residue, n⟩ := existence_of_close_ring_hom (congruence_inverse_group_action_mul g o) s
  obtain ⟨j, -, rfl⟩ := e.full_system_cond.property_downward 3 3 c u.1 c' v.1 _ _ _ _ _ _ h_compat_residue o'
  exact ⟨x'', h' * j, relation_forward_direction u.1 (by rwa [Matrix.mul_assoc]) k' h_compat_residue, n⟩
theorem relation_eq_uniqueness {x} (u : shift_le_x P c x h) (r : approximable_by_witness P Q) (v : shift_le_x Q c x h) : Eq P Q := by
  obtain ⟨y, a, E, w, k, o⟩ := relation_backward_direction u
  obtain ⟨y', a', E', w', k', o'⟩ := relation_backward_direction v
  obtain ⟨γ, g, rfl, rfl⟩ := ((c.fr _ _ _ o).2.2 _ _).1 o'
  refine eq_trans_idempotent_eigenvalue_bounds w (eq_trans_idempotent_eigenvalue_bounds (eq_from_gamma_data g rfl (congruence_implies_equality h3 fun M m c => ?_) ?_) (eq_symm_idempotent_eigenvalue_bounds w'))
  · obtain ⟨γ', g', s, t⟩ := equiv_witness_relation h3 r (eq_component_extraction w) (eq_component_extraction w') k k' M m c
    exact relation_M_transitive (relation_M_symmetric t) (rel_mul_right (fun _ => modular_set_implies_condition k) (to_witness e c g' g s))
  · rw [eq_int_cast_map]; exact Matrix.mul_assoc _ _ _
theorem eta_equals_one_under_conditions (n : height_bound_monomial_system D p) (o : P.base_change_data) (g : η ∈ unit_approximation_set D p 3) (r : approximable_by_witness P (P.mul_preservation η)) : η = 1 := by
  obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
  refine congruence_implies_equality h3 fun M m c => ?_
  obtain ⟨γ, g', s, t⟩ := equiv_witness_relation h3 r u (u.mul_preservation η) k (modular_set_mul_closed k g) M m c
  have := rel_mul_left (integral_iff_unit_everywhere.1 k.2.2) (relation_M_transitive (relation_M_symmetric t) (rel_mul_right (fun _ => modular_set_implies_condition k)
    (to_witness e c g' (one_mem _) (by rw [gl_rep_one]; exact s))))
  rwa [gamma_map_mul_inverse, map_preserves_one_p_adic_valuation_galois_2, one_mul, ← mul_assoc, left_inverse_in_units_set h3 k.1, one_mul] at this
omit h3
theorem exists_lift_etale_ring_hom (leaf_2 : loc_global_hypotheses) (fixed_point_neighborhood_convergence : hensel_lifting_etale) (e : Loc p) {m : ℕ} {R : Type} [CommRing R] (t : Fin m → R) (pad : p_adic_complete_regular p R)
    (etale_and_subring : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
      ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) (x : R →+* e.w.V) : ∃ x' : R →+* e.W, bounded_integer_matrix_independent_structure x (e.ι.comp x') := by
  obtain ⟨⟨-, hϖ, max_bound_bounded_arithmetic_instances_3_2⟩, nat_poly_bound_growth_bound_predicates, -, -, -, -, surjectivity_alpha, -⟩ := leaf_2.2 p e
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have z : ∀ a b : e.w.V, IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ e.w.V.valuation (a - b : ℂ) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; rfl
  have s : Function.Surjective ρ := fun r => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, u⟩ := surjectivity_alpha r
    exact ⟨a, ((z _ _).2 (e.lower_tail_sup.2 u)).symm⟩
  have k : RingHom.ker ρ = Ideal.span {(p : e.W)} := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ s), max_bound_bounded_arithmetic_instances_3_2]
    exact congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))
  let ι := RingHom.quotientKerEquivOfSurjective s
  let ξ := ι.symm.toRingHom.comp ((IsLocalRing.residue _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (ξ (t i))
  obtain ⟨x', ⟨u, -⟩, -⟩ := fixed_point_neighborhood_convergence p m R t pad etale_and_subring e.W _ (k ▸ nat_poly_bound_growth_bound_predicates.2) (k ▸ Ideal.mem_span_singleton_self _) ξ τ hτ
  exact ⟨x', fun f => (z _ _).1 (ι.symm_apply_eq.1 (RingHom.congr_fun u f).symm)⟩
omit [Fact p.Prime] in
theorem power_bounds (s : approx_condition_A) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
omit [Fact p.Prime] in
theorem subring_membership_below_p (e : Loc p) {c : ℕ} (l : c < p) : algebraic_group_decomposition.base_change_data c e.w.V.toSubring := by
  have n : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c.factorial_ne_zero
  obtain ⟨a, b, u⟩ := Nat.isCoprime_iff_coprime.2 (e.v.hp.1.coprime_iff_not_dvd.2 fun t => l.not_ge (e.v.hp.1.dvd_factorial.1 t))
  refine ⟨_, (e.w.V.valuation_le_one_iff _).1 ?_, inv_mul_cancel₀ n⟩
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n), ← not_lt]
  intro t
  have i : ∀ (a : ℤ) (z : ℂ), e.w.V.valuation z < 1 → e.w.V.valuation (a * z) < 1 := fun a z w => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((e.w.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le' w
  have := Valuation.map_add_lt _ (i a _ e.w.lt) (i b _ t)
  rw [show (a * p + b * c.factorial : ℂ) = 1 by exact_mod_cast u, map_one] at this
  exact lt_irrefl _ this
theorem truncated_composition_in_kernel (grp : ring_structure_axiom) (main_result_group_scaling : algebraic_integrality_condition) (leaf_2 : loc_global_hypotheses) (fixed_point_neighborhood_convergence : hensel_lifting_etale) (typeclass_composition : lift_uniqueness_condition) (fb : frobenius_lift_theta_axioms_bundle) (Iwasawa_decomposition : algebraic_group_decomposition.valuation_ring_Iwasawa_decomposition) : self_referential_property := fun D C g ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, main_result_group_scaling⟩ := main_result_group_scaling D C g ite_choice
  obtain ⟨abs_le_one_cases, -, typeclass_composition⟩ := typeclass_composition D C g ite_choice
  obtain ⟨main_result_step_three, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨linear_bound_coefficient, -, Iwasawa_decomposition⟩ := Iwasawa_decomposition _ _ g.H g.hH.1
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨h_main_conjunction, G2, ad_cubed_eq_ad, -⟩ := grp p e he (by omega)
  replace main_result_group_scaling := main_result_group_scaling p e he (by omega)
  replace typeclass_composition := typeclass_composition p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := lifting_property_sufficient_condition ad_cubed_eq_ad
  refine ⟨fun P o => ?_, fun P Q => ⟨eq_symm_idempotent_eigenvalue_bounds, fun r => ⟨equiv_symmetric_idempotent_eigenvalue_bounds h3 r, fun T t => t.elim (equiv_transitive_idempotent_eigenvalue_bounds h3 r) fun t => ?_,
    fun η => equiv_preserved_under_transform h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => relation_closeness_transfer h3 u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 t),
      fun Q => relation_eq_uniqueness h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := block_to_move_alt (u.pair_relation_preserves_integrality o.1)
    obtain ⟨F, v⟩ := eq_exists_left (P := (⟨y, a, (1 : sq_matrix e.s.N ℂ) * E⟩ : triplet_structure e)) u
    have t := relation_forward_direction m v k w
    refine ⟨equiv_transfer u u k (pair_relation_def.identity_2 (u.pair_relation_preserves_integrality o.1)), ⟨F, c, x, t⟩, ?_, fun η => eta_equals_one_under_conditions h3 n o⟩
    obtain ⟨x', iterate_99⟩ := exists_lift_etale_ring_hom leaf_2 fixed_point_neighborhood_convergence e.toLoc c.t ⟨c.list_to_fin_function, c.exists_compl_x⟩ c.etale_and_subring x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := relation_closeness_transfer h3 t iterate_99 ((1 : sq_matrix e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := typeclass_composition 3 c m
    obtain ⟨-, nat_poly_bound_growth_bound_predicates, -, p_lifts_to_ring, -⟩ := leaf_2.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ hasDerivAt_product_scaled (by omega) (power_bounds _) _ _ _ (ok φ l).1 _ e.sigma_on_W x' nat_poly_bound_growth_bound_predicates p_lifts_to_ring
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((weight_condition_commute_frobenius p e.H e.μ e.W * g).map e.W.subtype)⁻¹, equiv_transfer (eq_component_extraction s :) (eq_component_extraction s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, weight_condition_commute_frobenius, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := relation_backward_direction u
    exact existence_of_valid_Q_relation_factorization_and_transfer_2 h3 n u.1 (eq_respects_sieve_and_relation_foundation w η) (target_set_mul_closed k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := relation_compatibility_with_equivalence h3 u r v
    exact ⟨x'', h'', s, valuation_lt_one_iff_idempotent_eigenvalue_bounds.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := relation_backward_direction u
  obtain ⟨y', a', E', w', k', o'⟩ := relation_backward_direction v
  obtain ⟨d, cd, α, hk, (rfl : y' = transpose_2 α y), (rfl : a' = semiconj_map p α * (a * η)), f⟩ := eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds (eq_respects_sieve_and_relation_foundation w η)) w'
  obtain ⟨j, -, fl, t⟩ := coprime_over_relation h3 u.1 v.1 cd hk o o'
  have inverse_mul_self_eq_one_conjugate_transpose_eigenvalue : ∀ k ∈ unit_approximation_set D p 3, k ∈ e.good_p_adic_elements := fun k u => ⟨1, 1, k, u, positive_d, by rw [map_preserves_one_p_adic_valuation_galois_2, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [one_integral_extension_automorphism, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (h_main_conjunction e.good_p_adic_elements (.inl (.inr rfl))).2
  have s := (I _ (inverse_mul_self_eq_one_conjugate_transpose_eigenvalue a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, property_downward⟩ := (I _ (inverse_mul_self_eq_one_conjugate_transpose_eigenvalue _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, right_inverse_in_units_set h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := property_downward c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := main_result_group_scaling _ _ (mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism hk₀) hk) (by rwa [map_preserves_multiplication_p_adic_valuation_galois_2, f₀, ← mul_assoc, inv_det_mul_det_eq_one hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.full_system_cond.property_downward 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (Iwasawa_decomposition ⊤ ℂ e.w.V (subring_membership_below_p e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    matrix_congruence_left_cancellation o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [matrix_congruence_left_cancellation o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4,
        ← mul_assoc, right_inv_2 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
