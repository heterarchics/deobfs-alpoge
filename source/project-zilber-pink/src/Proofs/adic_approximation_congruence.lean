import Proofs.sigma_frobenius_lift
import Proofs.isometry_lattice_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
open Matrix K A MvPowerSeries IsLocalRing
open filtration_structure_filtration_weight_decomposition (map_weight_support_and_adic_conditions_3 action_inverse_id bounded_det_F bounded_mul_F one_weight_support_and_adic_conditions quotient_ker_map_first relation_mul_limit_integral_valuation product_inverse_in_S inv_map_ring_hom map_weight_support_and_adic_conditions_4)
open modulus_exponent_shifted hiding constraint_relaxation
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
abbrev prop_at_zero_p_adic_approximation_main_3 {Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop} (_ : uniformly_eventually_holds_p_adic_valuation_galois_2 Q) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ}
  [Fact p.Prime] (e : p_adic_data_structure D C p) : Prop := Q e 0
abbrev prop_forall_lambda_zero {Q : ∀ (_ : ℕ) {n l : ℕ}, frobenius_lift_framework.graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop} (_ : uniform_predicate_for_all_primes Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p N N' m : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {P Q : triplet_structure e} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l} {h h' h₃ b : sq_matrix e.s.N e.K}
  {r : PerfectoidData e.toLoc} {G G' Γ k k' : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W)} {G₀ γ : sq_matrix e.s.N e.W} {ε : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W →+* e.w.V} {φ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W}
theorem matrix_map_injective : Function.Injective (matrix_to_complex e) := Matrix.map_injective Subtype.val_injective
theorem unit_determinant_in_group (u : h ∈ algebraic_group_decomposition.G e.H Λ ⊤) : IsUnit h.det := (isUnit_iff_isUnit_det _).1 (pred_pseudoinverse e.hH.1 u).2.1
theorem relation_symmetric_p_adic_approximation_main (x : e.equivalence_mod_G h h') : e.equivalence_mod_G h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (pred_pseudoinverse e.hH.1 a).1, by rw [b, mul_nonsing_inv_cancel_right _ _ (unit_determinant_in_group (membership_relaxation a))]⟩
theorem relation_transitive_p_adic_approximation_main (x : e.equivalence_mod_G h h') (y : e.equivalence_mod_G h' h₃) : e.equivalence_mod_G h h₃ :=
  let ⟨k, a, b⟩ := x; let ⟨k', a', b'⟩ := y; ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem relation_congruence_p_adic_approximation_main (x : e.equivalence_mod_G h h') : e.equivalence_mod_G (e.iterated_twist b N h) (e.iterated_twist b N h') := by
  induction N with
  | zero => exact x
  | succ N ih => exact let ⟨k, a, q⟩ := ih; ⟨_, G_set_map_sigma_closed (.inr rfl) a, by rw [Loc.iterated_twist, Loc.iterated_twist, q, Matrix.map_mul, Matrix.mul_assoc]⟩
theorem b_in_G_top (x : e.full_theorem_hypotheses_bundle Λ e.μ b h) : b ∈ algebraic_group_decomposition.G e.H Λ ⊤ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have t : ∀ {k}, k ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring → k ∈ algebraic_group_decomposition.G e.H Λ ⊤ := fun c =>
    group_mem_map_ring_hom two_ne_zero.isUnit (.id _) (fun _ _ => trivial) le_rfl c
  have s := G_set_map_sigma_closed (.inl rfl) a
  have := mul_mem (mul_mem a (d ▸ mul_mem (mul_mem (t c) (algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T e.μ (u := e.ϖ) trivial trivial))) (t c'))) (pred_pseudoinverse e.hH.1 s).1
  rwa [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ (unit_determinant_in_group s), mul_nonsing_inv_cancel_left _ _ (unit_determinant_in_group a)] at this
theorem Galois_action_preserves_structure (u : b ∈ algebraic_group_decomposition.G e.H Λ ⊤) (w : e.unit_congruence_pair Λ b h G₀) : e.unit_congruence_pair Λ b (e.iterated_twist b N h) (G₀.map (e.sigma_on_W ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N ih =>
    have := map_sigma_preserved_p_adic_approximation_main_2 ih
    rw [pow_succ']
    exact ⟨mul_mem u this.1, this.2.1, by
      rw [Loc.iterated_twist, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_smul]; exact congrArg (b * ·) this.2.2⟩
theorem Galois_element_top (w : e.unit_congruence_pair Λ b h G₀) : e.unit_congruence_pair ⊤ b h G₀ := ⟨membership_relaxation w.1, existence_of_good_chart_and_polynomials w.2.1, w.2.2⟩
theorem local_condition_top {G G' Γ} (o : iterated_pair_data e.toLoc r Λ N b h h' G G' Γ) : iterated_pair_data e.toLoc r ⊤ N b h h' G G' Γ :=
  let ⟨G₀, G₀', γ, w, w', q, s, ⟨g₀, α, α', β, β', a1, a2, a3⟩, n⟩ := o
  ⟨G₀, G₀', γ, Galois_element_top w, Galois_element_top w', q, ⟨⟨existence_of_good_chart_and_polynomials s.wn.1, existence_of_good_chart_and_polynomials s.wn.2⟩, top_monotone_p_adic_approximation_main_4 s.up, s.mapped_G_satisfies_condition⟩,
    ⟨g₀, α, α', β, β', a1, fun k m => ⟨constraint_relaxation (a2 k m).1, (a2 k m).2⟩, a3⟩, n⟩
variable (ε) in
def specialization_property_p_adic_approximation_main : Prop := (∀ i, ε (X i) ∈ maximalIdeal e.w.V) ∧ ∃ s : e.K →+* ℂ, s.comp e.W.subtype = e.w.V.subtype.comp (ε.comp C)
variable (Λ N G) in
def minimal_idempotent_structure : Prop := ∀ ε, specialization_property_p_adic_approximation_main ε → ∃ g ∈ algebraic_group_decomposition.G e.H Λ (⊤ : Subring ℂ), matrix_map_subtype e (G.map ε) = (p : ℂ) ^ N • g
theorem minimal_idempotent_structure.mul (a : minimal_idempotent_structure N Λ G) (b : minimal_idempotent_structure N' Λ G') : minimal_idempotent_structure (N + N') Λ (G * G') := fun ε c =>
  let ⟨_, u, v⟩ := a ε c; let ⟨_, u', v'⟩ := b ε c
  ⟨_, mul_mem u u', by rw [Matrix.map_mul, map_mul, v, v', smul_mul_smul_comm, pow_add]⟩
theorem minimal_idempotent_structure.apply_group_element_at_index (w : frobenius_lift_condition_p_adic_valuation_galois_2 p e.sigma_on_W φ) (a : minimal_idempotent_structure N Λ G) : minimal_idempotent_structure N Λ (G.map φ) := fun ε ⟨c, s, t⟩ => a (ε.comp φ)
  ⟨fun i => by rw [RingHom.comp_apply, w.2.2.1, map_pow]; exact Ideal.pow_mem_of_mem _ (c i) _ (hasDerivAt_product_scaled (p := p)).pos,
    s.comp e.σ.toRingHom, RingHom.ext fun x => (RingHom.congr_fun t (e.sigma_on_W x)).trans (congrArg (fun z => (ε z : ℂ)) (w.2.2.2 x).symm)⟩
theorem divisibility_from_p_power (u : h ∈ algebraic_group_decomposition.G e.H Λ ⊤) (q : matrix_to_complex e γ = (p : e.K) ^ N • h) : minimal_idempotent_structure N Λ (γ.map (C : _ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W)) := fun ε ⟨_, s, t⟩ =>
  ⟨_, group_mem_map_ring_hom two_ne_zero.isUnit s (fun _ _ => trivial) le_rfl u, by
    rw [← map_natCast s, ← map_pow, ← smul_map_commute, ← q]; exact Matrix.ext fun i j => (RingHom.congr_fun t _).symm⟩
theorem minimal_idempotent_structure.exponent_q_P (w : frobenius_lift_condition_p_adic_valuation_galois_2 p e.sigma_on_W φ) (a : minimal_idempotent_structure 1 Λ G) (b : minimal_idempotent_structure N Λ Γ) : minimal_idempotent_structure (2 * N) Λ (exponent_q_P φ G Γ N) := by
  have u : ∀ n : ℕ, minimal_idempotent_structure N Λ (Γ.map (φ ^ n : _ →+* _)) ∧ minimal_idempotent_structure n Λ (iterate_map_multiply φ G n) := fun n => by
    induction n with
    | zero => exact ⟨b, fun ε _ => ⟨1, one_mem _, by rw [iterate_map_multiply, identity_map_ofReal, map_one, pow_zero, one_smul]⟩⟩
    | succ n ih => exact ⟨by rw [pow_succ']; exact (ih.1.apply_group_element_at_index w :), (ih.2.apply_group_element_at_index w).mul a⟩
  exact two_mul N ▸ (u N).1.mul (u N).2
variable (E : comprehensive_algebraic_structure e) (embed_to_r_vector : power_series_ring_properties)
include E
theorem lift_p_exists : Lift p e.sigma_on_W := (E.leaf_2.2 p e.toLoc).2.2.2.1
theorem expression_in_G_top {Y : sq_matrix e.s.N e.w.V} (a : weight_condition_and_lattice_diff e.H Λ Y) (c : algebraic_group_decomposition.comparison_condition (maximalIdeal _) Y 1) : matrix_map_subtype e Y ∈ algebraic_group_decomposition.G e.H Λ ⊤ :=
  let ⟨_, rho_commutes_with_smul, monic_polynomial_eval⟩ := E.G; (E.gamma_in_level3_implies_L_property e.ι (rho_commutes_with_smul.Z_satisfies_relation (map_natCast e.ι _ ▸ monic_polynomial_eval.map e.ι) a c)).2.2 _
theorem weight_function_sieve_bilinear_intersection_axioms {G G' Γ h₁ h₂} (o : iterated_pair_data e.toLoc r Λ N b h h' G G' Γ) (x : e.equivalence_mod_G h₁ h) (y : e.equivalence_mod_G h' h₂) : e.spectral_gap_data N (h₁⁻¹ * h₂) := by
  obtain ⟨_, _, γ, w, -, q, s, -⟩ := o
  obtain ⟨γ', t⟩ := s.up.2.1
  obtain ⟨_, x, rfl⟩ := x
  obtain ⟨_, y, rfl⟩ := y
  obtain ⟨j, -, rfl⟩ := E.eqv_scaling.1 x
  obtain ⟨j', -, rfl⟩ := E.eqv_scaling.1 y
  have u : (p : e.K) ^ N • h' = h₁ * matrix_to_complex e j * matrix_to_complex e γ' := filtration_structure_filtration_weight_decomposition.regular_scalar_cancellation (element_p_is_regular.pow N) (by
    rw [← Matrix.smul_mul, ← q, Matrix.mul_assoc, smul_smul, ← pow_add, ← two_mul]
    exact (by rw [t, smul_map_commute, identity_map_ofReal, map_pow, map_natCast, Matrix.mul_smul, Matrix.mul_one] : _ = h' * (γ * γ').map e.W.subtype).trans
      (congrArg (h' * ·) Matrix.map_mul))
  have v : (p : e.K) ^ N • (h₁⁻¹ * (h' * matrix_to_complex e j')) = matrix_to_complex e (j * γ' * j') := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, u, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _
      (isUnit_of_mul_isUnit_left (det_mul h₁ _ ▸ unit_determinant_in_group w.1)), map_mul, map_mul, Matrix.mul_assoc]
  exact fun a b => (congrArg (· a b ∈ e.W) v).mpr ((j * γ' * j') a b).2
theorem phi_satisfies_lift (Δ : uniformizer_structure Λ P) : frobenius_lift_condition_p_adic_valuation_galois_2 p e.sigma_on_W Δ.a.φ := ⟨E.p_in_weight_set, lift_p_exists E, fun i => (Δ.ok.2.1 i).2, Δ.ok.2.2⟩
theorem local_symbol_condition {modified_derivative_sequence : p_adic_solution_uniqueness} (nb : prop_forall_lambda_zero modified_derivative_sequence e.toLoc) (Δ : uniformizer_structure Λ P) (φ i) : derivation_compatibility_condition_p_adic_valuation_galois_2 e.H Δ.a (e.prod_pow_units Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.inverse_transition_map
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.sigma_on_W Δ.a.φ (.id _) Δ.F Δ.a.G G _ (lift_trivial_congruence e u.1 f) (phi_satisfies_lift E Δ)
    ⟨1, (E.K Λ).one_2 o (teichmuller_lift_p_odd_prime hasDerivAt_product_scaled E.p_gt_three o.pad.1) Δ.a.φ, (one_mul _).symm⟩ l_fixes_vector_c (isometry_inverse bracket_mul_vec_commute_phi ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (derivation_vanishes_via_etale (lift_p_exists E) (E.leaf_2.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
theorem valuation_bound_and_embedding {t : e.w.V} (l : e.v.ν t < 1) (d : t ∣ p) (c : cell_lifting_data (Ideal.span {t}) (e.ι.comp constantCoeff) ε) :
    (∀ x, ε (C x) = e.ι x) ∧ ∀ i, e.v.ν (ε (X i)).1 ≤ e.v.ν t :=
  ⟨RingHom.congr_fun (congruence_implies_equality_pi_adic (x := e.ι) (x' := ε.comp C) hasDerivAt_product_scaled (lift_p_exists E) (E.leaf_2.2 p e.toLoc).2.2.2.2.1.2 (fun z h => krull_intersection_zero (exists_compl_x E.v l d) fun k =>
    Ideal.span_singleton_pow t k ▸ Ideal.mem_span_singleton.2 (h k)) d fun f => c (C f)),
    fun i => divisibility_iff_padic_norm_bound.1 (by simpa using Ideal.mem_span_singleton.1 (c (X i)))⟩
include embed_to_r_vector
theorem main_result_bound (a : weight_condition_and_lattice_diff e.H Λ k) (u : matrix_to_complex e (k.map constantCoeff) ∈ algebraic_group_decomposition.G e.H Λ ⊤) : minimal_idempotent_structure 0 Λ k := fun ε c => by
  obtain ⟨g, g1, g2⟩ := divisibility_from_p_power (m := m) (N := 0) u (by rw [pow_zero, one_smul]) ε c
  have a' := map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 a constantCoeff) C) ε
  have n := Z_satisfies_relation embed_to_r_vector hasDerivAt_product_scaled E.p_in_weight_set (lift_p_exists E) (u := (ε.comp C).comp constantCoeff) (v := ε) rfl (fun i => by simp) c.1
  refine ⟨_, mul_mem (expression_in_G_top E (bounded_mul_F (map_weight_support_and_adic_conditions_3 a ε) (action_inverse_id a')) fun i j => ?_) g1, ?_⟩
  · rw [← ratio_of_values_A1 a', ← Matrix.sub_mul, mul_apply]
    exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (n (k i l))
  · rw [← Matrix.mul_smul, ← g2, ← map_mul, nonsing_inv_mul_cancel_right _ _ (bounded_det_F a')]
theorem existence_trivial_level_one (u : b ∈ algebraic_group_decomposition.G e.H Λ ⊤) (a : index_type_third_coproduct p e.H e.μ Λ G) (w : e.unit_congruence_pair Λ b h (G.map constantCoeff)) : minimal_idempotent_structure 1 Λ G := by
  have s := mul_mem u (G_set_map_sigma_closed (.inl rfl) w.1)
  have := divisibility_from_p_power (m := m) (N := 1) (mul_mem (pred_pseudoinverse e.hH.1 s).1 w.1) (by
    rw [pow_one, ← Matrix.mul_smul, ← w.2.2, nonsing_inv_mul_cancel_left _ _ (unit_determinant_in_group s)]; rfl : matrix_to_complex e (G.map constantCoeff) = _)
  obtain ⟨g, a, rfl⟩ := a
  have a' := map_weight_support_and_adic_conditions_3 (map_weight_support_and_adic_conditions_3 a constantCoeff) (C : _ →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W)
  have := this.mul (main_result_bound E embed_to_r_vector (bounded_mul_F (action_inverse_id a') a) (by
    rw [Matrix.map_mul, inv_map_ring_hom (bounded_det_F a')]
    exact (congrArg (matrix_to_complex e) (property_z_monotone_in_R (map_weight_support_and_adic_conditions_3 a constantCoeff))).symm ▸ (map_one (matrix_to_complex e)).symm ▸ one_mem _))
  rwa [Matrix.map_mul, Matrix.map_mul, map_weight_support_and_adic_conditions_4, map_weight_support_and_adic_conditions_4, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F a')] at this
theorem inverse_transition_map (witt_trunc_lift : ∀ P Q : triplet_structure e, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q P) (Δ : uniformizer_structure Λ P) (m : structure_special_element_closure_congruence P h b) : Δ.k.map constantCoeff ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧
    e.equivalence_mod_G h Δ.h ∧ e.unit_congruence_pair Λ b Δ.h (Δ.a.G.map constantCoeff) := by
  obtain ⟨f1, -, φ, G, f, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := Δ.iso
  obtain ⟨i, P₀, n, u⟩ := Δ.inverse_transition_map
  have q := unit_conjugate embed_to_r_vector hasDerivAt_product_scaled (phi_satisfies_lift E Δ)
  have a := map_weight_support_and_adic_conditions_3 (⟨f1, fun _ _ _ => trivial⟩ : weight_condition_and_lattice_diff e.H ⊤ Δ.k) constantCoeff
  obtain ⟨c, G₁, x, m⟩ := E.complement_wrt_subalgebra_sup m
  obtain ⟨_, _, v, iterate_99⟩ := relation_compatibility_with_equivalence E.p_gt_three u (witt_trunc_lift _ _ n).1 m.2.1
  obtain ⟨x', j, G', rfl, delta_x_expansion_sum, m'⟩ := E.admissibility_local_extension m one_mem_units ((congrArg (shift_le_x · Δ.c _ _) (from_membership P)).mpr v)
  rw [from_membership] at m'
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (integral_at_top u.1) _ _ _ _ _ E.prime_span_is_prime (E.ring_hom_agreement_mod_J iterate_99)).1
  have z : Δ.h * matrix_to_complex e (Δ.k.map constantCoeff) = h * matrix_to_complex e j * matrix_to_complex e Y :=
    map_injective_matrix ((map_mul _ _ _).trans ((E.main_result_Q (witt_trunc_lift _ _ n) u m'.2.1 (E.t y)).trans (map_mul (matrix_map_K_to_C e) _ _).symm))
  have one_le_y_x := E.Z_satisfies_relation u.1 y
  have matrix_right_inverse := E.hensel_lemma_style a ((E.gamma_in_level3_implies_L_property e.W.subtype (by
    rw [← nonsing_inv_mul_cancel_left _ (matrix_to_complex e _) (unit_determinant_in_group i), z]
    exact mul_mem (membership_relaxation (pred_pseudoinverse e.hH.1 i).1) (mul_mem m'.1 ((E.gamma_in_level3_implies_L_property (.id _) one_le_y_x).2.2 _)))).2.2 _)
  have z' : h * matrix_to_complex e j * matrix_to_complex e Y * matrix_to_complex e (Δ.k.map constantCoeff)⁻¹ = Δ.h := by
    rw [← z, Matrix.mul_assoc, ← map_mul, ratio_of_values_A1 a, map_one, Matrix.mul_one]
  refine ⟨matrix_right_inverse, ⟨_, E.eqv_scaling.2 ⟨_, mul_mem (mul_mem delta_x_expansion_sum one_le_y_x) (E.gamma_in_level3_implies_L_property (.id _) matrix_right_inverse).2.1, rfl⟩, by
    rw [← z', map_mul, map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]⟩, i, map_preservation_p_adic_approximation_main_3 Δ.ok.1.wn _, ?_⟩
  have := epsilon_ratio_multiplicative (epsilon_ratio_multiplicative m'.2.2.2 (((E.fb 3 _ u.1 _).2 _ ((E.lift_equiv u.1 f).1 (congruence_condition_map_ring_hom l_fixes_vector_c _ q))).2 _ _ _ m'.2.2.1 y)) (isometry_inverse (phi_galois_ring_map_compat bracket_mul_vec_commute_phi _ q) (bounded_det_F a))
  rwa [z'] at this
theorem quotient_is_reduced : IsReduced (e.W ⧸ Ideal.span {(p : e.W)}) :=
  have : (Ideal.span {(p : e.W)}).IsPrime := E.max_bound_bounded_arithmetic_instances_3_2 ▸ (maximalIdeal.isMaximal e.W).isPrime
  inferInstance
theorem decomposition_existence_p_adic_approximation_main {combined_p_adic_implicit_function_existence : p_adic_implicit_function_existence} (eval_theta : prop_forall_lambda_zero combined_p_adic_implicit_function_existence e.toLoc) (Δ : uniformizer_structure Λ P) (w_of_EE_identity : e.unit_congruence_pair Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.equivalence_mod_G h₃ Δ.h)
    {G : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)} (wn : index_type_third_coproduct p e.H e.μ Λ G) (w : e.unit_congruence_pair Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, compatible_family_truncated_gauge_approximation p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ weight_decomposition_data e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ minimal_idempotent_structure 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * matrix_to_complex e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, cancellation_mod_three⟩ := sl
  obtain ⟨j, delta_x_expansion_sum, rfl⟩ := E.eqv_scaling.1 s2
  have o := Δ.ok.1
  have delta_eq_difference : matrix_to_complex e j ∈ algebraic_group_decomposition.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (matrix_to_complex e j) (unit_determinant_in_group w.1), ← cancellation_mod_three]; exact mul_mem (pred_pseudoinverse e.hH.1 w.1).1 w_of_EE_identity.1
  have cm : commutes_with_all_tovs e.sigma_on_W (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := matrix_map_injective ((E.lift_factorization_existence (membership_relaxation w.1) w.2.2).1.mul_left_cancel (by
    have := w_of_EE_identity.2.2
    rw [cancellation_mod_three, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : is_eisenstein_conjugate p e.H Δ.a e.sigma_on_W constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [unit_conjugate embed_to_r_vector hasDerivAt_product_scaled (phi_satisfies_lift E Δ)]; exact (E.K Λ).one_2 o E.prime_span_is_prime _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := eval_theta Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.nat_poly_bound_growth_bound_predicates.1 (quotient_is_reduced E embed_to_r_vector) fb wn
    ⟨(E.gamma_in_level3_implies_L_property (.id _) delta_x_expansion_sum).1.1, fun a b c => group_mem_implies delta_eq_difference a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, h_zero_set_cover, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.prime_span_is_prime y.1).2 Y y
  obtain ⟨_, rho_commutes_with_smul, monic_polynomial_eval⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, main_result_bound E embed_to_r_vector a1 ?_, delta_x_expansion_sum, cancellation_mod_three⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (bounded_det_F y2), map_mul]
  exact mul_mem delta_eq_difference ((E.gamma_in_level3_implies_L_property (.id _) (rho_commutes_with_smul.aut monic_polynomial_eval (rho_commutes_with_smul.Z_satisfies_relation monic_polynomial_eval y2 (E.max_bound_bounded_arithmetic_instances_3_2 ▸ h_zero_set_cover))).2).2.2 _)
theorem refined_decomposition_existence {modified_derivative_sequence : p_adic_solution_uniqueness} (nb : prop_forall_lambda_zero modified_derivative_sequence e.toLoc) {combined_p_adic_implicit_function_existence : p_adic_implicit_function_existence} (eval_theta : prop_forall_lambda_zero combined_p_adic_implicit_function_existence e.toLoc) (witt_trunc_lift : ∀ P Q : triplet_structure e, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q P) (Δ : uniformizer_structure Λ P)
    (m : structure_special_element_closure_congruence P h b) (sl : e.equivalence_mod_G h h₃) {G : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)} (wn : index_type_third_coproduct p e.H e.μ Λ G) (w : e.unit_congruence_pair Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds Δ.m e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (κ : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) (P' : triplet_structure e), weight_condition_and_lattice_diff e.H Λ κ ∧ strict_weight_vanishing e.H e.μ κ ∧ minimal_idempotent_structure 0 Λ κ ∧
      cell_lifting_data (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ approx_pair_polynomial_approximation_bounds_2 P P' ∧ P'.a ∈ unit_approximation_set D p 3 ∧ period_domain_seminorm_axiom_bundle P' h₃ b ∧
      rep_compatible_with_ring_map Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨matrix_right_inverse, s1, w_of_EE_identity⟩ := inverse_transition_map E embed_to_r_vector witt_trunc_lift Δ m
  obtain ⟨ξ, κ, Y, fa, y, h_minimal_idempotent, delta_x_expansion_sum, cancellation_mod_three⟩ := decomposition_existence_p_adic_approximation_main (r := r) E embed_to_r_vector eval_theta Δ w_of_EE_identity (relation_transitive_p_adic_approximation_main (relation_symmetric_p_adic_approximation_main sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.inverse_transition_map
  have o := Δ.ok.1
  have K := E.K Λ
  have ack_monotone_add : weight_condition_and_lattice_diff e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := embed_to_r_vector p 1 _ _ hasDerivAt_product_scaled E.p_in_weight_set (lift_p_exists E)
  have q := unit_conjugate embed_to_r_vector hasDerivAt_product_scaled r.nat_poly_bound_growth_bound_predicates.1
  have height_bind_le := transfer_condition_along_lift K o (E.K ⊤) (lift_trivial_congruence e u.1 f) ack_monotone_add (local_symbol_condition E nb Δ φ) f2 l_fixes_vector_c bracket_mul_vec_commute_phi le_top z.2.2.1 (z.2.1 _ r.nat_poly_bound_growth_bound_predicates.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ weight_decomposition_data e.H (prod_pow_units Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, taylor_eval_irrelevant_extra_data (pull K o (E.K ⊤) (lift_trivial_congruence e u.1 f) ack_monotone_add (local_symbol_condition E nb Δ φ) E.prime_span_is_prime y.1 y) (prod_pow_units Δ.c).φ (prod_pow_units Δ.c).G⟩
  have one_le_y_x := E.Z_satisfies_relation u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (bounded_det_F (map_weight_support_and_adic_conditions_3 ack_monotone_add _)))
  obtain ⟨P', r', v⟩ := relation_closeness_transfer E.p_gt_three u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 t.lower_tail_sup) (matrix_map_K_to_C e (h₃ * matrix_to_complex e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : approx_pair_polynomial_approximation_bounds_2 P P' := E.trans n (relation_construction r' (by
    rw [show matrix_map_subtype e (Y'.map e.ι) = matrix_map_K_to_C e (matrix_to_complex e Y') from rfl, ← map_mul (matrix_map_K_to_C e), Matrix.mul_assoc, ← map_mul (matrix_to_complex e), e1, map_mul (matrix_to_complex e) (_ * _),
      ← Matrix.mul_assoc, ← cancellation_mod_three, map_mul (matrix_map_K_to_C e)]
    exact u) v t)
  obtain ⟨y', a', E', s, preserves_mem, on⟩ := relation_backward_direction v
  have matrix_left_inverse : (κ * Δ.k.map ξ).map constantCoeff ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (bounded_det_F (E.gamma_in_level3_implies_L_property (.id _) one_le_y_x).1), e1]
    exact mul_mem (mul_mem delta_x_expansion_sum matrix_right_inverse) (E.gamma_in_level3_implies_L_property (.id _) one_le_y_x).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, h_minimal_idempotent, y.1, eq_substitution n' s, preserves_mem, ?_, ⟨φ, f, height_bind_le⟩, E', on, rfl⟩
  obtain ⟨-, k_leq_R_bound, F', card_le_two_pow_T, block_matrix_assembly⟩ := height_bind_le
  exact ⟨_, E.eqv_scaling.2 ⟨_, matrix_left_inverse, rfl⟩, quotient_ker_map_first (quotient_ker_map_first k_leq_R_bound _) _, mul_mem (membership_relaxation w.1) ((E.gamma_in_level3_implies_L_property (.id _) matrix_left_inverse).2.2 _), Δ.c, _, unique_representation_of_bounded_integer_structure v s, φ, _, f,
    congruence_condition_map_ring_hom card_le_two_pow_T _ q, epsilon_ratio_multiplicative w.2.2 (phi_galois_ring_map_compat block_matrix_assembly _ q)⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
