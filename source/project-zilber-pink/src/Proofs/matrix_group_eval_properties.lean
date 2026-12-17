import Proofs.valuation_subring_matrix
import Proofs.valuation_galois_representation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.monic_weighted_homogeneous_structure
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q MvPowerSeries
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.P hiding tower_10_pow_100
open almost_complex_lattice_automorphic.transfer_structure_congruence (map_int_to_rat congruent_mod_N_refl relation_M_symmetric transfer_from_class)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv le_pow_base_bound transpose_2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : fixed_weight_structure T} {I : separating_model_data m} {τ : root_system_parameters T} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}

theorem ev_smul_eq_mul_valuation_integral_closure_galois (t : ℂˣ) (x : T.X) (i) : T.ev (t • x) (m.z i) = t.1 * T.ev x (m.z i) := (m.integer_matrix_one i t x).trans (congrArg (· * _) (pow_one _))
theorem annihilator_is_zero (h : m.integrality_expansion V) (x : T.X) : ∃ t : ℂˣ, m.triplet_structure V (t • x) := by
  obtain ⟨c, k, n⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  obtain ⟨i₀, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.degree_eq_e.1.ne (by simpa using m.degree_eq_e.2 _ k))
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q' := V.valuation.pos_iff.1 ((V.valuation.pos_iff.2 (n _ r)).trans_le (l i₀ (Finset.mem_univ _)))
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [ev_smul_eq_mul_valuation_integral_closure_galois, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, ev_smul_eq_mul_valuation_integral_closure_galois, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (((V.valuation_le_one_iff _).2 (m.ev_preserves_valuation_on_integral_closure (K := ⊤) a _ (m.aeval_monomial_in_V V c))).lt_of_ne fun z => k ⟨c, u, z⟩)
    ((V.valuation_le_one_iff _).2 (m.ev_preserves_valuation_on_integral_closure a _ (b c).2))
theorem ev_rho_action_identity (s : ℂˣ) (g : T.G) (y : T.X) (i) : T.ev (s • g • y) (m.z i) = s.1 * T.ev y (T.ρ g⁻¹ (m.z i)) := by rw [ev_smul_eq_mul_valuation_integral_closure_galois, rho_ev_commute, inv_inv]
theorem phi_evaluation_algebra_map (b : rho_structure s g Φ) (a : s.1 ∈ algebraic_closure_Q_in_C) (i) : Φ (m.z i) = algebraMap algebraic_closure_Q_in_C _ ⟨_, a⟩ * T.ρ g⁻¹ (m.z i) := ev_eq_implies_f_eq_f fun y => by
  rw [b, ev_rho_action_identity, map_mul, AlgHom.commutes]; rfl
theorem mat_inverse_product_identity (g : T.G) : o.mat g * o.mat g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem invertible_matrix_preserved_by_inverse (h : multiplier_structure D D d (o.mat g)) : multiplier_structure D D d (o.mat g⁻¹) :=
  let ⟨_, a, b, _⟩ := scaled_hom_has_inverse h; left_inv_eq_right_inv b (mat_inverse_product_identity g) ▸ a
theorem mat_is_homomorphism (g : T.G) : D.Hom D (o.mat g) := ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1
theorem fixed_point_eigenvalue_one (h : s • g • x = x) : transpose_2 (o.mat g) (o.pr x) = o.pr x := by rw [← o.eqv, ← pr_scalar_invariance s, h]
section
variable (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) (r : m.rational_point_def algebraic_closure_Q_in_C x) (z : T.ev x (m.z (I 0)) = 1)
include G c r z
theorem fixed_point_constant_coeff_condition (h : s • g • x = x) : s.1 * constantCoeff (τ (T.ρ g⁻¹ (m.z (I 0)))) = 1 ∧ s.1 ∈ algebraic_closure_Q_in_C :=
  have a := (congrArg _ (c.2.2.1 _)).trans ((ev_rho_action_identity s g x _).symm.trans (h.symm ▸ z))
  ⟨a, eq_inv_of_mul_eq_one_left a ▸ inv_mem (coeff_in_valuation_bound_substitution G c r _ 0)⟩
omit r z in
theorem coeff_of_invariant_is_invariant (f : galois_fixed_prop C o m x σ) (n : C.is_Galois_equivariant_pair σ (o.pr x) (o.pr x) u) {Ψ} (a : group_action_on_matroid C o m 3 σ u Ψ) {F} (h : Ψ F = F) (b) :
    σ (coeff b (τ F)) = coeff b (τ F) := by
  obtain ⟨A, l, k⟩ := m.congruence_subset fun _ : Unit => F
  obtain ⟨N, triangular_action_conditions, q⟩ := (o.op A).1 l.op
  obtain ⟨t, w⟩ := a.2.2 N A triangular_action_conditions q x x u n congruent_mod_N_refl
  obtain rfl := unit_trivial_if_ev_invariant (t := t) fun i => by rw [← f.1, ← w _ (fixed_point_in_span l.le (m.z_in_gamma_invariant i)), a.2.1]
  exact (congrArg (coeff b) ((congrArg τ h).symm.trans (iterated_power_tower_bounded_height_finiteness G c l.op l.le a.1.1 a.2.1 (by simpa only [one_smul] using w) F (k ())))).symm
end
theorem base_case_zero_index (fn : homomorphism_compatibility) (homogeneous_valuation_locus_equivalence : prime_division_valuation) (main_result_from_fn : galois_equivariance_statement_valuation_frobenius_approximation) (is : Is o 1 C 3 m) (G : hypothesis_structure_nonzero_weights m V p) (B : special_point_condition m V p s g Φ x I τ) (z : T.ev x (m.z (I 0)) = 1)
    (f : ∀ σ, function_definable V 1 σ → galois_fixed_prop C o m x σ ∧ ∃ u, C.is_Galois_equivariant_pair σ (o.pr x) (o.pr x) u ∧ ∀ M : ℕ, M.Coprime p → congruent_mod_n M (u M) 1) : compatible_embedding_structure m V p Φ τ :=
  fun i j b => homogeneous_valuation_locus_equivalence V p _ G.1 (valuation_lt_one_valuation_bound_substitution G) (coeff_in_valuation_bound_substitution G B.is_rat_of.1 B.is_rat_of.2 _ b) ((B.fr i).2 j b) fun σ F => by
  obtain ⟨f, u, n, u1⟩ := f σ F
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  have k := main_result_from_fn D C 3 T o m three_pos dvd_rfl is σ _ _ u Ψ g g n (C.wf _ _ _ _ n).2.2.1 a (equivalence_relation_preservation fn G.1 n (mat_is_homomorphism g) (fixed_point_eigenvalue_one B.pb.2) u1)
  obtain ⟨q, al⟩ := fixed_point_constant_coeff_condition G B.is_rat_of.1 B.is_rat_of.2 z B.pb.2
  have hs : σ s.1 = s.1 := by
    rw [eq_inv_of_mul_eq_one_left q, map_inv₀]; exact congrArg _ (coeff_of_invariant_is_invariant G B.is_rat_of.1 f n a (k _) 0)
  rw [phi_evaluation_algebra_map B.pb.1 al, phi_evaluation_algebra_map B.pb.1 al j, mul_assoc, mul_assoc, ← mul_sub, map_mul, AlgHom.commutes, algebra_map_eq_C, coeff_C_mul, map_mul, hs,
    coeff_of_invariant_is_invariant G B.is_rat_of.1 f n a (by simp only [map_sub, map_mul, map_pow, k, a.2.1])]
theorem theta_proportionality (fn : homomorphism_compatibility) (m0 : transfer_structure_congruence.galois_analytic_division_framework) (is : Is o 1 C 3 m) (hp : p.Prime) (v : transcendental_witness p) (two_pow_le_ack_three : p ≠ 3) (f : galois_fixed_prop C o m x σ)
    (n : C.is_Galois_equivariant_pair σ (o.pr x) (o.pr x) u) (u1 : ∀ M : ℕ, M.Coprime p → congruent_mod_n M (u M) 1) {δ θ a : T.G} {i B} (h : multiplier_structure D D (p ^ i) (o.mat δ))
    (h' : multiplier_structure D D d (o.mat θ)) (c : d.Coprime p) (cm : Commute δ θ) (fx : s • θ • x = x)
    (b : (d : ℚ) • (o.mat θ - map_int_to_rat (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • map_int_to_rat B) (l : a ∈ m.Γ ⊓ matrix_conjugate θ m.Γ) :
    ∃ t : ℂ, ∀ j, σ (T.ev (δ⁻¹ • a • x) (m.z j)) = t * T.ev (θ • δ⁻¹ • a • x) (m.z j) := by
  obtain ⟨_, -, k⟩ := C.lin 3 σ _ _ u three_pos dvd_rfl n
  rw [← mul_smul δ⁻¹]
  obtain ⟨y, w, n', -⟩ := (k _ (pr_maps_into_D_X_representation_galois_scaled_hom (o := o) ((δ⁻¹ * a) • x))).1
  obtain ⟨β, hb, span_of_algebra_map_image, rfl⟩ := fn D D C C σ _ _ _ y u w (mat_is_homomorphism (o := o) (δ⁻¹ * a)) n (o.eqv _ x ▸ n' : C.is_Galois_equivariant_pair σ (transpose_2 _ _) y w)
  obtain ⟨u', wf, -⟩ := (m0 D (transfer_from_class C) σ _ _ u n).1
  obtain ⟨γ, -, e⟩ := (mat_image_characterization is).1 l.1
  obtain ⟨γ', r, e'⟩ := (mat_image_characterization is (g := a * (θ * a⁻¹ * θ⁻¹))).1 (mul_mem l.1 (inv_mem l).2)
  obtain ⟨A₁, a₁⟩ := scaled_hom_integer_matrix_exists (invertible_matrix_preserved_by_inverse h)
  obtain ⟨A₂, a₂⟩ := scaled_hom_integer_matrix_exists h
  obtain ⟨T₁, t₁⟩ := scaled_hom_integer_matrix_exists h'
  obtain ⟨T₂, t₂⟩ := scaled_hom_integer_matrix_exists (invertible_matrix_preserved_by_inverse h')
  obtain ⟨G, q, eta2_over_eta3_cubed⟩ := indicator_nnreal_module_map_teichmuller (α' := o.mat (δ⁻¹ * a)⁻¹) (A₁ := A₁ * γ.1) (A₂ := γ⁻¹.1 * A₂) hp v
    ((Nat.coprime_primes Nat.prime_three hp).2 two_pow_le_ack_three.symm) span_of_algebra_map_image (galois_equivariant_pair_implies_approx_sequence n) (galois_equivariant_pair_implies_approx_sequence n') (C.wf _ _ _ _ n').2.2.1 u1
    (fun N z => ⟨_, (wf.inv N z).2⟩) (by rw [transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.mul_integral_extension_automorphism_2, a₁, ← e, map_mul, smul_mul_assoc])
    (by rw [transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.mul_integral_extension_automorphism_2, a₂, ← mat_inv_preserves_representation e, _root_.mul_inv_rev, inv_inv, map_mul, mul_smul_comm]) (mat_inverse_product_identity _) t₁ t₂ c b (by
      have := eqv_mul_compat_representation_galois_scaled_hom (l_power_denominator_clearing (invertible_matrix_preserved_by_inverse h)) (l_power_denominator_clearing h) (equiv_implies_eqv (unit_in_set_implies_coprime r))
      rw [← e', norm_one_integral_extension_automorphism, mul_one, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at this
      simp only [← map_mul]
      convert this using 2
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, cm.inv_right.eq])
  obtain ⟨η, r', rfl⟩ := lift_to_set_member (homomorphism_unit_property_rational_embedding_idempotent (q ▸ hom_compose (hom_compose (mat_is_homomorphism _) (hom_compose (mat_is_homomorphism _) (mat_is_homomorphism _))) hb) eta2_over_eta3_cubed) eta2_over_eta3_cubed
  obtain ⟨g, r₁, e₁⟩ := mat_image_surjectivity is r'
  have y : transpose_2 β (o.pr x) = o.pr (g • θ • (δ⁻¹ * a) • x) := by
    rw [← mul_smul θ, o.eqv, o.eqv, e₁, q, ← hom_composition_action, mul_assoc β, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_right,
      inv_mul_cancel_right, hom_composition_action, fixed_point_eigenvalue_one fx]
  obtain ⟨Ψ, a⟩ := f.2 _ _ w n'
  obtain ⟨t, mv⟩ := a.2.2 3 m.Γ three_pos (fun g γ r e => (mat_image_characterization is).2 ⟨γ, r, e⟩) _ _ w (y ▸ show C.is_Galois_equivariant_pair σ _ (transpose_2 β (o.pr x)) w from n') congruent_mod_N_refl
  exact ⟨t, fun j => by rw [← mv _ (m.z_in_gamma_invariant j), a.2.1, ev_smul_eq_mul_valuation_integral_closure_galois, ← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g (m.z j) (θ • (δ⁻¹ * _) • x), m.z_in_gamma_invariant j g r₁]⟩
theorem main_implication_chain_B_conclusion : main_theorem_implication_chain_B := by
  intro _ m0 fn t1 inverse_determinant_scalar transfer_prop_a diag_weight_shift inj exists_root_at_places tan main_result_step_three _ secondary_main_result_valuation_bound_substitution product_ratio_from_injectivity_and_comparison submonoid_element_is_nonsingular span_covers_top homogeneous_valuation_locus_equivalence opaque_triple_implication_result tor main_result_from_fn derive_transcendence_axioms_from_chain A_factorial_bound nat_literal_bound unit_l_adic_element theta_log_map rational_approximation_from_special_roots rc D C 𝔱 one
  obtain ⟨ρ⟩ := exists_root_at_places D 𝔱 one
  obtain ⟨T, o, m, is⟩ := sub_fin_succ inverse_determinant_scalar C
  obtain ⟨x, one_point_to_k, r, h1, h2⟩ := main_existence_theorem_representation_galois_scaled_hom inj main_result_step_three product_ratio_from_injectivity_and_comparison submonoid_element_is_nonsingular tor unit_l_adic_element theta_log_map one ρ is
  obtain ⟨N, inverse_matrix_is_positive, hN⟩ := existence_of_dual_basis_decomposition ρ.e ρ.alg
  refine isUnit'_monotone (isUnit'_conj (isUnit'_conj h2 (isUnit'_conj (rc D C 𝔱 one).2 (rational_approximation_from_special_roots D 𝔱 one))) (unit_predicate_implies_finite_dim_field_lift (dense_intersection (dense_intersection h1 (dense_intersection three_ne
    (X_in_W_level_set derive_transcendence_axioms_from_chain A_factorial_bound is r (one_point_to_k ▸ (nat_literal_bound D _ 𝔱 one.1).1)).1)) (dense_intersection (theta_log_map D C 3 T o m three_pos dvd_rfl is).2.1
      (ab_bindall fun i => ab_bindall fun b => dense_intersection (dense_algebraic_membership (ρ.alg i b)) (dense_algebraic_membership (inverse_matrix_is_positive i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, commutator_x, etale_and_subring⟩, rc, rational_approximation_from_special_roots⟩, ⟨⟨G, cp, pt⟩, two_pow_le_ack_three, fx⟩, theta_log_map, gl_inverse_right_action⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((valuation_of_ev_equals_one G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := valuation_unit_preserves_property c (t := (Units.mk0 _ z0)⁻¹) (by simp [(valuation_of_ev_equals_one G c).2])
  obtain ⟨s, Φ, B⟩ := commutator_x _ I τ c fun i => (ev_smul_eq_mul_valuation_integral_closure_galois _ x i).symm.subst (motive := (· ∈ algebraic_closure_Q_in_C)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (ev_smul_eq_mul_valuation_integral_closure_galois _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (pr_scalar_invariance _ x) z
  have x_proj_special := (pr_scalar_invariance (Units.mk0 _ z0)⁻¹ x).trans one_point_to_k
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, function_definable v.V 1 σ → C.is_Galois_equivariant_pair σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → congruent_mod_n M (u M) 1 := fun σ u F n M k =>
    relation_M_symmetric (eqv_implies_divisibility k (by simpa only [norm_one_integral_extension_automorphism, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, mk_indexed_function⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y x_proj_special
  obtain ⟨P, weight_condition_commute_frobenius, eg⟩ := span_covers_top T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := mk_indexed_function δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (unit_trivial_if_ev_invariant (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (transfer_from_class C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, amf_construction, q⟩ := rational_approximation_from_special_roots u u' (2 * i + 1) wf (valuation_bound_from_membership_valuation_subring_matrix_properties_2 t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := mk_indexed_function θ amf_construction
  have al := (fixed_point_constant_coeff_condition G c B.is_rat_of.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (diag_weight_shift T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := theta_log_map 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := theta_log_map _ 0 (k.pow_left 2)
  have E := etale_and_subring _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := transfer_prop_a T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (invertible_matrix_preserved_by_inverse hθ) r)
    fun x => iff_of_true (annihilator_is_zero cp _) (annihilator_is_zero cp _)
  have pair_relation_preserves_integrality := (secondary_main_result_valuation_bound_substitution T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have product_height := opaque_triple_implication_result T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (base_case_zero_index fn homogeneous_valuation_locus_equivalence main_result_from_fn is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [one_point_to_k] at n; exact ⟨x_proj_special.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' weight_condition_commute_frobenius, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using sl2f_apply_one_point ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) pair_relation_preserves_integrality hπ pb f₂ (fun j => pair_relation_preserves_integrality _ (by
      obtain ⟨j', t⟩ := unit_scaling_invariant ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, ev_smul_eq_mul_valuation_integral_closure_galois, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.mem_B_iff_mem_Galois_and_integral.2 ⟨fixed_point_in_span (le θ hθ) (fixes_f_under_conj pb (m.z_in_gamma_invariant j)), (m.mem_B_iff_mem_Galois_and_integral (A := ⊥)).1 ?_ |>.2⟩
      rw [phi_evaluation_algebra_map pb al]
      exact mul_mem (m.integral_closure_top_le_B bot_le (m.coeq_mem_span this)) ((iso.1 _).1 (by rw [rho_inv]; exact m.integral_closure_top_le_B bot_le (m.z_in_A_V_K _ j)))))
    F (fx' σ F).1 fun a r => theta_proportionality fn m0 is hp v two_pow_le_ack_three (fx' σ F) (x_proj_special.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ amf_construction) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have submatrix_2 : ∀ {X : sq_matrix D.n ℂ}, data_structure_height_bounds_and_theta_series_approximation v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (matrix_valuation_subring_mem_iff.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := le_pow_base_bound (o.mat θ)) (g' := le_pow_base_bound (o.mat θ⁻¹)) (fun i a => (gl_inverse_right_action i a).1) (submatrix_2 ?_) (ad_intertwining_map (Rat.castHom ℂ) hθ.2.1.1) (by rw [← mul_integral_extension_automorphism_4, mat_inverse_product_identity, one_integral_extension_automorphism])
      (fun _ => scalar_action_fixes_span amf_construction (ρ.tor _)) e₂ (fun j => eigenvalue_valuation_approximation weight_condition_commute_frobenius (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) product_height (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (gl_inverse_right_action j b).2))
  · have t : o.mat θ - map_int_to_rat (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • map_int_to_rat W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((equiv_int_matrix_implies_p_pow_divisibility (show congruent_mod_n (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact galois_equivariant_pair_implies_approx_sequence n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (data_structure_height_bounds_and_theta_series_approximation.neg_2 ⟨_, embed_to_r_vector (inverse_p_less_than_one hp k _) (smul_zero_is_zero W), ((congrArg le_pow_base_bound t).trans (map_q_matrix_smul _ _)).trans (by rw [pow_one]; rfl)⟩)).of_exists_and_bound ?_
    rw [content_sub]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [content_sub, one_integral_extension_automorphism, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.monic_weighted_homogeneous_structure
