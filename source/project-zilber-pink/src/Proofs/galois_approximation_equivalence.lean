import Proofs.derivation_compatible_ring_homomorphism
import Proofs.local_global_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound renaming_disjoint_prop structure_main_conditions local_data_structure_local_embedding_approximation_2)

theorem commuting_map_matrix_identity {n : ℕ} {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] {x : R →+* A} {x' : R' →+* A} {φ φ' σ} {G G'} {Γ : sq_matrix n A}
    (h : x.comp φ = RingHom.comp σ x) (h' : x'.comp φ' = σ.comp x') (c : commutes_with_all_tovs σ (G.map x) (G'.map x') Γ) (j : ℕ) :
    (iterate_map_multiply φ' G' j).map x' * Γ = Γ.map (σ ^ j : A →+* A) * (iterate_map_multiply φ G j).map x := by
  induction j with
  | zero => simp [iterate_map_multiply, identity_map_ofReal]
  | succ j ih =>
    have u : ∀ g : sq_matrix n R, (g.map φ).map x = (g.map x).map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h _
    have u' : ∀ g : sq_matrix n R', (g.map φ').map x' = (g.map x').map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h' _
    rw [iterate_map_multiply, iterate_map_multiply, Matrix.map_mul, Matrix.map_mul, u, u', mul_assoc, c, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, mul_assoc, pow_succ']
    rfl
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N d k : ℕ} {α β : sq_matrix D.n ℚ} {y y' : vec_2 D.n ℝ} {E E' : symplectic_change_of_basis e}
  {κ κ' : sq_matrix D.n (contraction_like_map p)}
theorem p_power_coprime_condition (h : multiplier_structure D D (d * p ^ k) α) (c : d.Coprime p) (u : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α)) (u' : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α⁻¹)) : multiplier_structure D D (p ^ k) α := by
  have t : ∀ α : sq_matrix D.n ℚ, (∃ A, frobenius_lift_framework.map_int_to_rat A = ((d * p ^ k : ℕ) : ℚ) • α) → (∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α)) → ∃ A, frobenius_lift_framework.map_int_to_rat A = ((p ^ k : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => den_one_iff_int_mul.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ k : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (Nat.pos_of_mul_pos_left (height_module_rank_nonneg c)).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine norm_le_one_denominator_coprime (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (nat_le_pow_T _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := iff_integral_extension_automorphism.1 h
  exact iff_integral_extension_automorphism.2 ⟨pow_pos hasDerivAt_product_scaled.pos k, h1, h2, h3, t _ h4 u, t _ h5 u'⟩
theorem max_bound_bounded_arithmetic_instances_3_2 {a : e.w.V} (h : IsUnit a) : 1 ≤ e.v.ν a.1 := by
  obtain ⟨u, h⟩ := h.exists_right_inv
  have := congrArg (fun z : e.w.V => e.v.ν z.1) h
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuation_power_set_bound _).1 u.2)
theorem e_operators_on_grade_two {a : partition_data e L} {ξ} (h : a.is_pull_family ξ y E) (h' : a.is_pull_family ξ y' E') : ∃ γ ∈ D.tag_of L, E' * le_pow_base_bound (int_vec_to_rat γ) = E :=
  let ⟨γ, g, _, u⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'; ⟨γ, g, eq_int_cast_map γ ▸ u⟩
theorem pfaffian_as_determinant_of_submatrix {A : Type} [CommRing A] (G : sq_matrix e.s.N A) : restricted_submatrix_determinant e.H e.μ G = (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    show _ ↔ _ = 2
    omega) (of fun i j : {c // e.s.w c = 2} => G i.1 j.1)
theorem delta_power_in_integral_ring (N : ℕ) : semiconj_map p (e.δ ^ N) ∈ unit_approximation_set D p 3 := by
  induction N with
  | zero => rw [pow_zero, map_preserves_one_p_adic_valuation_galois_2]; exact one_in_modular_set
  | succ N u => rw [pow_succ, map_preserves_multiplication_p_adic_valuation_galois_2]; exact modular_set_mul_closed u (e.M_of.opaque_composition_claim.1.elim fun _ h => power_construction_in_modular_set h e.M_of.opaque_composition_claim.2.2.1)
theorem delta_power_fixes_y0 (N : ℕ) : transpose_2 (e.δ ^ N) D.y₀ = D.y₀ := by
  induction N with
  | zero => exact hom_identity_action _
  | succ N u => rw [pow_succ, hom_composition_action, fixed_point_eigenvalue_one e.M_of.opaque_composition_claim.2.1, u]
variable (e) in
abbrev int_to_complex_vec : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem embedding_commutes_with_sigma_power (n : ℕ) (w) : int_to_complex_vec e ((e.sigma_on_W ^ n) w) = (e.v.σ.toRingHom ^ n) (int_to_complex_vec e w) :=
  RingHom.congr_fun (computable_pred_comp_computable_function_closure_5 (x := int_to_complex_vec e) (φ := e.sigma_on_W) (σ := e.v.σ.toRingHom) (RingHom.ext fun w => e.hK.1 w.1) n) w
section
variable {a a' : partition_data e L} {ξ index_map_2 Γ}
theorem cancellation_after_p_power_scaling (implies_E : almost_complex_lattice_automorphic.E.is_constructible_curve D) (o : a.is_pull_family ξ y E) (h : (p : ℂ) ^ k • (E * le_pow_base_bound α) = (p : ℂ) ^ k • (E * le_pow_base_bound β)) : α = β := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => congrFun (implies_E (fun i => (α - β) i j) fun y' m => funext fun r => ?_) i)
  have := ((a.fr _ _ _ o).2.1.2.2.1 (unit_conjugate (int_to_rat_coe fun i => (α - β) i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, mul_apply, unit_conjugate, int_to_rat_coe, mul_sub, sub_eq_zero] using congrFun₂ (smul_right_injective _ (zeta_eval_pair (K := ℂ) (p := p) k) h) r j) y' m
  rw [embed_right_real, almost_complex_lattice_automorphic.L.ad_complex_lifts_real] at this
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ r).trans (congrFun this r))
theorem submatrix_is_type_A (implies_E : almost_complex_lattice_automorphic.E.is_constructible_curve D) (t : principal_element_conditions e N a a' κ α y ξ index_map_2 Γ) (t' : principal_element_conditions e N a a' κ' β y' ξ index_map_2 Γ) (o : renaming_disjoint_prop e.w D β) : renaming_disjoint_prop e.w D α := by
  obtain ⟨-, -, E, E', u, u', t⟩ := t
  obtain ⟨h, -, F, F', v, v', t'⟩ := t'
  obtain ⟨γ, g, rfl⟩ := e_operators_on_grade_two u v
  obtain ⟨γ', g', rfl⟩ := e_operators_on_grade_two v' u'
  rw [cancellation_after_p_power_scaling (α := α) (β := int_vec_to_rat γ' * β * int_vec_to_rat γ) (k := 2 * N) implies_E u' (by
    rw [t, ← Matrix.mul_assoc, ← t', mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])]
  exact product_preserves_pade_approximation_main (unit_for g) (product_preserves_pade_approximation_main h (implies_pade_approximation_main ⟨1, Nat.coprime_one_left p, unit_for g'⟩) o) (implies_pade_approximation_main ⟨1, Nat.coprime_one_left p, unit_for g⟩)
variable (leaf_2 : loc_global_hypotheses) {φ : a.R →+* a.R} (l : matrix_degree_bounded.Lift a φ) {x : a.R →+* e.W}
include leaf_2 l
theorem galois_descent (K : modulus_exponent_shifted.hensel_lift_structure p e.H e.μ ⊤) (m : a ∈ e.𝒜 L) (f : matrix_degree_bounded.strict_weight_vanishing (e.Φ a φ)) (h : ∀ G, lift_compatibility_condition e a e.sigma_on_W x G → strict_weight_vanishing e.H e.μ G) :
    x.comp φ = e.sigma_on_W.comp x ∧ lift_compatibility_condition e a e.sigma_on_W x ((e.Φ a φ).map x) := by
  obtain ⟨-, P, -, w_param_2, -⟩ := leaf_2.2 p e.toLoc
  have o := modulus_exponent_shifted.lift_trivial_congruence e m l
  have d := modulus_exponent_shifted.teichmuller_lift_p_odd_prime K.hp.1 K.hp.2 P
  have q := modulus_exponent_shifted.lift_congruence_comp (x := x) l w_param_2
  obtain ⟨⟨Y, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d q
  obtain ⟨g, component_x, eg⟩ := o.wn
  have r := K.semitriviality_mod_p o d q t (cancel_2 (quotient_ker_map_first (shifted_value.1 f) x) (by
    rw [show e.Φ a φ = _ from eg, Matrix.map_mul, map_weight_support_and_adic_conditions_4, det_mul, weight_condition_commute_frobenius, det_diagonal]
    exact (IsRegular.prod fun _ _ => P.1.pow _).mul (bounded_det_F (map_weight_support_and_adic_conditions_3 component_x x)).isRegular) (h _ ⟨φ, l, Y, t, rfl⟩))
  exact ⟨r, φ, l, 1, r ▸ K.one_2 o d _, (one_mul _).symm⟩
theorem adic_contractive_fixed_point (h : x.comp φ = e.sigma_on_W.comp x) : ∃ n, 0 < n ∧ ∀ r, (e.sigma_on_W ^ n) (x r) = x r := by
  obtain ⟨-, P, -, -, commutator_maps_B_to_L, -⟩ := leaf_2.2 p e.toLoc
  obtain ⟨f, etale_and_subring, -⟩ := a.etale_and_subring
  obtain ⟨n, n0, u⟩ := amf_construction _ (project_onto_lie_g p e.W) f etale_and_subring x (weight_decomposition_data.span_t_le_R_one x) e.sigma_on_W (weight_decomposition_data.span_t_le_R_one _) fun w => by
    obtain ⟨b, hb, l⟩ := (e.hK.2 w.1.1).1 w.1.2 1 one_pos
    obtain ⟨n, n0, hn⟩ := cyclotomic_element_periodic_under_complex_automorphism e.v.σ.toRingHom hasDerivAt_product_scaled hb
    have ν : ∀ n c, e.v.ν ((e.v.σ.toRingHom ^ n) c) = e.v.ν c := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n u => exact fun c => pow_succ e.v.σ.toRingHom n ▸ (u _).trans (e.v.fr c).1
    refine ⟨n, n0, by_contra fun k => (max_bound_bounded_arithmetic_instances_3_2 ((is_unit_of_not_dvd_maximal P (option_degree_weight leaf_2 _).2.2.1 (mt Ideal.mem_span_singleton.2 k)).map e.ι)).not_gt ?_⟩
    show e.v.ν (int_to_complex_vec e _) < 1
    rw [map_sub, embedding_commutes_with_sigma_power, ← sub_add_sub_cancel _ b]
    nth_rw 1 [← hn]
    exact (e.v.le_add_dup _ _).trans_lt (max_lt (by rwa [← map_sub, ν]) (by rwa [e.v.ν.map_sub]))
  have := P.2
  exact ⟨n, n0, RingHom.congr_fun (semitriviality_mod_p hasDerivAt_product_scaled commutator_maps_B_to_L l (x := (e.sigma_on_W ^ n).comp x) (by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← RingHom.mul_def, ← RingHom.mul_def, pow_mul_comm']) h
    fun r => Ideal.mem_span_singleton.1 (u r))⟩
end
variable {a a' : partition_data e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : multiplier_structure D D p e.δ ∧ renaming_disjoint_prop e.w D e.δ) (m : a ∈ e.𝒜 3) (l : matrix_degree_bounded.Lift a φ)
  (f : matrix_degree_bounded.strict_weight_vanishing (e.Φ a φ))
include h3 hδ m l f
theorem ultrafilter_prod (o : Prop) (c : d.Coprime p) (N : ℕ) : ∀ x β E, (o → multiplier_structure D D d β) → a.is_pull_family x (transpose_2 β D.y₀) E → ∃ α β' E', multiplier_structure D D (p ^ N) α ∧
    semiconj_map p α ∈ unit_approximation_set D p 3 ∧ (o → multiplier_structure D D d β') ∧ α * β = β' * e.δ ^ N ∧ a.is_pull_family (x.comp (φ ^ N)) (transpose_2 α (transpose_2 β D.y₀)) E' ∧
    (p : ℂ) ^ N • (E' * le_pow_base_bound α) = ((iterate_map_multiply φ (e.Φ a φ) N).map x).map e.w.V.subtype * E := by
  induction N with
  | zero => exact fun x β E h u => ⟨1, β, E, positive_d, pow_zero e.δ ▸ delta_power_in_integral_ring 0, h, by simp, by rwa [hom_identity_action], by
      rw [iterate_map_multiply, identity_map_ofReal, identity_map_ofReal, one_integral_extension_automorphism, pow_zero, one_smul, Matrix.mul_one, Matrix.one_mul]⟩
  | succ N ih =>
    intro x β E h u
    obtain ⟨γ, g, β₁, h₁, r, F, F', v, v', w⟩ : ∃ γ ∈ D.tag_of 3, ∃ β', (o → multiplier_structure D D d β') ∧ e.δ * int_vec_to_rat γ * β = β' * e.δ ∧
        matrix_degree_bounded.shift_le_x a a p φ (e.Φ a φ) (e.δ * int_vec_to_rat γ) x (transpose_2 β D.y₀) := by
      by_cases n : o
      · obtain ⟨γ, g, β', k⟩ := e.full_system_cond.exists_gamma_beta_factorization a m φ d β x E l f c (h n) u
        exact ⟨γ, g, β', fun _ => k.1, k.2⟩
      · obtain ⟨γ, g, -, k⟩ := e.full_system_cond.ord a m φ l f x _ E u
        exact ⟨γ, g, e.δ * int_vec_to_rat γ * β * e.δ⁻¹, fun z => (n z).elim, by rw [mul_assoc _ _ e.δ, left_inv_2 hδ.1, mul_one], k⟩
    obtain rfl := unique_idempotent_eigenvalue_bounds h3 dvd_rfl v u
    have t : transpose_2 (e.δ * int_vec_to_rat γ) (transpose_2 β D.y₀) = transpose_2 β₁ D.y₀ := by rw [← hom_composition_action, r, hom_composition_action, fixed_point_eigenvalue_one e.M_of.opaque_composition_claim.2.1]
    obtain ⟨α, β', E', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := ih _ β₁ F' h₁ (t ▸ v')
    refine ⟨α * (e.δ * int_vec_to_rat γ), β', E', by simpa only [pow_succ, mul_one] using mul_integral_extension_automorphism_3 a1 (mul_integral_extension_automorphism_3 hδ.1 (unit_for g)), by
      rw [map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2]; exact modular_set_mul_closed a2 (modular_set_mul_closed (pow_one e.δ ▸ delta_power_in_integral_ring 1) (unit_in_level_set h3 (gamma_construction_in_special_set g))), a3,
      by rw [mul_assoc, r, ← mul_assoc, a_le_t_minus_invR_times_J_with_Q, mul_assoc, pow_succ], by rwa [hom_composition_action, t, pow_succ'], ?_⟩
    rw [mul_integral_extension_automorphism_4, pow_succ', mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul, iterate_ack_four_le_ack_six, Matrix.mul_assoc, ← Matrix.mul_smul, w, iterate_map_multiply,
      Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    rfl
omit h3 hδ m l f in
theorem matrix_map_composition_identity (G : sq_matrix e.s.N a.R) {ξ} {index_map_2 : a'.R →+* e.w.V} {Γ} : (G.map fun r => .X (.inl r)).map (eval_two_hom_construction e.ι ξ index_map_2 Γ) = G.map ξ :=
  Matrix.ext fun _ _ => eval_hom_on_left_injection ..
theorem mv_polynomial_evaluation_identity {ξ index_map_2 Γ} (g : p_adic_approximation_p_adic_valuation_galois_2 3 κ (semiconj_map p 1)) (o : weight_lattice_closure e N α y) (t : principal_element_conditions e N a a' κ α y ξ index_map_2 Γ) : morphism_data_spectral_diophantine_framework k (local_data_structure_local_embedding_approximation_2 e.w D 3 N False 1) MvPolynomial.C
    (fun r => .X (.inl ((φ ^ N) r))) (fun r => .X (.inr (.inl r))) ((p : filtration_structure_module_map_teichmuller_2.projection_pair_data e a a') ^ N • (iterate_map_multiply φ (e.Φ a φ) N).map fun r => .X (.inl r))
    ((p : filtration_structure_module_map_teichmuller_2.projection_pair_data e a a') ^ k • generic_matrix_valuation_transfer_conjugation a a') (eval_two_hom_construction e.ι ξ index_map_2 Γ) := by
  obtain ⟨d, β, β', τ, -, cd, b, b', rfl, -, hτ, -, -, r⟩ := o
  obtain ⟨t1, t2, E, E', o, o', t⟩ := t
  obtain ⟨α₁, β₁, F, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := ultrafilter_prod h3 hδ m l f True cd N ξ β E (fun _ => b) o
  have hk := mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 b' hτ) (inv_integral_extension_automorphism (a3 trivial))
  have q : β' * τ * β₁⁻¹ * α₁ = α := by
    rw [← mul_one α, ← mul_one α₁, ← right_inv_2 b, ← mul_assoc α, ← mul_assoc α₁, r, a_le_t_minus_invR_times_J_with_Q, mul_assoc β₁, mul_assoc _ β₁⁻¹, ← mul_assoc β₁⁻¹,
      left_inv_2 (a3 trivial), one_mul, ← mul_assoc, ← mul_assoc]
  generalize β' * τ * β₁⁻¹ = θ at q hk
  subst q
  have preserves_mem := power_construction_in_modular_set t1 (equiv_from_data three_pos (relation_M_transitive t2 g))
  rw [map_preserves_multiplication_p_adic_valuation_galois_2] at preserves_mem
  replace preserves_mem := mul_mem_of_mem h3 a2 preserves_mem
  have inverse_mul_self_eq_one_conjugate_transpose_eigenvalue := inverse_in_level_set h3 preserves_mem
  rw [det_inv_eq_inv_det hk] at inverse_mul_self_eq_one_conjugate_transpose_eigenvalue
  rw [mul_right_comm] at hk
  have u := is_unit_mod_p_adic ackermann_bound_by_A a1 iterate_ack_four_le_ack_six
  rw [hom_composition_action] at o'
  rw [two_mul, pow_add, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc] at t
  have w := (smul_mul_smul_comm ((p : ℂ) ^ k / p ^ N) _ ((p : ℂ) ^ N) _).trans
    (congrArg₂ (· • ·) (div_mul_cancel₀ _ (zeta_eval_pair N)) (nonsing_inv_mul_cancel_right _ (Γ.map e.w.V.subtype) u))
  refine ⟨eval_hom_composes_to_j .., θ, ⟨p_power_coprime_condition hk (cd.mul_left cd) (fun _ => modular_set_implies_condition preserves_mem) fun _ => modular_set_implies_condition inverse_mul_self_eq_one_conjugate_transpose_eigenvalue, equiv_from_data three_pos ?_, False.elim⟩,
    ξ.comp (φ ^ N), index_map_2, _, F, E', _, funext fun r => (eval_hom_on_left_injection e.ι ξ index_map_2 Γ _).symm, funext fun r => (eval_x_inr_inl_eq_xprime e.ι ξ index_map_2 Γ r).symm, ackermann_bound_by_A, o',
    (truncated_expansion (zeta_eval_pair N) (zeta_eval_pair k) (unit_mul_inv_eq_one_sieve_and_relation_foundation a1) iterate_ack_four_le_ack_six w).2 t, ?_⟩
  · rw [map_preserves_one_p_adic_valuation_galois_2]; exact preserves_mem.2.1
  · rw [base_case_zero_index, base_case_zero_index, base_case_zero_index, base_case_zero_index, map_eval_eq_gamma, matrix_map_composition_identity, w]
variable (implies_E : almost_complex_lattice_automorphic.E.is_constructible_curve D) (m' : a' ∈ e.𝒜 3)
include implies_E m'
theorem pair_with_shift {ξ index_map_2 Γ} (g : p_adic_approximation_p_adic_valuation_galois_2 3 κ (semiconj_map p 1)) (t : principal_element_conditions e N a a' κ α (transpose_2 1 D.y₀) ξ index_map_2 Γ) (h : ∀ f, (∀ α y ζ ζ' Γ', weight_lattice_closure e N α y →
    principal_element_conditions e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ index_map_2 Γ f = 0) : multiplier_structure D D (p ^ N) (α * (e.δ ^ N)⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ : ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ k c, structure_main_conditions a a' (local_data_structure_local_embedding_approximation_2 e.w D 3 N False 1) B ι ι' ω ζ k c :=
    e.full_system_cond.tg 1 c1 a m a' m' N False 1
  obtain ⟨-, β, u, x, x', y, F, F', c', h1, h2, o, o', matrix_right_inverse, matrix_left_inverse⟩ := evaluation_condition_sufficient T (eval_two_hom_construction e.ι ξ index_map_2 Γ) (eval_hom_composes_to_j e.ι ξ index_map_2 Γ) fun f' u =>
    h f' fun α y ξ index_map_2 Γ o t => u _ (mv_polynomial_evaluation_identity h3 hδ m l f g o t)
  obtain rfl : x = ξ.comp (φ ^ N) := RingHom.ext fun r => (congrFun h1 r).trans (eval_hom_on_left_injection ..)
  obtain rfl : x' = index_map_2 := RingHom.ext fun r => (congrFun h2 r).trans (eval_x_inr_inl_eq_xprime ..)
  obtain ⟨-, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F₁, a1, -, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := ultrafilter_prod h3 hδ m l f True c1 N ξ 1 E (fun _ => positive_d) v
  obtain ⟨γ, g, rfl⟩ := e_operators_on_grade_two ackermann_bound_by_A o
  obtain ⟨γ', g', rfl⟩ := e_operators_on_grade_two o' v'
  rw [base_case_zero_index, base_case_zero_index, base_case_zero_index, base_case_zero_index, map_eval_eq_gamma, matrix_map_composition_identity] at matrix_left_inverse
  have := (truncated_expansion (F := E' * le_pow_base_bound (int_vec_to_rat γ' * β * int_vec_to_rat γ)) (zeta_eval_pair N) (zeta_eval_pair k) (unit_mul_inv_eq_one_sieve_and_relation_foundation a1) iterate_ack_four_le_ack_six matrix_left_inverse).1 (by
    rw [← Matrix.mul_assoc c', ← matrix_right_inverse, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])
  rw [← pow_add, ← two_mul, ← t, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4] at this
  rw [← cancellation_after_p_power_scaling implies_E v' this, ← mul_one α₁, a_le_t_minus_invR_times_J_with_Q, ← mul_assoc, mul_assoc _ (e.δ ^ N), right_inv_2 (power_preserves_relation hδ.1 hδ.2 N).1, mul_one]
  simpa only [one_mul, mul_one] using mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 (unit_for g') u.1) (unit_for g)) (a3 trivial)
theorem eta2_over_eta3_cubed (leaf_2 : loc_global_hypotheses) {φ'} (l' : matrix_degree_bounded.Lift a' φ') (f' : matrix_degree_bounded.strict_weight_vanishing (e.Φ a' φ')) {x : a.R →+* e.W} {x' : a'.R →+* e.W} {Γ : arithmetic_galois_representation_data e}
    (t : principal_element_conditions e N a a' κ α (transpose_2 1 D.y₀) (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)) (h : x.comp φ = e.sigma_on_W.comp x) (h' : x'.comp φ' = e.sigma_on_W.comp x')
    (c : commutes_with_all_tovs e.sigma_on_W ((e.Φ a φ).map x) ((e.Φ a' φ').map x') Γ) : ∃ j, 0 < j ∧ multiplier_structure D D (p ^ j) (α * e.δ ^ j * α⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨n, n0, hn⟩ := adic_contractive_fixed_point leaf_2 l h
  have hc : bounded_coefficient_condition_bounded_growth_radical e N a a' κ (int_to_complex_vec e) ((int_to_complex_vec e).comp x) ((int_to_complex_vec e).comp x') (Γ.map (int_to_complex_vec e)) := fun f u =>
    (valuation_commutes_with_ring_hom e.w.V.subtype e.ι (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι) f).symm.trans (congrArg Subtype.val (u _ _ _ _ _ t))
  have al : ∀ i j, IsAlgebraic ((int_to_complex_vec e).comp x).range (int_to_complex_vec e (Γ i j)) := (integrality_transfer_through_injective_map (M := 1) c1 m m' ℂ _ _ _ _ hc).2.1
  obtain ⟨j, ring_int_embedding, hj⟩ := finite_common_multiple (fun (s : Bool ⊕ _ × _) j => ∀ w ∈ s.elim (cond · (Set.range x) (Set.range x')) fun i => {Γ i.1 i.2},
      (e.sigma_on_W ^ j) w = w) (Sum.rec (Bool.rec ((adic_contractive_fixed_point leaf_2 l' h').imp fun _ u => ⟨u.1, Set.forall_mem_range.2 u.2⟩)
      ⟨n, n0, Set.forall_mem_range.2 hn⟩) fun i => by
    obtain ⟨s, s0, u⟩ := algebraic_element_periodic_under_ring_endo (e.v.σ.toRingHom ^ n) (RingHom.injective _) Subtype.val_injective (RingHom.ext fun ⟨_, r, z⟩ => by
      subst z
      exact (embedding_commutes_with_sigma_power n (x r)).symm.trans (congrArg (int_to_complex_vec e) (hn r))) (al i.1 i.2)
    exact ⟨n * s, Nat.mul_pos n0 s0, fun _ z => z ▸ inclusion_map_injective_pade_approximation_main e.toLoc (Subtype.ext ((embedding_commutes_with_sigma_power _ _).trans (pow_mul e.v.σ.toRingHom n s ▸ u)))⟩)
    fun _ b c u v w z => by rw [pow_add, RingHom.mul_def, RingHom.comp_apply, v w z, u w z]
  have i := congrArg (int_to_complex_vec e).mapMatrix (commuting_map_matrix_identity h h' c j)
  rw [show Γ.map (e.sigma_on_W ^ j : _ →+* _) = Γ from Matrix.ext fun r s => hj (.inr (r, s)) _ rfl, map_mul, map_mul] at i
  obtain ⟨hα, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F, -, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := ultrafilter_prod h3 hδ m l f True c1 j _ 1 E (fun _ => positive_d) v
  obtain ⟨α₂, -, F', bound_iterated, -, -, -, le_two_pow_T, poly_struct_invariance⟩ := ultrafilter_prod h3 hδ m' l' f' False c1 j _ α E' False.elim (hom_identity_action D.y₀ ▸ v')
  rw [RingHom.comp_assoc, computable_pred_comp_computable_function_closure_5 h, show RingHom.comp _ x = x from RingHom.ext fun r => hj (.inl true) _ ⟨r, rfl⟩] at ackermann_bound_by_A
  rw [RingHom.comp_assoc, computable_pred_comp_computable_function_closure_5 h', show RingHom.comp _ x' = x' from RingHom.ext fun r => hj (.inl false) _ ⟨r, rfl⟩] at le_two_pow_T
  rw [mul_one] at a_le_t_minus_invR_times_J_with_Q
  subst a_le_t_minus_invR_times_J_with_Q
  obtain ⟨γ, g, rfl⟩ := lift_to_set_member (a3 trivial) c1 three_pos (abs_le_one_cases h3) (mul_mem_of_mem h3 (delta_power_in_integral_ring j) (map_preserves_multiplication_p_adic_valuation_galois_2 (p := p) β₁ _ ▸ a2))
  rw [hom_identity_action, hom_composition_action, delta_power_fixes_y0, hom_group_action_equiv] at ackermann_bound_by_A
  rw [mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, unique_idempotent_eigenvalue_bounds h3 dvd_rfl (congruence_group_action_mul g ackermann_bound_by_A) (hom_identity_action D.y₀ ▸ v)] at iterate_ack_four_le_ack_six
  obtain ⟨γ', g', rfl⟩ := e_operators_on_grade_two le_two_pow_T v'
  refine ⟨j, ring_int_embedding, ?_⟩
  rw [cancellation_after_p_power_scaling (α := α * e.δ ^ j) (β := int_vec_to_rat γ' * α₂ * α) (k := j + 2 * N) implies_E v' ?_, mul_assoc, right_inv_2 hα, mul_one]
  · simpa only [one_mul] using mul_integral_extension_automorphism_3 (unit_for g') bound_iterated
  rw [pow_add, mul_smul, mul_smul, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, ← Matrix.smul_mul, t, Matrix.mul_assoc, ← Matrix.mul_smul, iterate_ack_four_le_ack_six,
    smul_comm, ← Matrix.mul_assoc E', ← Matrix.mul_assoc E', ← Matrix.smul_mul, poly_struct_invariance, Matrix.mul_assoc, ← Matrix.mul_smul, t,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * E) i.symm
omit h3 hδ m l f implies_E m' in
theorem diag_weight_shift (leaf_2 : loc_global_hypotheses) (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) (approximation_main_estimate : auxiliary_field_reduction) (scaling_factor_existence : group_assignment_family) (adic_lifting_extension_main_conclusion : adic_lifting_and_extension_condition) (trace_divisibility_bound : step_two_vanishing_transfer) : axiom_set_for_main_theorem := fun D 𝒞 g s => by
  obtain ⟨c1, _, scaling_factor_existence⟩ := scaling_factor_existence D 𝒞 g s
  obtain ⟨c2, -, adic_lifting_extension_main_conclusion⟩ := adic_lifting_extension_main_conclusion D 𝒞 g s
  obtain ⟨abs_le_one_cases, -, trace_divisibility_bound⟩ := trace_divisibility_bound D 𝒞 g s
  obtain ⟨main_result_step_three, -, K⟩ := toE (toP (modulus_exponent_shifted.main_structure_holds ty nat gl_int_to_matrix_R)) D 𝒞 g s
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three, by omega, fun p _ e u l N α h_mu_property => ?_⟩
  have c := Nat.coprime_one_left p
  have one : matroid_structure_entropy_decomposition_determinant_4 D p 1 := ⟨1, c, positive_d⟩
  replace K : modulus_exponent_shifted.hensel_lift_structure p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, etale_and_subring, -⟩, scaling_factor_existence⟩ := scaling_factor_existence p e u (by omega)
  replace adic_lifting_extension_main_conclusion := adic_lifting_extension_main_conclusion p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, h_height_bound_17, -⟩ := id h_mu_property
  replace trace_divisibility_bound := trace_divisibility_bound p e u (by omega) N α D.y₀ 1 1 α h_mu_property one one (by simp) hα 1 c
  have implies_E := (approximation_main_estimate D _ s e.tower_one_lower_bound).1
  obtain ⟨-, P, -, w_param_2, -⟩ := leaf_2.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.full_system_cond.cover 1 (transpose_2 1 D.y₀) c (by rw [hom_identity_action]; exact convergence_from o₁)
  obtain ⟨φ₀, l₀⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.full_system_cond.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.full_system_cond.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c positive_d u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.full_system_cond.cover 1 (transpose_2 α (transpose_2 1 D.y₀)) c (by rw [hom_identity_action]; exact convergence_from h_height_bound_17)
  obtain ⟨φ₁, l₁⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := trace_divisibility_bound a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, index_map_2, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.full_system_cond.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← pfaffian_as_determinant_of_submatrix, RingHom.comp_apply, ← map_commutes_with_special_element]
    exact ((adic_lifting_extension_main_conclusion a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, span_inclusion, rfl, rfl, t⟩ := trace_divisibility_bound a m a' m' ξ index_map_2 E E' o o'
  obtain ⟨embed_to_r_vector, h_lifted_char_poly, cm, -, off, -⟩ := adic_lifting_extension_main_conclusion a m a' m' N _ U x x' Γ fa
  have z_mul_J_mem_adjoin : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp span_inclusion
  obtain ⟨_, _, v, t'⟩ := off _ z_mul_J_mem_adjoin
  obtain ⟨w, ε, k, h_radius_3, h_eps_prop_2, -, ex_witness⟩ := scaling_factor_existence 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => inclusion_map_injective_pade_approximation_main e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := galois_descent leaf_2 l K m f fun G b => relation_transfer_via_unit h_radius_3.1 h_eps_prop_2 (diagonal_satisfies_relation _) (ex_witness G b)
  obtain ⟨h', b'⟩ := galois_descent leaf_2 l' K m' f' (x := z.comp x') fun G b' => cancel_2 (quotient_ker_map_first h_lifted_char_poly z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (is_unit_mod_p_adic q t1 t).ne_zero (((int_to_complex_vec e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P w_param_2 b b') ▸ relation_mul_limit_integral_valuation (quotient_ker_map_first (quotient_ker_map_first h_lifted_char_poly z) _) (quotient_ker_map_first (shifted_value.1 f) _))
  exact ⟨submatrix_is_type_A implies_E t t' v, pair_with_shift K.hp.2 etale_and_subring.del m l f implies_E m' (equiv_of_eqv hasDerivAt_product_scaled ev) t fun r k => by
    have := valuation_commutes_with_ring_hom (e.ι.comp z) U.j x x' Γ r
    rw [z_mul_J_mem_adjoin] at this
    rw [← this, krull_intersection_zero U.pad fun i => embed_to_r_vector i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    eta2_over_eta3_cubed K.hp.2 etale_and_subring.del m l f implies_E m' leaf_2 l' f' t h h' (cm _ _ z _ _ P w_param_2 b b')⟩

end almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
