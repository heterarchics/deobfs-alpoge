import Proofs.free_lattice_evaluation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.C.jacobian_nonvanishing_height_bounds
open MvPolynomial hiding funext
open Matrix hiding map
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P Fintype
open arithmetic_galois_representation_data (structure_equiv_lift algebraic_closure_Q_in_C)
open M (multiplicative_submultiplicative galois_analytic_division_framework bounded_integral_matrix)
open tower_exp_and_integral_bounds (mv_poly_height_bound_mono)
open scoped Classical
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {R b N n : ℕ} {F : ℕ → ℕ} {x : T.X}

theorem diophantine_union (s : galois_analytic_division_framework m b) (k : RingHom.ker (aeval m.z : MvPolynomial m.κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] T.R) = .span {P | analytic_path_structure R P ∧ aeval m.z P = 0}) (l : R ≤ b)
    {u v : Fin n → T.R} (trace_zero_sl2_subalgebra : ∀ j, multiplicative_submultiplicative m b (u j)) (e2_matrix_product : ∀ j, v j ∈ T.span_implies m.Γ) {c} (h : c ∈ m.χ) {e : ℕ} (w : m.monomial_two_var c ^ e = ∑ j, v j * u j) :
    ∃ (e : ℕ) (v : Fin n → T.R), (∀ j, multiplicative_submultiplicative m (A 15 b) (v j)) ∧ m.monomial_two_var c ^ e = ∑ j, v j * u j := by
  choose U beta_representation_prop derivation_integrality using trace_zero_sl2_subalgebra
  choose V eval_subst_valuation using fun j => (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C m.z).le ((m.full _).1 (e2_matrix_product j)))
  obtain ⟨r, y, g, p⟩ := Submodule.mem_span_set'.1 (k.le (show monomial c 1 ^ e - ∑ j, V j * U j ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_pow, map_sum, map_mul, ← eval_monomial_eq, eval_subst_valuation, ← derivation_integrality, w, sub_self]))
  obtain ⟨e, z, integer_matrix_one, total_scale⟩ := norm_sq_of_bounded_degree (f := Sum.elim U fun i => (g i).1) (c := Sum.elim V y) (e := e) s.1 s.2.1 (by simp)
    (Sum.rec beta_representation_prop fun i => mv_poly_height_bound_mono (g i).2.1 l) (monomial_one_is_unit s h) (by
      rw [Fintype.sum_sum_type]; exact (congrArg _ p).trans (add_sub_cancel _ _))
  refine ⟨e, fun j => aeval m.z (z (.inl j)), fun j => ⟨_, integer_matrix_one _, rfl⟩, ?_⟩
  simpa only [Fintype.sum_sum_type, map_add, map_pow, map_sum, map_mul, ← eval_monomial_eq, Sum.elim_inl, Sum.elim_inr, ← derivation_integrality, fun i => (g i).2.2,
    mul_zero, Finset.sum_const_zero, add_zero] using congrArg (aeval m.z) total_scale
theorem relation_monotone_in_ring_bounded_complexity_predicate {a : local_chart_structure_nonvanishing_interpolation m n} {f} (h : morphism_compatibility_structure R m a (multiplicative_submultiplicative m R) f) (l : R ≤ b) : morphism_compatibility_structure b m a (multiplicative_submultiplicative m b) f :=
  let ⟨e, p, Φ, q, r, t⟩ := h; ⟨e, p.trans l, Φ, q, preserves_property_up r l, t⟩
theorem existence_of_special_element_bounded_complexity_predicate (s : bounded_integral_matrix m b) (height_bound_implications : N ≤ b) (a : local_chart_structure_nonvanishing_interpolation m n) (h : a.monotone_predicate_le x) {f : sq_matrix N T.F} (o : ∀ i j, morphism_compatibility_structure b m a (multiplicative_submultiplicative m b) (f i j)) : ∃ u,
    T.cyclic_vector_property_cartan_subalgebra_spectral (b * N * (T.k * (T.n + 1) + 2)) u ∧ multiplicative_submultiplicative m (A 6 b) u ∧ T.φ f.det * T.ι (m.z (a.I 0) * m.J a.I) ^ (b * N) = T.ι u := by
  have r := family_predicate_lift s.1
  have : ∀ i j, ∃ Φ, T.cyclic_vector_property_cartan_subalgebra_spectral (b * (T.k * (T.n + 1) + 2)) Φ ∧ multiplicative_submultiplicative m (A 3 b) Φ ∧ T.ι Φ = T.ι (m.z (a.I 0) * m.J a.I) ^ b * T.φ (f i j) := fun i j => by
    obtain ⟨e, p, Φ, -, q, d, t⟩ := o i j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le p
    refine ⟨Φ * (m.z (a.I 0) * m.J a.I) ^ k, ?_, r.mul (r.le (i := 0) q) (r.pow (r.mul (j := 0) (base_case_rho_t_in_relation (c := algebraMap algebraic_closure_Q_in_C T.R) s.1.1 (a.I 0))
      (s.2 a.I)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (Nat.le_add_left _ _))), by rw [map_mul, map_pow, ← t]; ring⟩
    convert homogeneous_mul_frame_derivation_lift_3 d (valuation_pow_of_valued (homogeneous_mul_frame_derivation_lift_3 (m.integer_matrix_one _) (predicate_holds_for_index a h)) k) using 1
    ring
  choose Φ d q t using this
  refine ⟨(of Φ).det, fun z y => ?_, r.det ((card_fin N).trans_le height_bound_implications) q, ?_⟩
  · simp only [AlgHom.map_det]
    rw [show (T.ev (z • y)).mapMatrix (of Φ) = z.1 ^ (b * (T.k * (T.n + 1) + 2)) • (T.ev y).mapMatrix (of Φ) from
      Matrix.ext fun i j => d i j z y, det_smul, card_fin, ← pow_mul, mul_right_comm]
  · rw [T.ι.map_det, T.φ.map_det, show T.ι.mapMatrix (of Φ) = T.ι (m.z (a.I 0) * m.J a.I) ^ b • T.φ.mapMatrix f from Matrix.ext t,
      det_smul, card_fin, ← pow_mul, mul_comm]

theorem complex_minimal_model_from_many_hypotheses (c2 : galois_descent_framework.structure_nonempty_galois_descent_framework) (el : transfer_structure_congruence.algebraic_integer_fixed_vector) (twisted_coeval_term : zilber_pink_proof) (fs : smooth_implies_smooth_alt) (va : main_axiom_system) (pt : hodge_locus_property) (spectral_sum_mul_e : nonempty_field_extension) (ln : good_matrix_product_closure) (fr : realization_and_frame_condition) (ta : separable_minpoly_factorization) (hk : compatibility_transfer_condition_frame_derivation_lift)
    (gb : existence_of_special_p) (kl : morphism_scalar_multiple) (g : fast_growing_structure F) (partial_in_weierstrass : M.h_prime_avoidance_finite_basis F) (matrix_eq_entrywise : M.main_conclusion_algebraic_characterization F) (valuation_implies_property_preservation : property_preservation F) (delta_x_expansion_sum : short_word_property_target F) (delta_eq_difference : matrix_coefficient_property_target F) : complex_minimal_model_property (iterate_99 F) := by
  intro T D o C m is R s l H ν 𝒬 E₀ R' q submatrix_2 sh alternating_form lR sq matrix_map_subtype
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := spectral_sum_mul_e D K
  obtain ⟨ψ, span_of_algebra_map_image⟩ := ln T D o C m is K μ
  have B := submatrix_2.2.1.1.1
  have n0 := submatrix_2.2.1.1.2.1
  have triangular_action_conditions : s.N ≤ R := sh.sz.1.1
  have du := fun a x h => omega_T_property (n := s.m) (x := x) g partial_in_weierstrass valuation_implies_property_preservation matrix_eq_entrywise submatrix_2.2.1 a h
  have l1 : F R ≤ F^[8] R := J.iterated_ack5_le_ack6 g (a := 1) (by decide) R
  have choice_q_H_pi_bound : A 30 (F^[8] R) ≤ iterate_99 F R := diophantine_approximation_and_covering.A_9i_le_iterated_F (k := 99) g R
  have m_divisible_by_three : A 4 R' ≤ iterate_99 F R' := diophantine_approximation_and_covering.A_9i_le_iterated_F (i := 0) (k := 99) g R'
  have choice_cp_log_q_bound : 3 * R ≤ F R := (gl_scaling_invariance.up (gl_scaling_invariance.filter_mul_step B (j := 0) (le_trans (by decide) B) le_rfl)).trans (g.le R)
  generalize F^[8] R = b at du l1 choice_q_H_pi_bound
  have general_block_matrix : 3 ≤ R := le_trans (by decide) B
  have valuation_sub_lt_valuation_derivation_core : bounded_integral_matrix m b := ⟨monotone_in_ring_extension submatrix_2.2.1.1 (by omega), fun I => preserves_property_up (submatrix_2.2.1.2 I) (by omega)⟩
  have le_H_plus_one_times_pi : b ≤ R' := ((gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans choice_q_H_pi_bound).trans lR
  suffices ∀ x, ∃ c 𝓔, ∃ a : main_hypothesis_bundle_derivation_property_equivalence o m H 𝒬 E₀, quaternion_structure o ψ a.toextended_chart_data a.P c 𝓔 ∧ (a.E = fun y => 𝓔.map (μ.val y)) ∧ T.ev x a.u ≠ 0 ∧
      multiplicative_submultiplicative m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, polynomial_system_rationality (iterate_99 F R') ρ a.P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap algebraic_closure_Q_in_C T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)) by
    choose c 𝓔 a a2 a3 a1 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨u_in_specialization_set _, a1 x⟩
    refine ⟨r, fun i => a (x i), span_of_algebra_map_image.cm, fun i j g π p => by
      simpa only [a3] using transition_matrix_existence twisted_coeval_term va pt hk span_of_algebra_map_image (a2 (x i)) (a2 (x j)) g π p, fun c k => ?_, fun j => ackermann_bound_by_A _⟩
    obtain ⟨e, v, v1, v2⟩ := h c k
    obtain ⟨e, v, v1, v2⟩ := diophantine_union (monotone_in_ring_extension valuation_sub_lt_valuation_derivation_core.1 (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (partial_in_weierstrass T m R submatrix_2.2.1.1).1 (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l1) (fun j => a_le_t_minus_invR_times_J_with_Q (x j)) v1 k v2
    exact ⟨e, v, fun j => preserves_property_up (v1 j) ((gl_scaling_invariance.up gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le).trans choice_q_H_pi_bound), v2⟩
  intro x
  obtain ⟨a₀, embed_single_coord⟩ := ((va T).2.2 m s.m).1 (alternating_form.1.trans o.can.2.symm) x
  obtain ⟨c, hc, t_is_divisible_by_p⟩ := span_of_algebra_map_image.co _ a₀
  obtain ⟨L, w_threshold, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, w, β, h_val_ext_2, hs, h_norm_bound_39, -, hw⟩ := gb T D o m K μ ψ _ a₀ c x L span_of_algebra_map_image hc t_is_divisible_by_p embed_single_coord hL s E₀ alternating_form
  obtain ⟨τ, h_ineq_6⟩ := ta D s l H ν 𝒬 E₀ sh.toapprox_condition_A alternating_form T o m K μ ψ a₀ c x L P₀ _ span_of_algebra_map_image t_is_divisible_by_p embed_single_coord hL h_val_ext_2 h_norm_bound_39
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := kl D K μ _ c _ L P₀ _ _ h_norm_bound_39
  choose G h_main_conjunction G2 using fun u a (h : u.length ≤ 3) j => delta_x_expansion_sum T D o C m is R s E₀ K μ ψ a₀ c submatrix_2 alternating_form span_of_algebra_map_image ⟨x, embed_single_coord⟩ hc t_is_divisible_by_p u a (w j) (β j) h
    ((hw j).1.trans (by decide))
  have form_preservation_diophantine := delta_eq_difference T D o C m is R s E₀ K μ ψ a₀ c submatrix_2 alternating_form span_of_algebra_map_image ⟨x, embed_single_coord⟩ hc t_is_divisible_by_p l H ν 𝒬 sh w β fun i => (hw i).1
  replace h_main_conjunction : ∀ u a h, ψ ∘ G u a h = c.row u a ᵥ* ((transpose_relation D.L μ.M)⁻¹ * (of fun i => c.row (w i) (β i))ᵀ) := fun u a h =>
    funext fun j => (h_main_conjunction u a h j).trans (by rw [inner_product_of_Z_up, dotProduct_mulVec, ← vecMul_vecMul]; rfl)
  generalize (of fun i => c.row (w i) (β i)) = 𝓔 at h_norm_bound_39 h_ineq_6 matrix_right_inverse h_main_conjunction form_preservation_diophantine
  obtain ⟨Z, integer_matrix_one, total_scale⟩ : ∃ Z : sq_matrix s.N T.F, Z.det ∈ L ∧ 𝓔 * ((transpose_relation D.L μ.M)⁻¹ * 𝓔ᵀ * Z.map ψ) = 1 :=
    ⟨_, (congrArg (· ∈ L) (L.subtype.map_det (of fun i j => (P₀.c i * P₀.c j).trace))).mp (Subtype.prop _),
      by simp only [← Matrix.mul_assoc]; exact matrix_right_inverse⟩
  have cons_vector_def : ∀ u a h k, (P₀.cons_vector u a k : T.F) = (G u a h ᵥ* Z) k := fun u a h k => ψ.injective (by
    rw [ψ.map_vecMul, h_main_conjunction, ← ring_hom_row_dot_product_identity h_norm_bound_39, vecMul_vecMul, vecMul_vecMul, total_scale, vecMul_one]; rfl)
  let f : sq_matrix s.N T.F := of fun i => G (w i) (β i) ((hw i).1.trans (by decide))
  have frobenius_lift_degree_bound_result : f * Z = 1 := Matrix.ext fun i k => (cons_vector_def _ _ _ k).symm.trans (by
    rw [(hw i).2.1, Pi.single_apply, one_apply, apply_ite Subtype.val]; exact if_congr eq_comm rfl rfl)
  have box_projection_property : ∀ i j, morphism_compatibility_structure b m a₀ (multiplicative_submultiplicative m b) (f i j) := fun i j => relation_monotone_in_ring_bounded_complexity_predicate (G2 _ _ _ j) l1
  clear_value f
  have fd : Z.det * f.det = 1 := by rw [mul_comm, ← det_mul, frobenius_lift_degree_bound_result, det_one]
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := existence_of_special_element_bounded_complexity_predicate valuation_sub_lt_valuation_derivation_core (by omega) a₀ embed_single_coord box_projection_property
  replace triple_product_of_t_minus_one_is_zero : T.φ Z.det * T.ι u = T.ι (m.z (a₀.I 0) * m.J a₀.I) ^ (b * s.N) := by rw [← triple_product_of_t_minus_one_is_zero, ← mul_assoc, ← map_mul, fd, map_one, one_mul]
  obtain ⟨k, k_coeff, scalar_coefficient_map⟩ := ((m.special_mu_set _).1 ⟨x, rfl⟩).1
  obtain ⟨a, ρ, υ, rfl, exp_to_GL, trace_zero_sl2_subalgebra, cs, smul_zero_is_zero, r1, r2, h⟩ := ring pt valuation_sub_lt_valuation_derivation_core a₀ embed_single_coord k_coeff (by
      rw [structure_equiv_lift.main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i p => (map_pow _ _ _).trans_ne (pow_ne_zero _ (scalar_coefficient_map i p)))
    (((hL _).1 integer_matrix_one).elim fun _ v => right_ne_zero_of_mul ((val_map_mul v (triple_product_of_t_minus_one_is_zero.trans (map_pow _ _ _).symm)).trans_ne
      ((map_pow _ _ _).trans_ne (pow_ne_zero _ embed_single_coord)))) u1 (gl_scaling_invariance.filter_mul_step valuation_sub_lt_valuation_derivation_core.1.1 (j := 0) le_rfl (triangular_action_conditions.trans (by omega : R ≤ b))) double_submodule_via_product (choice_q_H_pi_bound.trans lR)
    (by simp; omega) sq (fun z p => matrix_map_subtype z (tower_exp_and_integral_bounds.denominator_monotone p choice_q_H_pi_bound)) (du a₀ x embed_single_coord)
  obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := h _ rfl
  have height_bound_implications : card (Fin s.N) ≤ b := by simp; omega
  have S := relation_holds_for_all_levels (c := coeff_ring_hom T) (ρ := υ) valuation_sub_lt_valuation_derivation_core.1.1 (by simp; omega)
  have sZ : ∀ i j, strong_transcendental_witness b (coeff_ring_hom T) υ 13 (Z i j) := fun i j => by
    rw [show Z = Z.det • f.adjugate by
      rw [← mul_one f.adjugate, ← frobenius_lift_degree_bound_result, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, fd, one_smul]]
    exact S.mul (S.le (eventually_property_c_at_top _ triple_product_of_t_minus_one_is_zero)) (S.val_adjugate height_bound_implications (fun i j => g_inverse_lipschitz _ (box_projection_property i j)) i j)
  have h_sum_identity : ∀ u a, u.length ≤ 3 → ∀ k, strong_transcendental_witness b (coeff_ring_hom T) υ 15 (P₀.cons_vector u a k) := fun u a h k =>
    (cons_vector_def u a h k).symm ▸ S.dot_product height_bound_implications (fun j => S.le (g_inverse_lipschitz _ (relation_monotone_in_ring_bounded_complexity_predicate (G2 u a h j) l1))) fun j => sZ j k
  obtain ⟨perm_pair_x, sc⟩ := propagation_of_structural_property (S.preimage_2 L.subtype) (by omega) (a.hn.trans_le valuation_sub_lt_valuation_derivation_core.1.2.2.2.1) h_val_ext_2 (fun i j y p t =>
    (congrArg (strong_transcendental_witness b _ υ _) ((hs i).2 y)).mpr ((e2 i).2.2 j _ (by omega) t)) h_sum_identity
    (fun b p q => Subtype.ext (ψ.injective (matrix_left_inverse b p q))) fun i => ⟨_, _, (hw i).1, (hw i).2.1⟩
  have sτ : ∀ Q ∈ 𝒬, (τ Q).totalDegree ≤ R ∧ ∀ e, strong_transcendental_witness b (coeff_ring_hom T) υ 24 ((τ Q).coeff e) := fun Q p => by
    obtain ⟨W, v⟩ := (mem_range_map_iff_coeffs_subset (f := ψ)).2 fun y t =>
      let ⟨e, _, t⟩ := mem_coeffs_iff.1 t; let ⟨y, _, z⟩ := form_preservation_diophantine Q p e; ⟨y, z.trans t.symm⟩
    have d : W.totalDegree ≤ R := ((Finset.sup_mono ((support_map_of_injective W ψ.injective).ge.trans_eq (congrArg _ v))).trans
      (eval2_totalDegree_bound _ _ Q)).trans (sh.sz.2.2.2.2 Q p).1
    have t : map L.subtype (τ Q) = block_extract_lower_right (.id _) Z W := map_injective ψ ψ.injective (by
      rw [MvPolynomial.map_map, eval_matrix_map_commute, RingHom.comp_id, ← eval_matrix_map_simplify ψ, v, ← block_mul, Matrix.mul_assoc (E₀.map _), Matrix.mul_assoc (E₀.map _), block_mul,
        ← h_ineq_6 Q p, ← block_mul, total_scale, to_matrix_one])
    refine ⟨((Finset.sup_mono ((support_map_of_injective _ L.subtype_injective).ge.trans_eq (congrArg _ t))).trans (eval2_totalDegree_bound _ _ W)).trans d,
      fun e => (congrArg (strong_transcendental_witness b _ υ _) ((coeff_map L.subtype _ e).symm.trans (congrArg (·.coeff e) t))).mpr (eval2_coeff_predicate_bound valuation_sub_lt_valuation_derivation_core.1.1 (by simp; omega)
        (d.trans (by omega)) (fun e => ?_) sZ e)⟩
    obtain ⟨y, one_le_y_x, y2⟩ := form_preservation_diophantine Q p e
    rw [ψ.injective ((coeff_map ψ W e).symm.trans ((congrArg (·.coeff e) v).trans y2.symm))]
    exact S.le (g_inverse_lipschitz _ (relation_monotone_in_ring_bounded_complexity_predicate one_le_y_x l1))
  have st : ∀ i, strong_transcendental_witness b (coeff_ring_hom T) υ 30 (P₀.t i) := fun i => (hs i).1.symm ▸ S.le (e2 i).1
  have upper_bound_x : ∀ i, strong_transcendental_witness b (coeff_ring_hom T) υ 30 (P₀.h i) := fun i => (S.preimage_2 L.subtype).cross_block_apply ((hw i).2.2.imp_right .inr)
  obtain ⟨amf_construction, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x exp_to_GL).choose_spec.2 ⟨f, p⟩⟩
  have mem : ∀ {y : L}, strong_transcendental_witness b (coeff_ring_hom T) υ 30 y → y ∈ (Subring.inclusion le).range := fun p => ⟨⟨_, (e1 _ p).1⟩, rfl⟩
  obtain ⟨P, ok, up⟩ := lifting_structure_along_ring_hom (P := { P₀ with τ := τ }) ⟨h_val_ext_2.1, h_val_ext_2.2, h_val_ext_2.3, h_val_ext_2.4, h_val_ext_2.5, h_val_ext_2.6, h_val_ext_2.7⟩ 𝒬 (Subring.inclusion_injective le)
    (fun i => ⟨mem (st i), fun j => ⟨mem (S.le (h_sum_identity [] i (by simp) j)), fun k => mem (S.le (perm_pair_x i j k))⟩⟩)
    (fun i => ⟨mem (upper_bound_x i), fun j k => mem (S.le (sc i j k))⟩) (fun Q p e => mem (S.le ((sτ Q p).2 e)))
    (fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩) fun i => ⟨_, _, (hw i).2.1⟩
  have dt : quaternion_structure o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, t_is_divisible_by_p,
    (real_composition_transfer (φ := ψ.comp L.subtype) up ⟨h_norm_bound_39.1, h_norm_bound_39.2⟩ :)⟩
  have eval_zero_iff : eigenvalue_scaling_condition_p_adic_valuation_galois_2 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← h_ineq_6 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← eval_matrix_map_simplify (ψ.comp L.subtype), MvPolynomial.map_map, eval_matrix_map_simplify]; rfl
  have bounded_height_and_index_main_implication : ∀ {y : a.A} {y' : T.F}, strong_transcendental_witness b (coeff_ring_hom T) υ 30 y' → y' = y → bounded_by_iterated (iterate_99 F R') ρ y := fun p t =>
    (e1 _ (t ▸ p)).2.imp fun _ v => ⟨⟨v.1.1.trans m_divisible_by_three, fun e => (v.1.2 e).trans (Nat.cast_le.2 m_divisible_by_three)⟩, v.2⟩
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := up
  exact ⟨c, 𝓔, existence_with_preserved_property el twisted_coeval_term fs va pt fr hk span_of_algebra_map_image sh.toapprox_condition_A alternating_form dt eval_zero_iff exp_to_GL (fun a P => T.ev x a.u ≠ 0 ∧ multiplicative_submultiplicative m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧
    ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, polynomial_system_rationality (iterate_99 F R') ρ P 𝒬 ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap algebraic_closure_Q_in_C T.R (q i))) ∧
      ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ⟨exp_to_GL, trace_zero_sl2_subalgebra, cs, ρ, ⟨⟨smul_zero_is_zero.1.trans m_divisible_by_three, smul_zero_is_zero.2.1, fun w y w' y' t =>
      smul_zero_is_zero.2.2 w y w' y' fun P Q p r => t P Q (mv_poly_height_bound_mono p m_divisible_by_three) (mv_poly_height_bound_mono r m_divisible_by_three)⟩, fun i => ⟨bounded_height_and_index_main_implication (st i) (congrArg Subtype.val (ad_H_is_diagonalizable i).1),
      fun t => bounded_height_and_index_main_implication (S.le ((e2 i).2.1 t)) ((dt.over_preserves_membership i).2 _).symm, fun j => ⟨bounded_height_and_index_main_implication (S.le (h_sum_identity [] i (by simp) j)) (congrArg (fun M => (M i j).1) p2),
      fun k => bounded_height_and_index_main_implication (S.le (perm_pair_x i j k)) (congrArg (fun M => (M j k).1) (ad_H_is_diagonalizable i).2.1)⟩⟩, fun i => ⟨bounded_height_and_index_main_implication (upper_bound_x i) (congrArg (fun M => (M i).1) p1),
      fun j k => bounded_height_and_index_main_implication (S.le (sc i j k)) (congrArg (fun M => (M j k).1) (two_pow_le_ack_three i))⟩, fun Q p => ⟨((Finset.sup_mono ((support_map_of_injective _
        (Subring.inclusion_injective le)).ge.trans_eq (congrArg _ (pow_four_le_two_pow Q p).symm))).trans (sτ Q p).1).trans ((gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by omega)).trans m_divisible_by_three),
      fun e => bounded_height_and_index_main_implication (S.le ((sτ Q p).2 e)) (congrArg Subtype.val ((congrArg (·.coeff e) (pow_four_le_two_pow Q p)).trans (coeff_map _ _ e)))⟩⟩, r1, r2⟩⟩

end fast_growing_bounds_algebraic.C.jacobian_nonvanishing_height_bounds
