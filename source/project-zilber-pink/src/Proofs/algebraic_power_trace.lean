import Proofs.frobenius_pairing_orthogonality
import Proofs.analytic_zero_locus
import Proofs.scalar_mul_congruence
import Proofs.equivariant_homomorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}

theorem algebraic_integer_power_preservation {α : sq_matrix D.n ℚ} (h : D.matroid_isomorphism D α) (m : ℕ) : D.matroid_isomorphism D (α ^ m) := by
  have u : IsUnit α := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.1.trans (finrank_fin_fun ℚ).symm)))
  refine ⟨(rank_of_isUnit _ (u.pow m)).trans (Fintype.card_fin _), rfl, ?_⟩
  induction m with
  | zero => exact ⟨fun x => by simp, fun x hx => by
      rw [pow_zero, show (1 : sq_matrix D.n ℚ).map _ = 1 from coe_matrix_one, one_mulVec]; exact hx⟩
  | succ m ih =>
    rw [pow_succ']
    refine ⟨parabolic_automorphism_structure.mul h.2.2.1 ih.1, fun x hx => ?_⟩
    rw [show (α * α ^ m).map _ = _ from rat_det_mul α _, ← mulVec_mulVec]
    exact h.2.2.2 _ (ih.2 x hx)

theorem fixed_vector_pow_mulVec {α : sq_matrix D.n ℚ} (h : map_to_real_x α *ᵥ y = y) (m : ℕ) : map_to_real_x (α ^ m) *ᵥ y = y := by
  induction m with
  | zero => rw [pow_zero, coe_matrix_one, one_mulVec]
  | succ m ih => rw [pow_succ', rat_det_mul, ← mulVec_mulVec, ih, h]

theorem conjugate_pair_power_preservation {T : transfer_structure_transfer_structure_congruence D} {σ u} {α β : sq_matrix D.n ℚ} (h : proper_analytic_action_data T T σ u u α β) (m : ℕ) : proper_analytic_action_data T T σ u u (α ^ m) (β ^ m) := by
  induction m with
  | zero => exact fun M a => ⟨M, a, fun x x' b => by rwa [pow_zero, pow_zero, coe_matrix_one, one_mulVec, one_mulVec]⟩
  | succ m ih =>
    intro M a
    obtain ⟨M', b, c⟩ := h M a
    obtain ⟨M'', d, e⟩ := ih M' b
    refine ⟨M'', d, fun x x' f => ?_⟩
    rw [pow_succ', pow_succ', rat_det_mul, rat_det_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact c _ _ (e x x' f)

open Complex in
theorem trace_map_complex_formula (y : vec_2 D.n ℝ) (a : vec_2 D.n ℚ) :
    ((ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) * D.pm y).trace = 2⁻¹ * (I * (fixed_subfield_def D y (int_to_rat_coe a) : ℝ)) := by
  have e1 : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (unit_conjugate (int_to_rat_coe a)) := Matrix.ext fun i j => by
    simp [ad, unit_conjugate, int_to_rat_coe, Matrix.sum_apply]
  have e2 : ((fixed_subfield_def D y (int_to_rat_coe a) : ℝ) : ℂ) = (ad D.L ℂ (unit_conjugate (int_to_rat_coe a)) * D.embed_right_real y).trace := by
    rw [embed_right_real, trace_mul_comm, ← ad_trace_bilinear_form]
    simp [fixed_subfield_def, unit_conjugate, transpose_relation, mulVec, dotProduct]
  have g_inverse_lipschitz : (ad D.L ℂ (unit_conjugate (int_to_rat_coe a)) * D.embed_right_real y ^ 2).trace = 0 := by
    obtain ⟨K', k⟩ : ∃ K', transpose_relation D.L ℂ * K' = 1 := ⟨_, mul_nonsing_inv _ (M_nonsingular (R := ℂ) D.mem).isUnit⟩
    have a1 := ad_transpose_anti_commute (L := D.L) (unit_conjugate (int_to_rat_coe a))
    have a2 := ad_transpose_anti_commute (L := D.L) (unit_conjugate y)
    rw [embed_right_real, sq]
    generalize ad D.L ℂ (unit_conjugate (int_to_rat_coe a)) = A, ad D.L ℂ (unit_conjugate y) = Y, transpose_relation D.L ℂ = K at *
    have : (A * (Y * Y))ᵀ = -(K * (Y * Y * A) * K') := by
      rw [← mul_one _ᵀ, ← k, transpose_mul, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, a1, mul_assoc, neg_mul, mul_neg,
        mul_assoc K, ← mul_assoc Yᵀ K, a2, neg_mul, neg_neg, mul_assoc K, ← mul_assoc Yᵀ K, a2]
      simp only [neg_mul, mul_assoc]
    refine self_eq_neg.1 ((trace_transpose _).symm.trans ?_)
    rw [this, trace_neg, trace_mul_comm, ← mul_assoc, mul_eq_one_comm.1 k, one_mul, trace_mul_comm]
  rw [e1, e2, pm, mul_smul_comm, mul_sub, mul_smul_comm, trace_smul, trace_sub, trace_smul, g_inverse_lipschitz, sub_zero]
  rfl

theorem asymptotic_condition_implies (m0 : galois_analytic_division_framework) (span_of_algebra_map_image : frobenius_lift_framework) (pc : expressible_by_small_circuit) (hk : tensor_extension_with_matrix_compatibility) (el : algebraic_integer_fixed_vector) (ta : auxiliary_condition_b) : auxiliary_predicate_property := by
  intro D C σ y y' u a a' m h l
  obtain ⟨u', w, -⟩ := (m0 D (transfer_from_class C) σ y y' u m).1
  obtain ⟨α, Q, a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := el D y (C.wf _ _ _ _ m).1 a h
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := hk D D _ _ σ α y y' y' u u (pc D D C C) a1 m (a2.symm ▸ m)
  obtain ⟨a'', c1, c2⟩ := (span_of_algebra_map_image D u u' w).2.2.1 a _ (a_le_t_minus_invR_times_J_with_Q ▸ (span_of_algebra_map_image D u u' w).2.2.2 α β Q k_leq_R_bound)
  obtain rfl := (((span_of_algebra_map_image D u u' w).1 _ _ l).2.2.1 _ _ c1).2.2.2 rfl
  have key : ∀ Q : Polynomial ℚ, σ ((Polynomial.aeval α Q).map (Rat.cast : ℚ → ℂ) * D.pm y).trace =
      ((Polynomial.aeval β Q).map (Rat.cast : ℚ → ℂ) * D.pm y').trace := fun Q => by
    have ad : ∀ A B : sq_matrix D.n ℚ, (A + B).map (Rat.cast : ℚ → ℂ) = A.map Rat.cast + B.map Rat.cast := fun A B =>
      Matrix.ext fun i j => Rat.cast_add _ _
    have submatrix_2 : ∀ (c : ℚ) (A : sq_matrix D.n ℚ), (c • A).map (Rat.cast : ℚ → ℂ) = (c : ℂ) • A.map Rat.cast := fun c A =>
      Matrix.ext fun i j => Rat.cast_mul _ _
    induction Q using Polynomial.induction_on' with
    | add P Q p q => simp only [map_add, ad, add_mul, trace_add, p, q]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, submatrix_2, smul_mul_assoc, trace_smul, smul_eq_mul, map_mul,
        map_ratCast]
      rw [ta D C σ _ _ y y' u (algebraic_integer_power_preservation a1 k) (algebraic_integer_power_preservation bound_iterated k) (fixed_vector_pow_mulVec a2 k) (fixed_vector_pow_mulVec card_le_two_pow_T.symm k) m (conjugate_pair_power_preservation block_matrix_assembly k)]
  have := key Q
  rwa [← a_le_t_minus_invR_times_J_with_Q, c2, trace_map_complex_formula, trace_map_complex_formula, map_mul, map_inv₀, map_ofNat, mul_right_inj' (inv_ne_zero two_ne_zero)] at this

theorem sequence_domination_transfer {u v : ℕ → sq_matrix D.n ℤ} {U U' : nat_le_mul_class D.n} (c : perm_agreeing_below u U U') (h : ∀ N, 0 < N → ∃ γ : gl_int D.n,
    U'.map (int_vec_to_rat γ).mulVecLin ≤ U' ∧ congruent_mod_n N (v N) (γ.1 * u N)) : perm_agreeing_below v U U' := fun N hN a ha => by
  obtain ⟨γ, e1, e2⟩ := h N hN
  obtain ⟨b, hb, g_inverse_lipschitz⟩ := c N hN a ha
  refine ⟨γ.1 *ᵥ b, e1 ⟨_, hb, (bounded_lattice_approximation.embedding_mul_vec _ _).symm⟩, fun i => ?_⟩
  rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
  refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
  · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
  · exact Finset.dvd_sum fun j _ => (g_inverse_lipschitz j).mul_left _

theorem main_theorem_chain_conclusion_algebraic_bounds_and_galois_orbit_estimates : main_theorem_chain_matrix_quadratic_form_bounds := by
  intro le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 lie_algebra_decomp field_special_element_in_closure c2 m0 k c1 matrix_entry_bound_conjTranspose combined_symplectic_specialization_result S D
  generalize S.C D = C
  have key : ∀ σ y y' u, C.is_Galois_equivariant_pair σ y y' u → finrank ℚ (D.minimal_sub_object y') ≤ finrank ℚ (D.minimal_sub_object y) ∧ D.sd y' ≤ D.sd y ∧
      (finrank ℚ (D.minimal_sub_object y) ≤ finrank ℚ (D.minimal_sub_object y') → perm_agreeing_below u (D.minimal_sub_object y) (D.minimal_sub_object y')) := fun σ y y' u m => by
    have A := projection_satisfies_relation (C.wf _ _ _ _ m).1
    obtain ⟨U, le, sc_inv_lam_pow_c, e⟩ := (field_descent_valuation_3 D _ y).1 (strong_implies_weak_condition A)
    obtain ⟨x, hx, cm⟩ := closure_nonempty_iff.1 ⟨y, (field_special_element_in_closure D).2.2 _ y A⟩
    have x1 : D.minimal_sub_object x ≤ D.minimal_sub_object y := sInf_le (((lie_algebra_decomp D _ y).1 A).1 x hx).2
    rw [← e] at hx
    obtain ⟨U', j_is_integral, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := matrix_entry_bound_conjTranspose D (transfer_from_class C) σ y y' u U (c1 D C) m sc_inv_lam_pow_c
    obtain ⟨x', hx', v, mv, ackermann_bound_by_A⟩ := a_le_t_minus_invR_times_J_with_Q x hx
    obtain ⟨v', w, h_exists_32, -⟩ := (m0 D (transfer_from_class C) σ x x' v mv).1
    obtain ⟨bounded_index_implies_property, bound_iterated⟩ := combined_symplectic_specialization_result D C σ x x' v mv cm
    have k_leq_R_bound := (combined_symplectic_specialization_result D C _ x' x v' h_exists_32 bounded_index_implies_property).2
    have card_le_two_pow_T : perm_agreeing_below v U U' := sequence_domination_transfer a1 fun N hN => (ackermann_bound_by_A N hN).imp fun γ h => ⟨(c2 D U' y' γ h.1 j_is_integral h.2.1).1.le, h.2.2⟩
    have up : ∀ {U y x}, D.compatible_tau_lie U y → x ∈ D.shifted_set U y → y ∈ D.shifted_set (U ⊔ D.minimal_sub_object x) x := fun n h =>
      ⟨n.1, real_span_mono.2 le_sup_left (sub_mem_comm_iff.1 h.2)⟩
    have e1 : D.minimal_sub_object y = U ⊔ D.minimal_sub_object x := le_antisymm (sInf_le (((lie_algebra_decomp D _ x).1 ((lie_algebra_decomp D U x).2 ((galois_gl_finite_fiber_3 D U y sc_inv_lam_pow_c.1).1 x hx).1).1).1 y
      (up sc_inv_lam_pow_c.1 hx)).2) (sup_le le x1)
    obtain ⟨n', d1⟩ := (galois_gl_finite_fiber_3 D U' y' j_is_integral.1).1 x' hx'
    obtain ⟨V, d2⟩ := (lie_algebra_decomp D U' x').2 n'
    have V' := ((lie_algebra_decomp D _ x').1 V).1 y' (up j_is_integral.1 hx')
    have l' : D.minimal_sub_object y' ≤ U' ⊔ D.minimal_sub_object x' := sInf_le V'.2
    have r := (k D v' v (relation_symmetric_algebraic_bounds_and_galois_orbit_estimates w) _ _ ((k D v' v (relation_symmetric_algebraic_bounds_and_galois_orbit_estimates w) _ _ ((k D v v' w _ _ card_le_two_pow_T).2.2.2.2 a2.le).1).2.1 _ _ k_leq_R_bound).2).1
    have block_matrix_assembly := ((k D v v' w _ _ card_le_two_pow_T).2.1 _ _ bound_iterated).2
    rw [← e1] at r block_matrix_assembly
    refine ⟨(Submodule.finrank_mono l').trans r, ?_, fun h => ?_⟩
    · have d3 := ((lie_algebra_decomp D _ y').1 V').2.1
      have D4_vec_mul_injective := ((galois_gl_finite_fiber_3 D _ x' (strong_implies_weak_condition V)).1 y' (up j_is_integral.1 hx')).2
      have complex_sum_bounded_by := ((field_special_element_in_closure D).2.1 x' hx'.1).1 bounded_index_implies_property
      have derivation_six_is_zero : D.product_height U y ≤ D.sd y := ((galois_gl_finite_fiber_3 D U y sc_inv_lam_pow_c.1).2.1 _ (strong_implies_weak_condition A) e.le).1
      omega
    · have e2 := Submodule.eq_of_le_of_finrank_le l' (r.trans h)
      rw [← e2] at block_matrix_assembly
      refine sequence_domination_transfer block_matrix_assembly fun N hN => ?_
      obtain ⟨γ, g1, g2, eta2_over_eta3_cubed⟩ := ackermann_bound_by_A N hN
      obtain ⟨z, hz, analytic_zeta_polynomial_dependence_result⟩ := g2.ge (bounded_lattice_approximation.y_in V'.1)
      have integer_null_vector_existence_result := (f_property D D _ _ y' ((field_property_instance D 3).2 _ (((field_property_instance D 3).1 _).1 (inv_mem g1)).1) j_is_integral.1).2.2.2.1
      rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, show multiplicative_action_instance γ⁻¹ y' = z by rw [← analytic_zeta_polynomial_dependence_result, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]] at integer_null_vector_existence_result
      refine ⟨γ⁻¹, integer_null_vector_existence_result.ge.trans (sInf_le ⟨(projection_satisfies_relation V'.1).2.1, ?_⟩), fun i j => ?_⟩
      · exact sub_add_cancel z y' ▸ add_mem (real_span_mono.2 (le_sup_left.trans e2.ge) hz.2) (projection_satisfies_relation V'.1).2.2
      · have := relation_M_multiplicative γ⁻¹.1 eta2_over_eta3_cubed i j
        rw [← mul_assoc, Units.inv_mul, one_mul] at this
        exact dvd_sub_comm.1 this
  intro σ y y' u m
  obtain ⟨u', -, m', -⟩ := (m0 D (transfer_from_class C) σ y y' u m).1
  obtain ⟨-, a2, a3⟩ := key σ y y' u m
  obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := key _ y' y u' m'
  exact ⟨a2.antisymm k_leq_R_bound, a3 bound_iterated, fun U t => matrix_entry_bound_conjTranspose D (transfer_from_class C) σ y y' u U (c1 D C) m t⟩

theorem iff_is_algebraic {x : ℂ} : x ∈ matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
theorem is_algebraic_transitive_algebraic_bounds_and_galois_orbit_estimates {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem element_is_algebraic_over_integers {x : ℂ} (h : IsAlgebraic matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C x) : x ∈ matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C := iff_is_algebraic.2 (is_algebraic_transitive_algebraic_bounds_and_galois_orbit_estimates h)
theorem algebraic_closure_is_countable : Countable matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C := ((Algebraic.countable ℚ ℂ).mono fun _ => iff_is_algebraic.1).to_subtype

theorem lower_bound_implies_property : main_implication_chain_automorphic_transfer_framework := by
  intro property_N unit_shift_lemma lv lie_algebra_decomp action_preserves_subspace_and_rank field_special_element_in_closure fd t0 ho re al matrix_conjugate S D
  replace matrix_conjugate := matrix_conjugate S D
  generalize S.C D = C at matrix_conjugate ⊢
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  replace t0 := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have set_def : ∀ U y, jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact bounded_lattice_approximation.action_preserves_parabolic (((lv D 3).1 γ).1 a).1 b.1
  have p_adic_main_theorem : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → ∀ p ∈ D.X, ∃ p', matrix_quadratic_form_bounds.F.filtered_module_data D.X (C.θ 3) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 p hp
      exact ⟨p', (C.ex 3 σ three_pos dvd_rfl h).2 p p' u m c, (matrix_conjugate σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, mem_real_span_top⟩, Set.Subset.antisymm
    (fun x h => bounded_lattice_approximation.subset_of_saturation _ _ ⟨h, mem_real_span_top⟩) (set_def _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (p_adic_main_theorem σ h p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D 3 _ _ _ three_pos dvd_rfl B U y (strong_implies_weak_condition a)).1, (unit_shift_lemma _ _ D.X (C.θ 3)).2 matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C _ {x ∈ D.shifted_set U y | D.matrix_entrywise_bounded_analytic x}
      (fun x h => bounded_lattice_approximation.subset_of_saturation _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => element_is_algebraic_over_integers ((property_N _ algebraic_closure_is_countable).2.1 _
        (((field_special_element_in_closure D).1.image fun z => C.θ 3 z j / C.θ 3 z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := p_adic_main_theorem σ (s _ (iff_is_algebraic.2 hζ)) x h.1.1
      exact ⟨x', ((field_special_element_in_closure D).2.1 x' c.2.1).2 (e.trans (((field_special_element_in_closure D).2.1 x h.1.1).1 h.2)),
        (normalize_proportional c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.shifted_set U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.jet_implies i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.shifted_set U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => bounded_lattice_approximation.equivalence_of_members h.2 ▸ (field_special_element_in_closure D).2.2 U x (((lie_algebra_decomp D U y).1 a).1 x h)
      intro p hp
      have hX := set_def U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (transcendence_degree.F_equivalence_transfer (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D 3).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank u (strong_implies_weak_condition a)
    refine ⟨_, Set.mem_biUnion hP ⟨bounded_lattice_approximation.map_preserves_dependence u d, _, r, n⟩, ?_⟩
    rw [bounded_lattice_approximation.equivalence_of_members (x := multiplicative_action_instance γ y) (y := 0) (by rw [sub_zero]; exact bounded_lattice_approximation.span_membership_under_map a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (bounded_lattice_approximation.action_composition_group_action_height_bounds_2 _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
