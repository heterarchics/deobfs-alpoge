import Proofs.exponential_adjoint_nilpotent
import Proofs.lie_algebra_weight_support
import Proofs.lie_lattice_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix Complex almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.L Filter Topology
variable {D : data_bundle_almost_complex_lattice_automorphic} {s : approx_condition_A} {E : period_domain_seminorm_axiom_bundle s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : sq_matrix s.s.N ℂ} {x y : vec_2 D.n ℝ}
  {Z Z' a : vec_2 s.s.N ℂ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l} {U : nat_le_mul_class D.n} {t : vec_2 D.n ℤ}

theorem neg_z_preserves_property (h : main_arithmetic_geometry_results s.H s.μ Λ Z) : main_arithmetic_geometry_results s.H s.μ Λ (-Z) := fun i e => h i (neg_ne_zero.1 e)
theorem low_add_decompose (h : main_arithmetic_geometry_results s.H s.μ Λ Z) (k : main_arithmetic_geometry_results s.H s.μ Λ Z') : main_arithmetic_geometry_results s.H s.μ Λ (Z + Z') :=
  vector_weight_support.add (H := s.H) (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ Λ}) h k
theorem q_mul_vec_stays_in_set (h : multiplicative_submultiplicative s.H Λ q) (k : a ∈ weight_support_set s Λ) : q *ᵥ a ∈ weight_support_set s Λ := 
  show vector_weight_support s.H Λ (q *ᵥ a) from h.map_submodule_by_linear (show vector_weight_support s.H Λ a from k) fun _ b _ c => Λ.add_mem b c
theorem scaled_vector_lattice_condition (k : a ∈ weight_support_set s Λ) : main_arithmetic_geometry_results s.H s.μ Λ (matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ a) :=
  fixed_vector_implies (by rw [mulVec_mulVec, matroid_structure_entropy_decomposition_determinant_4]) (q_mul_vec_stays_in_set (diagonal_matrix_weight_support Λ.zero_mem _) k)
theorem iff_exists_congruence : topologically_nilpotent_approx s Λ a ↔ ∀ Z, main_arithmetic_geometry_results s.H s.μ Λ Z → matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ a ∈ weight_support_set s Λ :=
  forall₂_congr fun Z _ => forall_congr' fun i => by
    rw [matrix_mv_polynomial_entries, mulVec_diagonal]; split_ifs with h <;> simp [h]
theorem q_mul_vec_preserves (h : weight_condition_and_lattice_diff s.H Λ q) (f : strict_weight_vanishing s.H s.μ q) (k : topologically_nilpotent_approx s Λ a) : topologically_nilpotent_approx s Λ (q *ᵥ a) := iff_exists_congruence.2 fun Z l i n => by
  by_contra c
  obtain ⟨P, e⟩ := (((is_mvpolynomial_family.identity_is_polynomial_growth.smul (-1)).ex (.const (q *ᵥ a))).linear_combination_of_evaluations (matrix_mv_polynomial_entries s.H s.μ ℂ)).ev i
  simp only [neg_one_smul] at e
  refine n ((e Z).symm.trans (one_smul ℂ Z ▸ congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z)
    P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (nhdsWithin_univ (0 : ℂ) ▸ unit_eventually_nearby
      (g := fun z : ℂ => ex s.H (-(z • Z)) * q) ((ex_continuous.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
        simpa only [zero_smul, neg_zero, le_exp_sub_one, one_mul] using (h_mu_property s).pred_implies_unit_det h f)) fun z u => (e (z • Z)).trans ?_)) 1))
  have b := bounded_mul_F ((h_mu_property s).ex_mul_vec_eq_id (neg_z_preserves_property (scalar_multiple_q_submodule_and_formal_series l z))) h
  obtain ⟨W, ⟨w, g⟩, -⟩ := (h_mu_property s).tower_one_lower_bound b u
  have := scaled_vector_lattice_condition (q_mul_vec_stays_in_set (bounded_mul_F b ((h_mu_property s).ex_mul_vec_eq_id w)).2 (iff_exists_congruence.1 k W w))
  rw [mulVec_mulVec, mulVec_mulVec, ((h_mu_property s).pred_iff_two_sided_annihilation.1 g).1, mulVec_mulVec, mul_assoc, mul_assoc, (ex_preserves (ad_L_Z_cubed_zero w)).2, mul_one,
    ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact by_contra fun n => c (this i n).2
theorem z_uniqueness (p : analytic_path_structure s E Z x) (p' : analytic_path_structure s E Z' x) (l : main_arithmetic_geometry_results s.H s.μ ⊤ Z) (l' : main_arithmetic_geometry_results s.H s.μ ⊤ Z') : Z = Z' := by
  obtain ⟨q, -, f, e⟩ := uniqueness_up_to_Lie (neg_Z_equiv.2 p) (neg_Z_equiv.2 p')
  obtain ⟨-, ⟨S, h⟩, -⟩ := frame_at_zero_iff.1 (neg_Z_equiv.2 p)
  have := (h_mu_property s).pred_implies_annihilates_fGh f
  have k : (q * (ex s.H (-Z) * E) : Matrix _ _ ℂ) = ex s.H (-Z' + Z) * (ex s.H (-Z) * E) := e.symm.trans (by
    rw [← Matrix.mul_assoc, ← (h_mu_property s).exp_addition_formula (low_add_decompose (neg_z_preserves_property l') l) (neg_z_preserves_property l), add_neg_cancel_right])
  rwa [← h.twisted_eval_hom (h_mu_property s).h, mulVec_mulVec _ q, k, ← mulVec_mulVec, h.twisted_eval_hom, (h_mu_property s).ex_mul_vec_add_shift (low_add_decompose (neg_z_preserves_property l') l), mulVec_add, (h_mu_property s).acts_zero_on_Gh, zero_add, Z_is_fixed_vector (low_add_decompose (neg_z_preserves_property l') l),
    neg_add_eq_zero, eq_comm] at this
theorem span_equals : Submodule.span ℂ (unit_conjugate '' (real_span_lie U : Set (vec_2 D.n ℝ))) = cons_bit U := le_antisymm (Submodule.span_le.2
  (Set.image_subset_iff.2 fun _ a => lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)))
  (Submodule.span_mono (Set.image_subset_iff.2 fun _ a => ⟨_, coe_mem_real_span a, rfl⟩))
theorem mem_set_implies_mem_target (G : field_data D U t y) {v : vec_2 D.n ℂ} (m : v ∈ cons_bit U) : v ∈ product_at_index_definition D U t y := by
  have k : ∀ (b : vec_2 D.n ℝ) (W : Submodule ℂ (vec_2 D.n ℂ)), (∀ u ∈ U, unit_conjugate (ad D.L ℝ b *ᵥ int_to_rat_coe u) ∈ W) → ∀ v ∈ cons_bit U,
      ad D.L ℂ (unit_conjugate b) *ᵥ v ∈ W := fun b W h v m => (Submodule.span_le (p := W.comap (ad D.L ℂ (unit_conjugate b)).mulVecLin)).2
    (Set.image_subset_iff.2 fun u a => by
      rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding]; exact h u a) m
  refine ⟨(congrArg (ad D.L ℂ · *ᵥ v) (funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat])).trans (k (int_to_rat_coe (cast_vec_int_to_rat t)) ⊥ (fun u a => by
    rw [ad_real_mulVec_coe, G.2.2.1 u a]; exact funext fun i => by simp [unit_conjugate, int_to_rat_coe]) v m), fun x n => ?_⟩
  have := k x _ fun u a => span_equals.le (Submodule.subset_span ⟨_, (maximizer_neighborhood_membership (strong_implies_weak_condition G.1) n).2.2 u a, rfl⟩)
  rw [span_equals, group_action_analytic_solution.polynomial_data_structure.pm_commutes_with_group_action]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (this v m)) (this _ (this v m)))
theorem pm_range_iff_eigenvalue (p : analytic_path_structure s E 0 x) (v : vec_2 D.n ℂ) : matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ E *ᵥ D.pm x *ᵥ v = matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ E *ᵥ v ∧
    (matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ E *ᵥ v = 0 → D.pm x *ᵥ v = 0) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := frame_at_zero_iff.1 p
  obtain ⟨a, b⟩ := (up_positive_definite_criterion (h.tuple_x m)).1 u
  rw [← conjugation_properties_of_imaginary_element.2.1, norm_equiv_dual_norm, conjugation_properties_of_imaginary_element.2.2] at a
  refine ⟨by rw [pm_via_exponential, (h.e_fixes_d_vector _ _).2, mulVec_mulVec, b], fun e => (smul_eq_zero.1 ((group_action_analytic_solution.polynomial_data_structure.J_pm_eigenvalue
    (connectedComponentIn_subset _ _ m) v).symm.trans ((h.ker _).1 ?_ x m))).resolve_left (neg_ne_zero.2 I_ne_zero)⟩
  rw [pm_via_exponential, (h.e_fixes_d_vector _ _).2, ← a, ← mulVec_mulVec, e, mulVec_zero]
theorem tangent_space_def (A : cone_image_property s U t y Λ E) (l : main_arithmetic_geometry_results s.H s.μ Λ Z) (p : analytic_path_structure s E Z x) (n : x ∈ D.shifted_set U y) (b : vec_2 D.n ℂ) :
    D.pm x *ᵥ b ∈ cons_bit U ↔ matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ E *ᵥ b ∈ weight_support_set s Λ := by
  have k := pm_range_iff_eigenvalue (neg_Z_equiv.2 p)
  simp only [← mulVec_mulVec] at k
  refine ⟨fun c i e => (scaled_vector_lattice_condition (q_mul_vec_stays_in_set ((h_mu_property s).ex_mul_vec_eq_id (neg_z_preserves_property l)).2 (A.2.2.le ⟨_, mem_set_implies_mem_target A.1 c, rfl⟩)) i (by
    rwa [(k b).1])).2, fun c => ?_⟩
  obtain ⟨b', g, e⟩ := A.2.2.ge (q_mul_vec_stays_in_set ((h_mu_property s).ex_mul_vec_eq_id l).2 c)
  rw [sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans ((k (b - b')).2 (by
    rw [mulVec_sub, mulVec_sub, mulVec_sub, e, mulVec_mulVec _ (ex s.H (-Z)) (ex s.H Z), (h_mu_property s).ex_negation_inverse l, one_mulVec,
      mulVec_mulVec _ (matrix_mv_polynomial_entries _ _ _) (matrix_mv_polynomial_entries _ _ _), matroid_structure_entropy_decomposition_determinant_4, sub_self])))]
  exact span_equals.le (g.2 x n)
theorem scaling_preserves_structure_q_submodule_and_formal_series (A : cone_image_property s U t y Λ E) (h : weight_condition_and_lattice_diff s.H Λ q) (f : strict_weight_vanishing s.H s.μ q) : cone_image_property s U t y Λ (q * E) :=
  ⟨A.1, Lie_mul_stability A.2.1 h.1 f, Set.Subset.antisymm (Set.forall_mem_image.2 fun b m => mulVec_mulVec b q E ▸
    q_mul_vec_stays_in_set h.2 (A.2.2.le ⟨b, m, rfl⟩)) fun a m => (A.2.2.ge (q_mul_vec_stays_in_set (action_inverse_id h).2 m)).imp fun b e => ⟨e.1, by
      rw [← mulVec_mulVec, e.2, mulVec_mulVec, mul_nonsing_inv _ (bounded_det_F h), one_mulVec]⟩⟩
theorem M_of (p : analytic_path_structure s E 0 y) : ∃ n, main_arithmetic_geometry_results s.H (-s.μ) ⊤ n ∧ strict_weight_vanishing s.H s.μ (ex s.H n) ∧ ex s.H n *ᵥ c_i_nonzero s = E *ᵥ unit_conjugate y ∧
    n = -I • (c_i_nonzero s - E *ᵥ unit_conjugate y) := by
  have u := (frame_at_zero_iff.1 p).2.2
  have l : main_arithmetic_geometry_results s.H (-s.μ) ⊤ (-I • (c_i_nonzero s - E *ᵥ unit_conjugate y)) := fun i e => fixed_vector_implies (Λ := ⊤) (le_R_implies_le_E.1 u) (fun _ _ => trivial) i
    (right_ne_zero_of_mul e)
  have e : ex s.H (-I • (c_i_nonzero s - E *ᵥ unit_conjugate y)) *ᵥ c_i_nonzero s = E *ᵥ unit_conjugate y := by
    have w := u.wt conjugation_properties_of_imaginary_element.1
    generalize c_i_nonzero s = c at w ⊢
    rw [adjoin_matrix, smul_mulVec] at w
    have w' : ad s.H.L ℂ (-I • (c - E *ᵥ unit_conjugate y)) *ᵥ c = -(c - E *ᵥ unit_conjugate y) := by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_smul, neg_smul, neg_neg, w]
    rw [ex, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w', mulVec_neg, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
      ad_self_zero, smul_zero, neg_zero, smul_zero, add_zero, neg_sub, add_sub_cancel]
  have a := (h_mu_property s).neg_2.ex_mul_vec_eq_id l
  exact ⟨_, l, (unit_equiv_eigenvalue_shift a.1.2 (mul_nonsing_inv _ (bounded_det_F a))).2 (e.symm ▸ u), e, rfl⟩
theorem p_adic_lift_bound (ch : N.arc_relation_property) (p : analytic_path_structure s E 0 y) (e : E *ᵥ unit_conjugate y = c_i_nonzero s) (m : x ∈ D.X) :
    main_arithmetic_geometry_results s.H s.μ ⊤ (E *ᵥ D.co y x) ∧ analytic_path_structure s E (E *ᵥ D.co y x) x := by
  obtain ⟨k, ⟨S, h⟩, u⟩ := frame_at_zero_iff.1 p
  obtain ⟨c1, c2, -⟩ := ((ch D).1 y k).2 x m
  have l : main_arithmetic_geometry_results s.H s.μ ⊤ (E *ᵥ D.co y x) := fixed_vector_implies (by
    rw [← conjugation_properties_of_imaginary_element.2.2, ← e, ← (h.e_fixes_d_vector _ _).2, ← pm_via_exponential, c1]) fun _ _ => trivial
  refine ⟨l, (h.lift_frame_iff u k (ex_preserves (ad_L_Z_cubed_zero l)).1 (ex_preserves (ad_L_Z_cubed_zero l)).2).2 ?_⟩
  rw [N.is_fixed_point_condition, lift_mul_vec_decomposition, h.property_embedding_monotone_in_R k, sub_self, add_zero, show S *ᵥ _ = D.e2 (D.co y x) *ᵥ S *ᵥ E *ᵥ unit_conjugate y by
    simp only [ex, data_bundle_almost_complex_lattice_automorphic.e2, Ring.inverse_eq_inv', add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h.as,
      mulVec_add, mulVec_smul], h.property_embedding_monotone_in_R k]
  exact c2
theorem product_sum_eval (ch : N.arc_relation_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (A : cone_image_property s U t y Λ E) : ∃ k, weight_condition_and_lattice_diff s.H Λ k ∧ strict_weight_vanishing s.H s.μ k ∧ (k * E) *ᵥ unit_conjugate y = c_i_nonzero s ∧
    ∀ x ∈ D.X, x ∈ D.shifted_set U y ↔ main_arithmetic_geometry_results s.H s.μ Λ ((k * E) *ᵥ D.co y x) := by
  obtain ⟨n, l, f, e, d⟩ := M_of A.2.1
  have n1 : vector_weight_support s.H Λ (h_mu_property s).h := fun i b => (show s.H.wt i = 0 from (h_mu_property s).h_satisfies_weight_zero i b) ▸ Λ.zero_mem
  have shift_two : vector_weight_support s.H Λ (E *ᵥ unit_conjugate y) := A.2.2.le ⟨_, mem_set_implies_mem_target A.1 (span_equals.le (Submodule.subset_span ⟨y, A.1.1.2.2, rfl⟩)), rfl⟩
  have degree_triple : vector_weight_support s.H Λ n := by rw [d, sub_eq_add_neg]; exact ((n1.smul I).add shift_two.neg_2).smul _
  have a := (h_mu_property s).neg_2.ex_mul_vec_eq_id (Λ := Λ) fun i b => ⟨(l i b).1, degree_triple i b⟩
  have B := scaling_preserves_structure_q_submodule_and_formal_series A (action_inverse_id a) (product_inverse_in_S f (bounded_det_F a))
  have c : ((ex s.H n)⁻¹ * E) *ᵥ unit_conjugate y = c_i_nonzero s := by
    rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (bounded_det_F a), one_mulVec]
  refine ⟨_, action_inverse_id a, product_inverse_in_S f (bounded_det_F a), c, fun x m => ?_⟩
  have c1 := (((ch D).1 y B.2.1.1).2 x m).1
  have w := tangent_space_def B (Z := 0) (fun _ e => (e rfl).elim) B.2.1 ⟨B.2.1.1, by simp⟩ (D.co y x)
  rw [c1, neg_zero, le_exp_sub_one, one_mulVec, Z_is_fixed_vector (p_adic_lift_bound ch B.2.1 c m).1] at w
  rw [(le_H_plus_one_times_pi D U y (strong_implies_weak_condition A.1.1)).2.2.2.2.2.1 x m]
  exact ⟨fun b i e => ⟨((p_adic_lift_bound ch B.2.1 c m).1 i e).1, w.1 b.1 i e⟩, fun b => ⟨w.2 fun i e => (b i e).2, _, c1⟩⟩
variable (s Λ) in
def finite_rel_sublattice : Submodule ℂ (vec_2 s.s.N ℂ) := Pi.spanSubset ℂ {i | s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
theorem mem_weight_submodule_iff_q_submodule_and_formal_series : Z ∈ finite_rel_sublattice s Λ ↔ main_arithmetic_geometry_results s.H s.μ Λ Z := Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)

theorem main_result_with_three_hypotheses_q_submodule_and_formal_series (ch : N.arc_relation_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (commutator_x : orbit_covered_by_translates) : orbit_local_density_condition := fun D s U t y Λ E A => by
  obtain ⟨k, a, f, c, w⟩ := product_sum_eval ch le_H_plus_one_times_pi A
  have B := scaling_preserves_structure_q_submodule_and_formal_series A a f
  have o := strong_implies_weak_condition A.1.1
  have m := A.2.1.1
  refine ⟨?_, ?_, ((unit_eventually_nearby (g := fun x => ex s.H (-((k * E) *ᵥ D.co y x)) * k) ((((ex_continuous.comp (continuous_const.matrix_mulVec
    continuous_id).neg).mul continuous_const).continuousAt.comp_continuousWithinAt ((((ch D).1 y m).1 y m).mono
      fun _ h => h.1))) ?_).and self_mem_nhdsWithin).mono fun x b => div_nat_map (bounded_mul_F ((h_mu_property s).ex_mul_vec_eq_id (neg_z_preserves_property ((w x b.2.1).1 b.2))) a)
        b.1 (by rw [Matrix.mul_assoc]; exact neg_Z_equiv.2 (p_adic_lift_bound ch B.2.1 c b.2.1).2)⟩
  · obtain ⟨γ, g, h⟩ := commutator_x D s E y A.2.1 Λ 0 U y o fun Z v l b => (isomorphism_data_from_weight_condition (E := k * E) (action_inverse_id a) (product_inverse_in_S f (bounded_det_F a)) Z v l (by
      rwa [nonsing_inv_mul_cancel_left _ _ (bounded_det_F a)])).mono fun z ⟨W, d, e⟩ => ⟨1, one_mem _, _, (w _ e.1).2
        (z_uniqueness e (p_adic_lift_bound ch B.2.1 c e.1).2 (top_substitution d) (p_adic_lift_bound ch B.2.1 c e.1).1 ▸ d), (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one _).symm⟩
    obtain rfl : γ = 1 := Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (zero_dvd_iff.1 ((mem_set_iff_norm_and_coprime.1 g).2 i j)))
    simpa only [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one, Set.image_id'] using h
  · have z := tangent_space_def A (Z := 0) (fun _ e => (e rfl).elim) A.2.1 ⟨m, by simp⟩
    simp only [neg_zero, le_exp_sub_one, one_mulVec] at z
    rw [← (le_H_plus_one_times_pi D U y o).2.2.2.2.2.2.1, show evaluate_group_homomorphism_at_point s Λ = Module.finrank ℂ (finite_rel_sublattice s Λ) from Pi.dim_spanSubset.symm]
    refine (LinearEquiv.ofBijective (((matrix_mv_polynomial_entries s.H s.μ ℂ).mulVecLin ∘ₗ E.mulVecLin).restrict (p := D.slice U y) (q := finite_rel_sublattice s Λ)
      fun v b => mem_weight_submodule_iff_q_submodule_and_formal_series.2 (scaled_vector_lattice_condition (A.2.2.le ⟨v, mem_set_implies_mem_target A.1 b.1, rfl⟩))) ⟨(injective_iff_map_eq_zero _).2 ?_,
        fun ⟨Z, l⟩ => ?_⟩).finrank_eq.symm
    · rintro ⟨_, b, v, rfl⟩ e
      exact Subtype.ext ((pm_range_iff_eigenvalue A.2.1 v).2 ((pm_range_iff_eigenvalue A.2.1 v).1.symm.trans (congrArg Subtype.val e)))
    obtain ⟨b, g, rfl⟩ := A.2.2.ge fun i e => (mem_weight_submodule_iff_q_submodule_and_formal_series.1 l i e).2
    exact ⟨⟨_, span_equals.le (g.2 y ⟨m, by simp⟩), b, rfl⟩, Subtype.ext ((pm_range_iff_eigenvalue A.2.1 b).1.trans (Z_is_fixed_vector (mem_weight_submodule_iff_q_submodule_and_formal_series.1 l)))⟩
  simpa only [z_uniqueness (p_adic_lift_bound ch B.2.1 c m).2 B.2.1 (p_adic_lift_bound ch B.2.1 c m).1 fun _ e => (e rfl).elim, neg_zero, le_exp_sub_one, one_mul]
    using (h_mu_property s).pred_implies_unit_det a f

theorem main_result_with_two_hypotheses_q_submodule_and_formal_series (ch : N.arc_relation_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) : membership_characterization_field_extension_approximation := fun D s U t y Λ E A a => by
  obtain ⟨k, b, f, c, w⟩ := product_sum_eval ch le_H_plus_one_times_pi A
  have B := scaling_preserves_structure_q_submodule_and_formal_series A b f
  obtain ⟨-, ⟨S, h⟩, -⟩ := frame_at_zero_iff.1 A.2.1
  refine ⟨fun m => ⟨?_, fun Z l i _ => q_mul_vec_stays_in_set ((h_mu_property s).ex_mul_vec_eq_id (neg_z_preserves_property l)).2 m i⟩, fun ⟨e, n⟩ => A.2.2.le
    ⟨S *ᵥ a, ⟨by rw [h.as, e, mulVec_zero], fun x m => span_equals.ge ((tangent_space_def B ((w x m.1).1 m) (p_adic_lift_bound ch B.2.1 c m.1).2 m _).2 ?_)⟩,
      h.twisted_eval_hom a⟩⟩
  · obtain ⟨v, g, rfl⟩ := A.2.2.ge m
    rw [← h.idempotent_commutes_with_a, g.1, mulVec_zero]
  rw [← mulVec_mulVec (S *ᵥ a), h.twisted_eval_hom]
  exact iff_exists_congruence.1 (q_mul_vec_preserves b f n) _ ((w x m.1).1 m)
theorem is_mvpolynomial_family.det {N n : ℕ} {ι : Type} {M : vec_2 N ℂ → ι → sq_matrix n ℂ} (h : ∀ i a, is_mvpolynomial_family (M · i a)) : is_mvpolynomial_family fun Z i => (M Z i).det := fun i =>
  (congrArg (· ∈ _) (funext fun Z => by simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]; rfl)).mp
    (sum_mem fun (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) => mul_mem (intCast_mem _ (Equiv.Perm.sign σ))
      (prod_mem fun a (_ : a ∈ Finset.univ) => h i (σ a) a))
theorem adjugate_identity_with_exponential (l : main_arithmetic_geometry_results s.H s.μ Λ Z) : (prod_X_sub_C s.H s.μ (q * ex s.H (-Z))).adjugate *ᵥ matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ (q * ex s.H (-Z)) *ᵥ (h_mu_property s).h =
    (prod_X_sub_C s.H s.μ q).adjugate *ᵥ matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ q *ᵥ (h_mu_property s).h + (prod_X_sub_C s.H s.μ q).det • -Z := by
  rw [prod_X_sub_C, mul_assoc, mul_assoc, (h_mu_property s).ex_times_equals (neg_z_preserves_property l), ← mul_assoc, ← prod_X_sub_C, ← mulVec_mulVec, (h_mu_property s).ex_mul_vec_add_shift (neg_z_preserves_property l),
    mulVec_add, mulVec_add, mulVec_add, ← congrArg (q *ᵥ ·) (Z_is_fixed_vector (neg_z_preserves_property l)), mulVec_mulVec (-Z), mulVec_mulVec (-Z),
    ← mul_assoc, ← conjugation_relations.1, ← mulVec_mulVec (-Z), Z_is_fixed_vector (neg_z_preserves_property l), mulVec_mulVec (-Z), adjugate_mul, smul_mulVec, one_mulVec]
theorem lie_algebra_propagation_instance : lie_algebra_propagation := by
  intro s Λ q T a hT bounded_of_succ b m
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (vec_2 s.s.N ℂ), ∀ z, z ∈ weight_support_set s Λ ↔ z ∈ W := ⟨Pi.spanSubset ℂ {i | s.H.wt i ∈ Λ}, fun _ =>
    (Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)).symm⟩
  have lw : ∀ Z, main_arithmetic_geometry_results s.H s.μ Λ Z → Z ∈ W := fun Z l => (hW Z).1 fun i e => (l i e).2
  have combine_tori : ∀ F, is_mvpolynomial_family F → (∀ Z ∈ T, F Z ∈ W) → ∀ Z, main_arithmetic_geometry_results s.H s.μ Λ Z → F Z ∈ W := fun F f k Z l => (hW _).1 fun i n => by
    obtain ⟨P, e⟩ := f.ev i
    exact by_contra fun c => n ((e Z).symm.trans (bounded_of_succ P (fun Z t => (e Z).trans (by_contra fun n =>
      c ((hW _).2 (k Z t) i n))) Z l))
  have A : weight_condition_and_lattice_diff s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  have proj_omega_action : ∀ v, is_mvpolynomial_family fun Z => matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ v := fun v => by
    simpa only [neg_one_smul] using ((is_mvpolynomial_family.identity_is_polynomial_growth.smul (-1)).ex (.const v)).linear_combination_of_evaluations (matrix_mv_polynomial_entries s.H s.μ ℂ)
  replace hT : ∀ Z ∈ T, main_arithmetic_geometry_results s.H s.μ Λ Z ∧ ∃ Z' F, main_arithmetic_geometry_results s.H s.μ Λ Z' ∧ weight_condition_and_lattice_diff s.H ⊤ F ∧ strict_weight_vanishing s.H s.μ F ∧
      ex s.H (-Z) * q⁻¹ = F * ex s.H (-Z') := fun Z t => by
    obtain ⟨l, Z', l', f⟩ := hT Z t
    have c := bounded_mul_F (bounded_mul_F ((h_mu_property s).ex_mul_vec_eq_id (top_substitution (neg_z_preserves_property l'))) A) ((h_mu_property s).ex_mul_vec_eq_id (top_substitution l))
    exact ⟨l, Z', _, l', action_inverse_id c, product_inverse_in_S f (bounded_det_F c), by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (ex_preserves (ad_L_Z_cubed_zero l)).2, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ (bounded_det_F ((h_mu_property s).ex_mul_vec_eq_id (neg_z_preserves_property l')))]⟩
  have s1 := combine_tori (fun Z => (prod_X_sub_C s.H s.μ (ex s.H (-Z) * q⁻¹)).adjugate *ᵥ matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ (ex s.H (-Z) * q⁻¹) *ᵥ (h_mu_property s).h) (by
    simp only [← cramer_eq_adjugate_mulVec, ← mulVec_mulVec]
    refine is_mvpolynomial_family.det (M := fun Z i => updateCol _ i _) fun i c j => ?_
    simp only [updateCol_apply]
    split_ifs
    · exact proj_omega_action _ c
    · refine (congrArg (· ∈ _) (funext fun Z => ?_)).mp (((proj_omega_action (q⁻¹ *ᵥ matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ Pi.single j 1)).add
        (.const ((1 - matrix_mv_polynomial_entries s.H s.μ ℂ) *ᵥ Pi.single j 1))) c)
      simp only [mulVec_mulVec, ← add_mulVec]
      simp only [mulVec_single_one, prod_X_sub_C, mul_assoc, col_apply]) fun Z t => by
    obtain ⟨-, Z', F, l, -, f, e⟩ := hT Z t
    simp only [e, adjugate_identity_with_exponential l, (h_mu_property s).pred_implies_annihilates_fGh f, mulVec_zero, zero_add]
    exact W.smul_mem _ (neg_mem (lw _ l))
  refine iff_exists_congruence.2 fun Z l => (hW _).2 (combine_tori _ (proj_omega_action b) (fun Z t => ?_) Z l)
  obtain ⟨l, Z', F, l', c, f, e⟩ := hT Z t
  have u := (isUnit_iff_isUnit_det _).1 ((h_mu_property s).pred_implies_unit_det c f)
  have partial_sum_mul_element : ∀ v, matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ F *ᵥ matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ v = matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ F *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, ((h_mu_property s).pred_iff_two_sided_annihilation.1 f).1, mulVec_mulVec]
  have s2 : ∀ V, main_arithmetic_geometry_results s.H s.μ Λ V → (prod_X_sub_C s.H s.μ F).adjugate *ᵥ V ∈ W := fun V k => by
    have d : matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ ad s.H.L ℂ V *ᵥ F *ᵥ (h_mu_property s).h = V := by
      obtain ⟨X, rfl⟩ := mulVec_surjective_iff_isUnit.2 c.1.1 V
      rw [← parabolic_automorphism_structure.commutator_x c.1.2, ← partial_sum_mul_element, ad_antisymmetric_simultaneous_diagonalization_lie, hypothesis_structure_nonzero_weights.ad_h_maps_to_mu, show matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ -(weight_diagonal_matrix s.H s.μ ℂ *ᵥ X) = matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ X from
        funext fun i => by
        simp only [matrix_mv_polynomial_entries, weight_diagonal_matrix, mulVec_diagonal, Pi.neg_apply]; split_ifs with h <;> simp [h], partial_sum_mul_element, Z_is_fixed_vector k]
    have := W.closed_of_finiteDimensional.mem_of_tendsto (b := 𝓝[≠] (0 : ℂ)) ((show Continuous fun z : ℂ =>
      (prod_X_sub_C s.H s.μ (ex s.H (z • V) * F)).adjugate *ᵥ (V + z • (2 : ℂ)⁻¹ • matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ ad s.H.L ℂ V ^ 2 *ᵥ F *ᵥ (h_mu_property s).h) by
        have := ex_continuous (s := s)
        unfold prod_X_sub_C; fun_prop).continuousWithinAt (x := 0)) (eventually_nhdsWithin_of_forall fun z n => by
      have := s1 _ (neg_z_preserves_property (low_add_decompose (scalar_multiple_q_submodule_and_formal_series k z) (neg_z_preserves_property l)))
      simp only [neg_neg, (h_mu_property s).exp_addition_formula (scalar_multiple_q_submodule_and_formal_series k z) (neg_z_preserves_property l), mul_assoc, e] at this
      rw [← mul_assoc, adjugate_identity_with_exponential l', W.add_mem_iff_left (W.smul_mem _ (neg_mem (lw _ l')))] at this
      refine (W.smul_mem_iff n).1 ((congrArg (· ∈ W) ((congrArg _ ?_).trans (mulVec_smul _ _ _))).mp this)
      simp only [← mulVec_mulVec, ex, Ring.inverse_eq_inv', ad_smul_linear_bilinear_symplectic_bounds, smul_pow, add_mulVec, one_mulVec, smul_mulVec,
        mulVec_add, mulVec_smul, (h_mu_property s).pred_implies_annihilates_fGh f, d]
      module)
    simpa only [zero_smul, le_exp_sub_one, one_mul, add_zero, SetLike.mem_coe] using this
  obtain ⟨v, n, k⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun v n => by
      have g := scaled_vector_lattice_condition ((hW v).2 n)
      rw [Submodule.mem_comap, mulVecLin_apply, ← add_sub_cancel (matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ v) v, mulVec_add, ← show prod_X_sub_C s.H s.μ F *ᵥ
        (v - matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ v) = v - matrix_mv_polynomial_entries s.H s.μ ℂ *ᵥ v by
          simp only [prod_X_sub_C, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub, Z_is_fixed_vector g]; abel,
        mulVec_mulVec (_ - _), adjugate_mul, smul_mulVec, one_mulVec]
      exact add_mem (s2 _ g) (W.smul_mem _ (sub_mem n (lw _ g))))
    (Submodule.equivMapOfInjective (prod_X_sub_C s.H s.μ F).adjugate.mulVecLin (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (by rw [det_adjugate]; exact u.pow _))) W).finrank_eq.symm).ge
    ((hW _).1 (q_mul_vec_stays_in_set ((h_mu_property s).ex_mul_vec_eq_id (neg_z_preserves_property l')).2 m))
  rw [← nonsing_inv_mul_cancel_right q (ex s.H (-Z)) (bounded_det_F A), e, ← mulVec_mulVec, ← mulVec_mulVec, ← k, ← partial_sum_mul_element, mulVec_mulVec,
    mulVec_mulVec, ← conjugation_relations.2, mulVecLin_apply, mulVec_mulVec, mul_assoc, mul_adjugate, mul_smul_comm, mul_one, smul_mulVec]
  exact W.smul_mem _ (lw _ (scaled_vector_lattice_condition ((hW v).2 n)))

variable {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P : triplet_structure e}
theorem exists_factorization_of_E {c x h} (a : shift_le_x P c x h) : ∃ E, analytic_path_structure e.toapprox_condition_A E 0 P.y ∧ P.E = h * E := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, b, -, g⟩, -, E, o, f⟩ := a
  obtain ⟨⟨i, m, -⟩, r, -⟩ := c.fr _ _ _ o
  have := transfer_q_submodule_and_formal_series (s := e.toapprox_condition_A) (E' := E * matrix_degree_bounded.le_pow_base_bound α) ⟨m, by rwa [neg_zero, le_exp_sub_one, Matrix.one_mul]⟩ (inv_integral_extension_automorphism k) (by
    rw [Matrix.mul_assoc, ← K.mul_integral_extension_automorphism_4, right_inv_2 k, K.one_integral_extension_automorphism, Matrix.mul_one])
  rw [b, ← hom_composition_action, left_inv_2 k, hom_identity_action] at this
  exact ⟨_, this, by rw [← g, f, Matrix.mul_assoc]⟩
theorem structure_transfer {b γ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l} (B : cartan_matrix_condition P b γ) (G : field_data D U t P.y) (A : weight_support_condition_p_adic_valuation_galois_2 U t Λ P) : cone_image_property e.toapprox_condition_A U t P.y Λ P.E := by
  obtain ⟨h, -, -, f, m, c, x, a, -⟩ := B.2.1
  obtain ⟨E, o, r⟩ := exists_factorization_of_E a
  exact ⟨G, r ▸ Lie_mul_stability o (map_weight_support_and_adic_conditions_3 (Λ := ⊤) ⟨(existence_bound_constant e.hH.1 _).G_is_in_domain m, fun _ _ _ => trivial⟩ _).1 (quotient_ker_map_first f _), A⟩
theorem main_hypotheses_conjunction_holds_q_submodule_and_formal_series : main_hypotheses_chain_field_extension_approximation := fun _ _ gt matrix_entry_bound_conjTranspose over_matrix_identity twisted_coeval_term D C g ite_choice => by
  obtain ⟨c₁, h, h₁⟩ := matrix_entry_bound_conjTranspose D C g ite_choice
  obtain ⟨c₂, -, h₂⟩ := over_matrix_identity D C g ite_choice
  obtain ⟨c₃, -, h₃⟩ := twisted_coeval_term g.toapprox_condition_A
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 sum_bounded_by_next_growth opaque_implication_3 => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (commutes_with_span G.1.2.2 fun z m => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (structure_transfer B G A)
  refine h₃ p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 sum_bounded_by_next_growth opaque_implication_3 r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
