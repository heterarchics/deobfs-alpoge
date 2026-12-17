import Proofs.eigenvalue_conjugation_transfer
import Proofs.finite_basis_decomposition
import Proofs.eigenvalue_submodule_operator
import Proofs.loc_integral_matrix_conds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix Complex almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.L Filter Topology
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {s : approx_condition_A} {E E' : period_domain_seminorm_axiom_bundle s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : sq_matrix s.s.N ℂ} {x y : vec_2 D.n ℝ}
  {Z : vec_2 s.s.N ℂ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure s.l}

theorem ex_eq_ad_exp (Z : vec_2 s.s.N ℂ) : ex s.H Z = truncated_expansion (ad s.H.L ℂ Z) := by rw [ex, Ring.inverse_eq_inv', truncated_expansion]
theorem ex_preserves (h : ad s.H.L ℂ Z ^ 3 = 0) : parabolic_automorphism_structure s.H.L (ex s.H Z) ∧ ex s.H Z * ex s.H (-Z) = 1 := by
  rw [ex_eq_ad_exp, ex_eq_ad_exp, ad_negation_simultaneous_diagonalization_lie]; exact ⟨nilpotent_adjugate_in_group h, truncated_expansion_inverse h⟩
theorem ad_L_Z_cubed_zero (h : main_arithmetic_geometry_results s.H s.μ Λ Z) : ad s.H.L ℂ Z ^ 3 = 0 := (pow_three _).trans ((h_mu_property s).three_way_shifted_sum h h h)
theorem double_iterate_property (h : ad s.H.L ℂ Z ^ 3 = 0) (z : ℂ) : ad s.H.L ℂ (z • Z) ^ 3 = 0 := by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_pow, h, smul_zero]
theorem scalar_multiple_q_submodule_and_formal_series (h : main_arithmetic_geometry_results s.H s.μ Λ Z) (z : ℂ) : main_arithmetic_geometry_results s.H s.μ Λ (z • Z) := fun i e => h i (right_ne_zero_of_mul e)
theorem top_substitution (h : main_arithmetic_geometry_results s.H s.μ Λ Z) : main_arithmetic_geometry_results s.H s.μ ⊤ Z := fun i e => ⟨(h i e).1, trivial⟩
theorem le_exp_sub_one : ex s.H (0 : vec_2 s.s.N ℂ) = 1 := by simp [ex, ad_zero_simultaneous_diagonalization_lie]
theorem neg_Z_equiv : analytic_path_structure s (ex s.H (-Z) * E) 0 x ↔ analytic_path_structure s E Z x := by rw [analytic_path_structure, neg_zero, le_exp_sub_one, Matrix.one_mul, analytic_path_structure]
theorem frame_at_zero_iff : analytic_path_structure s E 0 y ↔ y ∈ D.X ∧ (∃ S, poly_degree_bound_structure E S) ∧ p_adic_field_data s.H.L (c_i_nonzero s) (c_i_nonzero s - E *ᵥ unit_conjugate y) := by
  rw [analytic_path_structure, neg_zero, le_exp_sub_one, Matrix.one_mul]; exact and_congr_right complexify_solution_iff
theorem injective_q_submodule_and_formal_series (a : analytic_path_structure s E Z x) (b : analytic_path_structure s E Z y) : x = y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := frame_at_zero_iff.1 (neg_Z_equiv.2 a)
  obtain ⟨k, -, v⟩ := frame_at_zero_iff.1 (neg_Z_equiv.2 b)
  have := congrArg (S *ᵥ ·) ((v.joint_condition_transfer conjugation_properties_of_imaginary_element.1 (h.tuple_x k) _).1 (v.sub_2 u))
  simp only [← (h.S_intertwines_norm_operators _ _).1, sub_sub_sub_cancel_left] at this
  rw [mulVec_sub S, h.property_embedding_monotone_in_R m, h.property_embedding_monotone_in_R k, show unit_conjugate x - unit_conjugate y = unit_conjugate (x - y) from funext fun _ => (ofReal_sub _ _).symm] at this
  exact sub_eq_zero.1 (poly_eq_zero_on_dense (p_adic_field_data.wt (real_vector_in_range (connectedComponentIn_subset _ _ k)) this))
theorem Lie_mul_stability (p : analytic_path_structure s E 0 y) (a : Lie.is_good_transform s.H.L q) (f : strict_weight_vanishing s.H s.μ q) : analytic_path_structure s (q * E) 0 y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := frame_at_zero_iff.1 p
  obtain ⟨q', e⟩ := a.1.exists_right_inv
  have k := (unit_equiv_eigenvalue_shift a.2 e).1 f
  refine frame_at_zero_iff.2 ⟨m, ⟨_, h.gamma_in_level3_implies_L_property a.2 e⟩, ?_⟩
  simpa only [mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] using
    k.add ((k.joint_condition_transfer conjugation_properties_of_imaginary_element.1 (parabolic_automorphism_structure.tuple_x a.2 e conjugation_properties_of_imaginary_element.1) _).2 (parabolic_automorphism_structure.up a.2 e u))
theorem uniqueness_up_to_Lie (p : analytic_path_structure s E 0 y) (p' : analytic_path_structure s E' 0 y) : ∃ q, Lie.is_good_transform s.H.L q ∧ strict_weight_vanishing s.H s.μ q ∧ E' = q * E := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := frame_at_zero_iff.1 p
  obtain ⟨-, ⟨S', h'⟩, u'⟩ := frame_at_zero_iff.1 p'
  have k : ∀ v, E' *ᵥ S *ᵥ E *ᵥ v = E' *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, h'.ker, ← h.ker, mulVec_sub, h.twisted_eval_hom, sub_self]
  have e : E' * S * (E * S') = 1 := ext_iff_mulVec.2 fun z => by simp only [← mulVec_mulVec, k, h'.twisted_eval_hom, one_mulVec]
  have a : parabolic_automorphism_structure s.H.L (E' * S) := fun z => ext_iff_mulVec.2 fun v => by simp only [← mulVec_mulVec, ← h'.idempotent_commutes_with_a, h.as, h.twisted_eval_hom]
  have w := a.up e u
  rw [mulVec_sub, ← mulVec_mulVec (E *ᵥ _), k] at w
  exact ⟨_, ⟨IsUnit.of_mul_eq_one _ e, a⟩, (unit_equiv_eigenvalue_shift a e).2 (by
    simpa only [sub_sub_sub_cancel_right] using u'.sub_2 ((u'.joint_condition_transfer conjugation_properties_of_imaginary_element.1 (h'.tuple_x m) _).2
      ((w.joint_condition_transfer (a.tuple_x e conjugation_properties_of_imaginary_element.1) (h'.tuple_x m) _).1 w))), ext_iff_mulVec.2 fun v =>
        (k v).symm.trans ((mulVec_mulVec _ _ _).trans (mulVec_mulVec _ _ _))⟩
theorem weight_and_action {d α} (h : multiplier_structure D D d α) : parabolic_automorphism_structure D.L (le_pow_base_bound α) ∧ ∀ y, unit_conjugate (transpose_2 α y) = le_pow_base_bound α *ᵥ unit_conjugate y := by
  rw [← show (map_to_real_x α).map ofReal = le_pow_base_bound α from Matrix.ext fun i j => ofReal_ratCast _]
  exact ⟨(transfer_structure_congruence.Ab.map_ofReal_preserves_property ⟨isUnit_det_of_right_inverse (B := map_to_real_x α⁻¹) (by rw [← rat_det_mul, right_inv_2 h, coe_matrix_one]), hom_equivariance_of_ad h.2.1⟩).2,
    mat_vec_mul_commutes_real_embedding _⟩
theorem transfer_q_submodule_and_formal_series {d α} (p : analytic_path_structure s E 0 y) (k : multiplier_structure D D d α) (e : E' * le_pow_base_bound α = E) : analytic_path_structure s E' 0 (transpose_2 α y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := frame_at_zero_iff.1 p
  obtain ⟨a, b⟩ := weight_and_action k
  have i : le_pow_base_bound α * le_pow_base_bound α⁻¹ = 1 := by rw [← K.mul_integral_extension_automorphism_4, right_inv_2 k, K.one_integral_extension_automorphism]
  have o : Function.Surjective (le_pow_base_bound α).mulVec := fun v => ⟨le_pow_base_bound α⁻¹ *ᵥ v, by rw [mulVec_mulVec, i, one_mulVec]⟩
  have g : ∀ v, E' *ᵥ le_pow_base_bound α *ᵥ v = E *ᵥ v := fun v => by rw [mulVec_mulVec, e]
  refine frame_at_zero_iff.2 ⟨k.2.1.2 y m, ⟨le_pow_base_bound α * S, fun z => by rw [← mulVec_mulVec, g, h.twisted_eval_hom], o.forall₂.2 fun c v => by
    rw [← a.commutator_x, g, g, g, h.idempotent_commutes_with_a], o.forall.2 fun c z => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← a.commutator_x, g, h.as],
    o.forall.2 fun v => ?_⟩, by rwa [b, g]⟩
  have t : ∀ x, D.embed_right_real (transpose_2 α x) *ᵥ le_pow_base_bound α *ᵥ v = 0 ↔ D.embed_right_real x *ᵥ v = 0 := fun x => by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, b, ← a.commutator_x]
    exact map_eq_zero_iff (le_pow_base_bound α).mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ i))
  rw [g, h.ker]
  exact ⟨fun c x n => by
    rw [← hom_identity_action x, ← right_inv_2 k, hom_composition_action, t]; exact c _ ((inv_integral_extension_automorphism k).2.1.2 x n), fun c x n => (t x).1 (c _ (k.2.1.2 x n))⟩

theorem from_conditions_q_submodule_and_formal_series (jet_universe_contains_special_set : N.spectral_data_statement) (chart_data_nonempty : group_action_analytic_solution.domain_topology_conditions) : exponential_map_uniqueness_condition := fun D s E y p => by
  refine ⟨fun x a => injective_q_submodule_and_formal_series a p, fun q => Lie_mul_stability p, fun E' => uniqueness_up_to_Lie p, fun d α E' => transfer_q_submodule_and_formal_series p, fun Z h3 => ?_⟩
  obtain ⟨m, ⟨S, h⟩, u⟩ := frame_at_zero_iff.1 p
  obtain ⟨Φ, f1, -, f2⟩ := jet_universe_contains_special_set D _ (mem_connectedComponentIn D.mem) y m
  have analytic : AnalyticAt ℂ (fun (z : ℂ) i j => lift E S (ex s.H (z • Z)) i j) 0 := analyticAt_pi_iff.2 fun i =>
    analyticAt_pi_iff.2 fun j => by
      simp only [lift, ex, ad_smul_linear_bilinear_symplectic_bounds, smul_pow, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
  have g_at_base : lift E S (ex s.H ((0 : ℂ) • Z)) = 1 := by rw [zero_smul, le_exp_sub_one, lift_one_eq_one]
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ x, analytic_path_structure s E (z • Z) x ∧ D.co D.y₀ x = Φ (lift E S (ex s.H (z • Z))) :=
    (analytic.continuousAt.tendsto.eventually ((congrArg 𝓝 g_at_base).le (f2 _ univ_mem))).mono fun z k => by
      obtain ⟨a, e⟩ := ex_preserves (double_iterate_property h3 z)
      obtain ⟨x, -, b, c⟩ := k ⟨isUnit_det_of_right_inverse (h.lift_mul_reflection_lift_homomorphism.trans (by rw [e, lift_one_eq_one])), h.lift_mem_domain_q_submodule_and_formal_series a⟩
      exact ⟨x, (h.lift_frame_iff u m a e).2 b, c⟩
  refine ⟨ev.choice.imp fun w k => ⟨h3, k.mono fun z => And.left⟩, fun w k => ?_⟩
  have a : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 := (f1.comp_of_eq analytic g_at_base).congr ((ev.and k.2).mono
    fun z ⟨⟨x, b, c⟩, d⟩ => (injective_q_submodule_and_formal_series b d ▸ c :).symm)
  obtain ⟨c, -⟩ := chart_data_nonempty D
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, l (D.co D.y₀ x) = c.cd x := fun x n =>
    (congrArg l (c.bij.2 x n).2.2.symm).trans (LinearMap.congr_fun hl _)
  obtain rfl : w 0 = y := injective_q_submodule_and_formal_series (zero_smul ℂ Z ▸ k.2.self_of_nhds) p
  have b : AnalyticAt ℝ w 0 := ((c.analytic.1 _ (c.bij.2 _ m).1).comp_of_eq
    (((LinearMap.toContinuousLinearMap l).analyticAt _).comp a).restrictScalars (e _ m)).congr
      (k.2.mono fun z n => (congrArg c.pt (e _ n.1)).trans (c.bij.2 _ n.1).2.1)
  exact ⟨a, by simpa only [sub_zero] using b.differentiableAt.isBigO_sub⟩

def is_mvpolynomial_family {N : ℕ} {ι : Type} (F : vec_2 N ℂ → ι → ℂ) : Prop := ∀ i, (F · i) ∈ (MvPolynomial.aeval (R := ℂ) fun j (Z : vec_2 N ℂ) => Z j).range
section
variable {N : ℕ} {ι κ : Type} {F G : vec_2 N ℂ → ι → ℂ}
theorem is_mvpolynomial_family.ev (h : is_mvpolynomial_family F) (i : ι) : ∃ P, ∀ Z, MvPolynomial.eval Z P = F Z i := (h i).imp fun P e Z =>
  (MvPolynomial.comp_aeval_apply (fun j (Z : vec_2 N ℂ) => Z j) (Pi.evalAlgHom ℂ _ Z) P).symm.trans (congrFun e Z)
theorem is_mvpolynomial_family.const (v : ι → ℂ) : is_mvpolynomial_family fun _ : vec_2 N ℂ => v := fun i => Subalgebra.algebraMap_mem _ (v i)
theorem is_mvpolynomial_family.identity_is_polynomial_growth : is_mvpolynomial_family fun Z : vec_2 N ℂ => Z := fun i => ⟨.X i, MvPolynomial.aeval_X _ i⟩
theorem is_mvpolynomial_family.add (h : is_mvpolynomial_family F) (k : is_mvpolynomial_family G) : is_mvpolynomial_family fun Z => F Z + G Z := fun i => add_mem (h i) (k i)
theorem is_mvpolynomial_family.sub_2 (h : is_mvpolynomial_family F) (k : is_mvpolynomial_family G) : is_mvpolynomial_family fun Z => F Z - G Z := fun i => sub_mem (h i) (k i)
theorem is_mvpolynomial_family.smul (h : is_mvpolynomial_family F) (c : ℂ) : is_mvpolynomial_family fun Z => c • F Z := fun i => Subalgebra.smul_mem _ (h i) c
theorem is_mvpolynomial_family.map_submodule_by_linear [Fintype ι] {M : vec_2 N ℂ → Matrix κ ι ℂ} (k : ∀ a, is_mvpolynomial_family (M · a)) (h : is_mvpolynomial_family F) : is_mvpolynomial_family fun Z => M Z *ᵥ F Z := fun a =>
  (congrArg (· ∈ _) (funext fun Z => Finset.sum_apply Z _ _)).mp (sum_mem fun i _ => mul_mem (k a i) (h i))
theorem is_mvpolynomial_family.linear_combination_of_evaluations [Fintype ι] (h : is_mvpolynomial_family F) (M : Matrix κ ι ℂ) : is_mvpolynomial_family fun Z => M *ᵥ F Z := .map_submodule_by_linear (fun a => .const (M a)) h
theorem is_mvpolynomial_family.ex {F G : vec_2 N ℂ → vec_2 s.s.N ℂ} (h : is_mvpolynomial_family F) (k : is_mvpolynomial_family G) : is_mvpolynomial_family fun Z => ex s.H (F Z) *ᵥ G Z := by
  have a : ∀ a, is_mvpolynomial_family fun Z => ad s.H.L ℂ (F Z) a := fun a b => (congrArg (· ∈ _) (funext fun Z => (dotProduct_comm _ _).trans
    (ad_formula_weight_support_and_adic_conditions (F Z) a b).symm)).mp (h.linear_combination_of_evaluations (of fun (_ : Unit) c => (s.H.L.c c a b : ℂ)) ())
  simpa only [filtration_structure_module_map_teichmuller_2.ex, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] using
    (k.add (.map_submodule_by_linear a k)).add ((is_mvpolynomial_family.map_submodule_by_linear a (.map_submodule_by_linear a k)).smul _)
theorem is_mvpolynomial_family.lift {F : vec_2 N ℂ → vec_2 s.s.N ℂ} {G : vec_2 N ℂ → vec_2 D.n ℂ} (h : is_mvpolynomial_family F) (k : is_mvpolynomial_family G) :
    is_mvpolynomial_family fun Z => lift E S (filtration_structure_module_map_teichmuller_2.ex s.H (F Z)) *ᵥ G Z := by
  simpa only [lift_mul_vec_decomposition] using ((h.ex (k.linear_combination_of_evaluations E)).linear_combination_of_evaluations S).add (k.sub_2 ((k.linear_combination_of_evaluations E).linear_combination_of_evaluations S))
end
theorem proj {V : nat_le_mul_class D.n} (o : D.compatible_tau_lie V y) : ∃ π : sq_matrix D.n ℝ, (∀ w, π *ᵥ w = 0 ↔ w ∈ real_span_lie V) ∧
    ∀ t, (∀ z ∈ real_span_lie V, ad D.L ℝ t *ᵥ z ∈ real_span_lie V) → Commute (π.map ofReal) (ad D.L ℂ (unit_conjugate t)) := by
  obtain ⟨N, v, p⟩ := existence_of_nonsingular_matrix o
  have P : H.eigenvalue_submodule_operator_bound.good_pair_structure_good_pair_approximation D (real_span_lie V) N _ := ⟨transfer_structure_congruence.bounded_approximation_properties.poly_q_is p, fun a _ m => transfer_structure_congruence.bounded_approximation_properties.p_ne_two_jet_integral_uniqueness p a m, nondegenerate_on_span o⟩
  refine ⟨(N : ℝ) • 1 - _, fun w => ?_, fun t k => (congrArg (Commute _) (ad_complex_lifts_real t)).mpr
    ((((Commute.one_left _).smul_left _).sub_left (P.monotone_sub k)).map ofRealHom.mapMatrix)⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact ⟨fun e => ((real_span_lie V).smul_mem_iff (transfer_structure_congruence.bounded_approximation_properties.zeta_eval_pair p).ne').1 (e ▸ P.mem w), fun m => (P.span_implies m).symm⟩

theorem exists_g_properties (p : analytic_path_structure s E 0 y) : ∃ g : vec_2 s.s.N ℂ → sq_matrix D.n ℂ, (∀ (c : ℂ) F, is_mvpolynomial_family F → is_mvpolynomial_family fun Z => g (c • Z) *ᵥ F Z) ∧
    ∀ Z x, main_arithmetic_geometry_results s.H s.μ ⊤ Z → analytic_path_structure s E Z x → (∀ v, g Z *ᵥ g (-Z) *ᵥ v = v ∧ g (-Z) *ᵥ g Z *ᵥ v = v ∧
      (p_adic_field_data D.L (unit_conjugate x) v ↔ p_adic_field_data D.L (unit_conjugate y) (g (-Z) *ᵥ v))) ∧ p_adic_field_data D.L (unit_conjugate x) (unit_conjugate x - g Z *ᵥ unit_conjugate y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := frame_at_zero_iff.1 p
  refine ⟨fun Z => lift E S (ex s.H Z), fun c F => (is_mvpolynomial_family.identity_is_polynomial_growth.smul c).lift, fun Z x l k => ?_⟩
  obtain ⟨a, e⟩ := ex_preserves (ad_L_Z_cubed_zero l)
  have b := ((h.lift_frame_iff u m a e).1 k).2
  rw [via_exponential] at b
  have e1 := h.lift_mul_reflection_lift_homomorphism.trans ((congrArg _ e).trans lift_one_eq_one)
  have e2 := mul_eq_one_comm.1 e1
  have g := h.lift_mem_domain_q_submodule_and_formal_series a
  refine ⟨fun v => ⟨by rw [mulVec_mulVec, e1, one_mulVec], by rw [mulVec_mulVec, e2, one_mulVec], (p_adic_field_data.joint_condition_transfer
    (real_vector_in_range (connectedComponentIn_subset _ _ k.1)) (g.tuple_x e1 (real_vector_in_range (connectedComponentIn_subset _ _ m))) b v).trans
      ⟨fun c => ?_, fun c => ?_⟩⟩, b⟩
  · have := (g.action_preserves_membership e1).up e2 c
    rwa [mulVec_mulVec (unit_conjugate y), e2, one_mulVec] at this
  · have := g.up e1 c
    rwa [mulVec_mulVec v, e1, one_mulVec] at this
theorem construction_under_conditions : orbit_separated_by_polynomials := fun D s E y p V y₁ o => by
  obtain ⟨π, p1, p2⟩ := proj o
  obtain ⟨g, proj_omega_action, t⟩ := exists_g_properties p
  have two_pow_le_ack_three := proj_omega_action 1
  have pow_four_le_two_pow := proj_omega_action (-1)
  simp only [neg_smul, one_smul] at two_pow_le_ack_three pow_four_le_two_pow
  have cs : ∀ x, unit_conjugate (π *ᵥ (x - y₁)) = π.map ofReal *ᵥ (unit_conjugate x - unit_conjugate y₁) := fun x =>
    (mat_vec_mul_commutes_real_embedding _ _).trans (congrArg _ (funext fun _ => ofReal_sub _ _))
  have iterate_f_bound : ∀ x ∈ D.shifted_set V y₁, ∀ v, p_adic_field_data D.L (unit_conjugate x) v → p_adic_field_data D.L (unit_conjugate x) (π.map ofReal *ᵥ v) := fun x n v c => by
    have := (p2 x (ad_real_span_closure (maximizer_neighborhood_membership o n).2.2)).smul_right I
    rw [p_adic_field_data, mulVec_mulVec, p_minus, adjoin_matrix, ← (((this.mul_right this).sub_right this).smul_right _).eq, ← mulVec_mulVec]
    exact congrArg _ c
  generalize π.map ofReal = ϖ at cs iterate_f_bound
  refine ⟨{P | ∀ Z x, main_arithmetic_geometry_results s.H s.μ ⊤ Z → analytic_path_structure s E Z x → x ∈ D.shifted_set V y₁ → MvPolynomial.eval Z P = 0}, fun Z x l k =>
    ⟨fun n P a => a Z x l k n, fun a => ⟨k.1, (p1 _).1 (poly_eq_zero_on_dense (p_adic_field_data.wt (real_vector_in_range (connectedComponentIn_subset _ _ k.1)) ?_))⟩⟩⟩
  have us : ∀ F, is_mvpolynomial_family F → (∀ Z x, main_arithmetic_geometry_results s.H s.μ ⊤ Z → analytic_path_structure s E Z x → x ∈ D.shifted_set V y₁ → p_adic_field_data D.L (unit_conjugate x) (F Z)) → p_adic_field_data D.L (unit_conjugate x) (F Z) :=
    fun F f b => ((t Z x l k).1 _).2.2.2 (sub_eq_zero.1 (funext fun i => by
      obtain ⟨P, e⟩ := (((pow_four_le_two_pow F f).linear_combination_of_evaluations (p_minus (adjoin_matrix D.L (unit_conjugate y)))).sub_2 (pow_four_le_two_pow F f)).ev i
      exact (e Z).symm.trans (a P fun Z x l k n => (e Z).trans (congrFun (sub_eq_zero.2
        (((t Z x l k).1 _).2.2.1 (b Z x l k n))) i))))
  have u1 := us _ (((two_pow_le_ack_three _ (.const (unit_conjugate y))).sub_2 (.const (unit_conjugate y₁))).linear_combination_of_evaluations ϖ) fun Z x l k n => by
    have := p_adic_field_data.sub_2 (v := unit_conjugate (π *ᵥ (x - y₁))) (by rw [(p1 _).2 n.2]; exact mulVec_zero _) (iterate_f_bound x n _ (t Z x l k).2)
    rwa [cs, ← mulVec_sub, sub_sub_sub_cancel_left] at this
  have double_submodule_via_product := us _ ((two_pow_le_ack_three _ (.const (g (-Z) *ᵥ (unit_conjugate x - g Z *ᵥ unit_conjugate y)))).linear_combination_of_evaluations ϖ) fun Z' x' l' k' n => iterate_f_bound x' n _
    (((t Z' x' l' k').1 _).2.2.2 (by rw [((t Z' x' l' k').1 _).2.1]; exact ((t Z x l k).1 _).2.2.1 (t Z x l k).2))
  have triple_product_of_t_minus_one_is_zero := double_submodule_via_product.add u1
  rwa [((t Z x l k).1 _).1, ← mulVec_add, sub_add_sub_cancel, ← cs] at triple_product_of_t_minus_one_is_zero

theorem global_root_family_existence_instance (ln : exponential_map_uniqueness_condition) (action_preserves_subspace_and_rank : F.axiom_equivariance) : orbit_covered_by_translates := fun D s E y p Λ M U y₀ o g => by
  classical
  have k := fun γ : D.tag_of M => action_preserves_subspace_and_rank D D _ U y₀ (scaled_hom_implies_lattice_hom (unit_for γ.2)) o
  simp only [show ∀ γ : gl_int D.n, (map_to_real_x (int_vec_to_rat γ)).mulVec = multiplicative_action_instance γ from fun γ => funext (hom_group_action_equiv γ)] at k
  choose T hT using fun γ : D.tag_of M => construction_under_conditions D s E y p _ _ (k γ).1
  obtain ⟨A, a1, a2⟩ : ∃ A : vec_2 s.s.N ℂ →ₗ[ℂ] vec_2 s.s.N ℂ, (∀ v, main_arithmetic_geometry_results s.H s.μ Λ (A v)) ∧ ∀ v, main_arithmetic_geometry_results s.H s.μ Λ v → A v = v :=
    ⟨(diagonal fun i => if s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ then 1 else 0).mulVecLin, fun v i e => by_contra fun n =>
      e ((mulVec_diagonal _ _ i).trans (by rw [if_neg n, zero_mul])), fun v l => funext fun i =>
        (mulVec_diagonal _ _ i).trans (by
          split_ifs with n
          exacts [one_mul _, (zero_mul _).trans (by_contra fun e => n (l i (Ne.symm e)))])⟩
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (gl_int D.n) := Units.val_injective.countable
  have analytic := fun (c : ℂ) => AnalyticOnNhd.eval_linearMap (c • A)
  obtain ⟨⟨γ, n⟩, v, boolean_component_weight⟩ := nonempty_interior_of_iUnion_of_closed (f := fun a : D.tag_of M × ℕ => ⋂ P ∈ T a.1,
    {v | MvPolynomial.eval (((1 / ((a.2 : ℂ) + 1)) • A) v) P = 0}) (fun a => isClosed_biInter fun P _ =>
      isClosed_eq (analytic _ P).continuous continuous_const) (Set.eq_univ_of_forall fun v => by
      obtain ⟨w, l⟩ := ((ln D s E y p).2.2.2.2 _ (ad_L_Z_cubed_zero (a1 v))).1
      obtain ⟨n, b, γ, c, x, d, e⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (l.2.and (g _ w (a1 v) l))).exists
      exact Set.mem_iUnion.2 ⟨(⟨γ, c⟩, n), Set.mem_iInter₂.2 ((hT ⟨γ, c⟩ _ _ (top_substitution (scalar_multiple_q_submodule_and_formal_series (a1 v) _)) b).1
        ((k ⟨γ, c⟩).2.1.le ⟨x, d, e.symm⟩))⟩)
  refine ⟨γ, γ.2, fun x ⟨Z, l, b⟩ => (k γ).2.1.ge ((hT γ Z x (top_substitution l) b).2 fun P a => ?_)⟩
  have := congrFun ((analytic _ P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (mem_interior_iff_mem_nhds.1 boolean_component_weight)
    fun v c => Set.mem_iInter₂.1 c P a)) (((n : ℂ) + 1) • Z)
  rwa [LinearMap.smul_apply, map_smul, a2 Z l, one_div, inv_smul_smul₀ n.cast_add_one_ne_zero] at this

theorem div_nat_map (a : weight_condition_and_lattice_diff s.H Λ q) (u : IsUnit (prod_X_sub_C s.H s.μ q)) (p : analytic_path_structure s (q * E) 0 x) : x ∈ filtration_structure_filtration_weight_decomposition s Λ E := by
  obtain ⟨Z, ⟨l, f⟩, -⟩ := (h_mu_property s).tower_one_lower_bound a u
  have b := bounded_mul_F a ((h_mu_property s).ex_mul_vec_eq_id l)
  have := Lie_mul_stability p (action_inverse_id b).1 (product_inverse_in_S f (bounded_det_F b))
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det_F a), inv_eq_right_inv (ex_preserves (ad_L_Z_cubed_zero l)).2]
    at this
  exact ⟨Z, l, neg_Z_equiv.1 this⟩
theorem unit_eventually_nearby {A : Type} [TopologicalSpace A] {a : A} {g : A → sq_matrix s.s.N ℂ} {B : Set A} (c : ContinuousWithinAt g B a)
    (u : IsUnit (prod_X_sub_C s.H s.μ (g a))) : ∀ᶠ z in 𝓝[B] a, IsUnit (prod_X_sub_C s.H s.μ (g z)) :=
  (((show Continuous fun g : sq_matrix s.s.N ℂ => (prod_X_sub_C s.H s.μ g).det by unfold prod_X_sub_C; fun_prop).continuousAt.comp_continuousWithinAt
    c).eventually_ne ((isUnit_iff_isUnit_det _).1 u).ne_zero).mono fun _ h => (isUnit_iff_isUnit_det _).2 h.isUnit
theorem ex_continuous : Continuous fun Z : vec_2 s.s.N ℂ => ex s.H Z := by
  have : Continuous (ad s.H.L ℂ) := (ad_linear_map_simultaneous_diagonalization_lie s.H.L ℂ).continuous_of_finiteDimensional
  unfold ex; fun_prop
theorem isomorphism_data_from_weight_condition (a : weight_condition_and_lattice_diff s.H Λ q) (f : strict_weight_vanishing s.H s.μ q) : isomorphism_data_affine_map_intertwining s Λ (q * E) (filtration_structure_filtration_weight_decomposition s Λ E) := fun Z w l k =>
  (k.2.and (nhdsWithin_univ (0 : ℂ) ▸ unit_eventually_nearby (g := fun z : ℂ => ex s.H (-(z • Z)) * q)
    ((ex_continuous.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
      simpa only [zero_smul, neg_zero, le_exp_sub_one, one_mul] using (h_mu_property s).pred_implies_unit_det a f))).mono fun z b =>
    div_nat_map (bounded_mul_F ((h_mu_property s).ex_mul_vec_eq_id (neg_smul z Z ▸ scalar_multiple_q_submodule_and_formal_series l (-z))) a) b.2 (by rw [Matrix.mul_assoc]; exact neg_Z_equiv.2 b.1)
theorem q_in_of_G_membership {A : Subring ℂ} (h : q ∈ algebraic_group_decomposition.G s.H Λ A) : weight_condition_and_lattice_diff s.H Λ q := by
  have one : weight_condition_and_lattice_diff s.H Λ (1 : sq_matrix s.s.N ℂ) := one_weight_support_and_adic_conditions
  let M : Submonoid (sq_matrix s.s.N ℂ) := ⟨⟨{g | multiplicative_submultiplicative s.H Λ g}, fun a b => multiplicative_submultiplicative.mul a b fun _ s _ t => Λ.add_mem s t⟩, one.2⟩
  refine ⟨(existence_bound_constant s.hH.1 ℂ).G_is_in_domain h, (sup_le (algebraic_group_decomposition.t_upper_bound fun _ _ _ _ => diagonal_matrix_weight_support Λ.zero_mem _) (algebraic_group_decomposition.upper_monotone_in_level fun i _ b _ _ => ?_) : _ ≤ M) h⟩
  have k : multiplicative_submultiplicative s.H Λ (ad s.H.L ℂ (Pi.single i 1)) := vector_weight_support.ad fun j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact b
  exact (multiplicative_submultiplicative.add one.2 (k.smul _)).add (multiplicative_submultiplicative.smul (M.pow_mem k 2) _)
theorem orbit_stability_proposition_holds : orbit_stability_under_group_elements := fun _ _ _ _ _ _ _ h => isomorphism_data_from_weight_condition (q_in_of_G_membership h)

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
