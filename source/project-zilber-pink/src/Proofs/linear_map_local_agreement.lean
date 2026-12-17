import Proofs.divisibility_height_axioms

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.galois_descent_framework almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform Matrix Complex Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level uniformly_expressible_family)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} (H : good_element_structure_graded_factorization_step) {k w r M : ℕ} {θ θ' θ₂ : vec_2 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : vec_2 D.n ℝ → vec_2 D.n ℝ} {J J₂ f f' : function_fin_to_complex D}
  {x y : vec_2 D.n ℝ} {z z' : ℂ × vec_2 D.n ℂ} {ξ : vec_2 D.n ℂ} {d d₂ : compatible_data D} {g e : sq_matrix D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : gl_int D.n}
variable (K k θ θ' ψ J x z ξ) in
def strong_transcendental_witness : Prop := ∀ i, hat_map_def K k (θ' · i) z =ᶠ[𝓝[D.X] x] p_is_unit k ψ J (hat_map_def K k (θ · i) (0, ξ))
variable (K k θ x ξ σ) in
def matroid_structure_entropy_decomposition_determinant_4 : Prop := ∃ (d : compatible_data D) (θ' : _) (ψ : _) (J : _) (z : _), d.σ = σ ∧ K.flat_up_to_order d k θ θ' ∧ good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J d.y' ∧ ψ d.y' = x ∧ strong_transcendental_witness K k θ θ' ψ J d.y' z ξ
section
variable {R : Type} [Field R] [CharZero R]
theorem rep (l : vec_2 D.n R →ₗ[R] R) : ∃ w, ∀ a, l a = w ⬝ᵥ transpose_relation D.L R *ᵥ a := by
  obtain ⟨w, h⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (L.M_nonsingular (R := R) D.mem).isUnit) fun i => l (Pi.single i 1)
  exact ⟨w, fun a => by rw [dotProduct_mulVec, show w ᵥ* _ = _ from h, ext_galois_basis a, map_sum, ← ext_galois_basis a]; simp [dotProduct, mul_comm]⟩
theorem Q_to_B {w : vec_2 D.n R} (h : ∀ a, w ⬝ᵥ transpose_relation D.L R *ᵥ a = 0) : w = 0 :=
  eq_zero_of_vecMul_eq_zero (L.M_nonsingular D.mem) (dotProduct_eq_zero _ fun a => (dotProduct_mulVec _ _ _).symm.trans (h a))
theorem lift_uniqueness_mod_p (l : vec_2 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : vec_2 D.n R) : l x = 0 := by
  obtain ⟨w, e⟩ := rep l
  rw [e, L.ad_trace_bilinear_form, show ad D.L R w = 0 from mulVec_injective (funext fun u => by
    rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, Q_to_B (w := ad D.L R u *ᵥ w) fun v => by rw [L.ad_skew_orthogonality, ← e, h, neg_zero], neg_zero, zero_mulVec]), zero_mul, trace_zero]
end
theorem tangent_space_def {V : Submodule ℝ (vec_2 r ℝ)} {A : sq_matrix r ℝ} {x : vec_2 r ℝ} (h : ∀ t : ℝ, NormedSpace.exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l m => (adjoint_action_invariant_subspace.standard_derivative_on_ratfunc A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((Submodule.mem_dualAnnihilator l).1 m _ (h t)))))
theorem monotone_sub (A B : sq_matrix r ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem eq_map_of_real (γ : gl_int D.n) : integer_cast_bound_at_level D γ = (L.gl_int_to_matrix_R ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem val_adjugate {A B : sq_matrix D.n ℂ} (h : Aᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * B) (u v : vec_2 D.n ℂ) :
    (A *ᵥ u) ⬝ᵥ transpose_relation D.L ℂ *ᵥ v = u ⬝ᵥ transpose_relation D.L ℂ *ᵥ B *ᵥ v := by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h, mulVec_mulVec]
theorem exp_decay_factor (i_e_anticommutation : idempotent_projection D e) (v : vec_2 D.n ℂ) : e.map ofReal *ᵥ (v - e.map ofReal *ᵥ v) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, ← monotone_sub, adjoint_action_invariant_subspace.e_is_idempotent i_e_anticommutation, sub_self]
theorem kernel_vanishes_on_range_complement (i_e_anticommutation : idempotent_projection D e) (h : e.map ofReal *ᵥ ξ = 0) (p) : K.V (0, ξ) p = 0 := by
  have c := adjoint_action_invariant_subspace.c_i_in_E i_e_anticommutation
  have b : e.map ofReal *ᵥ D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = 0 := by
    rw [mulVec_mulVec, show _ * D.e2 _ = D.e2 _ * _ from (((Commute.one_left _).add_left (c _)).add_left
      ((Commute.pow_left (c _) 2).smul_left _)).symm, ← mulVec_mulVec, h, mulVec_zero]
  rw [V_explicit_formula]
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = u at b ⊢
  rw [lift_to_O K (by rw [group_action_analytic_solution.polynomial_data_structure.pm_commutes_with_group_action, show D.embed_right_real D.y₀ *ᵥ u = 0 by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← adjoint_action_invariant_subspace.e_fixes_tangent_vector i_e_anticommutation zero_mem_V, c.ad, ← c, ← mulVec_mulVec, b, mulVec_zero]]; simp),
    show delta_i D u = (D.filter_add_step D.y₀ * ad D.L ℂ u).trace from rfl, ← adjoint_action_invariant_subspace.e_fixes_d_vector i_e_anticommutation zero_mem_V, mul_assoc, trace_mul_comm, mul_assoc, c, ← c.ad, b, L.ad_zero_simultaneous_diagonalization_lie]
  simp
include H
theorem integrand (i_e_anticommutation : idempotent_projection D e) (hy : y ∈ D.X) {W : Submodule ℂ (vec_2 D.n ℂ)} (a : ∀ γ ∈ D.tag_of 3, ∀ v ∈ W, integer_cast_bound_at_level D γ *ᵥ v ∈ W)
    (b : ∀ v, D.pm y *ᵥ v ∈ W) (c : ∀ v, e.map ofReal *ᵥ v = 0 → v ∈ W) (v : vec_2 D.n ℂ) : v ∈ W := by
  obtain ⟨U, -, u, u'⟩ := H.extract_witness_from_existential_bounded_field_degree_framework D 3 three_pos dvd_rfl
  let S : Submodule ℝ (sq_matrix D.n ℝ) :=
    { carrier := {A | ∀ v ∈ W, A.map ofReal *ᵥ v ∈ W}
      add_mem' := fun p q v m => by rw [Matrix.map_add _ ofReal_add, add_mulVec]; exact add_mem (p v m) (q v m)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun t A p v m => by
        rw [show (t • A).map ofReal = (t : ℂ) • A.map ofReal from Matrix.ext fun _ _ => ofReal_mul _ _, smul_mulVec]; exact W.smul_mem _ (p v m) }
  have s1 : real_span_lie U ≤ S.comap (L.ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) := Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => by
    refine (congrArg (· ∈ S) (L.ad_real_commutes_with_coe x)).mpr (Submodule.span_induction (p := fun A _ => map_to_real_x A ∈ S) ?_ ?_ (fun A B _ _ p q => ?_)
      (fun t A _ p => ?_) (u' x m))
    · rintro _ ⟨γ, o, rfl⟩ v m
      rw [show (map_to_real_x (int_vec_to_rat γ - 1)).map ofReal = integer_cast_bound_at_level D γ - 1 from Matrix.ext fun i j => by by_cases i = j <;> simp [map_to_real_x, int_vec_to_rat, integer_cast_bound_at_level, *], sub_mulVec, one_mulVec]
      exact sub_mem (a γ o v m) m
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_zero)).mpr S.zero_mem
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_add _ _)).mpr (S.add_mem p q)
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_mul _ _)).mpr (S.smul_mem (t : ℝ) p))
  have s2 : ∀ Z, Z ∈ S.comap (L.ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) := fun Z => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m =>
    lift_uniqueness_mod_p l (fun Z v => (Submodule.mem_dualAnnihilator l).1 m _ (by
      rw [← add_sub_cancel (e *ᵥ v) v, mulVec_add]
      refine add_mem (s1 ((Submodule.span_le (p := (real_span_lie U).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y m => tangent_space_def (V := real_span_lie U) fun t => ?_) (i_e_anticommutation.2 v).1))
        fun w _ => c _ ?_
      · rw [← L.ad_smul_linear_bilinear_symplectic_bounds, ← sub_sub_sub_cancel_right _ _ D.y₀]
        exact sub_mem (u.ge (L.exp_ad_preserves_set _ m)).2 (u.ge m).2
      · erw [← L.ad_complex_lifts_real, mulVec_mulVec, ← (adjoint_action_invariant_subspace.c_i_in_E i_e_anticommutation).ad, ← L.mat_vec_mul_commutes_real_embedding, adjoint_action_invariant_subspace.val i_e_anticommutation (zero_mem _) (by rw [sub_zero]; exact adjoint_action_invariant_subspace.main_hypothesis_structure_hypothesis_chains_and_bounded_existence.commutator_x (i_e_anticommutation.2 v).2 Z)]
        rw [L.ad_complex_lifts_real, L.ad_zero_simultaneous_diagonalization_lie]; simp)) Z
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m => ?_
  obtain ⟨w, h⟩ := rep l
  have t : ∀ a ∈ W, w ⬝ᵥ transpose_relation D.L ℂ *ᵥ a = 0 := fun a o => (h a).symm.trans ((Submodule.mem_dualAnnihilator l).1 m a o)
  have := adjoint_action_invariant_subspace.witt_ideal i_e_anticommutation hy I_ne_zero (W := {w | ∀ a ∈ W, w ⬝ᵥ transpose_relation D.L ℂ *ᵥ a = 0}) (fun Z w p a o => by
    rw [L.ad_skew_orthogonality, p _ (L.ad_complex_lifts_real (L := D.L) Z ▸ s2 Z a o), neg_zero]) (fun w p => by
      have := Q_to_B fun a => (val_adjugate (duality_commutation y) w a).trans (p _ (b a))
      simpa [data_bundle_almost_complex_lattice_automorphic.filter_add_step, neg_mulVec, smul_mulVec, add_mulVec, sq, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← neg_add, ← smul_add] using this) w t
  rw [h, ← add_sub_cancel (e.map ofReal *ᵥ v) v, mulVec_add, dotProduct_add, t _ (c _ (exp_decay_factor i_e_anticommutation v)), ← val_adjugate (adjoint_action_invariant_subspace.c_i_in_E i_e_anticommutation).transpose_relation, this]
  simp
variable (B : cartan_matrix_condition 3 k θ)
include B
theorem theta_indexed_property_holds (hx : x ∈ D.X) (i : Fin r) : analytic_at_point_galois_descent_framework D (θ · i) x := jet_implies H (B.2.2.1 i).1 hx
theorem indep_2 (j : K.flat_up_to_order d k θ θ') (l : good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J d.y') (j₂ : K.flat_up_to_order d₂ k θ θ₂) (l₂ : good_point_structure_analytic_rigidity_jet_transfer K k θ θ₂ ψ₂ J₂ d₂.y') (s : d₂.σ = d.σ)
    (m : γ ∈ D.tag_of 3) (e : ψ₂ d₂.y' = multiplicative_action_instance γ (ψ d.y')) (p : strong_transcendental_witness K k θ θ₂ ψ₂ J₂ d₂.y' z (integer_cast_bound_at_level D γ *ᵥ ξ)) : ∃ z', strong_transcendental_witness K k θ θ' ψ J d.y' z' ξ := by
  obtain ⟨_, b, -⟩ := B.1
  have submonoid_element_is_nonsingular := galois_descent_framework.K.congruence_element_maps_to_group H.cn m
  have fγ : ∀ u ∈ D.X, D.twisted_determinant (integer_cast_bound_at_level D γ) u ^ k ≠ 0 ∧ θ (multiplicative_action_instance γ u) = D.twisted_determinant (integer_cast_bound_at_level D γ) u ^ k • θ u := fun u o =>
    ⟨pow_ne_zero _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x H.cn (membership_implies_condition m) o).1, funext fun i => (B.2.2.1 i).2 γ m u o⟩
  obtain ⟨β, o, e'⟩ := (b.sep _ d.ok.1 _ d₂.ok.1).1 (divisibility_ring_equiv d.σ (relation_transitivity_theta_evaluation_matrix_construction (relation_symmetry_theta_evaluation_matrix_construction (relation_transitivity_theta_evaluation_matrix_construction l.theta_proportionality (galois_congruence_uniqueness.relation_implies_conjugation H.over_matrix_identity j)))
    (relation_transitivity_theta_evaluation_matrix_construction ⟨_, fγ _ l.lift_zero_mem⟩ (relation_transitivity_theta_evaluation_matrix_construction (e ▸ l₂.theta_proportionality) (s ▸ galois_congruence_uniqueness.relation_implies_conjugation H.over_matrix_identity j₂)))))
  obtain ⟨a, a1, a2, a3, -, -, a_le_t_minus_invR_times_J_with_Q⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.2.1
  obtain ⟨n, n1, shift_two, degree_triple, square_cubic_bound⟩ := galois_congruence_uniqueness.co_exp_ad_eq_xi (K := K) H.cast_to_complex H.over_matrix_identity d o d.ok.1
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, -, -, -, u4⟩ := (H.over_matrix_identity D K a).2.2.2.2.2.2.2.1 n (shift_two.trans a3.symm)
  obtain ⟨v, v1, v2, v3, -, -, -, bound_g_by_beta_J⟩ := (H.over_matrix_identity D K u).2.2.2.2.2.2.2.1 d₂ (e'.trans (triple_product_of_t_minus_one_is_zero.trans degree_triple).symm)
  have j₃ : K.flat_up_to_order v k θ' θ₂ := fun i => bound_g_by_beta_J _ _ _ _ (u4 _ _ _ _ ((a_le_t_minus_invR_times_J_with_Q _ _ _).1 (j i)) (galois_congruence_uniqueness.J_relation_respects_eq H.over_matrix_identity (square_cubic_bound k _ (theta_indexed_property_holds H B (e' ▸ d₂.ok.1) i))
    (fun _ => galois_congruence_uniqueness.agrees_with_f_on_D_M H.cn (B.2.2.1 i) o) fun _ _ => rfl)) (j₂ i)
  obtain ⟨t, q⟩ := (H.over_matrix_identity D K v).2.2.2.2.2.2.2.2.1 (by rw [v1, u1, a1, n1, s]; exact RingEquiv.ext d.σ.apply_symm_apply)
  obtain ⟨z', rfl⟩ := (H.over_matrix_identity D K v).2.1.2 z
  rw [v2, double_submodule_via_product, a2, v3] at t q
  have T : Tendsto (map_submodule_by_linear D v.h) (𝓝[D.X] d.y') (𝓝[D.X] d₂.y') := fun O o =>
    ((H.cast_to_complex D K _ v.ok.2.2.1 _ l.m _ t).2.1 O o).curry.self_of_nhds.mono fun _ c => (c v.ok.2.2.1).2
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := (H.embed_to_r_vector D K 3 k r θ three_pos dvd_rfl B _ l₂.lift_zero_mem).2.1
  refine ⟨z', fun i => ?_⟩
  filter_upwards [l.Z_satisfies_relation H, T.eventually l₂.e, T.eventually (p i), eventually_all.2 fun i => ((q _ _ _).1 (j₃ i)).2,
    ((q _ _ _).1 (jet_compatibility_with_map H (j₃ i))).2, T (l₂.ultralimit H one_le_I_one), l.ultralimit H (group_action_continuous_analytic_rigidity_jet_transfer submonoid_element_is_nonsingular l.lift_zero_mem (e ▸ one_le_I_one :))] with y one_le_y_x y2 h_zero_set_cover def_delta_weighted_term h_self_of_nhds_2 h_pred h_growth_bound_9
  have c : θ' y = (K.lam v ^ k * J₂ (map_submodule_by_linear D v.h y) ^ k / D.twisted_determinant v.h y ^ k) • θ (ψ₂ (map_submodule_by_linear D v.h y)) := funext fun i => (def_delta_weighted_term i).trans (by
    simp only [rescaled_function, Pi.smul_apply, smul_eq_mul, y2.2]; ring)
  have n := b.model.ne _ one_le_y_x.lift_zero_mem
  have h := (one_le_y_x.e.self_of_nhdsWithin one_le_y_x.m).2
  have r : ψ₂ (map_submodule_by_linear D v.h y) = multiplicative_action_instance γ (ψ y) :=
    one_le_two_pow_nat _ h_pred _ h_growth_bound_9 (relation_transitivity_theta_evaluation_matrix_construction (divisibility_scalar_mult (h ▸ smul_ne_zero (pow_ne_zero k one_le_y_x.n) n) c) (relation_transitivity_theta_evaluation_matrix_construction (relation_symmetry_theta_evaluation_matrix_construction one_le_y_x.theta_proportionality) ⟨_, fγ _ one_le_y_x.lift_zero_mem⟩))
  rw [r, (fγ _ one_le_y_x.lift_zero_mem).2, h, smul_smul] at c
  have w := ((hat_local_congruence (K := K) (k := k) (z := (0, ξ)) (eventually_mem_nhdsWithin.mono fun _ m' => (congrFun (galois_descent_framework.K.coercion_commutes γ) _).symm.trans
    (galois_congruence_uniqueness.agrees_with_f_on_D_M H.cn (B.2.2.1 i) m m'))).self_of_nhdsWithin one_le_y_x.lift_zero_mem).symm.trans (exchange_2 H submonoid_element_is_nonsingular one_le_y_x.lift_zero_mem (theta_indexed_property_holds H B (submonoid_element_is_nonsingular.2 _ one_le_y_x.lift_zero_mem) i))
  rw [← eq_map_of_real, ← galois_descent_framework.K.coercion_commutes] at w
  rw [h_self_of_nhds_2, p_is_unit, smul_left_injective ℂ n c, w]
  simp only [rescaled_function, Pi.smul_apply, smul_eq_mul, h_zero_set_cover, p_is_unit, r, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure]
  rw [mul_assoc, mul_div_cancel₀ _ (fγ _ one_le_y_x.lift_zero_mem).1]
  ring
theorem matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound (p : matroid_structure_entropy_decomposition_determinant_4 K k θ (ψ d.y') ξ d.σ) (j : K.flat_up_to_order d k θ θ') (l : good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J d.y') : ∃ z, strong_transcendental_witness K k θ θ' ψ J d.y' z ξ :=
  let ⟨_, _, _, _, _, a, b, c, e, q⟩ := p
  indep_2 H B j l b c a (one_mem _) (e.trans (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one _).symm) (by rwa [show integer_cast_bound_at_level D 1 = 1 from L.gl_int_to_matrix_R_one, one_mulVec])
variable (S : sigma_conjugation_pairing d.σ θ)
include S
theorem exists_weight_one (hx : x ∈ D.X) : ∃ (c : compatible_data D) (θ' : _) (ψ : _) (J : _), c.σ = d.σ ∧ K.flat_up_to_order c k θ θ' ∧ good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J c.y' ∧ ψ c.y' = x := by
  obtain ⟨y, hy, p⟩ := (S x hx).2
  obtain ⟨t, t', -⟩ := ((H.ch D).1 y hy).2 _ d.ok.1
  obtain ⟨a, a1, rfl, a3, -⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ ((H.property_N D).1 _ (((H.property_N D).2.2 y hy).2.1 _ t)) y hy _ t'
  obtain ⟨c, c1, c2, -⟩ := (H.over_matrix_identity D K a).2.2.2.2.2.2.2.1 d a3.symm
  replace c1 : c.σ = d.σ := by rw [c1, a1]; rfl
  rw [← c1] at p S
  obtain ⟨_, _, _, q⟩ := energy_minus_max_def (K := K) H B (mul_one k).symm three_pos dvd_rfl B S hx (c2 ▸ p)
  exact ⟨c, _, _, _, c1, q⟩
theorem transfer_prop_b (hx : x ∈ D.X) (hy : y ∈ D.X) : matroid_structure_entropy_decomposition_determinant_4 K k θ x ξ d.σ → matroid_structure_entropy_decomposition_determinant_4 K k θ y ξ d.σ := by
  refine isPreconnected_connectedComponentIn.induction₂' (fun x y => matroid_structure_entropy_decomposition_determinant_4 K k θ x ξ d.σ → matroid_structure_entropy_decomposition_determinant_4 K k θ y ξ d.σ) (fun x hx => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) hx hy
  obtain ⟨c, θ', ψ, J, s, j, l, rfl⟩ := exists_weight_one (K := K) H B S hx
  rw [← s] at S ⊢
  obtain ⟨⟨𝒢, -, g2, eta2_over_eta3_cubed⟩, -⟩ := H.witt_trunc_lift D K _ _ _ B
  obtain ⟨G, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := eta2_over_eta3_cubed _ c.ok.1
  choose G' existence_bound_lie_auxiliary using fun a b => (H.relation_monotone_zero_level D K _ _ _ c.ok.1 ((H.pf D K _ _ _ B _ c.ok.1 _).2 _ (g2 G analytic_zeta_polynomial_dependence_result) a b)).1 c rfl
  have h := fun a b => (H.it D _).2.1 _ l.m (alg_hom_rename H (existence_bound_lie_auxiliary a b)).2.1
  have n : ∀ᶠ x in 𝓝[D.X] c.y', (of fun a b => G' a b x).det ≠ 0 := ((continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => (h a b).1)).eventually_ne fun z => integer_null_vector_existence_result ((map_eq_zero (c.σ : ℂ →+* ℂ)).1 (by
      rw [RingHom.map_det, show (c.σ : ℂ →+* ℂ).mapMatrix _ = c.s ^ (k * G.1) • of fun a b => G' a b c.y' from Matrix.ext fun a b =>
        ((H.over_matrix_identity D K c).2.2.2.1 _ _ _ (existence_bound_lie_auxiliary a b)).2.2.1, det_smul]
      exact mul_eq_zero_of_right _ z))
  obtain ⟨O, o, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := count_in_set H l.m (((l.Z_satisfies_relation H).and n).and ((eventually_all.2 fun i => ((H.it D _).2.1 _ l.m (alg_hom_rename H (j i)).2.1).2.1).and
    (eventually_all.2 fun a => eventually_all.2 fun b => (h a b).2.1)))
  have t : ∀ x ∈ O, ∀ y ∈ O, ∀ z, strong_transcendental_witness K k θ θ' ψ J x z ξ → strong_transcendental_witness K k θ θ' ψ J y z ξ := fun x m y m' z p i =>
    mem_of_superset (one_le_I_one y m').2 ((H.it D _).2.2 _ _ one_le_I_one one_le_two_pow_nat (fun u v => ⟨operator_preserves_differentiability H (one_le_I_one u v).1 ((o v).2.1 i),
      (o v).1.1.jet_implies (operator_preserves_differentiability H (o v).1.1.lift_zero_mem (theta_indexed_property_holds H B (o v).1.1.lift_zero_mem i))⟩) x m (p i))
  filter_upwards [l.cocycle_ray_open (l.inj (theta_indexed_property_holds H B hx) ((unit_scale H three_pos dvd_rfl B c.ok.1).matrix_conjugate H j)) (P := fun p => ∃ u ∈ O, p.2 = K.cd (ψ u))
    (((pt_continuous_at_cd l.m 1).eventually (one_le_I_one _ positive_definite_preserved_by).2).mono fun p m => ⟨_, m, rfl⟩), self_mem_nhdsWithin] with x ⟨u, m, e⟩ hx
  obtain rfl : x = ψ u := (K.bij.2 x hx).2.1.symm.trans ((congrArg K.pt e).trans (K.bij.2 _ (o m).1.1.lift_zero_mem).2.1)
  obtain ⟨y, hy, p⟩ := (S _ hx).2
  obtain ⟨a, a1, -, rfl, a2, -⟩ := (H.sp D K _ _ _ B c _ _ _ (fun x => of fun a b => G' a b x) _ (g2 G analytic_zeta_polynomial_dependence_result) j existence_bound_lie_auxiliary one_le_I_one one_le_two_pow_nat positive_definite_preserved_by
    (fun x v => (o v).2) u m).2 y hy (o m).1.2 (relation_symmetry_theta_evaluation_matrix_construction (relation_transitivity_theta_evaluation_matrix_construction p (o m).1.1.theta_proportionality))
  exact ⟨fun q => (q.of_exists_and_bound H B j l).elim fun z q => ⟨a, _, _, _, z, a1, a2, (o m).1.1, rfl, t _ positive_definite_preserved_by _ m z q⟩,
    fun q => (matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound H B (a1 ▸ q) a2 (o m).1.1).elim fun z q => ⟨c, _, _, _, z, rfl, j, l, rfl, t _ m _ positive_definite_preserved_by z q⟩⟩
theorem all (i_e_anticommutation : idempotent_projection D e) (hy : y ∈ D.X) (hx : x ∈ D.X) (h : ∀ v, matroid_structure_entropy_decomposition_determinant_4 K k θ x (D.pm y *ᵥ v) d.σ) (j : K.flat_up_to_order d k θ θ')
    (l : good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J d.y') (ξ : vec_2 D.n ℂ) : ∃ z, strong_transcendental_witness K k θ θ' ψ J d.y' z ξ := by
  have z0 : ∀ ξ, e.map ofReal *ᵥ ξ = 0 → ∃ z, strong_transcendental_witness K k θ θ' ψ J d.y' z ξ := fun ξ u => ⟨(0, ξ), fun i => .of_forall fun y => by
    simp only [p_is_unit, hat_map_def, dvd_map, kernel_vanishes_on_range_complement i_e_anticommutation u, map_zero, mul_zero]⟩
  refine integrand H i_e_anticommutation hy (W := .ofLinearComb {ξ | ∃ z, strong_transcendental_witness K k θ θ' ψ J d.y' z ξ} ⟨0, z0 0 (mulVec_zero _)⟩ ?_) (fun γ m v ⟨z, p⟩ => ?_)
    (fun v => (transfer_prop_b H B S hx l.lift_zero_mem (h v)).of_exists_and_bound H B j l) z0 ξ
  · rintro u ⟨z, p⟩ v ⟨z', q⟩ a b
    have := fun f z z' y => (linearity_of_operator (K := K) (k := k) (f := f) (z := z) (z' := b • z' + 0) (y := y) H a).trans (congrArg _ (linearity_of_operator H b))
    refine ⟨a • z + (b • z' + 0), fun i => ((p i).and (q i)).mono fun y m => ?_⟩
    rw [this, p_is_unit, show ((0, a • u + b • v) : ℂ × _) = a • (0, u) + (b • (0, v) + 0) by simp, this, m.1, m.2]
    simp only [p_is_unit, hat_map_def, dvd_map, show ∀ p, K.V 0 p = 0 from kernel_vanishes_on_range_complement i_e_anticommutation (mulVec_zero _), map_zero]
    ring
  · obtain ⟨_, _, _, _, _, a, b, c, e, q⟩ := transfer_prop_b H B S l.lift_zero_mem (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset (membership_implies_condition (inv_mem m)) l.lift_zero_mem) ⟨d, _, _, _, z, rfl, j, l, rfl, p⟩
    exact indep_2 H B j l b c a (inv_mem m) e (by rwa [mulVec_mulVec, show integer_cast_bound_at_level D _ * integer_cast_bound_at_level D _ = 1 from (L.gl_int_to_matrix_R_inv γ).2, one_mulVec])
end

end fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
