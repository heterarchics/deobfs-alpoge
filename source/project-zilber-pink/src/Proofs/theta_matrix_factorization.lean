import Proofs.special_element_closure
import Proofs.group_action_relation
import Proofs.congruence_subgroup_invariance
import Proofs.approximation_data_valuation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.special_element_closure_congruence.approximation_property
open Matrix Complex Filter Topology adjoin_generator_algebraic_structure good_pair_approximation
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition vector_x action_composition_group_action_height_bounds_2 gl_rep_one group_action_preserves_subset gamma_decomposition_galois_analytic_approximation)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open galois_congruence_uniqueness (J_relation_respects_eq relation_scalar_compat_galois_congruence_uniqueness relation_implies_conjugation agrees_with_f_on_D_M)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (Y : fast_growing_bounds_algebraic.irreducible_triple_structure.automorphic_data_structure_automorphic_equivariance_bounds D)
def eval_theta (N : ℕ) (γ : gl_int D.n) (x : vec_2 D.n ℝ) (i : Fin (Y.r N)) : ℂ := matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w N) (Y.η N · i) x
def structure_morphism_data (c : compatible_data D) (N : ℕ) (B : sq_matrix (Y.r N) ℂ) (γ : gl_int D.n) (A : sq_matrix (Y.r N) ℂ) (β : gl_int D.n) : Prop :=
  ∀ i, K.J c (Y.w N) (fun x => (B *ᵥ eval_theta Y N γ x) i) fun x => (A *ᵥ eval_theta Y N β x) i
def respects_quadratic_scaling (c : compatible_data D) (N : ℕ) (u : sq_matrix D.n ℤ) (A : sq_matrix (Y.r N) ℂ) (γ β : gl_int D.n) : Prop :=
  map_int_to_rat (ZMod N) u * map_int_to_rat (ZMod N) γ.1 = map_int_to_rat (ZMod N) β.1 * map_int_to_rat (ZMod N) u ∧ structure_morphism_data K Y c N 1 γ A β
structure structure_special_element_closure_congruence (ζ : ℂ) (c : compatible_data D) (u : ℕ → sq_matrix D.n ℤ) : Prop where
  fix : c.σ ζ = ζ
  pair_element : K.flat_up_to_order c (Y.w 3) (Y.η 3) (Y.η 3)
  one : congruent_mod_n 3 (u 3) 1
  co : ∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N')
  wr : ∀ N, 0 < N → special_element_condition_special_element_closure_congruence (map_int_to_rat (ZMod N) (u N))
  span_of_algebra_map_image : ∀ N, 0 < N → 3 ∣ N → ∃ A, (∀ γ ∈ D.tag_of 3, ∃ β ∈ D.tag_of 3, respects_quadratic_scaling K Y c N (u N) A γ β) ∧
    ∀ β ∈ D.tag_of 3, ∃ γ ∈ D.tag_of 3, respects_quadratic_scaling K Y c N (u N) A γ β
variable {K Y} {N w : ℕ} {γ β δ γ' β' : gl_int D.n} {x y : vec_2 D.n ℝ} {c d : compatible_data D} {A B A' B' : sq_matrix (Y.r N) ℂ} {f g : function_fin_to_complex D} {ζ : ℂ}
  {u v : ℕ → sq_matrix D.n ℤ} (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (cast_to_complex : trivial_spectrum) (over_matrix_identity : jet_bundle_axioms) (it : analytic_function_axioms) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (c2 : F.main_rank_bound) (triangular_action_conditions : 0 < N) (projective_three_points : 3 ∣ N)

include it in
theorem eq_on_X_from_aeq (a : f ∈ D.tempered_analytic_functions) (b : g ∈ D.tempered_analytic_functions) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (it D f).2.2 g _ galois_congruence_uniqueness.D_DX isPreconnected_connectedComponentIn (fun y m => ⟨(it D f).1.1 a.1 y m, (it D g).1.1 b.1 y m⟩) y hy e
include over_matrix_identity in
theorem structure_morphism_data.mul (h : structure_morphism_data K Y c N B γ A β) (C : sq_matrix (Y.r N) ℂ) : structure_morphism_data K Y c N (C * B) γ (C.map c.σ * A) β := fun i => by
  have : ∀ s : Finset (Fin (Y.r N)), K.J c (Y.w N) (∑ j ∈ s, C i j • fun x => (B *ᵥ eval_theta Y N γ x) j)
      (∑ j ∈ s, c.σ (C i j) • fun x => (A *ᵥ eval_theta Y N β x) j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using relation_scalar_compat_galois_congruence_uniqueness over_matrix_identity (h i) 0
    | insert j s n ih =>
      rw [Finset.sum_insert n, Finset.sum_insert n]
      exact (((over_matrix_identity D K c).2.2.2.1 _ _ _ (h j)).2.2.2.2 _ _ _ _ ih).2 rfl
  refine J_relation_respects_eq over_matrix_identity (this Finset.univ) (fun x _ => ?_) fun x _ => ?_ <;>
  · simp only [← mulVec_mulVec, Finset.sum_apply]; rfl
include triangular_action_conditions projective_three_points
theorem of_entries {F : Fin (Y.r N) → function_fin_to_complex D} (h : ∀ i, D.symplectic_change_of_basis N (Y.w N) (F i)) : ∃ A : sq_matrix (Y.r N) ℂ, ∀ x ∈ D.X, ∀ i, F i x = (A *ᵥ Y.η N x) i := by
  choose P p1 p2 using fun i => (Y.bs N triangular_action_conditions projective_three_points).2.2.2.2.2 1 (F i) ((mul_one (Y.w N)).symm ▸ h i)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (MvPolynomial.homogeneousSubmodule_one_eq_span_X.le (p1 i))
  exact ⟨of a, fun x m i => by rw [p2 i x m, ← ha]; simp [mulVec, dotProduct]⟩
include property_B_monotone_in_R in
theorem theta_specialization (h : β ∈ D.tag_of 3) (A : sq_matrix (Y.r N) ℂ) (i) : D.symplectic_change_of_basis N (Y.w N) fun x => (A *ᵥ eval_theta Y N β x) i := by
  have := fun j => ((property_B_monotone_in_R D).2.2 β _ _ (membership_implies_condition h)).2.1 N ((Y.bs N triangular_action_conditions projective_three_points).2.2.2.1 j)
  refine ⟨?_, fun γ m y hy => ?_⟩
  · have := sum_mem (S := symplectic_family_condition D) fun j (_ : j ∈ Finset.univ) => (symplectic_family_condition D).smul_mem (this j).1 (A i j)
    rwa [Finset.sum_fn] at this
  · beta_reduce
    rw [show eval_theta Y N β (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ Y.w N • eval_theta Y N β y from funext fun j => (this j).2 γ m y hy, mulVec_smul]; rfl
include cn
omit triangular_action_conditions projective_three_points in
theorem theta_mul_gal_action (h : γ ∈ D.tag_of 3) (hx : x ∈ D.X) : eval_theta Y N (β * γ) x = (D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ Y.w N)⁻¹ • eval_theta Y N β (multiplicative_action_instance γ x) :=
  funext fun _ => (Ab.mat2_mul_apply cn h hx).symm.trans (div_eq_inv_mul _ _)
omit triangular_action_conditions projective_three_points in
theorem theta_gal_commute (h : γ ∈ D.tag_of 3) (hx : x ∈ D.X) (i) :
    matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w N) (fun x => (A *ᵥ eval_theta Y N β x) i) x = (A *ᵥ eval_theta Y N (β * γ) x) i := by
  rw [theta_mul_gal_action cn h hx, mulVec_smul]; exact div_eq_inv_mul _ _
theorem theta_trivial_gal (h : δ ∈ D.tag_of N) (hx : x ∈ D.X) : eval_theta Y N δ x = Y.η N x :=
  funext fun i => agrees_with_f_on_D_M cn ((Y.bs N triangular_action_conditions projective_three_points).2.2.2.1 i) h hx
theorem theta_congruence_implies_eq (h : γ ∈ D.tag_of 3) (h' : β ∈ D.tag_of 3) (e : map_int_to_rat (ZMod N) γ.1 = map_int_to_rat (ZMod N) β.1) (hx : x ∈ D.X) : eval_theta Y N γ x = eval_theta Y N β x :=
  funext fun i => galois_congruence_uniqueness.invariant_under_delta_shift cn ((Y.bs N triangular_action_conditions projective_three_points).2.2.2.1 i) h (lift_to_set_member (mul_mem h' (inv_mem h)) (by
    rw [Units.val_mul, map_mul, ← e, ← map_mul, Units.mul_inv, map_one])) hx
theorem lift_equiv (h : γ ∈ D.tag_of 3) (e : ∀ x ∈ D.X, A *ᵥ eval_theta Y N γ x = A' *ᵥ eval_theta Y N γ x) : A = A' := Matrix.ext fun i =>
  (Fintype.linearIndependent_iffₛ.1 (Y.bs N triangular_action_conditions projective_three_points).2.2.2.2.1) _ _ (funext fun x => by
    have := congrFun (congrArg ((D.twisted_determinant (integer_cast_bound_at_level D γ⁻¹) x ^ Y.w N)⁻¹ • ·) (e _ (group_action_preserves_subset (membership_implies_condition (inv_mem h)) x.2))) i
    simp only [← mulVec_smul, ← theta_mul_gal_action cn (inv_mem h) x.2, mul_inv_cancel, theta_trivial_gal cn triangular_action_conditions projective_three_points (one_mem _) x.2] at this
    rw [Finset.sum_apply, Finset.sum_apply]; exact this)
include c2 in
theorem inst_mem_setOf (h : γ ∈ D.tag_of 3) (h' : β ∈ D.tag_of 3) (hx : x ∈ D.X) (a : IsUnit A) (e : A *ᵥ eval_theta Y N γ x = A *ᵥ eval_theta Y N β x) :
    map_int_to_rat (ZMod N) γ.1 = map_int_to_rat (ZMod N) β.1 := by
  obtain ⟨𝒯, b, -⟩ := (Y.bs N triangular_action_conditions projective_three_points).2.1
  have delta_x_expansion_sum := pow_ne_zero (Y.w N) (vector_x cn (membership_implies_condition h) hx).1
  have delta_eq_difference := pow_ne_zero (Y.w N) (vector_x cn (membership_implies_condition h') hx).1
  obtain ⟨δ, d1, d2⟩ := (b.sep _ (group_action_preserves_subset (membership_implies_condition h) hx) _ (group_action_preserves_subset (membership_implies_condition h') hx)).1 ⟨_, div_ne_zero delta_eq_difference delta_x_expansion_sum, funext fun i =>
    ((div_eq_iff delta_eq_difference).1 (congrFun (mulVec_injective_of_isUnit a e) i).symm).trans (by
      rw [eval_theta, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, Pi.smul_apply, smul_eq_mul]; ring)⟩
  rw [inv_mul_eq_one.1 (of_card_le_r c2 (mul_mem (inv_mem h') (mul_mem (set_antitone_in_M projective_three_points d1) h)) hx (by
    rw [action_composition_group_action_height_bounds_2, action_composition_group_action_height_bounds_2, ← d2, Ab.action_inv_right])), Units.val_mul, map_mul, unit_in_set_implies_coprime d1, one_mul]
include over_matrix_identity it property_B_monotone_in_R
omit cn in
theorem structure_morphism_data.b_matrix_equality_from_gamma (h : γ ∈ D.tag_of 3) (h' : γ' ∈ D.tag_of 3) (a : structure_morphism_data K Y c N B γ A β) (b : structure_morphism_data K Y c N B' γ' A β) :
    ∀ x ∈ D.X, B *ᵥ eval_theta Y N γ x = B' *ᵥ eval_theta Y N γ' x := fun x m => funext fun i =>
  eq_on_X_from_aeq it (theta_specialization property_B_monotone_in_R triangular_action_conditions projective_three_points h B i).1 (theta_specialization property_B_monotone_in_R triangular_action_conditions projective_three_points h' B' i).1 c.ok.1 ((Ab.jet_local_equality_characterization K over_matrix_identity (a i)).1 (b i)) x m
omit cn in
theorem structure_morphism_data.r (h : β ∈ D.tag_of 3) (h' : β' ∈ D.tag_of 3) (a : structure_morphism_data K Y c N B γ A β) (b : structure_morphism_data K Y c N B γ A' β') :
    ∀ x ∈ D.X, A *ᵥ eval_theta Y N β x = A' *ᵥ eval_theta Y N β' x := fun x m => funext fun i =>
  eq_on_X_from_aeq it (theta_specialization property_B_monotone_in_R triangular_action_conditions projective_three_points h A i).1 (theta_specialization property_B_monotone_in_R triangular_action_conditions projective_three_points h' A' i).1 c.ok.2.1 ((group_action_relation_properties.relation_B_unique over_matrix_identity (a i)).1 (b i)) x m
theorem structure_morphism_data.det (h : γ ∈ D.tag_of 3) (a : structure_morphism_data K Y c N 1 γ A β) : IsUnit A := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
  obtain ⟨v, v0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  have b := a.mul over_matrix_identity (of fun _ j => c.σ.symm (v j))
  have b' := a.mul over_matrix_identity 0
  rw [show (of fun _ j => c.σ.symm (v j)).map c.σ * A = (0 : sq_matrix (Y.r N) ℂ).map c.σ * A from Matrix.ext fun i j => by
    simpa [mul_apply, vecMul, dotProduct] using congrFun e j] at b
  have := lift_equiv cn triangular_action_conditions projective_three_points h (b.b_matrix_equality_from_gamma over_matrix_identity it property_B_monotone_in_R triangular_action_conditions projective_three_points h h b')
  exact v0 (funext fun j => by simpa using congrFun₂ this j j))
theorem structure_morphism_data.unit_inverse_configuration (h : β ∈ D.tag_of 3) (a : structure_morphism_data K Y c N A γ 1 β) : IsUnit A ∧ ∀ γ β, structure_morphism_data K Y c N A γ 1 β → structure_morphism_data K Y c N 1 γ (A⁻¹.map c.σ) β := by
  obtain ⟨d, -, -, -, -, -, i⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.1
  have := structure_morphism_data.det (c := d) cn over_matrix_identity it property_B_monotone_in_R triangular_action_conditions projective_three_points h fun j => (i _ _ _).1 (a j)
  exact ⟨this, fun γ β b => by simpa only [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 this), mul_one] using b.mul over_matrix_identity A⁻¹⟩
omit it property_B_monotone_in_R in
theorem respects_quadratic_scaling.one_2 {u} (w : IsUnit (map_int_to_rat (ZMod N) u)) (h : β ∈ D.tag_of 3) (a : respects_quadratic_scaling K Y c N u A 1 β) : structure_morphism_data K Y c N 1 1 A 1 := fun i =>
  J_relation_respects_eq over_matrix_identity (a.2 i) (fun _ _ => rfl) fun x m => by
    rw [theta_congruence_implies_eq cn triangular_action_conditions projective_three_points h (one_mem _) (w.mul_right_cancel (by rw [← a.1, Units.val_one, map_one, mul_one, one_mul])) m]
omit triangular_action_conditions projective_three_points

theorem structure_special_element_closure_congruence.action_preserves_membership (h : structure_special_element_closure_congruence K Y ζ c u) : ∃ d v, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ structure_special_element_closure_congruence K Y ζ d v ∧
    ∀ N, 0 < N → map_int_to_rat (ZMod N) (v N) * map_int_to_rat (ZMod N) (u N) = 1 := by
  obtain ⟨d, d1, d2, d3, -, -, i⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.1
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : ℕ → sq_matrix D.n ℤ, ∀ N, map_int_to_rat (ZMod N) (v N) = (map_int_to_rat (ZMod N) (u N))⁻¹ :=
    ⟨fun N => (map_int_to_rat (ZMod N) (u N))⁻¹.map (Function.surjInv ZMod.intCast_surjective), fun N => Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
  have e : ∀ N, 0 < N → map_int_to_rat (ZMod N) (v N) * map_int_to_rat (ZMod N) (u N) = 1 := fun N a => by rw [boolean_component_weight, nonsing_inv_mul _ (h.wr N a).1.1]
  refine ⟨d, v, d1, d2, d3, ⟨d1 ▸ c.σ.symm_apply_eq.2 h.fix.symm, fun j => (i _ _ _).1 (h.pair_element j), zmod_matrix_equiv_iff.2 (by
    rw [boolean_component_weight, zmod_matrix_equiv_iff.1 h.one, map_one, inv_one]), fun N N' a b => zmod_matrix_equiv_iff.2 (by
      rw [boolean_component_weight, zmod_matrix_equiv_iff.1 (h.co N N' a b)]
      exact inv_eq_left_inv ((map_mul _ _ _).symm.trans ((teichmuller_downward b ((map_mul _ _ _).trans ((e N' a).trans (map_one _).symm))).trans
        (map_one _)))), fun N a => boolean_component_weight N ▸ (h.wr N a).action_preserves_membership, fun N a b => ?_⟩, e⟩
  obtain ⟨A, l1, choice_q_H_pi_bound⟩ := h.span_of_algebra_map_image N a b
  have k : ∀ γ ∈ D.tag_of 3, ∀ β, respects_quadratic_scaling K Y c N (u N) A γ β → respects_quadratic_scaling K Y d N (v N) (A⁻¹.map d.σ) β γ := fun γ m β r =>
    have t : structure_morphism_data K Y d N A β 1 γ := fun j => (i _ _ _).1 (r.2 j)
    ⟨(norm_is_unit (h.wr N a).1).mul_right_cancel (by rw [mul_assoc, ← r.1, ← mul_assoc, mul_assoc _ (map_int_to_rat (ZMod N) (v N)), e N a, one_mul, mul_one]),
      (t.unit_inverse_configuration cn over_matrix_identity it property_B_monotone_in_R a b m).2 _ _ t⟩
  exact ⟨_, fun β m => (choice_q_H_pi_bound β m).imp fun γ r => ⟨r.1, k γ r.1 β r.2⟩, fun γ m => (l1 γ m).imp fun β r => ⟨r.1, k γ m β r.2⟩⟩
omit cn it property_B_monotone_in_R in
theorem structure_special_element_closure_congruence.mul (h : structure_special_element_closure_congruence K Y ζ c u) (h' : structure_special_element_closure_congruence K Y ζ d v) (e : d.y = c.y') : ∃ b, b.σ = c.σ.trans d.σ ∧ b.y = c.y ∧ b.y' = d.y' ∧
    structure_special_element_closure_congruence K Y ζ b fun N => v N * u N := by
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T, -, -, -, i⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.2.1 d e
  refine ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T, by rw [bound_iterated, RingEquiv.trans_apply, h.fix, h'.fix], fun j => i _ _ _ _ (h.pair_element j) (h'.pair_element j), zmod_matrix_equiv_iff.2 (by
    rw [map_mul, zmod_matrix_equiv_iff.1 h.one, zmod_matrix_equiv_iff.1 h'.one, ← map_mul, mul_one]), fun N N' a b => zmod_matrix_equiv_iff.2 (by
      rw [map_mul, map_mul, zmod_matrix_equiv_iff.1 (h.co N N' a b), zmod_matrix_equiv_iff.1 (h'.co N N' a b)]), fun N a => by
      rw [map_mul]; exact (h'.wr N a).mul (h.wr N a), fun N a n => ?_⟩
  obtain ⟨A, l1, choice_q_H_pi_bound⟩ := h.span_of_algebra_map_image N a n
  obtain ⟨A', m1, double_poly_map⟩ := h'.span_of_algebra_map_image N a n
  have k : ∀ γ β δ, respects_quadratic_scaling K Y c N (u N) A γ β → respects_quadratic_scaling K Y d N (v N) A' β δ → respects_quadratic_scaling K Y b N (v N * u N) (A.map d.σ * A') γ δ := fun γ β δ r s =>
    ⟨by rw [map_mul, mul_assoc, r.1, ← mul_assoc, s.1, mul_assoc], fun j => i _ _ _ _ (r.2 j) (by
      have := s.2.mul over_matrix_identity A j
      rwa [mul_one] at this)⟩
  exact ⟨_, fun γ m => (l1 γ m).elim fun β r => (m1 β r.1).imp fun δ s => ⟨s.1, k _ _ _ r.2 s.2⟩,
    fun δ m => (double_poly_map δ m).elim fun β s => (choice_q_H_pi_bound β s.1).imp fun γ r => ⟨r.1, k _ _ _ r.2 s.2⟩⟩
include cast_to_complex in
theorem mk_one (el : group_action_closure_axioms) (c : compatible_data D) (h : δ ∈ D.tag_of 3) (hy : y ∈ D.X) (e : ∀ N, 0 < N → congruent_mod_n N (u N) δ.1) :
    ∃ d : compatible_data D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = multiplicative_action_instance δ y ∧ structure_special_element_closure_congruence K Y ζ d u := by
  obtain ⟨d, d1, d2, d3, -, -, D4_vec_mul_injective⟩ := group_action_relation_properties.one_2 (K := K) over_matrix_identity c (gamma_decomposition_galois_analytic_approximation (membership_implies_condition h)).1 hy ((gamma_decomposition_galois_analytic_approximation (membership_implies_condition h)).2.2 y hy)
  have j : ∀ w, ∀ f ∈ D.tempered_analytic_functions, ∀ g, (∀ x ∈ D.X, g x = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D δ w f x) → K.J d w g f := fun w f m g k =>
    D4_vec_mul_injective w f ((it D f).1.1 m.1 _ (group_action_preserves_subset (membership_implies_condition h) hy)) g (eventually_nhdsWithin_of_forall fun x hx => by
      rw [k x hx, rescaled_function, Ab.coordinate_map_agreement K cast_to_complex h hx, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure])
  have b := (Y.bs 3 three_pos dvd_rfl).2.2.2.1
  refine ⟨d, d1, d2, d3, d1 ▸ rfl, fun i => j _ _ (b i).1 _ fun x m => (agrees_with_f_on_D_M cn (b i) h m).symm,
    zmod_matrix_equiv_iff.2 ((zmod_matrix_equiv_iff.1 (e 3 three_pos)).trans ((unit_in_set_implies_coprime h).trans (map_one _).symm)), fun N N' a b => zmod_matrix_equiv_iff.2
      ((zmod_matrix_equiv_iff.1 (e N (Nat.pos_of_dvd_of_pos b a))).trans (teichmuller_downward b (zmod_matrix_equiv_iff.1 (e N' a))).symm),
    fun N a => zmod_matrix_equiv_iff.1 (e N a) ▸ embed_in_closure_special_element_closure_congruence el h, fun N a n => ?_⟩
  obtain ⟨A, hA⟩ := of_entries a n (theta_specialization (Y := Y) property_B_monotone_in_R a n (inv_mem h) 1)
  have k : ∀ β ∈ D.tag_of 3, respects_quadratic_scaling K Y d N (u N) A (δ⁻¹ * (β * δ)) β := fun β m => ⟨by
    rw [zmod_matrix_equiv_iff.1 (e N a), ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left, Units.val_mul], fun i =>
      j _ _ (theta_specialization property_B_monotone_in_R a n m A i).1 _ fun x hx => by
        have q := group_action_preserves_subset (membership_implies_condition (mul_mem m h)) hx
        rw [theta_gal_commute cn h hx, theta_mul_gal_action cn (mul_mem m h) hx, mulVec_smul, funext (hA _ q), ← theta_trivial_gal cn a n (one_mem _) q, ← mulVec_smul,
          ← theta_mul_gal_action cn (mul_mem m h) hx, one_mul]⟩
  refine ⟨A, fun γ m => ⟨_, mul_mem (mul_mem h m) (inv_mem h), ?_⟩, fun β m => ⟨_, mul_mem (inv_mem h) (mul_mem m h), k β m⟩⟩
  have := k _ (mul_mem (mul_mem h m) (inv_mem h))
  rwa [inv_mul_cancel_right, inv_mul_cancel_left] at this

end almost_complex_lattice_automorphic.galois_descent_framework.special_element_closure_congruence.approximation_property
