import Proofs.analytic_convergence_rigidity
import Proofs.analytic_inverse_twist
import Proofs.lie_group_action_analytic

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.galois_congruence_uniqueness
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.galois_descent_framework.Ab
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
open MvPolynomial (eval)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (cast_to_complex : trivial_spectrum) (over_matrix_identity : jet_bundle_axioms) (it : analytic_function_axioms) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) {k M N : ℕ} {f g f' g' : function_fin_to_complex D}
  {y : vec_2 D.n ℝ} {β γ δ : gl_int D.n} {c : compatible_data D}

theorem set_antitone_in_M (d : M ∣ N) : D.tag_of N ≤ D.tag_of M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem D_DX : growth_bound_structure D D.X := by
  exact fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem invariance_under_map : fiber_set_bounded_dependence_structure D (map_to_real_x (int_vec_to_rat γ)) k f = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f := by
  rw [K.coercion_commutes, show map_to_real_x (int_vec_to_rat γ) = L.gl_int_to_matrix_R ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
theorem ad_scaling_real_extended (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (D : data_bundle_almost_complex_lattice_automorphic) (h : 0 < N) : ∃ Δ : Set (gl_int D.n), Δ.Finite ∧ Δ ⊆ D.tag_of 3 ∧
    ∀ γ ∈ D.tag_of 3, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ D.tag_of N := by
  exact K.finite_transversal fun z => ((fintype_index D).1 N h).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right (set_antitone_in_M (one_dvd 3)) z)
theorem finite_divisors_of_N_multiples_of_3 (h : 0 < N) : Finite {M // 3 ∣ M ∧ M ∣ N} := by
  exact ((Set.finite_Iic N).subset (t := {M | 3 ∣ M ∧ M ∣ N}) fun _ m => Nat.le_of_dvd h m.2).to_subtype

section
include cn
theorem agrees_with_f_on_D_M (m : D.symplectic_change_of_basis M k f) (h : γ ∈ D.tag_of M) (hy : y ∈ D.X) : matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y = f y := by
  exact (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (vector_x cn (membership_implies_condition h) hy).1))
theorem invariant_under_delta_shift (m : D.symplectic_change_of_basis M k f) (h : δ ∈ D.tag_of 3) (e : γ * δ⁻¹ ∈ D.tag_of M) (hy : y ∈ D.X) :
    matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D δ k f y = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y := by
  rw [← inv_mul_cancel_right γ δ, ← mat2_mul_apply cn h hy]
  exact congrArg (· / _) (agrees_with_f_on_D_M cn m e (group_action_preserves_subset (membership_implies_condition h) hy)).symm
include property_B_monotone_in_R in
theorem rank_in_subset (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (h0 : 0 < M) (m : D.symplectic_change_of_basis M k f) (h : β ∈ D.tag_of 3) : finite_generation_bound D k (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β k f) ∧ finite_generation_bound D k f := by
  obtain ⟨Δ, a, b, e⟩ := ad_scaling_real_extended fintype_index D h0
  have : (fun γ (y : D.X) => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y) '' D.tag_of 3 ⊆ (fun γ (y : D.X) => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y) '' Δ := by
    rintro _ ⟨γ, p, rfl⟩
    exact (e γ p).imp fun δ q => ⟨q.1, funext fun y => invariant_under_delta_shift cn m (b q.1) q.2 y.2⟩
  refine ⟨⟨((property_B_monotone_in_R D).2.2 β k f (membership_implies_condition h)).1 m.1, ((a.image _).subset this).subset ?_⟩, m.1, (a.image _).subset this⟩
  rintro _ ⟨γ, p, rfl⟩
  exact ⟨β * γ, mul_mem h p, funext fun y => (mat2_mul_apply cn p y.2).symm⟩
theorem galois_invariance_implies_property (d : 3 ∣ M) {S : Set (gl_int D.n)} (s : D.tag_of M ≤ Subgroup.closure (S ∩ D.tag_of M)) (m : f ∈ D.tempered_analytic_functions)
    (h : ∀ γ ∈ S, γ ∈ D.tag_of M → ∀ y ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y = f y) : D.symplectic_change_of_basis M k f := by
  have : ∀ γ ∈ Subgroup.closure (S ∩ D.tag_of M), γ ∈ D.tag_of 3 ∧ ∀ y ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y = f y := fun γ p => by
    induction p using Subgroup.closure_induction with
    | mem γ p => exact ⟨set_antitone_in_M d p.2, h γ p.1 p.2⟩
    | one => exact ⟨one_mem _, fun y hy => by
        rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from L.gl_int_to_matrix_R_one, unit_element_one cn hy, one_pow, div_one]⟩
    | mul γ δ _ _ a b => exact ⟨mul_mem a.1 b.1, fun y hy => (mat2_mul_apply cn b.1 hy).symm.trans
        ((congrArg (· / _) (a.2 _ (group_action_preserves_subset (membership_implies_condition b.1) hy))).trans (b.2 y hy))⟩
    | inv γ _ a => exact ⟨inv_mem a.1, fun y hy => (congrArg (· / _) (a.2 _ (group_action_preserves_subset (membership_implies_condition (inv_mem a.1)) hy)).symm).trans
        (mat2_inv_formula cn a.1 hy)⟩
  exact ⟨m, fun γ p y hy => ((div_eq_iff (pow_ne_zero k (vector_x cn (membership_implies_condition p) hy).1)).1 ((this γ (s p)).2 y hy)).trans
    (mul_comm _ _)⟩
end

include over_matrix_identity
theorem J_relation_respects_eq (h : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' := by
  exact (jet_local_equality_characterization K over_matrix_identity ((((over_matrix_identity D K c).2.2.2.1 _ _ _ h).2.2.2.1 g').2 (eventually_mem_nhdsWithin.mono b))).2
    (eventually_mem_nhdsWithin.mono a)
theorem relation_scalar_compat_galois_congruence_uniqueness (h : K.J c k f f') (a : ℂ) : K.J c k (a • f) (c.σ a • f') := by
  have := (((over_matrix_identity D K c).2.2.2.1 _ _ _ h).2.2.2.2 _ _ _ (a - 1) h).2 rfl
  rwa [map_sub, map_one, sub_smul, sub_smul, one_smul, one_smul, sub_add_cancel, sub_add_cancel] at this
theorem relation_implies_conjugation {κ : Type} {θ θ' : vec_2 D.n ℝ → κ → ℂ} (h : K.flat_up_to_order c k θ θ') : valid_params_probabilistic_independence_bounds (θ' c.y') (c.σ ∘ θ c.y) := by
  exact ⟨_, pow_ne_zero k c.ok.2.2.2.1, funext fun i => ((over_matrix_identity D K c).2.2.2.1 _ _ _ (h i)).2.2.1⟩
include it in
theorem witt_ideal {r j : ℕ} {θ θ' : vec_2 D.n ℝ → Fin r → ℂ} (B : cartan_matrix_condition M k θ) (h : K.flat_up_to_order c k θ θ') {P : MvPolynomial (Fin r) ℂ}
    (p : P.IsHomogeneous j) (z : ∀ x ∈ D.X, eval (θ' x) (P.map (c.σ : ℂ →+* ℂ)) = 0) : ∀ x ∈ D.X, eval (θ x) P = 0 := by
  obtain ⟨⟨_, B, -⟩, -⟩ := B
  obtain ⟨_, -, u⟩ := B.full
  have a := (over_matrix_identity D K c).2.2.2.2.1 _ _ _ _ _ P h p
  exact (it D _).2.2 0 _ D_DX isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 ((u j _).2
    ⟨P, p, fun _ _ => rfl⟩).1.1 x m, 0, analyticAt_const, .of_forall fun _ => rfl⟩) _ c.ok.1 ((jet_local_equality_characterization K over_matrix_identity a).1
      (J_relation_respects_eq over_matrix_identity (relation_scalar_compat_galois_congruence_uniqueness over_matrix_identity a 0) (fun _ _ => zero_mul _) fun x m => by simp [z x m]))
include cn it in
theorem eval2_U_j_scaling {r : ℕ} {η : vec_2 D.n ℝ → Fin r → ℂ} (d : 3 ∣ M) (B : cartan_matrix_condition M k η) (R : rigidity_of_linear_maps η) {S : Set (gl_int D.n)}
    (s : D.tag_of M ≤ Subgroup.closure (S ∩ D.tag_of M)) : ∃ Q : Set (vec_2 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.matrix_entrywise_bounded_analytic q) ∧
    ∀ (σ : ℂ ≃+* ℂ) (η' : vec_2 D.n ℝ → Fin r → ℂ), (∀ i, (η' · i) ∈ D.tempered_analytic_functions) → (∀ x ∈ D.X,
      (∃ c : compatible_data D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ K.flat_up_to_order c k η η') ∧ ∃ c : compatible_data D, c.y' = x ∧ K.flat_up_to_order c k η η' ∧
        ∀ γ ∈ S, ∀ i, K.J c k (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (η · i)) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (η' · i))) → ∃ t : ℂ, t ≠ 0 ∧ ∀ x ∈ D.X, η' x = t • η x := by
  obtain ⟨Q, q_bracket_bound, pm_identity, R⟩ := R
  refine ⟨Q, q_bracket_bound, pm_identity, fun σ η' m h => ?_⟩
  choose A hA using fun i => show ∃ a : Fin r → ℂ, ∀ x ∈ D.X, η' x i = a ⬝ᵥ η x by
    obtain ⟨P, p, e⟩ := B.2.2.2.2 1 (η' · i) ((mul_one k).symm ▸ galois_invariance_implies_property cn d s (m i) fun γ a b x hx => by
      obtain ⟨c, rfl, u, v⟩ := (h x hx).2
      exact (((((over_matrix_identity D K c).2.2.2.1 _ _ _ (u i)).2.2.2.1 _).1 (J_relation_respects_eq over_matrix_identity (v γ a i) (fun _ => agrees_with_f_on_D_M cn (B.2.2.1 i) b)
        fun _ _ => rfl)).eq_of_nhdsWithin hx).symm)
    rw [← MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      Submodule.mem_span_range_iff_exists_fun] at p
    obtain ⟨a, rfl⟩ := p
    exact ⟨a, fun x hx => (e x hx).trans (by simp [dotProduct])⟩
  have e : ∀ x ∈ D.X, of A *ᵥ η x = η' x := fun x hx => funext fun i => (hA i x hx).symm
  obtain ⟨t, t0, ht⟩ := R σ (of A) (fun x hx => by
    obtain ⟨c, rfl, rfl, u, v⟩ := (h x hx).1
    exact ⟨c.y, c.ok.1, (e _ hx).symm ▸ relation_implies_conjugation over_matrix_identity v, u⟩) fun j P p => ⟨fun z x hx => by
      obtain ⟨c, rfl, rfl, -, v⟩ := (h x hx).1
      have := ((over_matrix_identity D K c).2.2.2.1 _ _ _ ((over_matrix_identity D K c).2.2.2.2.1 _ _ _ _ _ P v p)).2.2.1
      simp only [z _ c.ok.1, map_zero] at this
      rw [e _ hx]
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ c.ok.2.2.2.1), fun z => by
      obtain ⟨c, rfl, -, -, v⟩ := (h _ zero_mem_V).1
      exact witt_ideal over_matrix_identity it B v p fun x hx => e x hx ▸ z x hx⟩
  exact ⟨t, t0, fun x hx => by rw [← e x hx, ht, smul_mulVec, one_mulVec]⟩

include cn it property_B_monotone_in_R in
theorem main_assembly_step (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (fg : graded_finite_generation) (el : group_action_closure_axioms) (ex : global_jacobian_with_equivalence) : positive_definite_implies_membership := by
  intro D K Y N h0
  have h3 : 0 < 3 * N := by positivity
  obtain ⟨Δ, d1, d2, d3⟩ := ad_scaling_real_extended fintype_index D h3
  obtain ⟨S, s1, s2⟩ := (Subgroup.fg_iff _).1 (fg D _ h3)
  have cancellation_mod_three : S ⊆ D.tag_of (3 * N) := s1 ▸ Subgroup.subset_closure
  have := finite_divisors_of_N_multiples_of_3 h3
  let ι := {M // 3 ∣ M ∧ M ∣ 3 * N}
  have := Fintype.ofFinite ι
  have b := fun M : ι => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h3) M.2.1
  choose j hj using fun M => (b M).1
  choose Q q_bracket_bound pm_identity ev_negation_identity using fun M : ι => eval2_U_j_scaling (K := K) cn over_matrix_identity it M.2.1 (b M).2.1 (b M).2.2 (S := S ∪ Δ) fun γ p => by
    obtain ⟨δ, u, v⟩ := d3 γ (set_antitone_in_M M.2.1 p)
    rw [← inv_mul_cancel_right γ δ]
    exact mul_mem (Subgroup.closure_mono (Set.subset_inter Set.subset_union_left fun a q => set_antitone_in_M M.2.2 (cancellation_mod_three q)) (s1.ge v))
      (Subgroup.subset_closure ⟨.inr u, inv_mem_iff.1 ((mul_mem_cancel_left p).1 (set_antitone_in_M M.2.2 v))⟩)
  let o : ι := ⟨3, dvd_rfl, dvd_mul_right _ _⟩
  refine (ex D K _ _ _ (b o).2.1 (Σ M : ι, Fin (Y.r M)) (fun a => j a.1) (fun a x => Y.η a.1 x a.2) (int_vec_to_rat '' (S ∪ Δ)) _
    (fun a => hj a.1 ▸ (rank_in_subset cn property_B_monotone_in_R fintype_index (Nat.pos_of_dvd_of_pos a.1.2.2 h3) ((b a.1).2.1.2.2.1 a.2) (one_mem _)).2)
    ((s2.union d1).image _) (Set.forall_mem_image.2 fun γ p => (el D).2.2.1 γ (p.elim (fun p => set_antitone_in_M o.2.2 (cancellation_mod_three p)) (d2 ·)))
    (Set.finite_iUnion q_bracket_bound) fun q p => (Set.mem_iUnion.1 p).elim fun M => pm_identity M q).mono fun σ ⟨θ', f', _, m, h⟩ x hx => ?_
  have e : ∀ (d : compatible_data D) γ, Eqv K (Y.w 3) (Y.η 3) d θ' (fun a : Σ M : ι, Fin (Y.r M) => j a.1) (fun a x => Y.η a.1 x a.2) f'
      (int_vec_to_rat γ) → ∀ (M : ι) i, K.J d (Y.w M) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w M) (Y.η M · i)) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w M) (f' ⟨M, i⟩)) :=
    fun d γ a M i => by rw [← invariance_under_map, ← invariance_under_map, hj M]; exact a.2 ⟨M, i⟩
  choose t t0 ht using fun M : ι => ev_negation_identity M σ (fun x i => f' ⟨M, i⟩ x) (fun i => m _) fun x hx => by
    obtain ⟨⟨c, u, v, w⟩, d, u', v', w'⟩ := h x hx
    exact ⟨⟨c, u.1, u.2.1, fun q => v (Set.mem_iUnion.2 ⟨M, q⟩), fun i => hj M ▸ w ⟨M, i⟩⟩, d, u'.2.1,
      fun i => hj M ▸ v' ⟨M, i⟩, fun γ p => e d γ (w' _ ⟨γ, p, rfl⟩) M⟩
  obtain ⟨d, u, -, w⟩ := (h x hx).2
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (t o) (b o).2.1.2.1
  have h_intro_56 : τ ≠ 0 := fun z => t0 o (by rw [← hτ, z, zero_pow (b o).2.1.2.1.ne'])
  obtain ⟨c, c1, -, c2, -, -, abs_le_one_cases⟩ := (over_matrix_identity D K d).2.2.2.2.2.1 τ h_intro_56
  have a : ∀ M : ι, ∀ γ ∈ D.tag_of 3, ∀ i, K.J c (Y.w M) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w M) (Y.η M · i))
      ((t M / τ ^ Y.w M) • matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w M) (Y.η M · i)) := fun M γ p i => by
    obtain ⟨δ, q, q'⟩ := d3 γ p
    have r := fun x => invariant_under_delta_shift cn ((b M).2.1.2.2.1 i) (d2 q) (set_antitone_in_M M.2.2 q') (y := x)
    rw [abs_le_one_cases, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ h_intro_56)]
    refine J_relation_respects_eq over_matrix_identity (e d δ (w _ ⟨δ, .inr q, rfl⟩) M i) r fun x m => ?_
    rw [Pi.smul_apply, ← r x m]
    exact (congrArg (· / _) (congrFun (ht M _ (group_action_preserves_subset (membership_implies_condition (d2 q)) m)) i)).trans (mul_div_assoc _ _ _)
  refine ⟨c, c1.trans u.1, c2.trans u.2.1, fun i => ?_, fun M p q => ⟨_, div_ne_zero (t0 ⟨M, p, q.mul_left 3⟩)
    (pow_ne_zero _ h_intro_56), a ⟨M, p, q.mul_left 3⟩⟩⟩
  have r := fun x => agrees_with_f_on_D_M cn ((b o).2.1.2.2.1 i) (one_mem _) (y := x)
  exact J_relation_respects_eq over_matrix_identity (a o 1 (one_mem _) i) r fun x m => by rw [hτ, div_self (t0 o), one_smul]; exact r x m

include cast_to_complex in
theorem co_exp_ad_eq_xi (c : compatible_data D) (h : β ∈ D.tag_of 3) (hy : y ∈ D.X) : ∃ m : compatible_data D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = multiplicative_action_instance β y ∧
    ∀ k f, analytic_at_point_galois_descent_framework D f (multiplicative_action_instance β y) → K.J m k (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β k f) f := by
  have a := gamma_decomposition_galois_analytic_approximation (membership_implies_condition h)
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.2.2.2 _ a.1 _ hy _ (a.2.2 _ hy)
  refine ⟨t, t1, t2, sum_bounded_by_next_growth, fun k f o => (((over_matrix_identity D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨sum_bounded_by_next_growth ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩⟩
  rw [implies_four_properties, one_pow, one_smul, opaque_implication_3, rescaled_function, coordinate_map_agreement K cast_to_complex h hx]
  rfl
include cn cast_to_complex it property_B_monotone_in_R in
theorem step_integral {Y : automorphic_data_structure_automorphic_equivariance_bounds D} {σ : ℂ ≃+* ℂ} (h0 : 0 < N) (h : ∀ x ∈ D.X, ∃ c : compatible_data D, c.σ = σ ∧ c.y' = x ∧ hypothesis_structure_nonzero_weights K Y N c) :
    full_point σ (hypothesis_structure_nonzero_weights K Y N) := by
  refine fun y hy => ⟨?_, h y hy⟩
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨x, hx, s, s0, e⟩ := b.model.image (σ ∘ Y.η 3 y) (fun z => b.model.ne y hy (funext fun i =>
    (map_eq_zero σ).1 (congrFun z i))) ((b.model.Z_F_family y hy).imp fun T p => ⟨p.1, fun z => p.2 ((map_eq_zero σ).1
      ((map_prod σ _ _).trans z))⟩) fun j P p z => by
    obtain ⟨c, rfl, -, u, -⟩ := h y hy
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (c.σ : ℂ →+* ℂ) c.σ.surjective P
    have := congrArg (c.σ : ℂ →+* ℂ) (witt_ideal over_matrix_identity it B u (p.of_map c.σ.injective) z y hy)
    rwa [MvPolynomial.map_eval, map_zero] at this
  obtain ⟨c, rfl, rfl, u, v⟩ := h x hx
  obtain ⟨s', s1, e'⟩ := relation_implies_conjugation over_matrix_identity u
  obtain ⟨β, p, rfl⟩ := (b.sep _ c.ok.1 _ hy).1 ⟨c.σ.symm (s / s'), (map_ne_zero _).2 (div_ne_zero s0 s1), funext fun i =>
    c.σ.injective ((congrFun e i).trans (by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, c.σ.apply_symm_apply,
        show c.σ _ = s' * _ from congrFun e' i, ← mul_assoc, div_mul_cancel₀ _ s1]))⟩
  obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := co_exp_ad_eq_xi (K := K) cast_to_complex over_matrix_identity c p c.ok.1
  obtain ⟨n, n1, shift_two, -, square_cubic_bound⟩ := co_exp_ad_eq_xi (K := K) cast_to_complex over_matrix_identity c p hx
  obtain ⟨l, l1, choice_q_H_pi_bound, m_divisible_by_three, -, -, choice_cp_log_q_bound⟩ := (over_matrix_identity D K m).2.2.2.2.2.2.1
  obtain ⟨d, d1, d2, d3, -, -, -, D4_vec_mul_injective⟩ := (over_matrix_identity D K l).2.2.2.2.2.2.2.1 c (m_divisible_by_three.trans double_poly_map).symm
  obtain ⟨a, a1, a2, -, -, -, -, a_le_t_minus_invR_times_J_with_Q⟩ := (over_matrix_identity D K d).2.2.2.2.2.2.2.1 n (shift_two.trans d3.symm)
  have w : ∀ k (t : ℂ), ∀ f ∈ D.tempered_analytic_functions, K.J c k (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β k f) (t • matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β k f) → K.J a k f (t • f) := fun k t f o j => by
    have := relation_scalar_compat_galois_congruence_uniqueness over_matrix_identity (square_cubic_bound k f ((it D f).1.1 o.1 _ (group_action_preserves_subset (membership_implies_condition p) hx))) t
    rw [n1] at this
    exact a_le_t_minus_invR_times_J_with_Q _ _ _ _ (D4_vec_mul_injective _ _ _ _ ((choice_cp_log_q_bound _ _ _).1 (galois_division_valuation k f ((it D f).1.1 o.1 _ hy))) j) this
  refine ⟨a, by rw [a1, d1, l1, m1, n1]; rfl, a2.trans (d2.trans (choice_q_H_pi_bound.trans ad_J_is_idempotent_cubed)), fun i => ?_, fun M q q' => (v M q q').imp
    fun t z => ⟨z.1, fun γ o i => w _ _ _ (((property_B_monotone_in_R D).2.2 γ _ _ (membership_implies_condition o)).1 ((Y.bs M (Nat.pos_of_dvd_of_pos q' h0) q).2.1.2.2.1
      i).1) (J_relation_respects_eq over_matrix_identity (z.2 _ (mul_mem o p) i) (fun x m => (mat2_mul_apply cn p m).symm) fun x m => congrArg (t * ·) (mat2_mul_apply cn p m).symm)⟩⟩
  have r := fun x m => (agrees_with_f_on_D_M cn (B.2.2.1 i) p (y := x) m).symm
  simpa only [one_smul] using w _ 1 _ (B.2.2.1 i).1 (J_relation_respects_eq over_matrix_identity (u i) r fun x m => (r x m).trans (one_mul _).symm)
include cn it property_B_monotone_in_R in
theorem commute_on_span_extension (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (witt_trunc_lift : uniform_growth_bound) (pf : is_bounded_degree_poly_eval) (relation_monotone_zero_level : uniform_property) (sp : universal_equivalence_and_implication_subgroup_valuation_equivalence) (p_lifts_to_ring : local_jet_extension_axioms) (reindex_family_via_equiv_structure_transfer_via_reindexing : contractible_trace_balls_covering) (Y : automorphic_data_structure_automorphic_equivariance_bounds D) (h0 : 0 < N) :
    ∃ b : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → ∀ x ∈ D.X, ∃ c : compatible_data D, c.σ = σ ∧ c.y' = x ∧ hypothesis_structure_nonzero_weights K Y N c := by
  classical
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨Δ, d1, d2, d3⟩ := ad_scaling_real_extended fintype_index D h0
  obtain ⟨⟨𝒢, g1, g2, eta2_over_eta3_cubed⟩, -⟩ := witt_trunc_lift D K _ _ _ B
  have := finite_divisors_of_N_multiples_of_3 h0
  have := d1.to_subtype
  have := g1.fintype
  let ι := Σ M : {M // 3 ∣ M ∧ M ∣ N}, Fin (Y.r M) × Δ
  have := Fintype.ofFinite ι
  have b := fun M : {M // 3 ∣ M ∧ M ∣ N} => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h0) M.2.1
  choose j hj using fun M => (b M).1
  have r : ∀ a : ι, finite_generation_bound D (Y.w 3 * j a.1) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D a.2.2 (Y.w a.1) (Y.η a.1 · a.2.1)) := fun a =>
    hj a.1 ▸ (rank_in_subset cn property_B_monotone_in_R fintype_index (Nat.pos_of_dvd_of_pos a.1.2.2 h0) ((b a.1).2.1.2.2.1 _) (d2 a.2.2.2)).1
  have P := pf D K _ _ _ B _ zero_mem_V
  choose bound_iterated h1 using fun i => (relation_monotone_zero_level D K _ _ _ zero_mem_V ((P 1).1 (Y.η 3 · i) (by
    rw [mul_one]; exact (rank_in_subset cn property_B_monotone_in_R fintype_index three_pos (B.2.2.1 i) (one_mem _)).2))).2.1
  choose k_leq_R_bound h2 using fun a : 𝒢 × Fin D.n × Fin D.n => (relation_monotone_zero_level D K _ _ _ zero_mem_V ((P _).2 _ (g2 _ a.1.2) a.2.1 a.2.2)).2.1
  choose card_le_two_pow_T h3 using fun a => (relation_monotone_zero_level D K _ _ _ zero_mem_V ((P _).1 _ (r a))).2.1
  refine ⟨Finset.univ.biUnion bound_iterated ∪ Finset.univ.biUnion k_leq_R_bound ∪ Finset.univ.biUnion card_le_two_pow_T ∪
    Finset.univ.image fun a : Fin D.n × Fin D.n => D.filter_add_step D.y₀ a.1 a.2, fun σ h x hx => ?_⟩
  simp only [Finset.forall_mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.forall_mem_image,
    forall_exists_index, forall_true_left] at h
  obtain ⟨⟨⟨matrix_right_inverse, matrix_left_inverse⟩, unit_shift_lemma⟩, pair_four_eq_neg_2⟩ := h
  let c : compatible_data D := ⟨σ, _, _, 1, 1, zero_mem_V, zero_mem_V, ⟨by simp, by simp⟩, one_ne_zero, by
    rw [show (D.filter_add_step D.y₀).map σ = D.filter_add_step D.y₀ from Matrix.ext fun i j => @pair_four_eq_neg_2 (i, j), mul_one, one_mul, group_action_analytic_solution.polynomial_data_structure.idempotent_padic_matrix_lie_algebra D.mem]⟩
  have u : K.flat_up_to_order c (Y.w 3) (Y.η 3) (Y.η 3) := fun i => by
    simpa only [mul_one] using h1 i c rfl rfl rfl rfl fun z => matrix_right_inverse z i
  obtain ⟨f', v, w⟩ := p_lifts_to_ring D K _ _ _ B c _ _ ι _ _ D_DX (reindex_family_via_equiv_structure_transfer_via_reindexing D _ zero_mem_V).2.1 (fun x hx => by
    obtain ⟨G, p, q⟩ := eta2_over_eta3_cubed x hx
    obtain ⟨𝒯, t, -⟩ := B.1
    obtain ⟨s1, s2⟩ := sp D K _ _ _ B c _ _ _ G.2 _ (g2 G p) u (fun i l => h2 (⟨G, p⟩, i, l) c rfl rfl rfl rfl fun z => matrix_left_inverse z _)
      D_DX isPreconnected_connectedComponentIn zero_mem_V (fun y hy => ⟨fun i => (it D _).1.1 (t.jet_implies i).1 y hy,
        fun i l => (it D _).1.1 ((g2 G p).1 i l).1 y hy⟩) x hx
    obtain ⟨y, hy, e⟩ := s1 𝒯 t (t.model.Z_F_family x hx) (t.model.ne x hx)
    exact (s2 y hy q e).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩) zero_mem_V u r
  obtain ⟨d, a, a'⟩ := w x hx
  refine ⟨d, a.1, a.2.1, a.2.2, fun M p q => ⟨1, one_ne_zero, fun γ o i => ?_⟩⟩
  obtain ⟨δ, s, s'⟩ := d3 γ o
  have z := fun x => invariant_under_delta_shift cn ((b ⟨M, p, q⟩).2.1.2.2.1 i) (d2 s) (set_antitone_in_M q s') (y := x)
  have e := (it D _).2.2 _ _ D_DX isPreconnected_connectedComponentIn (fun y hy => ⟨(w y hy).elim fun d z => z.1.2.1 ▸
    ((over_matrix_identity D K d).2.2.2.1 _ _ _ (z.2 _)).2.1, (it D _).1.1 (r _).1.1 y hy⟩) _ zero_mem_V ((((over_matrix_identity D K c).2.2.2.1 _ _ _
      (v ⟨⟨M, p, q⟩, i, δ, s⟩)).2.2.2.1 _).1 (h3 _ c rfl rfl rfl rfl fun z => unit_shift_lemma z _))
  have := J_relation_respects_eq over_matrix_identity (a' ⟨⟨M, p, q⟩, i, δ, s⟩) z fun x m => (e m).trans (z x m)
  rw [one_smul]
  exact hj ⟨M, p, q⟩ ▸ this
include cn cast_to_complex it property_B_monotone_in_R in
theorem final_main_theorem_galois_congruence_uniqueness (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (witt_trunc_lift : uniform_growth_bound) (pf : is_bounded_degree_poly_eval) (relation_monotone_zero_level : uniform_property) (sp : universal_equivalence_and_implication_subgroup_valuation_equivalence) (p_lifts_to_ring : local_jet_extension_axioms) (reindex_family_via_equiv_structure_transfer_via_reindexing : contractible_trace_balls_covering) (to_onnf_abbrev : ring_structure_axiom) (fiber_norm_scaling : positive_definite_implies_membership) : algebraic_fixed_point_for_transformations := by
  intro D K Y N h0
  obtain ⟨b, hb⟩ := commute_on_span_extension (K := K) cn over_matrix_identity it property_B_monotone_in_R fintype_index witt_trunc_lift pf relation_monotone_zero_level sp p_lifts_to_ring reindex_family_via_equiv_structure_transfer_via_reindexing Y h0
  have T := fun σ => step_integral (K := K) (Y := Y) (σ := σ) cn cast_to_complex over_matrix_identity it property_B_monotone_in_R h0
  exact to_onnf_abbrev
    { carrier := {σ | full_point σ (hypothesis_structure_nonzero_weights K Y N)}
      one_mem' := T _ (hb _ fun _ _ => rfl)
      mul_mem' := fun p q => T _ fun x hx => by
        obtain ⟨d, rfl, rfl, u, v⟩ := (p x hx).2
        obtain ⟨c, rfl, e, u', v'⟩ := (q _ d.ok.1).2
        obtain ⟨a, a1, -, a2, -, -, -, a3⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.2.1 d e.symm
        refine ⟨a, a1, a2, fun i => a3 _ _ _ _ (u' i) (u i), fun M m m' => ?_⟩
        obtain ⟨t, t0, w⟩ := v M m m'
        obtain ⟨s, s0, w'⟩ := v' M m m'
        exact ⟨_, mul_ne_zero ((map_ne_zero d.σ).2 s0) t0, fun γ o i => by
          rw [← smul_smul]; exact a3 _ _ _ _ (w' γ o i) (relation_scalar_compat_galois_congruence_uniqueness over_matrix_identity (w γ o i) s)⟩
      inv_mem' := fun p => T _ fun x hx => by
        obtain ⟨c, rfl, rfl, u, v⟩ := (p x hx).1
        obtain ⟨a, a1, -, a2, -, -, a3⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.1
        refine ⟨a, a1, a2, fun i => (a3 _ _ _).1 (u i), fun M m m' => (v M m m').elim fun t w =>
          ⟨_, (map_ne_zero a.σ).2 (inv_ne_zero w.1), fun γ o i => ?_⟩⟩
        simpa only [inv_smul_smul₀ w.1] using relation_scalar_compat_galois_congruence_uniqueness over_matrix_identity ((a3 _ _ _).1 (w.2 γ o i)) t⁻¹ }
    b (fun σ h => T σ (hb σ h)) ((fiber_norm_scaling D K Y N h0).mono T)

omit over_matrix_identity
theorem all : True ∧ True := (fun _ _ => ⟨trivial, trivial⟩) @main_assembly_step @final_main_theorem_galois_congruence_uniqueness
end almost_complex_lattice_automorphic.galois_descent_framework.galois_congruence_uniqueness
