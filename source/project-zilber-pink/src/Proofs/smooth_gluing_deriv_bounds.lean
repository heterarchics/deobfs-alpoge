import Proofs.analytic_convergence_rigidity
import Proofs.lie_group_action_analytic
import Proofs.continuity_lie_algebra_maps

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.jet_smoothness_height_bounds
open Matrix Complex Filter Topology Set
open MvPolynomial (eval)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {k r : ℕ} {θ θ' θ₁ : vec_2 D.n ℝ → Fin r → ℂ} {f f' φ φ' : function_fin_to_complex D} {c d : compatible_data D} {g : sq_matrix D.n ℝ}
  {x x' : vec_2 D.n ℝ} {S T : Set (vec_2 D.n ℝ)} {σ : ℂ ≃+* ℂ}

theorem property_C_monotone (R : Polynomial (MvPolynomial (Fin r) ℂ)) (m : R.Monic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z, ‖w‖ ≤ 1 → (R.map (eval w)).eval z = 0 → ‖z‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin r → ℂ) 1).exists_bound_of_continuousOn
    (f := fun w (i : Fin R.natDegree) => eval w (R.coeff i)) (continuous_pi fun i => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨(B.toNNReal + 1 : NNReal), NNReal.coe_nonneg _, fun w z a e => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval w)).ne_zero e
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map] at this
  refine NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i h => NNReal.coe_le_coe.1 ?_) le_rfl))
  rw [Polynomial.coeff_map]
  exact ((norm_le_pi_norm (fun i : Fin R.natDegree => eval w (R.coeff i)) ⟨i, Finset.mem_range.1 h⟩).trans
    (hB w (mem_closedBall_zero_iff.2 a))).trans (Real.le_coe_toNNReal B)
theorem lift_concat {α β ι : Type} [Zero β] {S : ι → Set α} {ψ : ι → α → β} (h : ∀ i j, EqOn (ψ i) (ψ j) (S i ∩ S j)) :
    ∃ φ, ∀ i, EqOn φ (ψ i) (S i) := by
  classical
  exact ⟨fun x => if h : ∃ i, x ∈ S i then ψ h.choose x else 0, fun i x m =>
    (dif_pos ⟨i, m⟩).trans (h _ _ ⟨Exists.choose_spec (p := fun i => x ∈ S i) _, m⟩)⟩
theorem differentiable_inter (a : growth_bound_structure D S) (b : growth_bound_structure D T) : growth_bound_structure D (S ∩ T) := fun x m => ⟨(a x m.1).1, inter_mem (a x m.1).2 (b x m.2).2⟩
theorem D_DX : growth_bound_structure D D.X := fun _ m => ⟨m, self_mem_nhdsWithin⟩
theorem ball_monotone {s t : ℝ} (h : s ≤ t) : reindex_family_via_equiv_structure_transfer_via_reindexing D x s ⊆ reindex_family_via_equiv_structure_transfer_via_reindexing D x t := fun _ m => ⟨m.1, m.2.trans_le h⟩
theorem iterated_deriv_congr (a : uniformly_expressible_family D g) (h : f =ᶠ[𝓝[D.X] (g *ᵥ x)] f') : fiber_set_bounded_dependence_structure D g k f =ᶠ[𝓝[D.X] x] fiber_set_bounded_dependence_structure D g k f' :=
  (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2).eventually h).mono
    fun y e => congrArg (· / D.twisted_determinant (g.map ofReal) y ^ k) e
variable (K k θ σ S θ') in
def base_change_data : Prop := ∀ x ∈ S, ∃ d, shift_le_x K k θ θ' σ x d

variable (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (over_matrix_identity : jet_bundle_axioms) (cast_to_complex : trivial_spectrum) (minimal_primes_degree_bound : analytic_function_axioms) (rk : jet_polynomial_factorization) (p_lifts_to_ring : local_jet_extension_axioms) (mul_e2_eq_self : contractible_trace_balls_covering) (k_leq_R_bound : ball_system_axioms)
include cn in
theorem lift_factorization_existence (a : uniformly_expressible_family D g) : EqOn (fiber_set_bounded_dependence_structure D g⁻¹ k (fiber_set_bounded_dependence_structure D g k f)) f D.X := fun y hy => by
  rw [galois_descent_framework.K.composition_law_group_action_invariance_and_polynomial_algebra cn _ ((cn D).2.1 g a).1 hy, mul_nonsing_inv _ a.1.1, galois_descent_framework.K.identity_group_action_invariance_and_polynomial_algebra cn hy]
include cn in
theorem module_finite_bound (B : cartan_matrix_condition 3 k θ) (i : Fin r) : finite_generation_bound D k (θ · i) := ⟨(B.2.2.1 i).1, (finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, h, rfl⟩
  refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
  exact (congrArg (D.twisted_determinant · y) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)).trans_ne (galois_descent_framework.K.cocycle_property cn (galois_descent_framework.K.congruence_element_maps_to_group cn h) y.2).1)⟩
include cn in
theorem bounded_on_domain (G : sq_matrix D.n ℂ) : ∃ C, ∀ y ∈ D.X, ‖D.twisted_determinant G y‖ ≤ C := by
  obtain ⟨C, _, h, -⟩ := (cn D).2.2.2.2
  exact ((isCompact_closedBall (0 : vec_2 D.n ℂ) C).exists_bound_of_continuousOn (((continuous_const.mul matrix_entrywise_analytic_complex_structure_analytic_matrices.P.e2_continuity).mul
    continuous_const).add continuous_const).matrix_det.continuousOn).imp fun _ e y m =>
      e _ (mem_closedBall_zero_iff.2 (h y m).2.2.2.2)
include rk in
theorem path_bound_pair (K : matrix_inverse_data D) (B : cartan_matrix_condition 3 k θ) {w : ℕ} (e : k ∣ w) (h : finite_generation_bound D w f) {a : sq_matrix D.n ℚ} (q : degree_bound_transfer D a) : finite_generation_bound D w (fiber_set_bounded_dependence_structure D (map_to_real_x a) w f) := by
  obtain ⟨j, rfl⟩ := e
  exact ((rk D K k r θ B).1 j f).1 h a q
include p_lifts_to_ring in
theorem lift (B : cartan_matrix_condition 3 k θ) {ι : Type} [Finite ι] (w : ι → ℕ) (F : ι → function_fin_to_complex D) (o : growth_bound_structure D S) (t : ContractibleSpace S)
    (a : base_change_data K k θ θ' S c.σ) (m : c.y' ∈ S) (j : K.flat_up_to_order c k θ θ') (h : ∀ i, k ∣ w i ∧ finite_generation_bound D (w i) (F i)) : ∃ F' : ι → function_fin_to_complex D,
      (∀ i, K.J c (w i) (F i) (F' i)) ∧ ∀ x ∈ S, ∃ d, shift_le_x K k θ θ' c.σ x d ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  have := Fintype.ofFinite ι
  choose u hu using fun i => (h i).1
  obtain rfl : w = fun i => k * u i := funext hu
  exact p_lifts_to_ring D K k r θ B c θ' S ι u F o t a m j fun i => (h i).2
include over_matrix_identity
theorem relation_B_unique (h : K.J d k f f') : K.J d k f φ' ↔ f' =ᶠ[𝓝[D.X] d.y'] φ' := ((over_matrix_identity D K d).2.2.2.1 k f f' h).2.2.2.1 φ'
theorem jet_implies (h : K.J d k f f') : analytic_at_point_galois_descent_framework D f' d.y' := ((over_matrix_identity D K d).2.2.2.1 k f f' h).2.1
theorem j_invariant_like (h : K.J d k f f') (a : EqOn f φ D.X) : K.J d k φ f' := by
  obtain ⟨e, -, -, -, -, -, i⟩ := (over_matrix_identity D K d).2.2.2.2.2.2.1
  exact (i _ _ _).2 ((relation_B_unique over_matrix_identity ((i _ _ _).1 h)).2 (a.eventuallyEq_of_mem self_mem_nhdsWithin))
theorem real_part_of_2i_mu (h : K.J d k f f') (o : growth_bound_structure D S) (m : d.y' ∈ S) (a : EqOn f' φ' S) : K.J d k f φ' :=
  (relation_B_unique over_matrix_identity h).2 (a.eventuallyEq_of_mem (o _ m).2)
theorem shift_le_x.congr_pred (h : shift_le_x K k θ θ' σ x d) (o : growth_bound_structure D S) (m : x ∈ S) (a : EqOn θ₁ θ' S) : shift_le_x K k θ θ₁ σ x d :=
  ⟨h.1, h.2.1, fun i => real_part_of_2i_mu over_matrix_identity (h.2.2 i) o (h.2.1.symm ▸ m) fun _ z => (congrFun (a z) i).symm⟩
theorem base_change_data.jet_implies (a : base_change_data K k θ θ' S σ) (i : Fin r) : ∀ y ∈ S, analytic_at_point_galois_descent_framework D (θ' · i) y := fun y m =>
  (a y m).elim fun _ e => e.2.1 ▸ jet_smoothness_height_bounds.jet_implies over_matrix_identity (e.2.2 i)
include minimal_primes_degree_bound in
theorem eq_on_intersection_agreement (o : growth_bound_structure D (S ∩ T)) (p : IsPreconnected (S ∩ T)) (a : base_change_data K k θ θ' S σ) (b : base_change_data K k θ θ₁ T σ) (m : x ∈ S ∩ T)
    (e : ∀ i, (θ' · i) =ᶠ[𝓝[D.X] x] (θ₁ · i)) : EqOn θ' θ₁ (S ∩ T) := fun _ z => funext fun i =>
  (minimal_primes_degree_bound D _).2.2 _ _ o p (fun y u => ⟨a.jet_implies over_matrix_identity i y u.1, b.jet_implies over_matrix_identity i y u.2⟩) x m (e i) z
include rk in
theorem int (B : cartan_matrix_condition 3 k θ) {j : ℕ} (h : finite_generation_bound D (k * j) f) (σ : ℂ ≃+* ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x d θ' f', shift_le_x K k θ θ' σ x d →
    K.J d (k * j) f f' → ‖f' x‖ ≤ C * (1 + ‖θ' x‖) ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, m, e⟩ := (rk D K k r θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  obtain ⟨C, c0, hC⟩ := property_C_monotone _ ((m ()).map (MvPolynomial.map (σ : ℂ →+* ℂ)))
  refine ⟨C, c0, ?_⟩
  rintro _ d θ' f' ⟨rfl, rfl, a⟩ b
  have p : 0 < 1 + ‖θ' d.y'‖ := by positivity
  have s0 := d.ok.2.2.2.1
  have := hC ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) • θ' d.y') ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) ^ j * f' d.y') (by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_mul_le_iff₀ p]; linarith) (by
    generalize (((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) = t
    have := congrArg (d.σ : ℂ →+* ℂ) ((e (d.σ.symm (t / d.s ^ k)) d.y d.ok.1).2 ()).1
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at this
    rw [Polynomial.map_map, Polynomial.eval_map, ← this]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
      have := ((over_matrix_identity D K d).2.2.2.1 _ _ _ (a i)).2.2.1
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, this]
      field_simp
    · simp only [map_mul, map_pow, RingHom.coe_coe, RingEquiv.apply_symm_apply, ((over_matrix_identity D K d).2.2.2.1 _ _ _ b).2.2.1, div_pow, pow_mul]
      field_simp)
  rwa [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_pow, inv_mul_le_iff₀' (pow_pos p j)] at this
include cn cast_to_complex
theorem transpose_2 (a : uniformly_expressible_family D g) (m : x ∈ D.X) (m' : x' ∈ D.X) (e : g *ᵥ x = d.y) (e' : g *ᵥ x' = d.y') : ∃ d' : compatible_data D, d'.σ = d.σ ∧
    d'.y = x ∧ d'.y' = x' ∧ ∀ k f f', K.J d k f f' → K.J d' k (fiber_set_bounded_dependence_structure D g k f) (fiber_set_bounded_dependence_structure D g k f') := by
  have t := ((cn D).2.1 g a).2
  have u : ∀ x ∈ D.X, ∃ e : compatible_data D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = g *ᵥ x ∧ ∀ k f, analytic_at_point_galois_descent_framework D f (g *ᵥ x) → K.J e k (fiber_set_bounded_dependence_structure D g k f) f :=
    fun x m => by
      obtain ⟨e, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := (over_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.uniformly_expressible_family.c a) x m _ (t x m)
      refine ⟨e, e1, e2, g_inverse_lipschitz, fun k f h => (((over_matrix_identity D K e).2.2.2.2.2.2.2.2.1 e1).2 k _ f).2
        ⟨g_inverse_lipschitz ▸ h, eventuallyEq_of_mem self_mem_nhdsWithin fun z q => ?_⟩⟩
      rw [bounded_height_and_index_main_implication, one_pow, one_smul, eventually_property_c_at_top, rescaled_function, (cast_to_complex D K _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.uniformly_expressible_family.c a) z q _ (t z q)).1]; rfl
  obtain ⟨p, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := u x m
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := u x' m'
  obtain ⟨q', s1, s2, cancellation_mod_three, -, -, existence_bound_nat_param⟩ := (over_matrix_identity D K q).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, -, -, -, bound_g_by_beta_J⟩ := (over_matrix_identity D K p).2.2.2.2.2.2.2.1 d (e.symm.trans two_pow_le_ack_three.symm)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, -, -, -, W_Ex_zero_if_EE_eigen⟩ := (over_matrix_identity D K v).2.2.2.2.2.2.2.1 q' (by rw [s2, ev_negation_identity, v3, e'])
  exact ⟨w, by rw [w_of_EE_identity, v1, s1, p1, q_bracket_bound]; rfl, by rw [w_of_WEx_identity, v2, p2], by rw [W_cubed_zero, cancellation_mod_three, pm_identity], fun k f f' h =>
    W_Ex_zero_if_EE_eigen _ _ _ _ (bound_g_by_beta_J _ _ _ _ (pow_four_le_two_pow k f (e ▸ ((over_matrix_identity D K d).2.2.2.1 k f f' h).1)) h) ((existence_bound_nat_param _ _ _).1 (four_arg_typed_product k f' (e' ▸ jet_implies over_matrix_identity h)))⟩
theorem group_action_jet_inverse_transfer (a : uniformly_expressible_family D g) (d : compatible_data D) : ∃ d' : compatible_data D, d'.σ = d.σ ∧ d'.y = g *ᵥ d.y ∧ d'.y' = g *ᵥ d.y' ∧
    ∀ k f f', K.J d k (fiber_set_bounded_dependence_structure D g k f) f' → K.J d' k f (fiber_set_bounded_dependence_structure D g⁻¹ k f') :=
  have i : ∀ y, g⁻¹ *ᵥ g *ᵥ y = y := fun y => by rw [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]
  (transpose_2 cn over_matrix_identity cast_to_complex ((cn D).2.1 g a).1 (a.2 _ d.ok.1) (a.2 _ d.ok.2.1) (i _) (i _)).imp fun _ e =>
    ⟨e.1, e.2.1, e.2.2.1, fun k _ _ h => j_invariant_like over_matrix_identity (e.2.2.2 k _ _ h) (lift_factorization_existence cn a)⟩
theorem group_action_jet_smoothness (a : uniformly_expressible_family D g) (m : x ∈ D.X) (e : d.y' = g *ᵥ x) (h : K.J d k f f') : analytic_at_point_galois_descent_framework D (fiber_set_bounded_dependence_structure D g k f') x := by
  obtain ⟨d', -, -, rfl, t⟩ := transpose_2 (K := K) (d := d) cn over_matrix_identity cast_to_complex a (((cn D).2.1 g a).1.2 _ d.ok.1) m
    (by rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]) e.symm
  exact jet_implies over_matrix_identity (t _ _ _ h)
include minimal_primes_degree_bound rk p_lifts_to_ring mul_e2_eq_self k_leq_R_bound
theorem approximate_function (B : cartan_matrix_condition 3 k θ) {ρ : ℝ} {𝒜 : Set (sq_matrix D.n ℚ)} (n : D.n < ρ) (proper_subgroup_existence : 𝒜.Finite) (one : 1 ∈ 𝒜) (j : K.flat_up_to_order c k θ θ')
    (A : ∀ a ∈ 𝒜, degree_bound_transfer D a ∧ map_to_real_x a *ᵥ c.y' ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' ρ ∧ K.flat_up_to_order c k (rational_hat_eval D a k θ) (rational_hat_eval D a k θ')) (o : base_change_data K k θ θ' (reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' ρ) c.σ) :
    ∃ θ₂, EqOn θ₂ θ' (reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' ρ) ∧ base_change_data K k θ θ₂ (⋃ a ∈ 𝒜, (map_to_real_x a).mulVec '' reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' ρ) c.σ := by
  have := proper_subgroup_existence.to_subtype
  have p := c.ok.2.1
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, -, k_times_Co_le, -⟩ := k_leq_R_bound D _ p ρ
  have submonoid_element_is_nonsingular := fun a : 𝒜 => galois_descent_framework.K.rational_matrix_to_real_group (A a a.2).1.1
  have op := fun a : 𝒜 => k_leq_R_bound D _ ((submonoid_element_is_nonsingular a).2 _ p) ρ
  obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := lift p_lifts_to_ring B (fun _ : 𝒜 × Fin r => k) (fun t => fiber_set_bounded_dependence_structure D (map_to_real_x t.1.1) k (θ · t.2)) one_le_I_one (one_le_two_pow_nat n).2 o (one_le_two_pow_nat n).1 j
    fun t => ⟨dvd_rfl, path_bound_pair rk K B dvd_rfl (module_finite_bound cn B _) (A _ t.1.2).1⟩
  have ok : ∀ a : 𝒜, base_change_data K k θ (fun x i => fiber_set_bounded_dependence_structure D (map_to_real_x a.1)⁻¹ k (φ (a, i)) x) (reindex_family_via_equiv_structure_transfer_via_reindexing D (map_to_real_x a.1 *ᵥ c.y') ρ) c.σ := fun a x m => by
    obtain ⟨y, q, rfl⟩ := (positive_definite_preserved_by _ (submonoid_element_is_nonsingular a)).ge m
    obtain ⟨d, ⟨d1, rfl, -⟩, d2⟩ := alg_hom_def y q
    obtain ⟨e, e1, -, e2, g_inverse_lipschitz⟩ := group_action_jet_inverse_transfer (K := K) cn over_matrix_identity cast_to_complex (submonoid_element_is_nonsingular a) d
    exact ⟨e, e1.trans d1, e2, fun i => g_inverse_lipschitz _ _ _ (d2 (a, i))⟩
  have e1 := fun a : 𝒜 => eq_on_intersection_agreement over_matrix_identity minimal_primes_degree_bound (differentiable_inter (op a).1 one_le_I_one) ((mul_e2_eq_self D _ ((submonoid_element_is_nonsingular a).2 _ p)).2.2.1 _ p ρ) (ok a) o
    ⟨((op a).2.1 n).1, (A a a.2).2.1⟩ fun i => (iterated_deriv_congr ((cn D).2.1 _ (submonoid_element_is_nonsingular a)).1 (by
      rw [mulVec_mulVec, nonsing_inv_mul _ (submonoid_element_is_nonsingular a).1.1, one_mulVec]
      exact (relation_B_unique over_matrix_identity (eval_alg_hom (a, i))).1 ((A a a.2).2.2 i))).trans ((lift_factorization_existence cn (submonoid_element_is_nonsingular a)).eventuallyEq_of_mem self_mem_nhdsWithin)
  have pm := fun a : 𝒜 => (k_times_Co_le _ ((submonoid_element_is_nonsingular a).2 _ p)).1 (A a a.2).2.1
  have e2 := fun a : 𝒜 => (e1 a).eventuallyEq_of_mem (differentiable_inter (op a).1 one_le_I_one _ ⟨pm a, (one_le_two_pow_nat n).1⟩).2
  obtain ⟨ψ, e⟩ := lift_concat fun a b : 𝒜 => eq_on_intersection_agreement over_matrix_identity minimal_primes_degree_bound (differentiable_inter (op a).1 (op b).1) ((mul_e2_eq_self D _ ((submonoid_element_is_nonsingular a).2 _ p)).2.2.1 _ ((submonoid_element_is_nonsingular b).2 _ p) ρ)
    (ok a) (ok b) ⟨pm a, pm b⟩ fun i => ((e2 a).trans (e2 b).symm).mono fun _ z => congrFun z i
  refine ⟨ψ, fun x m => ?_, fun x m => ?_⟩
  · have : x ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D (map_to_real_x (1 : sq_matrix D.n ℚ) *ᵥ c.y') ρ := by rwa [L.coe_matrix_one, one_mulVec]
    exact (e ⟨1, one⟩ this).trans (e1 ⟨1, one⟩ ⟨this, m⟩)
  · obtain ⟨a, q, m⟩ := mem_iUnion₂.1 m
    have := (positive_definite_preserved_by _ (submonoid_element_is_nonsingular ⟨a, q⟩)).le m
    exact (ok ⟨a, q⟩ x this).imp fun d z => shift_le_x.congr_pred over_matrix_identity z (op _).1 this (e ⟨a, q⟩)

theorem exists_weight_one : global_jacobian_gluing := fun D K k r θ B c θ' r₀ l 𝒜 n l1 proper_subgroup_existence one j A matrix_map_subtype o => by
  have p := c.ok.2.1
  have height_zero_real : 0 < r₀ := (Nat.cast_nonneg _).trans_lt n
  have le : ∀ m : ℕ, r₀ ≤ l ^ m * r₀ := fun m => le_mul_of_one_le_left height_zero_real.le (one_le_pow₀ l1.le)
  have op := fun ρ => (k_leq_R_bound D _ p ρ).1
  have p0 := ((k_leq_R_bound D _ p r₀).2.1 n).1
  have submonoid_element_is_nonsingular := fun a q => galois_descent_framework.K.rational_matrix_to_real_group (A a q).1.1
  have pair_element : ∀ {θ₁}, EqOn θ₁ θ' (reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' r₀) → K.flat_up_to_order c k θ θ₁ ∧ ∀ a ∈ 𝒜, K.flat_up_to_order c k (rational_hat_eval D a k θ) (rational_hat_eval D a k θ₁) := fun e =>
    ⟨(shift_le_x.congr_pred over_matrix_identity ⟨rfl, rfl, j⟩ (op _) p0 e).2.2, fun a q i => (relation_B_unique over_matrix_identity ((A a q).2.2 i)).2 (iterated_deriv_congr (submonoid_element_is_nonsingular a q)
      (eventuallyEq_of_mem (op _ _ (A a q).2.1).2 fun _ z => (congrFun (e z) i).symm))⟩
  choose t t1 t2 using show ∀ m : ℕ, ∃ θ₁, EqOn θ₁ θ' (reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' r₀) ∧ base_change_data K k θ θ₁ (reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' (l ^ m * r₀)) c.σ from fun m => by
    induction m with
    | zero => exact ⟨θ', eqOn_refl _ _, by rwa [pow_zero, one_mul]⟩
    | succ m ih =>
      obtain ⟨θ₁, a, b⟩ := ih
      obtain ⟨θ₂, u, v⟩ := approximate_function cn over_matrix_identity cast_to_complex minimal_primes_degree_bound rk p_lifts_to_ring mul_e2_eq_self k_leq_R_bound B (n.trans_le (le m)) proper_subgroup_existence one (pair_element a).1
        (fun x q => ⟨(A x q).1, ball_monotone (le m) (A x q).2.1, (pair_element a).2 x q⟩) b
      exact ⟨θ₂, (u.mono (ball_monotone (le m))).trans a, fun x q => v x (matrix_map_subtype _ (le m) (by rwa [← mul_assoc, ← pow_succ']))⟩
  obtain ⟨ψ, e⟩ := lift_concat fun a b => eq_on_intersection_agreement over_matrix_identity minimal_primes_degree_bound (differentiable_inter (op _) (op _)) (by
    have := (mul_e2_eq_self D _ p).2.2.1 _ p (min (l ^ a * r₀) (l ^ b * r₀))
    rw [inter_self] at this
    exact (Set.ext fun y => (and_congr_right' lt_min_iff).trans and_and_left : reindex_family_via_equiv_structure_transfer_via_reindexing D _ _ = reindex_family_via_equiv_structure_transfer_via_reindexing D _ _ ∩ reindex_family_via_equiv_structure_transfer_via_reindexing D _ _) ▸ this)
    (t2 a) (t2 b) ⟨ball_monotone (le a) p0, ball_monotone (le b) p0⟩ fun i =>
      eventuallyEq_of_mem (op _ _ p0).2 fun _ z => congrFun ((t1 a z).trans (t1 b z).symm) i
  obtain ⟨C, hC⟩ := (k_leq_R_bound D _ p 0).2.2.2.2.2
  have ex : ∀ y ∈ D.X, ∃ m : ℕ, l ^ m ≤ (|C| / r₀ + 1) * (1 + ‖y‖) ^ 2 ∧ y ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' (l ^ (m + 1) * r₀) := fun y q => by
    have a : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))
    refine (exists_nat_pow_near (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) a) l1).imp
      fun m z => ⟨z.1, ball_monotone (le_trans ?_ (mul_le_mul_of_nonneg_right z.2.le height_zero_real.le)) (hC y q).1⟩
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ height_zero_real.ne']
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
  have ok : base_change_data K k θ ψ D.X c.σ := fun y q => (ex y q).elim fun m z => (t2 _ y z.2).imp fun d u => shift_le_x.congr_pred over_matrix_identity u (op _) z.2 (e _)
  have e0 : EqOn ψ θ' (reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' r₀) := ((e 0).mono (ball_monotone (le 0))).trans (t1 0)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ a ∈ 𝒜, ∀ i, ∀ x ∈ D.X, ‖ψ (map_to_real_x a *ᵥ x) i‖ ≤ E * (1 + ‖ψ x‖) := by
    refine (((eventually_all_finite proper_subgroup_existence).2 fun a q => eventually_all.2 fun i => ?_ : ∀ᶠ E : ℝ in atTop, _)).exists
    have real_span_lie := path_bound_pair rk K B dvd_rfl (module_finite_bound cn B i) (A a q).1
    obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := lift p_lifts_to_ring B (fun _ : Unit => k) _ D_DX (mul_e2_eq_self D _ p).2.1 ok p (pair_element e0).1 fun _ => ⟨dvd_rfl, real_span_lie⟩
    have := (minimal_primes_degree_bound D _).2.2 _ _ D_DX isPreconnected_connectedComponentIn (fun y z => ⟨(alg_hom_def y z).elim fun d u => u.1.2.1 ▸ jet_implies over_matrix_identity (u.2 ()),
      (ok _ ((submonoid_element_is_nonsingular a q).2 y z)).elim fun d u => group_action_jet_smoothness cn over_matrix_identity cast_to_complex (submonoid_element_is_nonsingular a q) z u.2.1 (u.2.2 i)⟩) _ p ((relation_B_unique over_matrix_identity (eval_alg_hom ())).1 ((pair_element e0).2 a q i))
    obtain ⟨F, f_i_nonzero, hF⟩ := int (K := K) (j := 1) over_matrix_identity rk B (by rw [mul_one]; exact real_span_lie) c.σ
    obtain ⟨G, hG⟩ := bounded_on_domain cn ((map_to_real_x a).map ofReal)
    refine (eventually_ge_atTop (F * G ^ k)).mono fun E u x z => le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
    obtain ⟨d, d1, d2⟩ := alg_hom_def x z
    have v := hF x d _ _ d1 (by rw [mul_one]; exact d2 ())
    rw [this z, fiber_set_bounded_dependence_structure, norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero k (galois_descent_framework.K.cocycle_property cn (submonoid_element_is_nonsingular a q) z).1)), pow_one, norm_pow] at v
    rw [mul_right_comm]
    exact v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x z) k) (by positivity))
  obtain ⟨T, c1, c2, abs_le_one_cases⟩ := (k_leq_R_bound D _ p r₀).2.2.2.1 _ (lt_add_one r₀)
  obtain ⟨F, hF⟩ := c1.exists_bound_of_continuousOn (f := ψ) (continuousOn_pi.2 fun i y z =>
    ((minimal_primes_degree_bound D _).2.1 y (abs_le_one_cases z).1 (ok.jet_implies over_matrix_identity i y (abs_le_one_cases z).1)).1.mono fun _ z => (abs_le_one_cases z).1)
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (1 + |E|) l1
  have to_onnf_abbrev : ∀ m : ℕ, ∀ y ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' (l ^ m * r₀), 1 + ‖ψ y‖ ≤ (1 + |F|) * (l ^ m) ^ u := fun m => by
    induction m with
    | zero => exact fun y z => by simpa using (hF y (c2 (by simpa using z))).trans (le_abs_self F)
    | succ m ih =>
      intro y z
      obtain ⟨a, q, x, v, rfl⟩ := mem_iUnion₂.1 (matrix_map_subtype _ (le m) (by rwa [← mul_assoc, ← pow_succ']))
      have := (pi_norm_le_iff_of_nonneg (x := ψ (map_to_real_x a *ᵥ x)) (by positivity)).2 fun i => (hE a q i x v.1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity))
      rw [pow_succ, mul_pow, ← mul_assoc]
      exact le_trans (by nlinarith [norm_nonneg (ψ x)]) (mul_le_mul (ih x v) hu.le (by positivity) (by positivity))
  refine ⟨ψ, e0, fun i => ⟨(minimal_primes_degree_bound D _).1.2 (ok.jet_implies over_matrix_identity i), (1 + |F|) * ((|C| / r₀ + 1) * l) ^ u, 2 * u, fun y q => ?_⟩, ok⟩
  obtain ⟨m, a, b⟩ := ex y q
  refine ((norm_le_pi_norm (ψ y) i).trans (le_add_of_nonneg_left zero_le_one)).trans ((to_onnf_abbrev _ y b).trans ?_)
  rw [mul_assoc, pow_mul, ← mul_pow, mul_right_comm, pow_succ]
  gcongr

end almost_complex_lattice_automorphic.galois_descent_framework.jet_smoothness_height_bounds
