import Proofs.bordered_det_interpolation
import Proofs.lie_norm_main_result
import Proofs.is_relation_transfer
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.jacobian_chart_auxiliary
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L W matrix_determinant_diophantine_approximation.A
open group_action_analytic_solution (chart_data_structure domain_topology_conditions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up proj_second_component image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V analytic_on_chart_iff symplectic_family_condition membership_preserved_on_X)
open matrix_determinant_diophantine_approximation (real_part_of_2i_mu)
open Z.ultraproduct_germs_and_hyperfilter (congruence_element_maps_to_group)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) {e : ℕ}
theorem apply_group_element_at_index (h : e = derivation_as_end D) {b : Fin e → vec_2 D.n ℂ} (i : LinearIndependent ℂ b) (p : ∀ k, D.pm D.y₀ *ᵥ b k = b k) :
    ∃ T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ, ∀ v, c.B *ᵥ T v = ∑ k, v k • b k := by
  choose w hw using fun k => group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c lie_algebra_property_instance lie_instance (b k)
  have h_pow_le_mul : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ k, v k • b k := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, p]
  exact ⟨(LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' q =>
    i.fintypeLinearCombination_injective (((h_pow_le_mul v).symm.trans (congrArg _ q)).trans (h_pow_le_mul v'))) (by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, h, lie_algebra_main.lie_def_norm_eq lie_algebra_property_instance lie_instance c])).toContinuousLinearEquiv, h_pow_le_mul⟩
theorem directional_derivative_via_chart_jacobian_chart_auxiliary {f : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ} (m : y ∈ D.X) {F : (Fin c.N → ℂ) →L[ℂ] ℂ}
    (d : HasFDerivAt (fun v => f (c.pt v)) F (c.cd y)) (w : Fin c.N → ℂ) : prime_span_is_prime D (c.B *ᵥ w) f y = F w := by
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  have l : HasDerivAt (fun s : ℂ => c.cd y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (c.cd y)
  refine ((d.comp_hasDerivAt_of_eq 0 l (by simp)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [l.continuousAt.eventually (c.op.1.eventually_mem (by simpa using (c.bij.2 y m).1))] with s hs
  refine congrArg f ?_
  rw [← (c.bij.2 y m).2.2, ← mulVec_smul, ← mulVec_add, ← group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c hs]
  exact inj.leftInvOn_invFunOn (c.bij.1 _ hs).1
theorem mem_open_map_mul {O : Set (Fin e → ℂ)} (o : IsOpen O) (S T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ) {p : (Fin e → ℂ) → vec_2 D.n ℝ}
    (h : ∀ v ∈ O, p v ∈ D.X ∧ c.cd (p v) = T v) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ t, uniformly_expressible_family D t → ∀ v ∈ O, ∃ A : (Fin e → ℂ) →L[ℂ] Fin e → ℂ,
      HasFDerivAt (fun v => S.symm (c.cd (t *ᵥ p v))) A v ∧ real_part_of_2i_mu D t (p v) * A.det = κ := by
  have q : ∀ v ∈ O, T v ∈ c.Ω ∧ c.pt (T v) = p v := fun v m =>
    (h v m).2 ▸ ⟨(c.bij.2 _ (h v m).1).1, (c.bij.2 _ (h v m).1).2.1⟩
  refine ⟨_, (T.trans S.symm).toLinearEquiv.isUnit_det'.ne_zero, fun t g v m => ?_⟩
  have j := Z.ultraproduct_germs_and_hyperfilter.jacobian_determinant_equals_one c g (q v m).1
  have d := (Z.ultraproduct_germs_and_hyperfilter.analytic_at_composed_map_local_invertibility_and_analytic_estimates c g (q v m).1).differentiableAt.hasFDerivAt
  generalize fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) (T v) = F at j d
  refine ⟨_, (S.symm.hasFDerivAt.comp v (d.comp v T.hasFDerivAt)).congr_of_eventuallyEq
    ((o.eventually_mem m).mono fun x hx => by simp only [Function.comp, (q x hx).2]), ?_⟩
  rw [LinearMap.det_toMatrix', (q v m).2, ← LinearMap.det_conj _ T.symm.toLinearEquiv] at j
  rw [← mul_one (LinearMap.det _), ← j, mul_left_comm, ← LinearMap.det_comp]
  exact congrArg (_ * LinearMap.det ·) (LinearMap.ext fun x => by simp)
theorem unit_norm_lift {γ : gl_int D.n} (r : uniformly_expressible_family D (gl_int_to_matrix_R ℝ γ)) (r' : uniformly_expressible_family D (gl_int_to_matrix_R ℝ γ⁻¹)) : preserves_structure D.L D.y₀ γ := by
  have mp : ∀ y : vec_2 D.n ℤ, (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ y) = ad D.L ℝ fun i => y i := fun y => by
    ext p q
    simp only [RingHom.mapMatrix_apply, eq_intCast, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_id]
  refine ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_,
    Set.Subset.antisymm (Set.image_subset_iff.2 r.2) fun y m => ⟨_, r'.2 y m, ?_⟩⟩
  · change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _
    rw [map_mul, map_mul, mp, mp]
    exact (r.1.2 _).trans (congrArg (ad D.L ℝ · * _) (funext fun i => ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm))
  · rw [multiplicative_action_instance, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]
end

theorem auxiliary_result_jacobian_chart_auxiliary_2 (cn : image_density_property) (matrix_entry_bound_conjTranspose : domain_topology_conditions) : jacobian_determinant_bound_smoothness_elimination_density := fun D β hβ => by
  obtain ⟨cd, k⟩ := K.ex (lie_algebra_main.lie_main_result lie_algebra_property_instance lie_instance matrix_entry_bound_conjTranspose) hβ
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨T, hT⟩ := apply_group_element_at_index c rfl hβ.1 hβ.2
  obtain ⟨κ, kappa_witness, hk⟩ := mem_open_map_mul c k.op T T (p := scaled_y0 D β) fun v m => ⟨(k.mem v m).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (k.mem v m).1).2.2, ← k.co _ (k.mem v m).1, (k.mem v m).2])⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (T.symm.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1)
  have := FiniteDimensional.proper ℂ ((Fin (derivation_as_end D) → ℂ) →L[ℂ] Fin (derivation_as_end D) → ℂ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin (derivation_as_end D) → ℂ) →L[ℂ] Fin (derivation_as_end D) → ℂ) (R / 1)).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨(C / ‖κ‖) ^ 2, fun φ d m => ?_⟩
  have z : (0 : Fin (derivation_as_end D) → ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  obtain ⟨g, g', -, r, e, y⟩ := Z.ultraproduct_germs_and_hyperfilter.exists_inverse_pair_acting_on_y0 (k.mem _ (m z)).1
  have w := fun u hu => Set.mem_image_of_mem T.symm (c.bij.2 _ (r.2 _ (k.mem _ (@m u hu)).1)).1
  have s := Complex.norm_fderiv_le_div_of_mapsTo_ball (f := (fun v => T.symm (c.cd (g' *ᵥ scaled_y0 D β v))) ∘ φ) (R₂ := R)
    (fun u hu => let ⟨_, a, _⟩ := hk g' r _ (m hu); a.differentiableAt.comp_differentiableWithinAt u (d u hu))
    (fun u hu => hR (w u hu) (w 0 z)) one_pos
  obtain ⟨A, a, j⟩ := hk g' r _ (m z)
  rw [(a.comp 0 (d.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).hasFDerivAt).fderiv] at s
  have q := jacobian_norm_measure_invariance r (k.mem _ (m z)).1
  rw [show g' *ᵥ scaled_y0 D β (φ 0) = D.y₀ by rw [← y, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec], matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up, bilinear_form_basepoint_one cn zero_mem_V, norm_one,
    mul_one] at q
  rw [← q, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 kappa_witness), ← j, norm_mul, mul_left_comm, mul_comm, ← norm_mul, mul_comm _ A.det]
  exact mul_le_mul_of_nonneg_right ((congrArg norm (LinearMap.det_comp _ _).symm).trans_le (hC _ (mem_closedBall_zero_iff.2 s)))
    (norm_nonneg _)

theorem matrix_conjugate {n N M : ℕ} {L L' : structure_alt_jac n} {g g' : sq_matrix n ℝ} (i : Is L' L g g') {A γ : sq_matrix n ℤ} (a : A.map (↑) = (N : ℤ) • g)
    (h : congruent_mod_n (M * N ^ 2 * (transpose_relation L' ℤ).det.natAbs) γ 1) : ∃ Z : sq_matrix n ℤ, congruent_mod_n M Z 1 ∧ Z.map (↑) * g = g * γ.map (↑) := by
  choose E hE using fun p q => show (M * N ^ 2 * (transpose_relation L' ℤ).det : ℤ) ∣ (γ - 1) p q from
    Dvd.dvd.trans (by push_cast; exact mul_dvd_mul_left _ (self_dvd_abs _)) (h p q)
  let φ : sq_matrix n ℤ →+* sq_matrix n ℝ := (Int.castRingHom ℝ).mapMatrix
  have k : ∀ L : structure_alt_jac n, φ (transpose_relation L ℤ) = transpose_relation L ℝ := fun _ => rfl
  have a1 : φ A = (N : ℤ) • g := a
  have a2 : φ Aᵀ = (N : ℤ) • gᵀ := congrArg transpose a
  have t : φ (adjugate (transpose_relation L' ℤ) * (Aᵀ * transpose_relation L ℤ)) * g = ((N : ℤ) * (transpose_relation L' ℤ).det) • 1 := by
    rw [map_mul, map_mul, a2, k, mul_assoc, smul_mul_assoc, smul_mul_assoc, i.transpose_relation, ← k, mul_smul_comm, ← map_mul, adjugate_mul,
      map_zsmul, map_one, smul_smul]
  refine ⟨1 + (M : ℤ) • (A * of E * (adjugate (transpose_relation L' ℤ) * (Aᵀ * transpose_relation L ℤ))), fun p q => ⟨_, by rw [add_sub_cancel_left]; rfl⟩, ?_⟩
  change φ _ * g = g * φ γ
  rw [eq_add_of_sub_eq' (Matrix.ext hE : γ - 1 = (_ : ℤ) • of E), map_add, map_add, map_zsmul, map_zsmul, map_mul, map_mul, map_one, add_mul,
    mul_add, smul_mul_assoc, mul_assoc, t, a1]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  congr 2
  ring

theorem integrality_transfer_through_injective_map {u j s j' s' d κ : ℂ} (a : u * j * s = 1) (b : u * j' * s' = 1) (c : j' * d = κ) : d * j * s = κ * s' := by
  linear_combination d * j' * s' * a - d * j * s * b + s' * c

theorem twisted_discriminant (cn : image_density_property) (matrix_entry_bound_conjTranspose : domain_topology_conditions) : transfer_data_property := by
  intro D D' α N β β' hα den _ hβ hβ'
  have h2 := hom_equivariance_of_ad hα.2.2
  have u := (equiv_implies_bijective_and_image_containment hα).1.2
  have b : ∀ y ∈ D'.X, map_to_real_x α *ᵥ y ∈ D.X := hα.2.2.2
  obtain ⟨A₀, a0⟩ : ∃ A : Matrix _ _ ℤ, A.map Int.cast = (N : ℤ) • map_to_real_x α := by
    choose q hq using den
    refine ⟨of fun i k => q i k * (α i k).num, Matrix.ext fun i k => ?_⟩
    change (((q i k : ℤ) * (α i k).num : ℤ) : ℝ) = (N : ℤ) • (α i k : ℝ)
    rw [hq i k, zsmul_eq_mul]
    exact_mod_cast (by rw [← Rat.mul_den_eq_num]; ring : (q i k * (α i k).num : ℚ) = (α i k).den * q i k * α i k)
  rw [show integrality_conditions_main α = fun x => map_to_real_x α *ᵥ x from rfl]
  generalize map_to_real_x α = g at h2 u b a0
  obtain ⟨cd, k⟩ := K.ex (lie_algebra_main.lie_main_result lie_algebra_property_instance lie_instance matrix_entry_bound_conjTranspose) hβ'
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have T := transpose_2 cn matrix_entry_bound_conjTranspose D' D g
  have m0 : D'.y₀ ∈ D'.X := zero_mem_V
  obtain ⟨⟨n, L, a, m⟩, n', L', a', m'⟩ := D, D'
  obtain ⟨-, rfl : n' = n, -⟩ := hα
  replace u := mulVec_surjective_iff_isUnit.1 u
  have i : Is L' L g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u), h2⟩
  obtain ⟨commutator_maps_B_to_L, -, -, hl, j, -, ideal_map_preservation, over_matrix_identity, b_jacobi_identity⟩ := T ⟨(rank_of_isUnit g u).trans (Fintype.card_fin _), rfl, h2, b _ m0⟩
  obtain ⟨h₀, G, G', r, s, e, eg⟩ := i.M_of (m' := m) (b _ m0)
  have h : derivation_as_end ⟨n', L', a', m'⟩ = derivation_as_end ⟨n', L, a, m⟩ := show (ad L' ℝ a').rank / 2 = (ad L ℝ a).rank / 2 by
    rw [e, s.ad, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse s.e),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse s.e)]
  have mG : ∀ x ∈ affine_set L' a', G *ᵥ x ∈ affine_set L a := fun x => s.affine_set (by rw [← e]; exact mem_connectedComponentIn m) m'
  have H_satisfies_conditions : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  obtain ⟨S, hS⟩ := apply_group_element_at_index c h (hβ.1.comp _ (Fin.cast_injective h)) fun _ => hβ.2 _
  obtain ⟨T, hT⟩ := apply_group_element_at_index c h (b := fun k => G.map ofReal *ᵥ β' k) (hβ'.1.map' (G.map ofReal).mulVecLin (LinearMap.ker_eq_bot.2
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse s.e_map_i_idempotent))))) fun k =>
      (congrArg (data_bundle_almost_complex_lattice_automorphic.pm ⟨n', L, a, m⟩ · *ᵥ _) e).trans (by rw [s.pm (m := m'), s.conjugation_mul_vec_commute, hβ'.2])
  obtain ⟨κ, kappa_witness, hk⟩ := mem_open_map_mul c k.op S T (p := fun v => G *ᵥ scaled_y0 _ β' v) fun v o => ⟨mG _ (k.mem v o).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (mG _ (k.mem v o).1)).2.2]
    have := s.co (m := m') (m' := m) a' (scaled_y0 _ β' v)
    rw [← e] at this
    refine this.trans ?_
    rw [← k.co _ (k.mem v o).1, (k.mem v o).2, mulVec_sum]
    simp only [mulVec_smul])⟩
  choose! A hA alg_hom_to_integral_closure using hk h₀ r
  obtain ⟨κ', h_kappa_witness, corrected_q_module_map⟩ : ∃ κ' : ℂ, κ' ≠ 0 ∧ ∀ y ∈ affine_set L' a', (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ.det * j y = κ' := by
    have p1 := fun y hy => ((over_matrix_identity y hy).2 _ m0).trans (bilinear_form_basepoint_one cn hy)
    have p2 := fun y hy => (jacobian_cocycle_identity r (mG y hy) zero_mem_V).trans (bilinear_form_basepoint_one cn (mG y hy))
    have s1 := right_ne_zero_of_mul_eq_one (p1 _ m0)
    refine ⟨_, div_ne_zero (mul_ne_zero kappa_witness (right_ne_zero_of_mul_eq_one (p2 _ m0))) s1, fun y hy => eq_div_of_mul_eq s1 ?_⟩
    have q_bracket_bound := p1 y hy
    have pm_identity := p2 y hy
    have ev_negation_identity := alg_hom_to_integral_closure _ (k.inv y hy).1
    rw [H_satisfies_conditions, H_satisfies_conditions y, ← e] at q_bracket_bound
    rw [(k.inv y hy).2, ContinuousLinearMap.det] at ev_negation_identity
    rw [det_transpose, LinearMap.det_toMatrix']
    exact integrality_transfer_through_injective_map q_bracket_bound pm_identity ev_negation_identity
  have ring_int_embedding := fun y hy => right_ne_zero_of_mul (corrected_q_module_map y hy ▸ h_kappa_witness :)
  have product_height := membership_preserved_on_X ((symplectic_family_condition _).smul_mem ideal_map_preservation κ') fun y hy => (eq_mul_inv_iff_mul_eq₀ (ring_int_embedding y hy)).2 (corrected_q_module_map y hy)
  refine ⟨commutator_maps_B_to_L.surjOn, h, fun y => (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ, fun y hy => left_ne_zero_of_mul (corrected_q_module_map y hy ▸ h_kappa_witness :),
    product_height.1, fun f hf => ⟨(hl f).1 hf, fun y hy p => ?_⟩, fun M w f hf => ⟨(symplectic_family_condition _).mul_mem ((symplectic_family_condition _).pow_mem product_height w) ?_, fun γ hγ y hy => ?_⟩⟩
  · have d := (((analytic_on_chart_iff c).1 hf).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ (b y hy)).1)).hasFDerivAt
    generalize fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y)) = F at d
    have q := (HasFDerivAt.comp (cd y) (g := fun v => f (c.pt v)) (by
      rw [Function.comp, S.apply_symm_apply, (k.inv y hy).2, ← H_satisfies_conditions]; exact d)
        (S.hasFDerivAt.comp _ (hA _ (k.inv y hy).1))).congr_of_eventuallyEq (f₁ := fun v => f (g *ᵥ scaled_y0 _ β' v))
          ((k.op.eventually_mem (k.inv y hy).1).mono fun v o => by
            simp only [Function.comp, S.apply_symm_apply, ← H_satisfies_conditions, (c.bij.2 _ (b _ (k.mem v o).1)).2.1])
    rw [k.finite_dimensional_join ((hl f).1 hf) hy, q.fderiv]
    change F (S (A (cd y) (Pi.single p 1))) = _
    rw [pi_eq_sum_univ' (A (cd y) _), map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, ← directional_derivative_via_chart_jacobian_chart_auxiliary c (b y hy) d, hS]
    simp [Pi.single_apply, ite_smul]
  · obtain ⟨o, C, l, t⟩ := hf.1
    obtain ⟨B, p, v⟩ := g.mulVecLin.toContinuousLinearMap.bound
    refine ⟨(hl f).1 o, |C| * (1 + B) ^ l, l, fun y hy => (t _ (b y hy)).trans ?_⟩
    have : ‖g *ᵥ y‖ ≤ B * ‖y‖ := v y
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) l) (by positivity) (abs_nonneg C)
  obtain ⟨a1, c1⟩ := ((field_property_instance _ _).1 γ).1 hγ
  obtain ⟨a2, c2⟩ := ((field_property_instance _ _).1 _).1 (inv_mem hγ)
  obtain ⟨Z, z0, integer_matrix_one⟩ := matrix_conjugate i a0 c1
  obtain ⟨Z', -, total_scale⟩ := matrix_conjugate i a0 c2
  have twist_unit : Z * Z' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (u.mul_right_cancel (by
    change (Int.castRingHom ℝ).mapMatrix _ * g = (Int.castRingHom ℝ).mapMatrix _ * g
    rw [map_mul, map_one, mul_assoc]
    exact (congrArg _ total_scale).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) integer_matrix_one).trans (by
      rw [mul_assoc, (gl_int_to_matrix_R_inv γ).1, mul_one, one_mul])))))
  have r1 := (b_jacobi_identity _ _ integer_matrix_one).1.2 (congruence_element_maps_to_group a1)
  have t := hf.2 ⟨Z, Z', twist_unit, mul_eq_one_comm.1 twist_unit⟩ (((field_property_instance _ _).1 _).2 ⟨unit_norm_lift r1 ((b_jacobi_identity _ _ total_scale).1.2 (congruence_element_maps_to_group a2)), z0⟩) _ (b y hy)
  have v := (b_jacobi_identity _ _ integer_matrix_one).2.2 r1 y hy
  have o : ∀ Y : sq_matrix n' ℤ, (Y.map ((↑) : ℤ → ℝ)).map ofReal = Y.map (↑) := fun Y => Matrix.ext fun _ _ => ofReal_intCast _
  rw [real_part_of_2i_mu, real_part_of_2i_mu, o, o] at v
  rw [multiplicative_action_instance, mulVec_mulVec, integer_matrix_one, ← mulVec_mulVec] at t
  have d1 := corrected_q_module_map _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset a1 hy)
  refine (congrArg _ t).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  refine congrArg (· ^ w * _) (mul_right_cancel₀ (ring_int_embedding y hy) ?_)
  rw [mul_assoc, v, mul_assoc, corrected_q_module_map y hy, ← mul_assoc, mul_comm]
  exact congrArg _ d1

end almost_complex_lattice_automorphic.smoothness_elimination_density.jacobian_chart_auxiliary
