import Proofs.analytic_chart_group_action
import Proofs.kronecker_det_analytic_bounds
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.pullback_fixed_point_lattice
open Matrix Complex almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.group_action_analytic_solution almost_complex_lattice_automorphic.group_action_analytic_solution.units_subgroup almost_complex_lattice_automorphic.L Kronecker
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (beta_representation_prop derivation_integrality matrix_fderiv matrix_chain_rule)

def pull {g g₀ : main_structure_unitary_approximation_setup} {p : Type} [Fintype p] [DecidableEq p] (R : represented_structure g₀ p) (π : multiplicative_submultiplicative g →* multiplicative_submultiplicative g₀) (f : upper_triangle_function g → upper_triangle_function g₀)
    (a : AnalyticOnNhd ℂ f g.X) (m : ∀ v ∈ g.X, f v ∈ g₀.X ∧ ∀ γ, f (extend_action γ v) = extend_action (π γ) (f v)) : represented_structure g p where
  ρ := R.ρ.comp π
  K v := R.K (f v)
  H v := R.H (f v)
  analytic := ⟨fun i j v h => (R.analytic.1 i j _ (m v h).1).comp (a v h).restrictScalars,
    fun i j v h => (R.analytic.2 i j _ (m v h).1).comp (a v h).restrictScalars⟩
  pos v h := ⟨(R.pos _ (m v h).1).1, fun w => by
    have h3 := (a v h).differentiableAt
    rw [matrix_chain_rule (fun i j => (R.analytic.2 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ),
      matrix_chain_rule (fun i j => (R.analytic.1 i j _ (m v h).1).differentiableAt) (h3.restrictScalars ℝ), (R.pos _ (m v h).1).2,
      h3.fderiv_restrictScalars ℝ]
    exact congrArg (fun z => _ * matrix_fderiv ℝ R.K _ z) ((fderiv ℂ f v).map_smul I w).symm⟩
  inv γ v h := by rw [(m v h).2]; exact R.inv (π γ) _ (m v h).1
  grow_function β h h' := R.grow_function (f ∘ β) (a.comp h h') fun _ hu => (m _ (h' hu)).1

theorem pt_continuous_and_height_bound (chart_data_nonempty : domain_topology_conditions) (specialized_chart_implication : pair_transition_existence) {D : data_bundle_almost_complex_lattice_automorphic} {g : main_structure_unitary_approximation_setup} (R : e7_structure D g) (j : Bool) : ContinuousOn (R.pt j) g.X ∧
    ∃ H : represented_structure g (Fin D.n), (∀ γ, H.ρ γ = (R.ρ j γ).1.1) ∧ ∀ v ∈ g.X, H.K v = (2 : ℝ) • ad D.L ℝ (R.pt j v) := by
  obtain ⟨c, hc⟩ := chart_data_nonempty D
  obtain ⟨a, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, to_transfer_data, h₁, h₂⟩ := hc 3
  obtain ⟨H, r1, r2⟩ := specialized_chart_implication D c 3 a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ to_transfer_data
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have b := fun v h => c.bij.2 _ (R.mem j v h).1
  have analytic : AnalyticOnNhd ℂ (fun v => c.cd (R.pt j v)) g.X := AnalyticOnNhd.congr g.op
    (fun v h => ((LinearMap.toContinuousLinearMap l).analyticAt _).comp (R.analytic j v h)) fun v h =>
      (congrArg l (b v h).2.2.symm).trans (LinearMap.congr_fun hl _)
  exact ⟨(c.analytic.1.continuousOn.comp analytic.continuousOn fun v h => (b v h).1).congr fun v h => (b v h).2.1.symm,
    pull H (R.ρ j) _ analytic fun v h => ⟨(b v h).1, fun γ => ((if_pos (b v h).1).trans ((to_transfer_data.1 _ _).1.trans (by
      rw [(b v h).2.1, (R.mem j v h).2]))).symm⟩, fun γ => r1 _, fun v h => (r2 _).trans (by rw [(b v h).2.1])⟩

variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem lift_matrix_invariance {φ : Module.End ℝ (sq_matrix D.n ℝ)} {Λ : Set (sq_matrix D.n ℤ)} (h : ∀ y ∈ Λ, φ (int_to_real_matrix y) ∈ span_of_integer_set Λ) : Stab φ Λ :=
  fun _ m => (Submodule.span_le (p := (span_of_integer_set Λ).comap φ)).2 (Set.image_subset_iff.2 h) m
theorem action_via_norm (γ : gl_int D.n) (y : vec_2 D.n ℝ) : map_to_real_x (int_vec_to_rat γ) *ᵥ y = multiplicative_action_instance γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem adic_contractive_fixed_point (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (c2 : F.main_rank_bound) {B : Set (vec_2 D.n ℝ)} {U : nat_le_mul_class D.n}
    (n : B.Nonempty) (h : ∀ y ∈ B, D.compatible_tau_lie U y ∧ B ⊆ D.shifted_set U y) :
    ∃ Z, (∀ y ∈ B, y - Z ∈ real_span_lie U) ∧ ∀ γ ∈ D.tag_of 3, multiplicative_action_instance γ '' B = B → multiplicative_action_instance γ Z = Z := by
  obtain ⟨y, m⟩ := n
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ : ∃ W, IsLeast {V | ∀ y ∈ B, D.compatible_tau_lie V y ∧ B ⊆ D.shifted_set V y} W :=
    ⟨sInf _, fun z k => ⟨⟨(h z k).1.1, sub_sInf fun V a => (a z k).1.2.1, fun x b => mem_real_span_sInf.2 fun V a =>
      (a z k).1.2.2 x (sInf_le a b)⟩, fun x b => ⟨(h x b).1.1, mem_real_span_sInf.2 fun V a => ((a z k).2 b).2⟩⟩,
      fun _ => sInf_le⟩
  obtain ⟨V, v1, v2, v3⟩ := (field_descent_valuation_3 D W y).1 (w_of_EE_identity y m).1
  obtain ⟨a, a1, a2⟩ := (le_H_plus_one_times_pi D V y v2.1).2.2.1
  refine ⟨y - a, fun z k => ?_, fun γ g e => ?_⟩
  · rw [← sub_add]
    exact add_mem ((h y m).2 k).2 (real_span_mono.2 (v1.trans (w_of_WEx_identity h)) a1)
  have k := fun z b => action_preserves_subspace_and_rank D D _ W z ((lv D 3).2 γ (((lv D 3).1 γ).1 g).1) (w_of_EE_identity z b).1
  simp only [show (map_to_real_x (int_vec_to_rat γ)).mulVec = multiplicative_action_instance γ from funext (action_via_norm γ)] at k
  have q := Submodule.eq_of_le_of_finrank_le (w_of_WEx_identity (a := W.map (int_vec_to_rat γ).mulVecLin) fun z b => by
    obtain ⟨z', b', rfl⟩ := e.ge b
    exact ⟨(k z' b').1, e.ge.trans ((Set.image_mono (w_of_EE_identity z' b').2).trans (k z' b').2.1.le)⟩) (Submodule.finrank_map_le _ _)
  have f := (c2 D V y γ g v2 (by
    rw [v3, (k y m).2.1, ← q]
    exact Set.ext fun x => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel x (multiplicative_action_instance γ y) y, (real_span_lie W).add_mem_iff_left ((w_of_EE_identity y m).2 (e.le ⟨y, m, rfl⟩)).2])).2
  exact (action_via_norm γ _).symm.trans ((real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x (int_vec_to_rat γ)).mulVecLin .id)).2
    (fun z b => (coe_matrix_vecMul_commute _ z).trans (congrArg int_to_rat_coe (f z b))) a2)

theorem height_bind_le (u1 : beta_representation_prop) (double_submodule_via_product : derivation_integrality) (specialized_chart_implication : pair_transition_existence) : covering_implication := by
  intro lv le_H_plus_one_times_pi field_descent_valuation_3 action_preserves_subspace_and_rank c2 chart_data_nonempty _ key mon D g R d e _ _ h S Γ block_to_move_alt con four
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ p ∈ S, p.2.1 ∈ g.X := fun p m => (block_to_move_alt.mem p m).2 1 (one_mem Γ)
  choose matrix_entry_bound_conjTranspose H r1 r2 using pt_continuous_and_height_bound chart_data_nonempty specialized_chart_implication R
  have action_preserves_C : Continuous (ad D.L ℝ) := (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional
  have mv : ∀ (γ : Γ), ∀ p ∈ S, ∀ j, R.pt j (p.1, fiber_action_on_point γ.1 p.2).2.1 = multiplicative_action_instance (threshold_count R Γ j γ).1 (R.pt j p.2.1) :=
    fun γ p m j => (R.mem j _ (max_bound_bounded_arithmetic_instances_3_2 p m)).2 γ
  refine ⟨fun τ m => ⟨m.2, fun γ => ⟨map_mem_closure (f := fun (τ : Bool → vec_2 D.n ℝ) j => multiplicative_action_instance (threshold_count R Γ j γ).1 (τ j))
    (continuous_pi fun j => continuous_const.matrix_mulVec (continuous_apply j)) m.1 ?_, fun j =>
      (((lv D 3).1 _).1 (threshold_count R Γ j γ).2).1.2.le ⟨_, m.2 j, rfl⟩⟩⟩, (con.isPreconnected.image _ (continuousOn_pi.2 fun j =>
        (matrix_entry_bound_conjTranspose j).comp (continuous_fst.comp continuous_snd).continuousOn max_bound_bounded_arithmetic_instances_3_2)).subset_closure (Set.subset_inter subset_closure
        (Set.image_subset_iff.2 fun p m j => (R.mem j _ (max_bound_bounded_arithmetic_instances_3_2 p m)).1)) Set.inter_subset_left,
    fun j γ => four γ γ.2 j, fun i j Λ inv_apply_2 τ m τ' m' => lift_matrix_invariance fun y k => ?_, ?_⟩
  · rintro _ ⟨p, m, rfl⟩
    exact ⟨_, block_to_move_alt.u_range_countable γ γ.2 p m, funext (mv γ p m)⟩
  · refine (span_of_integer_set Λ).closed_of_finiteDimensional.closure_subset (map_mem_closure₂ (f := fun τ τ' : Bool → vec_2 D.n ℝ =>
      ad D.L ℝ (τ j - τ' j) * int_to_real_matrix y - int_to_real_matrix y * ad D.L ℝ (τ i - τ' i)) (by unfold Function.uncurry; fun_prop) m.1 m'.1 ?_)
    rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
    obtain ⟨R', s1, s2⟩ : ∃ R' : represented_structure g (Fin D.n × Fin D.n), (∀ γ, R'.ρ γ = (H j).ρ γ ⊗ₖ ((H i).ρ γ⁻¹)ᵀ) ∧
        ∀ v, R'.K v = (H j).K v ⊗ₖ (1 : sq_matrix D.n ℝ)ᵀ + (1 : sq_matrix D.n ℝ) ⊗ₖ (-(H i).K v)ᵀ :=
      ⟨kron_id (H j) (dual_rep u1 double_submodule_via_product (H i)), fun γ => rfl, fun v => by rw [transpose_one]; rfl⟩
    have ceil_t_pow := key g d e h S Γ block_to_move_alt con _ R' (Submodule.span ℤ
      ((fun (z : sq_matrix D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)) (fun γ c z t => (Submodule.span_le (p :=
        (Submodule.span ℤ ((fun (z : sq_matrix D.n ℤ) (y : Fin D.n × Fin D.n) => z y.1 y.2) '' Λ)).comap
          (R'.ρ γ).mulVecLin)).2 (by
        rintro _ ⟨z, t, rfl⟩
        refine Submodule.subset_span ⟨_, inv_apply_2 ⟨γ, c⟩ z t, funext fun x => ?_⟩
        rw [mulVecLin_apply, s1, r1, r1, map_inv]
        exact (kronecker_matvec_identity _ _ z x).symm) t) p a q b _ (Submodule.subset_span ⟨y, k, rfl⟩)
    refine ((span_of_integer_set Λ).smul_mem_iff (two_ne_zero' ℝ)).1 (span_lift_to_representations Λ (fun z => z) ?_)
    convert ceil_t_pow using 1
    refine funext fun x => Eq.symm ?_
    show ((R'.K p.2.1 - R'.K q.2.1) *ᵥ fun x : Fin D.n × Fin D.n => int_to_real_matrix y x.1 x.2) x = _
    simp only [s2, sub_mulVec, add_mulVec, Pi.sub_apply, Pi.add_apply, kronecker_matvec_identity, fun j => r2 j _ (max_bound_bounded_arithmetic_instances_3_2 p a),
      fun j => r2 j _ (max_bound_bounded_arithmetic_instances_3_2 q b), ad_subtractive_simultaneous_diagonalization_lie, mul_one, one_mul, mul_neg, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  obtain ⟨U, t1, t2⟩ := mon D g R d e h S Γ false block_to_move_alt con
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := adic_contractive_fixed_point lv le_H_plus_one_times_pi field_descent_valuation_3 action_preserves_subspace_and_rank c2 (con.nonempty.image _) fun y m => (t1 y m).imp_left And.left
  refine ⟨Z, fun γ => total_scale _ (threshold_count R Γ false γ).2 (Set.Subset.antisymm ?_ ?_), fun Λ inv_apply_2 τ m => lift_matrix_invariance fun y k => ?_⟩
  · rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩
    exact ⟨_, block_to_move_alt.u_range_countable γ γ.2 p m, mv γ p m false⟩
  · rintro _ ⟨p, m, rfl⟩
    refine ⟨_, ⟨_, block_to_move_alt.u_range_countable _ γ⁻¹.2 p m, mv γ⁻¹ p m false⟩, ?_⟩
    rw [map_inv, multiplicative_action_instance, multiplicative_action_instance, mulVec_mulVec]
    exact (congrArg (· *ᵥ _) (gl_int_to_matrix_R_inv _).1).trans (one_mulVec _)
  refine (real_span_le_iff (W := (span_of_integer_set Λ).comap ((LinearMap.mulRight ℝ (int_to_real_matrix y) - LinearMap.mulLeft ℝ (int_to_real_matrix y)) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ))).2
    (fun x a => ?_) ((real_span_lie U).closed_of_finiteDimensional.closure_subset (map_mem_closure
      (f := fun τ : Bool → vec_2 D.n ℝ => τ false - Z) (by fun_prop) m.1 ?_))
  · obtain ⟨n, c, γ, g1, g2⟩ := t2 x a
    have q : ∀ M : sq_matrix D.n ℤ, (Rat.castHom ℝ).mapMatrix (M.map Int.cast) = (Int.castRingHom ℝ).mapMatrix M :=
      fun M => Matrix.ext fun _ _ => Rat.cast_intCast _
    have := congrArg (Rat.castHom ℝ).mapMatrix (g2 (y.map Int.cast))
    simp only [map_sub, map_mul, map_sum, map_rat_smul, q] at this
    show ad D.L ℝ (int_to_rat_coe x) * int_to_real_matrix y - int_to_real_matrix y * ad D.L ℝ (int_to_rat_coe x) ∈ span_of_integer_set Λ
    rw [ad_real_commutes_with_coe]
    refine (congrArg (· ∈ span_of_integer_set Λ) this).mpr (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _
      (sub_mem ?_ (Submodule.subset_span ⟨y, k, rfl⟩)))
    obtain ⟨δ, b, e⟩ := g1 i
    rw [← map_mul, ← map_mul, ← e]
    exact Submodule.subset_span ⟨_, inv_apply_2 ⟨δ, b⟩ y k, rfl⟩
  · rintro _ ⟨p, m, rfl⟩
    exact integer_matrix_one _ ⟨p, m, rfl⟩

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.pullback_fixed_point_lattice
