import Proofs.manifold_chart_structure
import Proofs.complex_smooth_fderiv

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open Filter Topology Complex MeasureTheory
open scoped ContDiff

theorem extended_hypotheses_imply_top_form_integral : extended_hypotheses_spectral_sl2_analytic_3 → top_form_integral := by
  intro C n V _ _ _ G Z K Ω sym_implies
  have ev : ∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → ∀ y ∈ c.target, G.rep (fun x => Ω x • G.top) c =ᶠ[𝓝 y] fun z => pullback_scalar_scaled Ω c z • G.top :=
    fun c h y m => (c.open_target.eventually_mem m).mono fun z q => ((C.ring_hom_valuation_descend n V G Z).2.2.1 c h z q).2.2.2.2.2.2.2.2 Ω
  have sum_is_type_fn : locally_smooth_on_charts (G.rep fun x => Ω x • G.top) := (C.D2 n V G Z).2.1 _ fun x => by
    obtain ⟨c, h, m, a⟩ := sym_implies x
    obtain ⟨O, hO, nhds_eventually, h_aeval_in_o_2⟩ := eventually_nhds_iff.1 a
    exact ⟨c, ((C.D1 n Z).1 c h).1, m, complex_real_smoothness_bridge.card_ge_three_bound ((C.e_two_arg_function _ _ _ O nhds_eventually fun z q => (hO z q).differentiableWithinAt).contDiffAt (nhds_eventually.mem_nhds h_aeval_in_o_2))
      (ev c h _ (c.map_source m))⟩
  have op := C.operator_lift_algebra n V G Z K
  have e1 : K.ι (K.top Ω) = fun x => Ω x • G.top := op.2.2.1 _ sum_is_type_fn
  have loc : ∀ x : Z.M, G.a_evaluation (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 ∧
      G.b_evaluation (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 := fun x => by
    have h := ((C.complex_smooth_fderiv_properties n Z _ _ x (Z.c_prime_is_valid x) (Z.c_prime_is_valid x) (mem_chart_source _ x) (mem_chart_source _ x)).2.2.1 Ω sym_implies).self_of_nhds
    have e := ev _ (Z.c_prime_is_valid x) _ (mem_chart_target _ x)
    refine ⟨Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_⟩
    · rw [primrec_list_int_get, complex_real_smoothness_bridge.fderiv_comp_T_n h e, complex_real_smoothness_bridge.fderiv_comp_T_n h e, smul_smul, ← sub_smul, smul_smul, map_smul, ((C.field_torsion_bound n V G).2.2.2.2.2.2.2.2.2.2.1 j).1, smul_zero]
    · rw [power_basis_from_adjoin, complex_real_smoothness_bridge.approximation_from_matrix_structure_homogeneous_approximation_4 h e, smul_zero, map_zero]
  have zero_label := fun x => (C.form_preservation_diophantine n V G _ (Z.pos x)).2.2.2.2.2.2.1
  refine ⟨e1, K.inj ?_, K.inj ?_, K.inj (funext fun x => ?_), complex_real_smoothness_bridge.hermitian_norm ((K.inner _ _).trans (integral_congr_ae (.of_forall fun x => ?_)))⟩
  · rw [K.d_eq, e1, map_zero]
    exact funext fun x => (congrArg₂ (· + ·) (loc x).1 (loc x).2).trans (add_zero _)
  · rw [map_zero]
    refine funext fun x => ((C.D2 n V G Z).1 _ x).1.symm.trans ((op.2.2.2.2.2.2.2.2 _ _ (Z.c_prime_is_valid x) _ (mem_chart_target _ x)).1.trans ?_)
    rw [e1]
    exact (loc x).2
  · refine (op.2.2.2.2.2.1 _ x).trans ?_
    rw [map_smul K.ι, e1]
    exact (map_smul _ _ _).trans ((congrArg (Ω x • ·) (zero_label x)).trans (smul_comm _ _ _))
  · obtain ⟨ρ, hρ⟩ := complex_real_smoothness_bridge.sq_2 V
    have s := ((C.A1 _ n (G.T (Z.g x))).2.2.2 V ρ 0 G.top (Nat.zero_le _) (by rw [hρ, zero_label x]; simp [pair_index_to_nat])).2
    rw [hρ, pow_zero, one_smul] at s
    have s' : G.σ (Z.g x) (Ω x • G.top) = Ω x • G.top := (map_smul _ _ _).trans (congrArg (Ω x • ·) s)
    rw [e1]
    exact (congrArg₂ (fun a b => G.q (Ω x • G.top) a / b) s' ((C.germ_at_zero n).2.1 _ (Z.pos x)).2.1).trans (complex_real_smoothness_bridge.c_smul_formula G.q G.q_top_top_eq_one _ _)

end ideal_saturation_main_theorems.spectral_sl2_analytic
