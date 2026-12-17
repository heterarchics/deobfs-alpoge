import Proofs.smooth_chart_pullback

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace approximation_relation_algebraic_closure
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n} {K : cone_data_transcendence_cone_existence G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem mul (h : K.commutes_with_family X a) (h' : K.commutes_with_family Y b) : K.commutes_with_family (X * Y) fun x => a x * b x := fun s x =>
  (h _ x).trans (congrArg (a x) (h' s x))
theorem sub_2 (h : K.commutes_with_family X a) (h' : K.commutes_with_family Y b) : K.commutes_with_family (X - Y) fun x => a x - b x := fun s x => by
  rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, h, h']; rfl
theorem smul (c : ℂ) (h : K.commutes_with_family X a) : K.commutes_with_family (c • X) fun x => c • a x := fun s x => by
  rw [ContinuousLinearMap.smul_apply, map_smul, Pi.smul_apply, h]; rfl
theorem zero_2 : K.commutes_with_family 0 fun _ => 0 := fun s x => by simp
theorem pow (h : K.commutes_with_family X a) (m : ℕ) : K.commutes_with_family (X ^ m) fun x => a x ^ m := by
  induction m with
  | zero => exact fun s x => by simp
  | succ m ih => simpa only [pow_succ] using mul ih h
theorem floor_div_unique (h : K.commutes_with_family X a) (h' : K.commutes_with_family Y b) (e : ∀ x, a x = b x) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => by rw [h, h', e])
theorem nil_list [FiniteDimensional ℂ V] {T : V →L[ℂ] V} (h : IsNilpotent T) : T ^ Module.finrank ℂ V = 0 := by
  obtain ⟨m, hm⟩ := h
  ext v
  have h1 : ∀ k : ℕ, ((T : Module.End ℂ V) ^ k) v = (T ^ k) v := fun k => by
    rw [Module.End.pow_apply, ContinuousLinearMap.coe_pow']; rfl
  have := Module.End.ker_pow_le_ker_pow_finrank (T : Module.End ℂ V) m (show v ∈ _ by rw [LinearMap.mem_ker, h1, hm]; rfl)
  rwa [LinearMap.mem_ker, h1] at this
theorem local_agreement_complex_derivative {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.a_evaluation f y = G.a_evaluation f' y := by
  simp only [clifford_module_structure.a_evaluation, primrec_list_int_get, h.fderiv_eq]
theorem well_defined_ae {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.b_evaluation f y = G.b_evaluation f' y := by
  simp only [clifford_module_structure.b_evaluation, power_basis_from_adjoin, h.fderiv_eq]
theorem G_local_congruence {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.vec_val_eq_is_prop f y = G.vec_val_eq_is_prop f' y := by
  rw [clifford_module_structure.vec_val_eq_is_prop, local_agreement_complex_derivative h, well_defined_ae h]; rfl
theorem rep_sub_decomposition (s s' : K.S) (c : refined_local_solution_data n Z.M) (y : E n) : G.rep (K.ι (s - s')) c y = G.rep (K.ι s) c y - G.rep (K.ι s') c y := by
  simp only [clifford_module_structure.rep, map_sub, Pi.sub_apply]

theorem index_type_constructor [FiniteDimensional ℂ V] (field_torsion_bound : clifford_module_axioms) (form_preservation_diophantine : positive_definite_compatibility_axioms) (dvr_uniformizer_order : sigma_operator_axioms) (weighted_finsupp_sum_def : derivative_identities_axioms)
    (hN : K.commutes_with_family K.P.N fun _ => G.N) (hh : K.commutes_with_family K.P.h fun _ => G.h) (hL : K.commutes_with_family K.P.L fun x => G.L (Z.g x))
    (hΛ : K.commutes_with_family K.P.Λ fun x => G.Λ (Z.g x)) (hgr : is_nodal_root K.P.n K.P.T) (hst : ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v))
    (hloc : ∀ x, ∃ c : refined_local_solution_data n Z.M, (∀ s s', G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x) → K.ι s x = K.ι s' x) ∧
      (∀ᶠ y in 𝓝 (c x), ∀ s, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.vec_val_eq_is_prop (G.rep (K.ι s) c) y ∧
        G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) ∧ G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) ∧
        G.rep (K.ι (K.P.L s)) c y = G.L (pull_map Z.g c y) (G.rep (K.ι s) c y)) ∧
      ∀ f : E n → V, ContDiffAt ℝ ∞ f (c x) →
        G.vec_val_eq_is_prop (fun z => G.L (pull_map Z.g c z) (f z)) (c x) = G.L (pull_map Z.g c (c x)) (G.vec_val_eq_is_prop f (c x))) : K.P.hodge_structure_props := by
  have cp_log_q_times_H1_pi_le_q_times := fun x => form_preservation_diophantine n V G (Z.g x) (Z.pos x)
  have counting_function_upper_bound_choice_cardinality_bounds := fun x => dvr_uniformizer_order n V G (Z.g x) (Z.pos x)
  have h_adjoint_rel : G.adjoint_relation G.N G.N := (field_torsion_bound n V G).2.2.2.2.2.2.2.1
  refine ⟨⟨floor_div_unique (sub_2 (mul hL hΛ) (mul hΛ hL)) hh fun x => (cp_log_q_times_H1_pi_le_q_times x).1.commutator_eq_h,
      floor_div_unique (sub_2 (mul hh hL) (mul hL hh)) (smul _ hL) fun x => (cp_log_q_times_H1_pi_le_q_times x).1.hL,
      floor_div_unique (sub_2 (mul hh hΛ) (mul hΛ hh)) (smul _ hΛ) fun x => (cp_log_q_times_H1_pi_le_q_times x).1.hΛ,
      _, floor_div_unique (pow hΛ _) zero_2 fun x => nil_list (cp_log_q_times_H1_pi_le_q_times x).1.nil⟩,
    floor_div_unique (mul hN hL) (mul hL hN) fun x => (cp_log_q_times_H1_pi_le_q_times x).2.1, floor_div_unique (mul hN hΛ) (mul hΛ hN) fun x => (cp_log_q_times_H1_pi_le_q_times x).2.2.1, hgr,
    fun u v => ?_, fun u v => ?_, ?_, ?_, ?_, ?_, hst⟩
  · change ⟪K.P.N u, v⟫_ℂ = ⟪u, K.P.N v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hN, hN, h_adjoint_rel]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (counting_function_upper_bound_choice_cardinality_bounds x).2.2.2.2.eq _)
  · change ⟪K.P.L u, v⟫_ℂ = ⟪u, K.P.Λ v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hL, hΛ, (cp_log_q_times_H1_pi_le_q_times x).2.2.2.2.1]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (counting_function_upper_bound_choice_cardinality_bounds x).2.2.2.1 _).symm
  all_goals
    refine LinearMap.ext fun s => K.inj (funext fun x => ?_)
    obtain ⟨c, h1, h2, h3⟩ := hloc x
    have h0 := h2.self_of_nhds
    have e1 := weighted_finsupp_sum_def n V G _ _ (h0 s).1
    refine h1 _ _ ?_
  · change G.rep (K.ι (K.d (K.d s))) c (c x) = G.rep (K.ι 0) c (c x)
    rw [(h0 _).2.1, G_local_congruence (h2.mono fun y hy => (hy s).2.1), e1.2.2.1]
    simp [clifford_module_structure.rep]
  · change G.rep (K.ι (K.P.L (K.d s))) c (c x) = G.rep (K.ι (K.d (K.P.L s))) c (c x)
    rw [(h0 _).2.2.2.2, (h0 _).2.1, (h0 _).2.1, G_local_congruence (h2.mono fun y hy => (hy s).2.2.2.2), h3 _ (h0 s).1]
  · change G.rep (K.ι (K.P.h (K.d s) - K.d (K.P.h s))) c (c x) = G.rep (K.ι ((1 : ℂ) • K.d s)) c (c x)
    rw [one_smul, rep_sub_decomposition, (h0 _).2.2.2.1, (h0 _).2.1, (h0 _).2.1, G_local_congruence (h2.mono fun y hy => (hy s).2.2.2.1)]
    exact e1.2.2.2.2.2.2.2.1
  · have hc : ∀ r, G.rep (K.ι (K.P.commutator_N_d r)) c (c x) = G.a_evaluation (G.rep (K.ι r) c) (c x) - G.b_evaluation (G.rep (K.ι r) c) (c x) := fun r => by
      change G.rep (K.ι (K.P.N (K.d r) - K.d (K.P.N r))) c (c x) = _
      rw [rep_sub_decomposition, (h0 _).2.2.1, (h0 _).2.1, (h0 _).2.1, G_local_congruence (h2.mono fun y hy => (hy r).2.2.1)]
      exact (weighted_finsupp_sum_def n V G _ _ (h0 r).1).2.2.2.2.1
    change G.rep (K.ι (K.P.N (K.P.commutator_N_d s) - K.P.commutator_N_d (K.P.N s))) c (c x) = G.rep (K.ι (K.d s)) c (c x)
    have hn := h2.mono fun y hy => (hy s).2.2.1
    rw [rep_sub_decomposition, (h0 _).2.2.1, hc, hc, local_agreement_complex_derivative hn, well_defined_ae hn, (h0 _).2.1, map_sub, sub_sub_sub_comm, e1.2.2.2.2.2.1,
      e1.2.2.2.2.2.2.1, sub_neg_eq_add]
    rfl
end approximation_relation_algebraic_closure
end ideal_saturation_main_theorems.spectral_sl2_analytic
