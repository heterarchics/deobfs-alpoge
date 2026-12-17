import Proofs.braid_monodromy_axioms
import Proofs.nonseparable_specialization
import Proofs.root_norm_projection
import Proofs.implicit_function_roots
import Proofs.covering_map_fiber_degree_2

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open polynomial_family_separability root_norm_and_projection implicit_function_roots covering_map_fiber_cardinality

variable {k d : ℕ}

private theorem derivative_of_polynomial_family_eval (u : integral_data k d) (T Y : ℂ) : (derivative (u.F T)).eval Y =
    k * Y ^ (k - 1) + ∑ p : configuration_type_transcendence_size_parameter_2 k, u.1 p * T ^ (p.1.1 : ℕ) * ((p.1.2 : ℕ) * Y ^ ((p.1.2 : ℕ) - 1)) := by
  have h0 : ∀ n : ℕ, derivative (C T ^ n) = 0 := fun n => by rw [← C_pow, derivative_C]
  simp [integral_data.F, derivative_X_pow, eval_finsetSum, mul_assoc, h0]

private theorem covering_map_on_separable_roots (hk : 0 < k) :
    IsCoveringMapOn (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable} := by
  apply (root_projection_is_closed hk).isCoveringMapOn_of_isLocalHomeomorphOn
  · intro w _
    have kernel_nonzero : w.1.F w.2 ≠ 0 := (F_T_monic hk w.1 w.2).1.ne_zero
    refine Set.Finite.of_finite_image (f := fun z => z.1.2) ((Polynomial.finite_setOfPred_isRoot kernel_nonzero).subset ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff] at hz
      have := z.2
      rw [hz] at this
      exact this
    · intro z hz z' hz' h
      simp only [mem_preimage, mem_singleton_iff] at hz hz'
      exact Subtype.ext (Prod.ext (hz.trans hz'.symm) h)
  · rintro ⟨⟨w₀, Y₀⟩, hr⟩ hw
    obtain ⟨S, V, g, hS, hV, zero_in_s, h_root_selection, hg, -, hgV, huniq⟩ := root_continuous_selection hw hr
    classical
    refine ⟨{ toFun := fun z => z.1.1
              invFun := fun w => if h : w ∈ V then ⟨(w, g w), (hgV w h).2⟩ else ⟨(w₀, Y₀), hr⟩
              source := {z | z.1 ∈ S}
              target := V
              map_source' := fun z hz => (huniq z.1 hz z.2).1
              map_target' := fun w hw => by simp [hw, (hgV w hw).1]
              left_inv' := fun z hz => by
                obtain ⟨h1, h2⟩ := huniq z.1 hz z.2
                apply Subtype.ext
                simp [h1, h2]
              right_inv' := fun w hw => by simp [hw]
              open_source := hS.preimage continuous_subtype_val
              open_target := hV
              continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
              continuousOn_invFun := ?_ }, zero_in_s, rfl⟩
    rw [continuousOn_iff_continuous_domRestrict]
    apply Topology.IsInducing.subtypeVal.continuous_iff.2
    refine (continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.1 hg)).congr fun w => ?_
    simp [Set.domRestrict]
    rfl

private theorem separable_set_is_open_root_continuation_monodromy_2 (hk : 0 < k) : IsOpen {w : integral_data k d × ℂ | (w.1.F w.2).Separable} := by
  have hcont : Continuous fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} =>
      (derivative (z.1.1.1.F z.1.1.2)).eval z.1.2 := by
    simp only [derivative_of_polynomial_family_eval]
    fun_prop
  have hC := root_projection_is_closed (d := d) hk {z | (derivative (z.1.1.1.F z.1.1.2)).eval z.1.2 = 0}
    (isClosed_eq hcont continuous_const)
  convert hC.isOpen_compl using 1
  ext w
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Subtype.exists, exists_prop]
  rw [← not_iff_not, not_not, F_T_not_separable_iff_common_root_with_derivative]
  constructor
  · rintro ⟨Y, h1, h2⟩
    exact ⟨(w, Y), h1, h2, rfl⟩
  · rintro ⟨z, h1, h2, rfl⟩
    exact ⟨z.2, h1, h2⟩

theorem root_continuity_bijection_implies_covering_analyticity : root_continuity_and_bijection_imply_covering_analyticity := by
  intro _ limit_of_frobenius_twists k d hk
  obtain ⟨ρ, W, hρ, -, hinf⟩ := limit_of_frobenius_twists k d hk
  have hopen := separable_set_is_open_root_continuation_monodromy_2 (d := d) hk
  refine ⟨covering_map_on_separable_roots hk, hopen, fun u => ⟨F_T_monic hk u, ?_, ?_, ?_, ?_⟩⟩
  · refine finite_non_separable_set hk u ⟨((|ρ u| + 1 : ℝ) : ℂ) ^ k, (hinf u _ ?_).2.1⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self (ρ u)]
  · set R := max (ρ u + 1) 1
    refine ⟨R ^ k, ?_⟩
    filter_upwards [hρ.continuousAt.eventually (gt_mem_nhds (lt_add_one (ρ u)))] with u' hu' T hT
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq T hk
    refine (hinf u' t ?_).2.1
    rw [norm_pow] at hT
    have : R < ‖t‖ := lt_of_pow_lt_pow_left₀ k (norm_nonneg t) hT
    linarith [le_max_left (ρ u + 1) 1]
  · exact fun β hβ => covering_map_fiber_card hk (covering_map_on_separable_roots hk) hopen u β hβ
  · intro O Y hO hY h_separation_3 T₀ hT₀
    obtain ⟨-, hs, hr⟩ := h_separation_3 T₀ hT₀
    obtain ⟨S, V, g, hS, -, zero_in_s, -, -, hgd, -, huniq⟩ := root_continuous_selection (w₀ := (u, T₀)) hs hr
    have h_continuous_ext : ContinuousAt Y T₀ := hY.continuousAt (hO.mem_nhds hT₀)
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ T in 𝓝 T₀, ((u, T), Y T) ∈ S :=
      (continuousAt_const.prodMk continuousAt_id |>.prodMk h_continuous_ext).eventually (hS.mem_nhds zero_in_s)
    have heq : (fun T => g (u, T)) =ᶠ[𝓝 T₀] Y := by
      filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, hO.mem_nhds hT₀] with T h1 h2
      exact (huniq _ h1 (h_separation_3 T h2).2.2).2
    have hd : DifferentiableAt ℂ (fun T => g (u, T)) T₀ :=
      hgd.comp T₀ (differentiableAt_const _ |>.prodMk differentiableAt_id)
    exact (hd.congr_of_eventuallyEq heq.symm).differentiableWithinAt

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
