module
public import Proofs.theta_series_analyticity_4
import Mathlib

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex Set Filter Topology
open scoped Convex

private lemma pos_def_locally_persistent {X : Type*} [TopologicalSpace X] {n : Type*} [Fintype n]
    {f : X → Matrix n n ℝ} (hf : Continuous f) (hs : ∀ x, (f x).IsSymm) {x₀ : X}
    (h₀ : (f x₀).PosDef) : ∀ᶠ x in 𝓝 x₀, (f x).PosDef := by
  have hK : IsCompact (Metric.sphere (0 : n → ℝ) 1) := isCompact_sphere 0 1
  have hq : Continuous fun p : X × (n → ℝ) => p.2 ⬝ᵥ f p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct ((hf.comp continuous_fst).matrix_mulVec continuous_snd)
  have key : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : n → ℝ) 1, 0 < v ⬝ᵥ f x *ᵥ v := by
    refine hK.eventually_forall_of_forall_eventually fun v ratio_le_sum_cross => ?_
    have cons_le_sum_pairs : v ≠ 0 := by
      rintro rfl
      simp at ratio_le_sum_cross
    have hpos : 0 < v ⬝ᵥ f x₀ *ᵥ v := by simpa using h₀.dotProduct_mulVec_pos cons_le_sum_pairs
    exact (hq.tendsto (x₀, v)).eventually (lt_mem_nhds hpos)
  filter_upwards [key] with x hx
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v ratio_le_sum_cross => ?_⟩
  · change (f x)ᴴ = f x
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hs x
  have hn : 0 < ‖v‖ := norm_pos_iff.2 ratio_le_sum_cross
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖v‖⁻¹ := inv_pos.2 hn
  have h' := (pos_iff_pos_of_mul_pos ((pos_iff_pos_of_mul_pos h).1 hi)).1 hi
  simpa using h'

private lemma unitary_of_special {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_complex_matrix τ) :
    τ ∈ positive_definite_imaginary_set g := by
  unfold symmetric_positive_definite_complex_matrix at h
  change ((τ + τᵀ).map Complex.im).PosDef
  rw [h.1.eq]
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (τ + τ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    ext i j
    simp
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  exact h.2.add h.2

private lemma positive_definite_set_is_convex (g : ℕ) :
    Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | symmetric_positive_definite_complex_matrix τ} := by
  intro τ₁ h₁ τ₂ h₂ a b ha hb hab
  simp only [mem_ofPred_eq] at h₁ h₂ ⊢
  unfold symmetric_positive_definite_complex_matrix at h₁ h₂ ⊢
  refine ⟨(h₁.1.smul a).add (h₂.1.smul b), ?_⟩
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (a • τ₁ + b • τ₂).map Complex.im =
      a • τ₁.map Complex.im + b • τ₂.map Complex.im := by
    ext i j
    simp
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using h₂.2
  · exact (h₁.2.smul ha').add_posSemidef (h₂.2.posSemidef.smul hb)

private lemma line_segment_open_and_constrained_is_open {g : ℕ} {x y : Matrix (Fin g) (Fin g) ℂ} (hx : x.IsSymm)
    (hy : y.IsSymm) {V : Set (Matrix (Fin g) (Fin g) ℂ)} (hV : IsOpen V) :
    IsOpen {t : ℂ | x + t • (y - x) ∈ V ∧ symmetric_positive_definite_complex_matrix (x + t • (y - x))} := by
  have hL : Continuous fun t : ℂ => x + t • (y - x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsymm : ∀ t : ℂ, (x + t • (y - x)).IsSymm := fun t => hx.add ((hy.sub hx).smul t)
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨htV, htS⟩
  unfold symmetric_positive_definite_complex_matrix at htS
  have h₁ : ∀ᶠ s in 𝓝 t, x + s • (y - x) ∈ V :=
    hL.continuousAt.preimage_mem_nhds (hV.mem_nhds htV)
  have h₂ : ∀ᶠ s in 𝓝 t, ((x + s • (y - x)).map Complex.im).PosDef :=
    pos_def_locally_persistent (hL.matrix_map continuous_im) (fun s => (hsymm s).map _) htS.2
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  exact ⟨hs₁, hsymm s, hs₂⟩

private lemma line_segment_open_and_constrained_is_convex {g : ℕ} (x y : Matrix (Fin g) (Fin g) ℂ)
    {V : Set (Matrix (Fin g) (Fin g) ℂ)} (hV : Convex ℝ V) :
    Convex ℝ {t : ℂ | x + t • (y - x) ∈ V ∧ symmetric_positive_definite_complex_matrix (x + t • (y - x))} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have key : x + (a • t₁ + (1 - a) • t₂) • (y - x) =
      a • (x + t₁ • (y - x)) + (1 - a) • (x + t₂ • (y - x)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.real_smul]
    push_cast
    ring
  change x + (a • t₁ + (1 - a) • t₂) • (y - x) ∈ V ∧
    symmetric_positive_definite_complex_matrix (x + (a • t₁ + (1 - a) • t₂) • (y - x))
  rw [key]
  exact ⟨hV ht₁.1 ht₂.1 ha hb hab, positive_definite_set_is_convex g ht₁.2 ht₂.2 ha hb hab⟩

private lemma zeros_of_nonvanishing_holomorphic_are_countable {W : Set ℂ} (h_is_open_w : IsOpen W) (w_continuous_on : Convex ℝ W) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) (kernel_nonzero : h z₀ ≠ 0) :
    {t | t ∈ W ∧ h t = 0}.Countable := by
  have ha : AnalyticOnNhd ℂ h W := hd.analyticOnNhd h_is_open_w
  apply IsLindelof.countable (HereditarilyLindelofSpace.isLindelof _)
  rw [discreteTopology_subtype_iff]
  rintro z ⟨h_witness_118, -⟩
  rcases (ha z h_witness_118).eventually_eq_zero_or_eventually_ne_zero with h' | h'
  · exact (kernel_nonzero (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero w_continuous_on.isPreconnected h_witness_118 h'
      hz₀)).elim
  · rw [inf_principal_eq_bot]
    filter_upwards [h'] with w hw aeval_eq_3
    exact hw aeval_eq_3.2

private lemma real_and_imaginary_linearly_independent (c : ℝ) (hc : c ≠ 0) :
    LinearIndependent ℝ ![(c : ℂ), I] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h₁ := congrArg Complex.re hst
  have h₂ := congrArg Complex.im hst
  simp at h₁ h₂
  exact ⟨by simpa [hc] using h₁, h₂⟩

private lemma exists_point_splitting_convex_open_set {W Z : Set ℂ} (w_continuous_on : Convex ℝ W) (h_is_open_w : IsOpen W)
    (h₀ : (0 : ℂ) ∈ W) (h₁ : (1 : ℂ) ∈ W) (morphism_evaluation_at_points : Z.Countable) (zero_set_exists : (0 : ℂ) ∉ Z)
    (finite_reindex_prop : (1 : ℂ) ∉ Z) : ∃ m : ℂ, segment ℝ 0 m ∪ segment ℝ m 1 ⊆ W \ Z := by
  have hdisj : ∀ (d : ℝ), d ≠ 0 → ((1 / 2 : ℂ) + (d : ℂ)) ∉ Z →
      Set.Countable {t : ℝ | ([(1 / 2 : ℂ) + (d : ℂ) -[ℝ] (1 / 2 : ℂ) + t • I] ∩ Z).Nonempty} := by
    intro d hd h_d_exists
    apply countable_ofPred_nonempty_of_disjoint _ (fun t => inter_subset_right) morphism_evaluation_at_points
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {(1 / 2 : ℂ) + (d : ℂ)} ∩ Z = ∅ := singleton_inter_eq_empty.2 h_d_exists
    rw [inter_assoc, inter_comm Z, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff,
      ← N]
    apply inter_subset_inter_left
    exact (segment_inter_eq_endpoint_of_linearIndependent_of_ne
      (real_and_imaginary_linearly_independent d hd) htt'.symm _).subset
  have hA := hdisj (-(1 / 2)) (by norm_num) (by convert zero_set_exists using 1; norm_num)
  have hB := hdisj (1 / 2) (by norm_num) (by convert finite_reindex_prop using 1; norm_num)
  have hφ : Continuous fun s : ℝ => (1 / 2 : ℂ) + s • I :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc : (1 / 2 : ℂ) ∈ W := by
    have := w_continuous_on h₀ h₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    rw [Complex.ext_iff]
    norm_num
  have hU : IsOpen ((fun s : ℝ => (1 / 2 : ℂ) + s • I) ⁻¹' W) := h_is_open_w.preimage hφ
  have kernel_nonzero : ((fun s : ℝ => (1 / 2 : ℂ) + s • I) ⁻¹' W).Nonempty := ⟨0, by simpa using hc⟩
  obtain ⟨t, ht, h_local_bound_5⟩ := ((hA.union hB).dense_compl ℝ).exists_mem_open hU kernel_nonzero
  simp only [mem_compl_iff, mem_union, not_or, mem_ofPred_eq, not_nonempty_iff_eq_empty] at ht
  simp only [mem_preimage] at h_local_bound_5
  refine ⟨(1 / 2 : ℂ) + t • I, ?_⟩
  rintro z (hz | hz)
  · refine ⟨w_continuous_on.segment_subset h₀ h_local_bound_5 hz, fun h_z_eq => ?_⟩
    have hz' : z ∈ [(1 / 2 : ℂ) + ((-(1 / 2) : ℝ) : ℂ) -[ℝ] (1 / 2 : ℂ) + t • I] ∩ Z := by
      refine ⟨?_, h_z_eq⟩
      convert hz using 2
      norm_num
    rw [ht.1] at hz'
    exact hz'
  · refine ⟨w_continuous_on.segment_subset h_local_bound_5 h₁ hz, fun h_z_eq => ?_⟩
    have hz' : z ∈ [(1 / 2 : ℂ) + ((1 / 2 : ℝ) : ℂ) -[ℝ] (1 / 2 : ℂ) + t • I] ∩ Z := by
      refine ⟨?_, h_z_eq⟩
      rw [segment_symm]
      convert hz using 2
      norm_num
    rw [ht.2] at hz'
    exact hz'

theorem nonvanishing_set_preconnected_main : nonvanishing_set_preconnected_gaussian_theta_transformations := by
  intro g F hF V hVc hVo
  apply isPreconnected_of_forall_pair
  rintro x ⟨hxV, hxS, hxF⟩ y ⟨hyV, hyS, primitive_recursive_primitive_recursive_approximation_3⟩
  have analytic_linear_factor_bound := hxS
  have symplectic_well_defined := hyS
  unfold symmetric_positive_definite_complex_matrix at analytic_linear_factor_bound symplectic_well_defined
  let W : Set ℂ := {t : ℂ | x + t • (y - x) ∈ V ∧ symmetric_positive_definite_complex_matrix (x + t • (y - x))}
  have h_is_open_w : IsOpen W := line_segment_open_and_constrained_is_open analytic_linear_factor_bound.1 symplectic_well_defined.1 hVo
  have w_continuous_on : Convex ℝ W := line_segment_open_and_constrained_is_convex x y hVc
  have h_min_model : (0 : ℂ) ∈ W := by
    change x + (0 : ℂ) • (y - x) ∈ V ∧ symmetric_positive_definite_complex_matrix (x + (0 : ℂ) • (y - x))
    simpa using ⟨hxV, hxS⟩
  have hW₁ : (1 : ℂ) ∈ W := by
    change x + (1 : ℂ) • (y - x) ∈ V ∧ symmetric_positive_definite_complex_matrix (x + (1 : ℂ) • (y - x))
    simpa using ⟨hyV, hyS⟩
  have hd : DifferentiableOn ℂ (fun t : ℂ => F (x + t • (y - x))) W := by
    intro t ht
    have hD := hF _ (unitary_of_special ht.2) (y - x)
    have hD' : DifferentiableAt ℂ (fun s : ℂ => F (x + t • (y - x) + s • (y - x)))
        ((fun u : ℂ => u - t) t) := by simpa using hD
    have hsub : DifferentiableAt ℂ (fun u : ℂ => u - t) t := differentiableAt_id.sub_const t
    have hcomp := hD'.comp (f := fun u : ℂ => u - t) t hsub
    have heq : (fun u : ℂ => F (x + u • (y - x))) =
        (fun s : ℂ => F (x + t • (y - x) + s • (y - x))) ∘ (fun u : ℂ => u - t) := by
      funext u
      simp only [Function.comp_apply]
      congr 1
      rw [sub_smul]
      abel
    rw [heq]
    exact hcomp.differentiableWithinAt
  have morphism_evaluation_at_points := zeros_of_nonvanishing_holomorphic_are_countable h_is_open_w w_continuous_on hd h_min_model (by simpa using hxF)
  obtain ⟨m, hm⟩ := exists_point_splitting_convex_open_set w_continuous_on h_is_open_w h_min_model hW₁ morphism_evaluation_at_points
    (fun h => hxF (by simpa using h.2)) (fun h => primitive_recursive_primitive_recursive_approximation_3 (by simpa using h.2))
  refine ⟨(fun t : ℂ => x + t • (y - x)) '' (segment ℝ 0 m ∪ segment ℝ m 1), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨⟨htV, htS⟩, t_le_z⟩ := hm ht
    exact ⟨htV, htS, fun h => t_le_z ⟨⟨htV, htS⟩, h⟩⟩
  · exact ⟨0, Or.inl (left_mem_segment ℝ 0 m), by simp⟩
  · exact ⟨1, Or.inr (right_mem_segment ℝ m 1), by simp⟩
  · exact (IsPreconnected.union m (right_mem_segment ℝ 0 m) (left_mem_segment ℝ m 1)
      (convex_segment 0 m).isPreconnected (convex_segment m 1).isPreconnected).image _
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn

end bounded_height_framework_2.gaussian_theta_transformations
