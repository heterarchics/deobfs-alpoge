import Mathlib
import Proofs.approx_rate_transfer

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K.approximation_transfer_2

open Metric Set Module Filter Topology smoothness_algebra cont_diff_preservation bounded_function_algebra

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem sublevel_set_of_continuous_on_compact {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (R : ℝ) :
    IsCompact {x | x ∈ K ∧ f x ≤ R} :=
  hK.of_isClosed_subset (hK.isClosed.isClosed_le hf continuousOn_const) fun _ hx => hx.1

theorem taylor_shift_preserves_approximation {C : auxiliary_sequence_data X} {α e : ℕ} {ξ : X → X →L[ℝ] X} (h : frame_structure_lift_frame_transfer C α ξ) {g : X → ℝ}
    (hg : hermitian_complex_structure C e g) : frame_structure_lift_frame_transfer (C.implies_loc g) (α + e + 2) ξ := by
  have hS := h.smooth
  obtain ⟨ρ, h1, h2, h3⟩ := h.D_orthogonal_to_basis
  have hi : hermitian_complex_structure (C.implies_loc g) 1 (fun x => (g x)⁻¹) := .gen (Or.inl rfl)
  refine ⟨cont_diff_on_mul_smooth hS (bounded_implies_contdiff hS hg), fun x hx => h.bij x hx.1, ?_,
    ⟨fun x => ρ x + (g x)⁻¹ * (g x)⁻¹, .add (.mono (by omega) (scalar_mult_preserves_smoothness g h1))
      (.mono (by omega) (.mul hi hi)), fun x hx => add_nonneg (h2 x hx.1) (mul_self_nonneg _),
      fun R => ?_⟩, fun x hx ζ hζ => ?_⟩
  · rintro f (rfl | hf) v
    · refine .congr (fun x hx => ?_) (.mono (by omega)
        (bounded_scalar_mult_bounded_function_algebra (.mul (.mul hi hi) (scalar_mult_preserves_smoothness g (bounded_directional_derivative h hg v))) (-1)))
      have := ((hasDerivAt_inv hx.2).comp_hasFDerivAt x (bounded_implies_differentiable_at hS hg hx.1).hasFDerivAt).fderiv
      show fderiv ℝ ((fun y => y⁻¹) ∘ g) x _ = _
      rw [this]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, sq, mul_inv]
      ring
    · exact .mono (by omega) (scalar_mult_preserves_smoothness g (h.frame f hf v))
  · have hc : ContinuousOn (fun x => 1 - g x * g x * (R - ρ x)) {x | x ∈ C.U ∧ ρ x ≤ R} :=
      (continuousOn_const.sub (((bounded_implies_contdiff hS hg).continuousOn.mul (bounded_implies_contdiff hS hg).continuousOn).mul
        (continuousOn_const.sub (bounded_implies_contdiff hS h1).continuousOn))).mono fun x hx => hx.1
    convert sublevel_set_of_continuous_on_compact (h3 R) hc 0 using 1
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      have e1 : g x * g x * ((g x)⁻¹ * (g x)⁻¹) = 1 := by field_simp
      have := mul_self_nonneg (g x)⁻¹
      have := mul_self_nonneg (g x)
      exact ⟨⟨a, by linarith⟩, by nlinarith⟩
    · rintro ⟨⟨a, b⟩, c⟩
      have hb : g x ≠ 0 := fun h0 => by rw [h0] at c; norm_num at c
      have e1 : (g x)⁻¹ * (g x)⁻¹ * (g x * g x) = 1 := by field_simp
      have e2 := mul_self_nonneg (g x)⁻¹
      refine ⟨⟨a, hb⟩, ?_⟩
      have phi_preserves_sum_condition := mul_le_mul_of_nonneg_left (show 1 ≤ g x * g x * (R - ρ x) by linarith) e2
      rw [← mul_assoc, e1] at phi_preserves_sum_condition
      show ρ x + (g x)⁻¹ * (g x)⁻¹ ≤ R
      linarith
  · obtain ⟨f, hf, hf'⟩ := h.sep x hx.1 ζ hζ
    exact ⟨f, Or.inr hf, hf'⟩

theorem taylor_shift_order_monotone {C : auxiliary_sequence_data X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : complex_factorization C α ξ K c) (g : X → ℝ)
    (hα : α ≤ α') : complex_factorization (C.implies_loc g) α' ξ K c := by
  obtain ⟨μ, A, k, f, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := (cont_diff_on_mono h hα).ex
  exact ⟨h.diff.mono fun _ hx => hx.1, μ, A, k, f, h1, h2.mono fun _ hx => hx.1, fun x hx => h3 x hx.1,
    fun e l => scalar_mult_preserves_smoothness g (h4 e l), fun i => ⟨scalar_mult_preserves_smoothness g (h5 i).1, fun x hx => (h5 i).2 x hx.1⟩,
    fun x hx => reduction_coordinate_height_dichotomy x hx.1⟩

theorem taylor_shift_fst_component {X Y : Type} {C : auxiliary_sequence_data X} {D : auxiliary_sequence_data Y} {d : ℕ} {f : X → ℝ} (h : hermitian_complex_structure C d f) :
    hermitian_complex_structure (C.prod_2 D) d (fun p => f p.1) :=
  pullback_preserves_approximation (C := C) (D := C.prod_2 D) Prod.fst (fun _ hp => hp.1) (fun g hg => Or.inl ⟨g, hg, rfl⟩) h

theorem taylor_shift_snd_component {X Y : Type} {C : auxiliary_sequence_data X} {D : auxiliary_sequence_data Y} {d : ℕ} {f : Y → ℝ} (h : hermitian_complex_structure D d f) :
    hermitian_complex_structure (C.prod_2 D) d (fun p => f p.2) :=
  pullback_preserves_approximation (C := D) (D := C.prod_2 D) Prod.snd (fun _ hp => hp.2) (fun g hg => Or.inr ⟨g, hg, rfl⟩) h

theorem fderiv_fst_composition {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} {p : X × Y}
    (h : DifferentiableAt ℝ f p.1) (ζ : X × Y) :
    fderiv ℝ (fun q : X × Y => f q.1) p ζ = fderiv ℝ f p.1 ζ.1 :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p hasFDerivAt_fst).fderiv ζ

theorem fderiv_snd_composition {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V} {p : X × Y}
    (h : DifferentiableAt ℝ f p.2) (ζ : X × Y) :
    fderiv ℝ (fun q : X × Y => f q.2) p ζ = fderiv ℝ f p.2 ζ.2 :=
  DFunLike.congr_fun (h.hasFDerivAt.comp p hasFDerivAt_snd).fderiv ζ

theorem taylor_product_rule {C : auxiliary_sequence_data X} {D : auxiliary_sequence_data Y} {α : ℕ} {ξ : X → X →L[ℝ] X} {η : Y → Y →L[ℝ] Y}
    (h : frame_structure_lift_frame_transfer C α ξ) (h' : frame_structure_lift_frame_transfer D α η) : frame_structure_lift_frame_transfer (C.prod_2 D) α (fun p => (ξ p.1).prodMap (η p.2)) := by
  have hS := cont_diff_on_comp h.smooth h'.smooth
  obtain ⟨ρ, h1, h2, h3⟩ := h.D_orthogonal_to_basis
  obtain ⟨ρ', nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := h'.D_orthogonal_to_basis
  have hP : hermitian_complex_structure (C.prod_2 D) α (fun p => ρ p.1 + ρ' p.2) := .add (taylor_shift_fst_component h1) (taylor_shift_snd_component nat_index_eq)
  refine ⟨hS, fun p hp => (h.bij _ hp.1).prodMap (h'.bij _ hp.2), ?_,
    ⟨_, hP, fun p hp => add_nonneg (h2 _ hp.1) (pair_two_eq_add _ hp.2), fun R => ?_⟩, fun p hp ζ hζ => ?_⟩
  · rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) v
    · exact .congr (fun p hp => fderiv_fst_composition (bounded_implies_differentiable_at h.smooth (.gen hg) hp.1) _) (taylor_shift_fst_component (h.frame g hg v.1))
    · exact .congr (fun p hp => fderiv_snd_composition (bounded_implies_differentiable_at h'.smooth (.gen hg) hp.2) _) (taylor_shift_snd_component (h'.frame g hg v.2))
  · convert sublevel_set_of_continuous_on_compact ((h3 R).prod (pair_three_eq_mul R)) ((bounded_implies_contdiff hS hP).continuousOn.mono
      fun p hp => ⟨hp.1.1, hp.2.1⟩) R using 1
    ext p
    constructor
    · rintro ⟨a, b⟩
      have := h2 _ a.1
      have := pair_two_eq_add _ a.2
      exact ⟨⟨⟨a.1, by linarith⟩, ⟨a.2, by linarith⟩⟩, b⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨a.1.1, a.2.1⟩, b⟩
  · by_cases h0 : ζ.1 = 0
    · obtain ⟨g, hg, hg'⟩ := h'.sep _ hp.2 ζ.2 fun h => hζ (Prod.ext h0 h)
      exact ⟨_, Or.inr ⟨g, hg, rfl⟩, by rwa [fderiv_snd_composition (bounded_implies_differentiable_at h'.smooth (.gen hg) hp.2)]⟩
    · obtain ⟨g, hg, hg'⟩ := h.sep _ hp.1 ζ.1 h0
      exact ⟨_, Or.inl ⟨g, hg, rfl⟩, by rwa [fderiv_fst_composition (bounded_implies_differentiable_at h.smooth (.gen hg) hp.1)]⟩

theorem prod_map_preserves_property {C : auxiliary_sequence_data X} {D : auxiliary_sequence_data Y} {α K : ℕ} (ξ : X → X →L[ℝ] X) {η : Y → Y →L[ℝ] Y}
    (hD : smooth_homogeneous D) {c : Y → ℂ} (h : complex_factorization D α η K c) :
    complex_factorization (C.prod_2 D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2) := by
  obtain ⟨μ, A, k, f, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := h.ex
  refine ⟨h.diff.comp contDiff_snd.contDiffOn fun p hp => hp.2, fun p => μ p.2,
    fun p => (A p.2).comp (.snd ℝ X Y), k, fun i p => f i p.2, h1,
    h2.comp differentiable_snd.differentiableOn fun p hp => hp.2, fun p hp => ⟨(h3 _ hp.2).1, fun ζ => ?_⟩,
    fun e l => taylor_shift_snd_component (h4 e.2 l), fun i => ⟨taylor_shift_snd_component (h5 i).1, fun p hp => (h5 i).2 _ hp.2⟩,
    fun p hp ζ => ?_⟩
  · rw [fderiv_snd_composition ((h.diff.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hp.2))]
    exact (h3 _ hp.2).2 _
  · rw [fderiv_snd_composition (h2.differentiableAt (hD.1.mem_nhds hp.2))]
    simp only [fun i => fderiv_snd_composition (X := X) (p := p) (bounded_implies_differentiable_at hD (h5 i).1 hp.2) ζ]
    exact reduction_coordinate_height_dichotomy _ hp.2 _

def linear_map_preserves_reduction (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : auxiliary_sequence_data Y :=
  ⟨univ, {h | ∃ l : Y →L[ℝ] ℝ, h = l}⟩

theorem extend_injective_recovery {X : Type} (C : auxiliary_sequence_data X) : C.ext Y = C.prod_2 (linear_map_preserves_reduction Y) := by
  unfold auxiliary_sequence_data.ext auxiliary_sequence_data.prod_2 linear_map_preserves_reduction
  congr 1
  ext h
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨l, rfl⟩; exact ⟨l, ⟨l, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩; exact ⟨l, rfl⟩

theorem identity_satisfies_property_approximation_transfer_2 [FiniteDimensional ℝ Y] {α : ℕ} (hα : 2 ≤ α) :
    frame_structure_lift_frame_transfer (linear_map_preserves_reduction Y) α (fun _ => ContinuousLinearMap.id ℝ Y) := by
  let B := Module.finBasis ℝ Y
  haveI := FiniteDimensional.proper_real Y
  refine ⟨⟨isOpen_univ, ?_⟩, fun _ _ => Function.bijective_id, ?_,
    ⟨fun y => ∑ i, co B i y * co B i y, .mono hα (bounded_sum_of_bounded_bounded_function_algebra _ fun i =>
      hermitian_complex_structure.mul (C := linear_map_preserves_reduction Y) (.gen ⟨co B i, rfl⟩) (.gen ⟨co B i, rfl⟩)),
      fun y _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _, fun R => ?_⟩, fun y _ ζ hζ => ?_⟩
  · rintro _ ⟨l, rfl⟩; exact l.contDiff.contDiffOn
  · rintro _ ⟨l, rfl⟩ v
    exact .congr (fun y _ => by rw [l.fderiv]; rfl) (.mono (Nat.zero_le _) (.const (l v)))
  · convert sublevel_set_of_continuous_on_compact (isCompact_closedBall (0 : Y) (∑ i, (1 + R) * ‖B i‖))
      (f := fun y => ∑ i, co B i y * co B i y) (by fun_prop) R using 1
    ext y
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩
    rw [mem_closedBall_zero_iff, ← B.sum_repr y]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs, ← co_decomposition]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : co B i y * co B i y ≤ R := le_trans (Finset.single_le_sum
      (f := fun i => co B i y * co B i y) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)) h.2
    rw [abs_le]; constructor <;> nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, B.repr ζ j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hζ (B.ext_elem fun i => by simpa using hc i)
    exact ⟨_, ⟨co B j, rfl⟩, by rw [(co B j).fderiv]; exact hj⟩

theorem pushforward_preserves_property {C : auxiliary_sequence_data X} {α : ℕ} {ξ : X → X →L[ℝ] X} (r : X → ℂ) (h : frame_structure_lift_frame_transfer C α ξ)
    (hr : ContDiffOn ℝ 1 r C.U) (hf : ∀ e, weakly_constructible (C.adjoin_element_reduction_mod_p r) α (fun x => fderiv ℝ r x (ξ x e))) :
    frame_structure_lift_frame_transfer (C.adjoin_element_reduction_mod_p r) α ξ := by
  have up : ∀ {d f}, hermitian_complex_structure C d f → hermitian_complex_structure (C.adjoin_element_reduction_mod_p r) d f := fun hp =>
    property_monotone_in_cover (C := C) (C' := C.adjoin_element_reduction_mod_p r) (fun _ hx => hx) (fun _ hg => Or.inr (Or.inr hg)) hp
  obtain ⟨ρ, h1, h2⟩ := h.D_orthogonal_to_basis
  have hl : ∀ (l : ℂ →L[ℝ] ℝ) v, hermitian_complex_structure (C.adjoin_element_reduction_mod_p r) α fun x => fderiv ℝ (fun x => l (r x)) x (ξ x v) :=
    fun l v => .congr (fun x hx => DFunLike.congr_fun (l.hasFDerivAt.comp x
      ((hr.differentiableOn one_ne_zero).differentiableAt
        (h.smooth.1.mem_nhds hx)).hasFDerivAt).fderiv _) (hf v l)
  refine ⟨⟨h.smooth.1, ?_⟩, h.bij, ?_, ⟨ρ, up h1, h2⟩, fun x hx ζ hζ => ?_⟩
  · rintro g (rfl | rfl | hg)
    · exact Complex.reCLM.contDiff.comp_contDiffOn hr
    · exact Complex.imCLM.contDiff.comp_contDiffOn hr
    · exact h.smooth.2 g hg
  · rintro g (rfl | rfl | hg) v
    · exact hl Complex.reCLM v
    · exact hl Complex.imCLM v
    · exact up (h.frame g hg v)
  · obtain ⟨f, hf, hf'⟩ := h.sep x hx ζ hζ
    exact ⟨f, Or.inr (Or.inr hf), hf'⟩

theorem restriction_to_positive_sublevel {C : auxiliary_sequence_data X} {α e : ℕ} {ξ : X → X →L[ℝ] X} {g : X → ℝ} (hC : smooth_homogeneous C) (hg : hermitian_complex_structure C e g)
    (h : frame_structure_lift_frame_transfer (C.implies_loc g) α ξ) : frame_structure_lift_frame_transfer ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.implies_loc g).G⟩ α ξ := by
  have sub : {x | x ∈ C.U ∧ 0 < g x} ⊆ (C.implies_loc g).U := fun x hx => ⟨hx.1, hx.2.ne'⟩
  have eval_composed_with_w_nonzero : ∀ {d f}, hermitian_complex_structure (C.implies_loc g) d f → hermitian_complex_structure ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.implies_loc g).G⟩ d f := fun hp =>
    property_monotone_in_cover (C := C.implies_loc g) (C' := ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.implies_loc g).G⟩) sub (fun _ hf => hf) hp
  obtain ⟨ρ, h1, h2, h3⟩ := h.D_orthogonal_to_basis
  refine ⟨⟨(bounded_implies_contdiff hC hg).continuousOn.isOpen_inter_preimage hC.1 (isOpen_Ioi (a := (0 : ℝ))),
    fun f hf => (h.smooth.2 f hf).mono sub⟩, fun x hx => h.bij x (sub hx),
    fun f hf v => eval_composed_with_w_nonzero (h.frame f hf v), ⟨ρ, eval_composed_with_w_nonzero h1, fun x hx => h2 x (sub hx), fun R => ?_⟩,
    fun x hx => h.sep x (sub hx)⟩
  convert sublevel_set_of_continuous_on_compact (h3 R) (f := fun x => -g x) ((bounded_implies_contdiff hC hg).continuousOn.neg.mono
    fun x hx => hx.1.1) 0 using 1
  ext x
  exact ⟨fun a => ⟨⟨sub a.1, a.2⟩, neg_nonpos.2 a.1.2.le⟩,
    fun a => ⟨⟨a.1.1.1, lt_of_le_of_ne (neg_nonpos.1 a.2) a.1.1.2.symm⟩, a.1.2⟩⟩

theorem monotone_bound_preserves_property {C : auxiliary_sequence_data X} {b b' : ℕ → ℕ} (hb : ∀ M, b M ≤ b' M) (h : uniform_zero_bound C b) : uniform_zero_bound C b' :=
  fun M W _ _ _ hM V _ _ _ F hF Z morphism_evaluation_at_points => (h M W hM V F hF Z morphism_evaluation_at_points).trans (hb M)

end bounded_height_finiteness.K.approximation_transfer_2

namespace bounded_height_finiteness.K

open Set smoothness_algebra cont_diff_preservation bounded_function_algebra approximation_transfer_2

theorem frame_transfer_main : frame_transfer_lift_frame_transfer := fun _ _ _ _ _ _ _ _ C _ ξ hα h =>
  ⟨fun _ g hg => ⟨taylor_shift_preserves_approximation h hg, fun _ _ hc => taylor_shift_order_monotone hc g (by omega)⟩,
    by rw [extend_injective_recovery C]; exact taylor_product_rule h (identity_satisfies_property_approximation_transfer_2 hα),
    fun _ _ h' => ⟨taylor_product_rule h h', fun _ _ hc => prod_map_preserves_property ξ h'.smooth hc⟩⟩

theorem main_inductive_statement_main : main_inductive_statement_lift_frame_transfer := by
  refine ⟨fun X _ _ _ C α ξ => ⟨fun _ hα h => condition_monotone_in_alpha h hα, pushforward_preserves_property, fun _ _ => restriction_to_positive_sublevel⟩,
    fun U x hU hx hi hd X _ _ _ C b hC hb h => ?_, fun D n e hD hB => ⟨fun n' hn X _ _ _ C b hC hb h =>
      monotone_bound_preserves_property (fun M => hb (by omega)) (hB X C b hC hb h), fun r p hr hp hpr X _ _ _ C b hC hb h => ?_,
      fun g hg hg0 X _ _ _ C b hC hb h => ?_⟩⟩
  · refine monotone_bound_preserves_property (b := fun M => b (1 * M)) (fun M => hb (by omega))
      (approx_rate_composition (C := C.ext ℂ) (Prod.map id x) 1 le_rfl (cont_diff_on_ext hC) (hC.1.prod hU)
        (fun p hp => ⟨hp.1, mem_univ _⟩) (fun p hp q hq hpq =>
          Prod.ext (Prod.ext_iff.1 hpq).1 (hi hp.2 hq.2 (Prod.ext_iff.1 hpq).2)) (fun p hp => ?_) ?_
        (approx_rate_extension hC h))
    · have d1 := hx.differentiableAt (hU.mem_nhds hp.2)
      have := (hasFDerivAt_id p.1).prodMap p (d1.restrictScalars ℝ).hasFDerivAt
      refine ⟨this.differentiableAt, ?_⟩
      rw [this.fderiv]
      exact Function.bijective_id.prodMap (nonzero_derivative_implies_bijective_fderiv d1.hasDerivAt (hd _ hp.2))
    · rintro _ (⟨g, hg, rfl⟩ | ⟨_, (rfl | rfl), rfl⟩)
      · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩
      · exact ⟨_, .gen (Or.inr ⟨Complex.reCLM, rfl⟩), fun _ _ => rfl⟩
      · exact ⟨_, .gen (Or.inr ⟨Complex.imCLM, rfl⟩), fun _ _ => rfl⟩
  · have := implicit_function_preserves_growth_bound (e := e) (cont_diff_on_comp hC hD) (fun q => r q.2) (fun q => p (q.1.2, q.2))
      (hr.comp contDiff_snd.contDiffOn fun q hq => hq.2) (fun l => by
        refine pullback_preserves_approximation (C := D.ext ℂ) (D := (C.prod_2 D).ext ℂ) (fun q => (q.1.2, q.2))
          (fun q hq => ⟨hq.1.2, mem_univ _⟩) ?_ (hp l)
        rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
        · exact Or.inl ⟨_, Or.inr ⟨g, hg, rfl⟩, rfl⟩
        · exact Or.inr ⟨l, rfl⟩)
      (fun q hq => by
        obtain ⟨h1, w, hw, h2⟩ := hpr _ hq.2
        exact ⟨h1, nonzero_derivative_implies_bijective_fderiv h2 hw⟩) (hB X C b hC hb h)
    refine monotone_bound_preserves_property (b := fun M => b (M + e + 2 + n)) (fun M => hb (by omega))
      (approx_rate_subset_generators (C := (C.prod_2 D).adjoin_element_reduction_mod_p fun q => r q.2) (D := C.prod_2 (D.adjoin_element_reduction_mod_p r)) rfl ?_ this)
    rintro _ (⟨g, hg, rfl⟩ | ⟨_, (rfl | rfl | hg), rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨_, hg, rfl⟩))
  · have := real_reparam_preserves_growth_bound (cont_diff_on_comp hC hD) (taylor_shift_snd_component hg) (hB X C b hC hb h)
    refine monotone_bound_preserves_property (b := fun M => b (M + e + 3 + n)) (fun M => hb (by omega))
      (approx_rate_subset_generators (D := C.prod_2 ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩) ?_ ?_ this)
    · ext q
      exact ⟨fun hq => ⟨hq, hg0 _ hq.2⟩, fun hq => hq.1⟩
    · rintro _ (⟨f, hf, rfl⟩ | ⟨_, (rfl | hf), rfl⟩)
      · exact Or.inr (Or.inl ⟨f, hf, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, hf, rfl⟩)

end bounded_height_finiteness.K
