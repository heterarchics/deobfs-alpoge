import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace conditional_extension_of_sections

open MeasureTheory Set Filter Topology main_multivariable_approximation
open scoped ENNReal

variable {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n)

open Classical in
def conditional_extension (z : U.Ω) (σ : complex_vector_main_multivariable_approximation n → X) (ξ : complex_vector_main_multivariable_approximation n) : U.Ω :=
  if h : σ ξ ∈ U.Ω then ⟨σ ξ, h⟩ else z

omit [TopologicalSpace X] in
theorem conditional_extension_agrees {z : U.Ω} {σ : complex_vector_main_multivariable_approximation n → X} {ξ : complex_vector_main_multivariable_approximation n} (h : σ ξ ∈ U.Ω) :
    (conditional_extension U z σ ξ : X) = σ ξ := by
  simp [conditional_extension, h]

theorem conditional_extension_preserves_chart_property [MeasurableSpace U.Ω] (hU : U.valid_branch_chart) (C : measurable_fibration_structure U.Ω n)
    (hp : ∀ x, C.p x = U.p x) (hb : C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}) (z : U.Ω)
    {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (h : U.local_section O σ) : C.local_section O (conditional_extension U z σ) := by
  obtain ⟨hO, hc, hσ⟩ := h
  refine ⟨hO, fun ξ hξ => ?_, ?_, fun ξ hξ => ?_⟩
  · rw [hb]
    have := hU.2.1 _ (hσ ξ hξ).1
    rwa [(hσ ξ hξ).2] at this
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr fun ξ hξ => conditional_extension_agrees U (hσ ξ hξ).1
  · rw [hp, conditional_extension_agrees U (hσ ξ hξ).1, (hσ ξ hξ).2]

theorem local_agreement_of_sections (box_extension_bound : ∀ O σ, U.local_section O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x)
    {O O' : Set (complex_vector_main_multivariable_approximation n)} {σ τ : complex_vector_main_multivariable_approximation n → X} (hσ : U.local_section O σ) (hτ : U.local_section O' τ)
    {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) (neg_varpi_le_xi : ξ ∈ O') (he : σ ξ = τ ξ) : σ =ᶠ[𝓝 ξ] τ := by
  have hO : O ∈ 𝓝 ξ := hσ.1.mem_nhds hξ
  have ht : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (τ ξ)) := by
    rw [← he, tendsto_nhdsWithin_iff]
    exact ⟨(hσ.2.1.continuousAt hO).tendsto,
      Filter.mem_of_superset hO fun η h => (hσ.2.2 η h).1⟩
  filter_upwards [ht.eventually (box_extension_bound O' τ hτ ξ neg_varpi_le_xi), hO] with η h1 h2
  rw [(hσ.2.2 η h2).2] at h1
  exact h1.symm

end conditional_extension_of_sections

open conditional_extension_of_sections MeasureTheory Set Filter Topology main_multivariable_approximation in
open scoped ENNReal in
open Classical in
theorem conditional_extension_of_sections : prop_implication_p_main_implication_framework := by
  intro h_intro_41 covering_basic_props covering_implies_bound n X _ U _ _ hU
  obtain ⟨hpc, -, hsplit, box_extension_bound, non_splitting_chain, -, -, -⟩ := covering_basic_props n X U hU
  obtain ⟨⟨algebraic_integral_closure_valuation_characterization, eval2_homogeneous_scaling_compatible_embedding_lifting, -, hμ⟩, -⟩ := covering_implies_bound n X U hU
  obtain ⟨μ, -, -, top_val_eq⟩ := hμ
  have hbase : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  have hex : ∀ x : U.Ω, ∃ (O : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → X),
      U.local_section O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x
    have h0 : U.holomorphic_on_chart 0 := fun O σ _ => (differentiableOn_const (0 : ℂ)).congr fun _ _ => rfl
    obtain ⟨O, σ, hs, hO, hx, -⟩ := (non_splitting_chain 0).1 h0 x x.2
    exact ⟨O, σ, hs, hO, hx⟩
  choose O σ hs hO hx using hex
  let C : measurable_fibration_structure U.Ω n :=
    ⟨fun x => U.p x, fun x => conditional_extension U x (σ x), {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}, μ⟩
  have h_approx_cond_2 : ∀ (z : U.Ω) {O' : Set (complex_vector_main_multivariable_approximation n)} {τ : complex_vector_main_multivariable_approximation n → X}, U.local_section O' τ →
      C.local_section O' (conditional_extension U z τ) := fun z _ _ h => conditional_extension_preserves_chart_property U hU C (fun _ => rfl) rfl z h
  refine ⟨C, ⟨algebraic_integral_closure_valuation_characterization, eval2_homogeneous_scaling_compatible_embedding_lifting, inferInstance, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, rfl, ?_, ?_⟩
  · exact isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  · exact continuousOn_iff_continuous_domRestrict.mp hpc
  · intro x _
    refine ⟨⟨O x, h_approx_cond_2 x (hs x), hO x⟩, ?_⟩
    have hT : Tendsto (fun y : U.Ω => (y : X)) (𝓝 x) (𝓝[U.Ω] (x : X)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Filter.Eventually.of_forall fun y => y.2⟩
    have h1 := box_extension_bound _ _ (hs x) _ (hO x)
    rw [hx x] at h1
    filter_upwards [hT.eventually h1] with y hy
    apply Subtype.ext
    change ((conditional_extension U x (σ x) (U.p y) : U.Ω) : X) = y
    rw [conditional_extension_agrees U (by rw [hy]; exact y.2), hy]
  · intro O' h_comap_bound hc hsub
    rcases isEmpty_or_nonempty U.Ω with hE | hN
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun ξ _ =>
        ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun y _ => isEmptyElim y⟩⟩
    obtain ⟨z⟩ := hN
    obtain ⟨τ, hτ, hbij⟩ := hsplit O' h_comap_bound hc fun ξ h => hsub h
    refine ⟨U.max_fiber_cardinality, fun i => conditional_extension U z (τ i), ⟨fun i => h_approx_cond_2 z (hτ i), fun ξ hξ => ?_⟩⟩
    have hb := hbij ξ hξ
    have hm : ∀ i, τ i ξ ∈ U.fiber_of_p ξ := fun i => hb.mapsTo (mem_univ i)
    refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun y hy => ?_⟩
    · change U.p (conditional_extension U z (τ i) ξ : X) = ξ
      rw [conditional_extension_agrees U (hm i).1]
      exact (hm i).2
    · apply hb.injOn (mem_univ i) (mem_univ j)
      have := congrArg Subtype.val hij
      simp only at this
      rwa [conditional_extension_agrees U (hm i).1, conditional_extension_agrees U (hm j).1] at this
    · obtain ⟨i, -, hi⟩ := hb.surjOn (show (y : X) ∈ U.fiber_of_p ξ from ⟨y.2, hy⟩)
      refine ⟨i, mem_univ i, Subtype.ext ?_⟩
      simp only at hi ⊢
      rw [conditional_extension_agrees U (hm i).1, hi]
  · intro g hg
    let g' : X → ℝ≥0∞ := fun y => if h : y ∈ U.Ω then g ⟨y, h⟩ else 0
    have hr : U.Ω.domRestrict g' = g := funext fun x => by simp [Set.domRestrict, g', x.2]
    obtain ⟨-, hm⟩ := top_val_eq g' (by rw [hr]; exact hg)
    have hg' : ∀ x : U.Ω, g' x = g x := fun x => by simp [g', x.2]
    calc ∫⁻ x, g x ∂C.μ = ∫⁻ x, g' x ∂μ := lintegral_congr fun x => (hg' x).symm
      _ = ∫⁻ ξ, ∑' x : U.fiber_of_p ξ, g' x := hm.symm
      _ = ∫⁻ ξ in C.base, ∑' x : U.fiber_of_p ξ, g' x := by
        refine (setLIntegral_eq_of_support_subset fun ξ hξ => ?_).symm
        by_contra hn
        apply hξ
        have : IsEmpty (U.fiber_of_p ξ) :=
          ⟨fun y => hn ((show U.p y = ξ from y.2.2) ▸ hbase y y.2.1)⟩
        exact tsum_empty
      _ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
        refine lintegral_congr fun ξ => ?_
        let e : (C.p ⁻¹' {ξ}) ≃ U.fiber_of_p ξ :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact (e.tsum_eq fun y => g' y).symm.trans (tsum_congr fun x => hg' x.1)
  · intro f
    constructor
    · intro hf x _
      have hN : O x ∈ 𝓝 (U.p x) := (hs x).1.mem_nhds (hO x)
      refine ((hf _ _ (hs x)).differentiableAt hN).congr_of_eventuallyEq ?_
      filter_upwards [hN] with η hη
      change f (conditional_extension U x (σ x) η : X) = f (σ x η)
      rw [conditional_extension_agrees U ((hs x).2.2 η hη).1]
    · intro hf O' τ hτ ξ hξ
      let x : U.Ω := ⟨τ ξ, (hτ.2.2 ξ hξ).1⟩
      have hpx : U.p x = ξ := (hτ.2.2 ξ hξ).2
      have hd := hf x (hbase x x.2)
      have deriv_pair : ξ ∈ O x := hpx ▸ hO x
      have he : τ ξ = σ x ξ := by
        have := hx x
        rw [hpx] at this
        exact this.symm
      have hg := local_agreement_of_sections U box_extension_bound hτ (hs x) hξ deriv_pair he
      have hN : O x ∈ 𝓝 ξ := (hs x).1.mem_nhds deriv_pair
      rw [show C.p x = ξ from hpx] at hd
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hg, hN] with η h1 h2
      change f (τ η) = f (conditional_extension U x (σ x) η : X)
      rw [conditional_extension_agrees U ((hs x).2.2 η h2).1, h1]
  · exact fun g hg => (top_val_eq g hg).2

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
