import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {Y : Type} [TopologicalSpace Y] {m : ℕ}

private lemma local_ball_extension (l : entropy_admissibility) {V : structure_with_polynomial_data Y m} (hV : V.valid_branch_chart) {x : Y} (hx : x ∈ V.Ω) :
    ∃ (r : ℝ) (σ : complex_vector_main_multivariable_approximation m → Y), 0 < r ∧ V.local_section (ball (V.p x) r) σ ∧ σ (V.p x) = x := by
  obtain ⟨-, -, hsplit, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars m Y V hV
  have hopen : IsOpen {ξ : complex_vector_main_multivariable_approximation m | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (V.p x) (hV.2.1 x hx)
  obtain ⟨σ, hσ, hbij⟩ := hsplit (ball (V.p x) r) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  obtain ⟨i, -, hi⟩ := (hbij (V.p x) (mem_ball_self hr)).surjOn (show x ∈ V.fiber_of_p (V.p x) from ⟨hx, rfl⟩)
  exact ⟨r, σ i, hr, hσ i, hi⟩

private lemma connected_component_in_nhds (l : entropy_admissibility) {V : structure_with_polynomial_data Y m} (hV : V.valid_branch_chart) {x : Y}
    (hx : x ∈ V.Ω) : connectedComponentIn V.Ω x ∈ 𝓝[V.Ω] x := by
  obtain ⟨hcont, -, -, hloc, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars m Y V hV
  obtain ⟨r, σ, hr, hσ, h_val_ge_one⟩ := local_ball_extension l hV hx
  have hsub : σ '' ball (V.p x) r ⊆ connectedComponentIn V.Ω x := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨V.p x, mem_ball_self hr, h_val_ge_one⟩ ?_
    · exact (convex_ball _ _).isPreconnected.image _ hσ.2.1
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact (hσ.2.2 ξ hξ).1
  have h₁ : ∀ᶠ y in 𝓝[V.Ω] x, σ (V.p y) = y := by
    have h := hloc _ σ hσ (V.p x) (mem_ball_self hr)
    rwa [h_val_ge_one] at h
  have h₂ : ∀ᶠ y in 𝓝[V.Ω] x, V.p y ∈ ball (V.p x) r := (hcont x hx) (ball_mem_nhds _ hr)
  filter_upwards [h₁, h₂] with y hy hyb
  exact hsub ⟨V.p y, hyb, hy⟩

private lemma countable_component_reps (l : entropy_admissibility) {V : structure_with_polynomial_data Y m} (hV : V.valid_branch_chart) :
    ∃ T : Set Y, T.Countable ∧ T ⊆ V.Ω ∧
      ∀ y ∈ V.Ω, ∃ x ∈ T, connectedComponentIn V.Ω y = connectedComponentIn V.Ω x := by
  obtain ⟨⟨-, eval2_homogeneous_scaling_compatible_embedding_lifting, -⟩, -⟩ := l.mass m Y V hV
  let W : V.Ω → Set V.Ω := fun x => Subtype.val ⁻¹' connectedComponentIn V.Ω x
  have hW : ∀ x, IsOpen (W x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hxy : connectedComponentIn V.Ω x = connectedComponentIn V.Ω y := connectedComponentIn_eq hy
    show Subtype.val ⁻¹' connectedComponentIn V.Ω x ∈ 𝓝 y
    rw [hxy, preimage_coe_mem_nhds_subtype]
    exact connected_component_in_nhds l hV y.2
  obtain ⟨S, hS, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  refine ⟨Subtype.val '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro y hy
    have hmem : (⟨y, hy⟩ : V.Ω) ∈ ⋃ x ∈ S, W x := by
      rw [hSU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_connectedComponentIn hy⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hmem
    exact ⟨x, ⟨x, hx, rfl⟩, (connectedComponentIn_eq hyx).symm⟩

private lemma projection_image_nonzero_measure (l : entropy_admissibility) {V : structure_with_polynomial_data Y m} (hV : V.valid_branch_chart) {x : Y} (hx : x ∈ V.Ω) :
    volume (V.p '' V.Ω) ≠ 0 := by
  obtain ⟨r, σ, hr, hσ, -⟩ := local_ball_extension l hV hx
  intro h
  refine (measure_ball_pos volume (V.p x) hr).ne' (measure_mono_null ?_ h)
  intro ξ hξ
  exact ⟨σ ξ, (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩

theorem core_premise_chain_main_result : core_prop_5_premise_chain := by
  intro l v us iso twisted_determinant n X _ A U hU hA
  obtain ⟨c, hc⟩ := us (n + 1) U.Δ
  have valid_branch_chart_2 : ∀ j, (U.pull (A.proj j)).valid_branch_chart := fun j =>
    (l.cover (n + 1) X (A.orbit_quotient_type j) U (A.proj j) _ hU.1 ((v X A j).2.1 (n + 1) U)).1
  have hsep : ∀ j, (U.pull (A.proj j)).denominator_clearing_pair_valuation_construction c := fun j => hc _ _ (valid_branch_chart_2 j) rfl
  refine ⟨c, fun μ => ?_⟩
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  choose T h_continuous_6 sub_mem_span hT using fun j => countable_component_reps l (valid_branch_chart_2 j)
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  apply projection_image_nonzero_measure l hU.1 hx₀
  refine measure_mono_null (t := ⋃ j, ⋃ z ∈ T j, (U.p ∘ A.proj j) ''
    {w ∈ ((U.pull (A.proj j)).comp z).Ω | ((U.pull (A.proj j)).comp z).combinatorial_structure_probabilistic_independence_bounds_2 c w μ}) ?_
    (measure_iUnion_null fun j => (measure_biUnion_null_iff (h_continuous_6 j)).2 fun z hz => kernel_nonzero j z (sub_mem_span j hz))
  rintro _ ⟨x, hx, rfl⟩
  have h_measure_bound : (A.proj 0 ⁻¹' {x}).Nonempty := by
    rw [← Set.encard_ne_zero, ((v X A 0).2.1 (n + 1) U).2 x hx]
    exact_mod_cast (v X A 0).1.ne'
  obtain ⟨y₀, hy₀⟩ := h_measure_bound
  obtain ⟨z₀, rfl⟩ := Quotient.mk''_surjective y₀
  have hπ : A.π z₀ = x := hy₀
  have hz₀ : A.π z₀ ∈ U.Ω := hπ ▸ hx
  obtain ⟨j, hfin⟩ := iso (n + 1) c μ X A U z₀ hU.1 hA hsep hz₀
  have hy : (Quotient.mk'' z₀ : A.orbit_quotient_type j) ∈ (U.pull (A.proj j)).Ω := hz₀
  have h_frobenius_lifting := (twisted_determinant n c μ (A.orbit_quotient_type j) (U.pull (A.proj j)) (valid_branch_chart_2 j) (hsep j) _ hy hfin).2
  obtain ⟨z, hypothesis_z, hcomp⟩ := hT j _ hy
  have hreg : (U.pull (A.proj j)).comp (Quotient.mk'' z₀) = (U.pull (A.proj j)).comp z := by
    unfold structure_with_polynomial_data.comp
    rw [hcomp]
  rw [hreg] at h_frobenius_lifting
  refine mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨z, hypothesis_z, Quotient.mk'' z₀, ⟨?_, h_frobenius_lifting⟩, congrArg U.p hπ⟩⟩
  show _ ∈ connectedComponentIn _ z
  rw [← hcomp]
  exact mem_connectedComponentIn hy

end bounded_height_framework.height_bound_conjectures_2.Core
