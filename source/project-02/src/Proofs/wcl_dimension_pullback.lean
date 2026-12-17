import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.Core.weakly_cohesively_bounded_pullback
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X]

private lemma analytic_on_congr {Y : Type} [TopologicalSpace Y] {m : ℕ} {W : structure_with_polynomial_data Y m} {f g : Y → ℂ} (hf : W.monodromy_around_circle f)
    (h : ∀ y ∈ W.Ω, f y = g y) : W.monodromy_around_circle g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h _ (hσ.2.2 ξ hξ).1).symm

theorem dimension_bound_pullback (hl : entropy_admissibility) (hT : graded_valuation_witt_vectors) {n r : ℕ} {X' : Type} [TopologicalSpace X']
    {U V : structure_with_polynomial_data X (n + 1)} {J : X → ℂ} (hU : U.connected_branch_chart) (hUV : U.graded_automorphism V J) (x : Fin r → X)
    (hxU : ∀ i, x i ∈ U.Ω) (π : X' → X) (d μ : ℕ) (hπ : U.degree_d_covering π d) {L : X → ℝ} (hL : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation L)
    {φ : X' → ℝ} (hφ : (V.pull π).finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ)
    (hB : ∀ f ∈ (U.pull π).bounded_function_subalgebra (L ∘ π), (∀ i z, π z = x i → (U.pull π).integral_element_at_point f z μ) →
      ∃ C : ℝ, ∀ w ∈ π ⁻¹' V.Ω, ‖f w‖ ^ 2 ≤ C * Real.exp (φ w)) :
    dim ((U.pull π).bounded_function_subalgebra (L ∘ π)) ≤ dim ((V.pull π).bounded_function_subalgebra φ) + r * (d * (μ + n).choose (n + 1)) := by
  classical
  have cover_result := hl.cover (n + 1) X X' U π d hU.1 hπ
  have hU' : (U.pull π).valid_branch_chart := cover_result.1
  have h_cont_on_comp : (U.pull π).finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (L ∘ π) := cover_result.2.2.2.2.2.1 L hL
  have hLc : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) :=
    ((hl.weakly_differentiable_of_norm_bounded (n + 1) X' (U.pull π) hU').2.2.2.2.2.2.2.2 _ h_cont_on_comp).1
  obtain ⟨h_witness_change, -, -, h_affine_intertwine⟩ := hl.change (n + 1) X U V J hU hUV
  obtain ⟨h_covering_9, minimal_bound_result, -, -, hφc⟩ := h_affine_intertwine X' π d hπ
  obtain ⟨-, group_morphism_eq_of_hom_eq, -, h_applied_27⟩ := hφc (L ∘ π) hLc
  have hV' : (V.pull π).valid_branch_chart := (hl.cover (n + 1) X X' V π d h_witness_change.1 h_covering_9).1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, sym_implies, _⟩, _⟩ := hUV
    rw [sym_implies]; exact fun w hw => hw.1
  set A := Submodule.span ℂ ((U.pull π).bounded_function_subalgebra (L ∘ π)) with ha_def_2
  set B := Submodule.span ℂ ((V.pull π).bounded_function_subalgebra φ) with b_def
  have h_bounded_set_eq : (A : Set (X' → ℂ)) = (U.pull π).bounded_function_subalgebra (L ∘ π) :=
    (hl.mass (n + 1) X' (U.pull π) hU').2.2.1 _
  have gen_set_finite : Module.Finite ℂ A := ((hl.chart_growth_finiteness (n + 1) X' (U.pull π) hU').2 _ h_cont_on_comp).2.1
  have h_dedekind_finite : Module.Finite ℂ B := ((hl.chart_growth_finiteness (n + 1) X' (V.pull π) hV').2 _ hφ).2.1
  have mem_adjoin : ∀ f : A, (f : X' → ℂ) ∈ (U.pull π).bounded_function_subalgebra (L ∘ π) := fun f => by
    rw [← h_bounded_set_eq]; exact f.2
  let R : (X' → ℂ) →ₗ[ℂ] (X' → ℂ) :=
    { toFun := fun f => (π ⁻¹' V.Ω).indicator f
      map_add' := fun f g => by
        ext w; simp only [Set.indicator_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f => by
        ext w; simp only [Set.indicator_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hR : ∀ f w, R f w = (π ⁻¹' V.Ω).indicator f w := fun _ _ => rfl
  have h_diff_transfer_2 : ∀ f, (U.pull π).monodromy_around_circle f → (V.pull π).monodromy_around_circle (R f) := fun f hf =>
    analytic_on_congr (minimal_bound_result f hf) fun y hy => (Set.indicator_of_mem (s := π ⁻¹' V.Ω) hy f).symm
  have h_split_unit_map_zero : ∀ f, ∀ w ∉ (V.pull π).Ω, R f w = 0 := fun f w hw => by
    exact Set.indicator_of_notMem (s := π ⁻¹' V.Ω) hw f
  let uniformly_expressible_family := R ∘ₗ A.subtype
  have hrange : LinearMap.range uniformly_expressible_family = Submodule.span ℂ ((V.pull π).bounded_function_subalgebra (L ∘ π)) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      apply Submodule.subset_span
      obtain ⟨hfh, -, C, hC⟩ := mem_adjoin f
      refine ⟨h_diff_transfer_2 _ hfh, h_split_unit_map_zero _, C, fun w hw => ?_⟩
      simp only [uniformly_expressible_family, LinearMap.comp_apply, Submodule.subtype_apply, hR]
      rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
      exact hC w (hVU hw)
    · rw [Submodule.span_le]
      intro g hg
      obtain ⟨f, hf, hfg⟩ := group_morphism_eq_of_hom_eq g hg
      refine ⟨⟨f, by rw [← SetLike.mem_coe, h_bounded_set_eq]; exact hf⟩, ?_⟩
      ext w
      simp only [uniformly_expressible_family, LinearMap.comp_apply, Submodule.subtype_apply, hR, Set.indicator_apply]
      split_ifs with hw
      · exact hfg hw
      · exact (hg.2.1 w hw).symm
  have hinj : Function.Injective uniformly_expressible_family := by
    have h1 := LinearMap.finrank_range_add_finrank_ker uniformly_expressible_family
    rw [hrange] at h1
    have h2 : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).bounded_function_subalgebra (L ∘ π))) = Module.finrank ℂ A := h_applied_27
    rw [h2] at h1
    have h3 : Module.finrank ℂ (LinearMap.ker uniformly_expressible_family) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp h3
  have hfin : ∀ i, (π ⁻¹' {x i}).Finite := fun i => Set.finite_of_encard_eq_coe (hπ.2 (x i) (hxU i))
  have hcard : ∀ i, Nat.card (π ⁻¹' {x i}) = d := fun i => by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hπ.2 (x i) (hxU i)]; rfl
  have : ∀ i, Finite (π ⁻¹' {x i}) := fun i => (hfin i).to_subtype
  let I := Σ i : Fin r, (π ⁻¹' {x i})
  have : Fintype I := Fintype.ofFinite I
  have structure_diff_at_zero : ∀ f ∈ A, (U.pull π).monodromy_around_circle f := fun f hf => by
    rw [← SetLike.mem_coe, h_bounded_set_eq] at hf; exact hf.1
  have h_sum_eq_10 : ∀ p : I, ∃ l : A →ₗ[ℂ] (Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ),
      ∀ f, l f = 0 → (U.pull π).integral_element_at_point f.1 p.2.1 μ := by
    rintro ⟨i, z, hz⟩
    have h_product_rule_2 : z ∈ (U.pull π).Ω := by
      show π z ∈ U.Ω
      rw [show π z = x i from hz]; exact hxU i
    exact (hT (n + 1) μ X' (U.pull π) hU' z h_product_rule_2).2.2 A structure_diff_at_zero
  choose l hlv using h_sum_eq_10
  let Φ : A →ₗ[ℂ] (I → Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ) := LinearMap.pi l
  let K := LinearMap.ker Φ
  let T := uniformly_expressible_family ∘ₗ K.subtype
  have injective_t : Function.Injective T := hinj.comp Subtype.val_injective
  have h_equivariant_perm : LinearMap.range T ≤ B := by
    rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    have rational_in_zmultiples_implies_zero : ∀ p, l p f.1 = 0 := fun p => by
      have := congrFun (LinearMap.mem_ker.mp f.2) p
      simpa [Φ] using this
    have h_homogeneous_in_set : ∀ i z, π z = x i → (U.pull π).integral_element_at_point (f.1 : X' → ℂ) z μ := fun i z hz =>
      hlv ⟨i, z, hz⟩ f.1 (rational_in_zmultiples_implies_zero _)
    obtain ⟨C, hC⟩ := hB _ (mem_adjoin f.1) h_homogeneous_in_set
    refine ⟨h_diff_transfer_2 _ (mem_adjoin f.1).1, h_split_unit_map_zero _, C, fun w hw => ?_⟩
    simp only [T, uniformly_expressible_family, LinearMap.comp_apply, Submodule.subtype_apply, hR]
    rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
    exact hC w hw
  have hK : Module.finrank ℂ K ≤ Module.finrank ℂ B := by
    rw [← LinearMap.finrank_range_of_inj injective_t]
    exact Submodule.finrank_mono h_equivariant_perm
  have hΦ : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * (μ + n).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_eq_nat_card, Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show μ + (n + 1) - 1 = μ + n by omega]; ring
  have hrn : Module.finrank ℂ (LinearMap.range Φ) + Module.finrank ℂ K = Module.finrank ℂ A :=
    LinearMap.finrank_range_add_finrank_ker Φ
  show Module.finrank ℂ A ≤ Module.finrank ℂ B + _
  omega

end bounded_height_framework.height_bound_conjectures_2.Core.weakly_cohesively_bounded_pullback
