module
public import Proofs.derivation_wronskian_identities

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

theorem group_law_structure_exists_derivation_height_main_2 : main_implication_3 := by
  intro hF hC hL k _ r ι ρ hρ T hT
  obtain ⟨o, e, h0⟩ := T.cover (0 : T.tree_truncation_data k)
  obtain ⟨ht, M, c, hhom, delta_bound_hypothesis, row_op_closed⟩ := hF k r ι ρ T o e h0
  obtain ⟨n, law, analyticity_hyp⟩ := hL k r ι ρ T
  let ω : gluing_data_structure_derivation_height_main ρ :=
    { M := M, g := r + 1, c := c, Λ := fun _ => ∅, homogeneous := hhom
      unit := fun L _ _ x _ _ b _ l hl => absurd hl (Finset.notMem_empty l)
      kind_one_indicator := fun L _ _ x _ _ a b hb => by
        have h1 : ∑ l, aeval x (c a b l) * x l = 0 := by simpa using congrArg (aeval x) (delta_bound_hypothesis a b)
        simp [ratio_expression, h1]
      glue := fun L _ _ x y hxy _ a b b' hb hb' => by
        rw [← main_implication_3.homogeneous_wronskian_formula (hhom a b) (delta_bound_hypothesis a b) hb,
          ← main_implication_3.homogeneous_wronskian_formula (hhom a b') (delta_bound_hypothesis a b') hb']
        exact main_implication_3.piSum_of_families T hρ hT row_op_closed hxy hb hb' a }
  have hΛ : ∀ b, ω.Λ b = ∅ := fun _ => rfl
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.tree_truncation_data L ≃ ω.pointed_stalk_hom L := fun L _ _ =>
    main_implication_3.predicate_equiv T hρ hΛ hT
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.tree_truncation_data L) x, (E L P).compatibility_condition_extension_data_boundedness x ↔ T.compatibility_condition_extension_data_boundedness P x := fun L _ _ P x =>
    main_implication_3.integral_basis_equiv_coefficients T hρ hΛ hT P x
  have h_k_exists : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.pointed_stalk_hom L) x, P.compatibility_condition_extension_data_boundedness x → T.compatibility_condition_extension_data_boundedness ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.tree_truncation_data L) (b : Fin (r + 1)) x, T.compatibility_condition_extension_data_boundedness P x → ω.base_point_condition b x →
      T.extended_graph_type P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using subtraction_law_exists.normalize_nonzero_coordinate_torus_quotients_and_separation T h (hT b) (by simp [hb.2.1])
  let grp : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.pointed_stalk_hom L) := fun L _ _ => (E L).symm.addCommGroup
  have hsub : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.pointed_stalk_hom L),
      (grp L).sub P Q = E L ((E L).symm P - (E L).symm Q) := fun _ _ _ _ _ => rfl
  let G : ω.group_structure_data :=
    { group := grp, n := n, law := law
      complete := fun L _ _ P Q x y hP hQ => (analyticity_hyp L _ _ x y (h_k_exists L P x hP) (h_k_exists L Q y hQ)).1
      sound := fun L _ _ P Q x y hP hQ j l h => by
        rw [hsub]
        exact (hE L _ _).mpr ((analyticity_hyp L _ _ x y (h_k_exists L P x hP) (h_k_exists L Q y hQ)).2 j l h)
      invariant := fun L _ _ P Q x y z o₁ o₂ tolerance_epsilon hP hQ hz h₁ h₂ h₃ a D => by
        rw [hsub] at hz
        exact main_implication_3.derivation_map_sub T h0 ht row_op_closed (hat L _ o₁ x (h_k_exists L P x hP) h₁) (hat L _ o₂ y (h_k_exists L Q y hQ) h₂)
          (hat L _ tolerance_epsilon z ((hE L _ z).mp hz) h₃) a D }
  refine ⟨ω, G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, hΛ, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous (hT b) hx.2.1 hx.2.2
    exact main_implication_3.derivation_zero_on_pair T h0 row_op_closed hP D hD l
  · exact hC k r ι ρ T o e c h0 ht row_op_closed L b x (hT b) hx.2.1 hx.2.2 a D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end valuation_height_bounds_4.derivation_height_main
