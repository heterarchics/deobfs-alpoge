module
public import Proofs.group_law_existence
public import Proofs.functor_localization_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace main_claim_implication
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)
  {L : Type} [Field L] [Algebra k L] {ω : gluing_data_structure_derivation_height_main ρ}

theorem chart_hom_existence (hρ : abelian_function_data ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.good_parametrization_structure b) (P : T.tree_truncation_data L) :
    ∃ (P' : ω.pointed_stalk_hom L) (x : Fin (r + 1) → L), P'.compatibility_condition_extension_data_boundedness x ∧ T.compatibility_condition_extension_data_boundedness P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.valuation_condition_equiv_invariance hx
  obtain ⟨P', hP'⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ h1.2 ⟨j, (hΛ j).mpr (T.affine_open_contains_evaluation_range hx), by simp [h1.1]⟩
  exact ⟨P', x, hP', main_implication_3.partial_derivative_implies_singular T hx⟩

def topointed_stalk_hom (hρ : abelian_function_data ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.good_parametrization_structure b) (P : T.tree_truncation_data L) : ω.pointed_stalk_hom L :=
  (chart_hom_existence T hρ hΛ P).choose

theorem correspondence_preserves_relation (hρ : abelian_function_data ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.good_parametrization_structure b) (P : T.tree_truncation_data L)
    (x : Fin (r + 1) → L) : (topointed_stalk_hom T hρ hΛ P).compatibility_condition_extension_data_boundedness x ↔ T.compatibility_condition_extension_data_boundedness P x := by
  obtain ⟨x₀, h1, h2⟩ := (chart_hom_existence T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h1 h
    exact main_implication_3.nonscalar_mult_preserves_span T h2 hu
  · obtain ⟨u, hu, rfl⟩ := main_implication_3.spanning_vectors_proportional T h2 h
    exact h1.smul hu

theorem to_solution_bijective (hρ : abelian_function_data ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.good_parametrization_structure b) :
    Function.Bijective (topointed_stalk_hom (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (chart_hom_existence T hρ hΛ P).choose_spec
    have h3 : (topointed_stalk_hom T hρ hΛ Q).compatibility_condition_extension_data_boundedness x := hPQ ▸ h1
    exact main_implication_3.projective_point_unique_with_one T h2 ((correspondence_preserves_relation T hρ hΛ Q x).mp h3)
  · have hrep := gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P'
    obtain ⟨j, hj, hj'⟩ := P'.2.2
    have frame_derivative_formula := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous ((hΛ j).mp hj) (by simp [hj']) (frame_derivative_formula.system_aeval_vanishing hρ)
    exact ⟨P, gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext ((correspondence_preserves_relation T hρ hΛ P _).mpr (main_implication_3.partial_derivative_implies_singular T hP)) frame_derivative_formula⟩

def predicate_equiv (hρ : abelian_function_data ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.good_parametrization_structure b) : T.tree_truncation_data L ≃ ω.pointed_stalk_hom L :=
  Equiv.ofBijective _ (to_solution_bijective T hρ hΛ)

end main_claim_implication

theorem main_claim_implication_instance : main_claim_implication := by
  intro hF hC hL k _ r ι ρ hρ T o e h0 ω h hΛ row_op_closed
  set c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k := fun a => ω.c (a.cast h.symm)
  have hc : ∀ (L : Type) [Field L] [Algebra k L] a b (x : Fin (r + 1) → L) (D : L → L),
      ω.gen_element_of_index_schanuel_main_existence a b x D = ∑ l, aeval x (c (a.cast h) b l) * D (x l) := fun _ _ _ _ _ _ _ => by
    simp [c, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence]
  have h_lambda_nonneg_2 := hΛ
  have ht := (hF k r ι ρ T o e h0).1
  obtain ⟨n, law, analyticity_hyp⟩ := hL k r ι ρ T
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.tree_truncation_data L ≃ ω.pointed_stalk_hom L := fun L _ _ =>
    main_claim_implication.predicate_equiv T hρ h_lambda_nonneg_2
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.tree_truncation_data L) x, (E L P).compatibility_condition_extension_data_boundedness x ↔ T.compatibility_condition_extension_data_boundedness P x := fun L _ _ P x =>
    main_claim_implication.correspondence_preserves_relation T hρ h_lambda_nonneg_2 P x
  have h_k_exists : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.pointed_stalk_hom L) x, P.compatibility_condition_extension_data_boundedness x → T.compatibility_condition_extension_data_boundedness ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.tree_truncation_data L) (b : Fin (r + 1)) x, T.compatibility_condition_extension_data_boundedness P x → ω.base_point_condition b x →
      T.solution_point_data P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using subtraction_law_exists.normalize_nonzero_coordinate_torus_quotients_and_separation T h ((h_lambda_nonneg_2 b).mp hb.1) (by simp [hb.2.1])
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
        simp only [hc]
        exact main_implication_3.derivation_map_sub T h0 ht row_op_closed (hat L _ o₁ x (h_k_exists L P x hP) h₁) (hat L _ o₂ y (h_k_exists L Q y hQ) h₂)
          (hat L _ tolerance_epsilon z ((hE L _ z).mp hz) h₃) _ D }
  refine ⟨G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.existence_of_specialization_graded_lifts_homogeneous ((h_lambda_nonneg_2 b).mp hx.1) hx.2.1 hx.2.2
    refine main_implication_3.derivation_zero_on_pair T h0 row_op_closed hP D (fun a => ?_) l
    simpa [hc] using hD (a.cast h.symm)
  · simp only [hc]
    exact hC k r ι ρ T o e c h0 ht row_op_closed L b x ((h_lambda_nonneg_2 b).mp hx.1) hx.2.1 hx.2.2 _ D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end valuation_height_bounds_3.derivation_height_main
