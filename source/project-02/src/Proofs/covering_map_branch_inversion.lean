import Proofs.punctured_disk_poly_roots

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.covering_sheets_mobius_maps
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

theorem beta_re_strictly_interior {Z : Set ℂ} (morphism_evaluation_at_points : Z.Finite) :
    ∃ r > (0 : ℝ), ∀ b ∈ Z, ‖b‖ + r < r⁻¹ ∧ ∀ b' ∈ Z, b' ≠ b → 2 * r < ‖b' - b‖ := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b ∈ Z, ‖b‖ + r < r⁻¹ ∧ ∀ b' ∈ Z, b' ≠ b → 2 * r < ‖b' - b‖ := by
    refine (eventually_all_finite morphism_evaluation_at_points).2 fun b _ => Eventually.and ?_ ((eventually_all_finite morphism_evaluation_at_points).2 fun b' _ => ?_)
    · filter_upwards [tendsto_inv_nhdsGT_zero.eventually_gt_atTop (‖b‖ + 1), Ioo_mem_nhdsGT one_pos] with r h1 h2
      linarith [h2.2]
    · by_cases hb : b' = b
      · simp [hb]
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hb)))] with r h _
        linarith [h.2]
  obtain ⟨r, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r, h2, h1⟩

theorem covering_map_composition_partial_homeo {E A B : Type} [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]
    {f : E → A} {S : Set A} (hf : IsCoveringMapOn f S) (hc : Continuous f) (g : OpenPartialHomeomorph A B)
    (hg : ∀ a, g a ∈ g.target → a ∈ g.source) {T : Set B} (hT : T ⊆ g.target) (hS : MapsTo g.symm T S) :
    IsCoveringMapOn (g ∘ f) T := by
  intro y hy
  have hs : (g ∘ f) ⁻¹' g.target = f ⁻¹' g.source := Set.ext fun x => ⟨hg _, fun h => g.map_source h⟩
  have h := ((((hf _ (hS hy)).restrictPreimage g.source (g.map_target (hT hy))).homeomorph_comp
    g.toHomeomorphSourceTarget).subtypeVal_comp g.target g.open_target).comp_homeomorph (Homeomorph.setCongr hs)
  refine (IsEvenlyCovered.comp_subtypeVal g.target g.open_target (hs ▸ g.open_source.preimage hc) (hT hy)
    (I := f ⁻¹' {g.symm y}) ?_).to_isEvenlyCovered_preimage
  convert h using 1
  · rfl
  · exact (g.right_inv (hT hy)).symm

def embed_option_sigma (b : Option ℂ) (z : ℂ) : ℂ := b.elim z⁻¹ fun c => z - c

theorem mobius_or_shift_power_eq_iff_branch_map (b : Option ℂ) (e : ℕ) (z s : ℂ) : embed_option_sigma b z = s ^ e ↔ z = branch_map b e s := by
  cases b with
  | none => exact inv_eq_iff_eq_inv
  | some c => exact sub_eq_iff_eq_add'

def complex_inversion_partial_homeo : OpenPartialHomeomorph ℂ ℂ where
  toFun z := z⁻¹
  invFun z := z⁻¹
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' _ h := inv_ne_zero h
  map_target' _ h := inv_ne_zero h
  left_inv' z _ := inv_inv z
  right_inv' z _ := inv_inv z
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_inv₀
  continuousOn_invFun := continuousOn_inv₀

theorem covering_map_on_punctured_ball {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} (hC : C.valid_branch_chart)
    (b : Option ℂ) {r : ℝ} (hr : ∀ t ∈ punctured_disk 1 r, MvPolynomial.eval (fun _ => branch_map b 1 t) C.Δ ≠ 0) :
    IsCoveringMapOn (fun x : C.Ω => embed_option_sigma b (C.p x 0)) (ball 0 r \ {0}) := by
  have h1 := hC.2.2.1.homeomorph_comp (Homeomorph.funUnique (Fin 1) ℂ)
  have hc : Continuous (C.Ω.domRestrict C.p) :=
    continuous_iff_continuousAt.2 fun x => hC.2.2.1.continuousAt (hC.2.1 x x.2)
  have hD : ∀ t ∈ ball (0 : ℂ) r \ {0}, MvPolynomial.eval (fun _ => branch_map b 1 t) C.Δ ≠ 0 := fun t ht =>
    hr t ⟨ht.2, by simpa using ht.1⟩
  cases b with
  | none =>
    refine covering_map_composition_partial_homeo h1 ((Homeomorph.funUnique (Fin 1) ℂ).continuous.comp hc) complex_inversion_partial_homeo
      (fun a ha h0 => ha (inv_eq_zero.2 h0)) (fun t ht => ht.2) fun t ht => ?_
    have h := hD t ht
    rw [branch_map, pow_one] at h
    exact h
  | some c =>
    refine (h1.homeomorph_comp (Homeomorph.subRight c)).mono fun t ht => ?_
    have h := hD t ht
    rw [branch_map, pow_one, Option.elim_some, add_comm] at h
    exact h

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.covering_sheets_mobius_maps
