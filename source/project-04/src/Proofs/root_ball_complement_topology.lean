import Proofs.punctured_disk_poly_roots

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.punctured_disk_root_topology
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X ι : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X}
  {r ρ : ℝ}

def complement_of_roots_and_ball_union (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : Set ℂ :=
  {z | ρ⁻¹ < ‖z‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) Δ = 0 ∧ ‖z - b‖ < ρ}

theorem complement_set_is_open (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsOpen (complement_of_roots_and_ball_union Δ ρ) := by
  have h : complement_of_roots_and_ball_union Δ ρ = {z | ρ⁻¹ < ‖z‖} ∪ ⋃ b ∈ {b : ℂ | MvPolynomial.eval (fun _ => b) Δ = 0}, ball b ρ := by
    ext z
    simp [complement_of_roots_and_ball_union, dist_eq_norm]
  rw [h]
  exact (isOpen_lt continuous_const continuous_norm).union (isOpen_biUnion fun _ _ => isOpen_ball)

theorem complement_set_complement_is_compact (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsCompact (complement_of_roots_and_ball_union Δ ρ)ᶜ :=
  (isCompact_closedBall (0 : ℂ) ρ⁻¹).of_isClosed_subset (complement_set_is_open Δ ρ).isClosed_compl fun _ hz =>
    mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz (Or.inl h))

theorem non_root_outside_set {Δ : MvPolynomial (Fin 1) ℂ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∉ complement_of_roots_and_ball_union Δ ρ) : MvPolynomial.eval (fun _ => z) Δ ≠ 0 := fun h =>
  hz (Or.inr ⟨z, h, by simpa using hρ⟩)

theorem parametrization_evaluation_identity (h : C.chart_parametrization_condition β e σ r) (i : ι) {s : ℂ} (hs : s ∈ punctured_disk (e i) r) :
    C.p (σ i s) = fun _ => branch_map (β i) (e i) s := by
  rw [← singleton_funext (C.p (σ i s)), ((h.2.2.1 i).2.2.2 s hs).2]

theorem membership_equivalence_in_sets (h : C.chart_parametrization_condition β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (i : ι) {s : ℂ}
    (hs : s ∈ punctured_disk (e i) r) : branch_map (β i) (e i) s ∈ complement_of_roots_and_ball_union C.Δ ρ ↔ s ∈ punctured_disk (e i) ρ := by
  have ha : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hr : ‖s‖ ^ e i < r := hs.2
  rcases hβ : β i with _ | b
  · have hz : ‖branch_map none (e i) s‖ = (‖s‖ ^ e i)⁻¹ := by simp [branch_map]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inl ?_⟩
    · rcases hn with hn | ⟨b, hb, hn⟩
      · rwa [hz, inv_lt_inv₀ hρ ha] at hn
      · have h1 := (h.2.1 b hb).1
        have h2 := norm_sub_norm_le (branch_map none (e i) s) b
        have h3 := (inv_lt_inv₀ h.1 ha).2 hr
        linarith
    · rw [hz, inv_lt_inv₀ hρ ha]
      exact hn.2
  · have hb := (h.2.2.1 i).2.1 b hβ
    have hz : ‖branch_map (some b) (e i) s - b‖ = ‖s‖ ^ e i := by simp [branch_map]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inr ⟨b, hb, hz ▸ hn.2⟩⟩
    rcases hn with hn | ⟨b', hb', hn⟩
    · have h1 := (h.2.1 b hb).1
      have h2 := norm_sub_norm_le (branch_map (some b) (e i) s) b
      have h3 := inv_anti₀ hρ hρr
      linarith
    · by_cases h_place_height_2 : b' = b
      · rwa [h_place_height_2, hz] at hn
      · have h1 := (h.2.1 b hb).2 b' hb' h_place_height_2
        have h2 := norm_sub_le_norm_sub_add_norm_sub b' (branch_map (some b) (e i) s) b
        rw [norm_sub_rev] at hn
        linarith

theorem bijection_on_fiber_product (h : C.chart_parametrization_condition β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {z : ℂ} (hz : z ∈ complement_of_roots_and_ball_union C.Δ ρ) :
    BijOn (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ punctured_disk (e w.1) ρ ∧ branch_map (β w.1) (e w.1) w.2 = z}
      (C.fiber_of_p fun _ => z) := by
  have hu : ∀ x ∈ C.fiber_of_p fun _ => z, ∃! w : ι × ℂ, w.2 ∈ punctured_disk (e w.1) r ∧ σ w.1 w.2 = x := fun x hx => by
    refine h.2.2.2 x hx.1 ?_
    rw [show C.p x = fun _ => z from hx.2]
    exact hz.imp (inv_anti₀ hρ hρr).trans_lt fun ⟨b, hb, hn⟩ => ⟨b, hb, hn.trans_le hρr⟩
  have hm : MapsTo (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ punctured_disk (e w.1) ρ ∧ branch_map (β w.1) (e w.1) w.2 = z}
      (C.fiber_of_p fun _ => z) := fun w hw =>
    ⟨((h.2.2.1 w.1).2.2.2 _ (punctured_disk_monotone_in_radius _ hρr hw.1)).1, by
      rw [mem_preimage, parametrization_evaluation_identity h _ (punctured_disk_monotone_in_radius _ hρr hw.1), hw.2, mem_singleton_iff]⟩
  refine ⟨hm, fun w hw w' hw' he => ?_, fun x hx => ?_⟩
  · exact (hu _ (hm hw')).unique ⟨punctured_disk_monotone_in_radius _ hρr hw.1, he⟩ ⟨punctured_disk_monotone_in_radius _ hρr hw'.1, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (hu x hx).exists
    have he : branch_map (β w.1) (e w.1) w.2 = z := congrFun ((parametrization_evaluation_identity h _ hw).symm.trans hx.2) 0
    exact ⟨w, ⟨(membership_equivalence_in_sets h hρ hρr _ hw).1 (he ▸ hz), he⟩, rfl⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.punctured_disk_root_topology
