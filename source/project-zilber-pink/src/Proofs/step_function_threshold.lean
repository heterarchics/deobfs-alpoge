module

public import Proofs.decay_integrable_weight

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.decay_step_function
open valued_lattice valued_complete_lattice

variable {L : Type*} [valued_complete_lattice L]

theorem step_inequality_from_dense {x y : step_function_structure_entropy_decomposition_determinant L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, x.step a ≤ y.step a) (a : ℝ) :
    x.step a ≤ y.step a := by
  refine le_G1 y fun b hb => ?_
  obtain ⟨d, h_finrank_pos, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hda⟩ := hD.exists_between hb
  exact (x.anti hda.le).trans ((h d h_finrank_pos).trans (y.anti homogeneous_poly_eval_bound_galois_valuation_analytic_structure.le))

theorem finite_range_step_attains_top_decay_step_function {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨_, ⟨c, rfl⟩, hmax⟩ := hx.exists_maximal (range_nonempty x.step)
  have hle : ∀ a, x.step a ≤ x.step c := fun a => by
    rcases le_total a c with h | h
    · exact hmax ⟨a, rfl⟩ (x.anti h)
    · exact x.anti h
  refine ⟨c, top_unique ?_⟩
  rw [← x.top]
  exact iSup_le hle

def step_threshold (x : step_function_structure_entropy_decomposition_determinant L) (S : L) : ℝ := sSup {b | S ≤ x.step b}

theorem step_greatest_element_exists (x : step_function_structure_entropy_decomposition_determinant L) {a : ℝ} (ha : x.step a ≠ ⊥) :
    IsGreatest {b | x.step a ≤ x.step b} (step_threshold x (x.step a)) := by
  have hbdd : BddAbove {b | x.step a ≤ x.step b} := by
    by_contra hb
    refine ha (eq_bot_iff.2 ?_)
    rw [← x.bot]
    refine le_iInf fun c => ?_
    obtain ⟨b, hb', hcb⟩ := not_bddAbove_iff.1 hb c
    exact hb'.trans (x.anti hcb.le)
  refine ⟨le_G1 x fun b hb => ?_, fun b hb => le_csSup hbdd hb⟩
  obtain ⟨c, hc, hbc⟩ := exists_lt_of_lt_csSup (s := {b | x.step a ≤ x.step b})
    ⟨a, show x.step a ≤ x.step a from le_rfl⟩ hb
  exact hc.trans (x.anti hbc.le)

theorem nonempty_lift_structure {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) :
    ∃ B : Finset ℝ, (∃ b ∈ B, x.step b = ⊤) ∧
    ∀ a, x.step a ≠ ⊥ → ∃ b ∈ B, a ≤ b ∧ x.step a ≤ x.step b := by
  obtain ⟨c, hc⟩ := finite_range_step_attains_top_decay_step_function hx
  refine ⟨insert c (hx.toFinset.image (step_threshold x)), ⟨c, Finset.mem_insert_self _ _, hc⟩,
    fun a ha => ?_⟩
  have h := step_greatest_element_exists x ha
  exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hx.mem_toFinset.2 ⟨a, rfl⟩)),
    h.2 (show x.step a ≤ x.step a from le_rfl), h.1⟩

theorem finite_step_strictly_monic_decomposition {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) := by
  obtain ⟨B, ⟨c, h_nonvanishing_6, hc⟩, hB⟩ := nonempty_lift_structure hx
  have hcard : B.card = B.card - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨c, h_nonvanishing_6⟩)).symm
  have hr : ∀ b ∈ B, ∃ i, B.orderEmbOfFin hcard i = b := fun b hb => by
    have : b ∈ Set.range (B.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact hb
    exact this
  refine ⟨B.card - 1, B.orderEmbOfFin hcard, (B.orderEmbOfFin hcard).strictMono, ?_, fun a => ?_⟩
  · obtain ⟨j, hj⟩ := hr c h_nonvanishing_6
    refine top_unique ?_
    rw [← hc, ← hj]
    exact x.anti ((B.orderEmbOfFin hcard).monotone (Fin.zero_le j))
  · refine le_antisymm ?_ (iSup₂_le fun i hi => x.anti hi)
    by_cases ha : x.step a = ⊥
    · rw [ha]
      exact bot_le
    obtain ⟨b, hb, hab, hle⟩ := hB a ha
    obtain ⟨i, rfl⟩ := hr b hb
    exact hle.trans (le_iSup₂_of_le i hab le_rfl)

end entropy_decomposition_determinant.decay_step_function
