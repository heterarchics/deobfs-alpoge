module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

private theorem le_act_congruence {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ index_map_x : approximation_data_field_sieve_construction w Γ} {y y' : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = index_map_x.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act index_map_x y' δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_mul_le_16

private theorem injectivity_of_crt_map {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => zmod_shift_add a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [zmod_shift_add] at h'
  exact add_right_cancel h'

omit [DecidableEq Φ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
private theorem bijectivity_of_crt_map (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) =>
      (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (injectivity_of_crt_map d.1 h.1) (injectivity_of_crt_map d.2 h.2)

private theorem le_of_crt_map_with_weighted_second (i : ℕ) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2))
      (perturbed_element_construction 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => restrict_zmod_family i a.2) (zero_2 : approximation_data_field_sieve_construction w _))
      (perturbed_element_construction 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => restrict_zmod_family i d.2) (zero_2 : approximation_data_field_sieve_construction w _)) 0 :=
  le_entropy_transfer bijectivity_of_crt_map 1 _ _ (fun e x => zmod_shift_add x e) (fun e => injectivity_of_crt_map e)
    (fun _ _ => rfl)

private theorem le_of_crt_map_with_rho_weighted_second (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2))
      (perturbed_element_construction ρ₀ (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => a.2) (zero_2 : approximation_data_field_sieve_construction w _))
      (perturbed_element_construction ρ₀ (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => d.2) (zero_2 : approximation_data_field_sieve_construction w _)) 0 :=
  le_entropy_transfer bijectivity_of_crt_map ρ₀ _ _ (fun e x => zmod_shift_add x e) (fun e => injectivity_of_crt_map e)
    (fun _ _ => rfl)

private theorem existence_of_crt_map_with_list_measure (L : List ℕ) :
    ∃ (ξ : approximation_data_field_sieve_construction w ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))))
      (y : approximation_data_field_sieve_construction w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))),
      (∀ A, ξ.Y A = (L.map fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (A o).2).foldr (· ⊞₂ ·) 0) ∧
      (∀ X, y.Y X = (L.map fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2).foldr (· ⊞₂ ·) 0) ∧
      Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2)) ξ y 0 := by
  induction L with
  | nil =>
    refine ⟨zero_2, zero_2, fun _ => rfl, fun _ => rfl, bijectivity_of_crt_map, fun A X _ => ?_⟩
    show dist ((0 : w.A.M.F) ⊞₂ 0) (0 ⊞₂ 0) ≤ 0
    rw [dist_self]
  | cons i L ih =>
    obtain ⟨ξ, y, hξ, hy, hle⟩ := ih
    refine ⟨add (perturbed_element_construction 1 (fun a : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => restrict_zmod_family i a.2) zero_2) ξ,
      add (perturbed_element_construction 1 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => restrict_zmod_family i d.2) zero_2) y,
      fun A => ?_, fun X => ?_, ?_⟩
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ ξ.Y A = _
      rw [hξ, midpoint_zero_left, one_smul]
      rfl
    · show ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • _) ⊞₂ y.Y X = _
      rw [hy, midpoint_zero_left, one_smul]
      rfl
    · have h := le_additivity (le_of_crt_map_with_weighted_second (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') i) hle
      rwa [add_zero] at h

theorem le_of_crt_map_with_v_weighted (v : option_int_type) (ρ₀ : ℝ≥0) :
    Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2))
      (mk_lifted_product_field (q' := Q') v ρ₀ (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))))
      (mk_lifted_product_field (q' := q') v ρ₀ (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))) 0 := by
  obtain ⟨ξ, y, hξ, hy, hle⟩ := existence_of_crt_map_with_list_measure (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q')
    (Finset.range r).toList
  have h := le_additivity hle (le_of_crt_map_with_rho_weighted_second (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') ρ₀)
  rw [add_zero] at h
  refine le_act_congruence h (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hξ, midpoint_zero_left, midpoint_zero_left]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = (0 : w.A.M.F) ⊞₂ (_ ⊞₂ _)
    rw [hy, midpoint_zero_left, midpoint_zero_left]
    rfl

end spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds
