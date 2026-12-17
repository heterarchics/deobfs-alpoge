module
public import Proofs.cone_construction_error_bound
public import Proofs.cone_decomposition_slices
public import Proofs.entropy_independent_families

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)

theorem bilinear_swap_independent_indices {m : ℕ} (E : σ → saturation_set → ZMod m) {i j i' j' : σ} (hi'i : i' ≠ i) (h_nej : i' ≠ j)
    (h_j_ne_i : j' ≠ i) (s χ : ZMod m) :
    update_add_multiple_additive_combinatorics_sieve (update_add_multiple_additive_combinatorics_sieve E i' j' χ) i j s = update_add_multiple_additive_combinatorics_sieve (update_add_multiple_additive_combinatorics_sieve E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hi'i.symm, Function.update_of_ne h_nej.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hi'i, Function.update_of_ne h_j_ne_i]
    · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hα, Function.update_of_ne hα']

theorem cone_invariant_under_bilinear_modification (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) {i' j' : σ} (hi'j' : i' ≠ j') (h_place_height : b i' = b j')
    (χ : ZMod (p ^ n)) (E : σ → saturation_set → ZMod (p ^ n)) (hE : proper_analytic_action_data fun ω α => E α ω) :
    Cone.cone_module_from_family S n b (fun ω α => update_add_multiple_additive_combinatorics_sieve E i' j' χ α ω) = Cone.cone_module_from_family S n b (fun ω α => E α ω) := by
  have key := Cone.p_power_update_invariance S hb hi'j' 0 (fun m μ _ => by simp [h_place_height]) 1 χ hE
  convert key using 2
  funext ω α
  by_cases hα : α = i'
  · subst hα; simp [update_add_multiple_additive_combinatorics_sieve]
  · simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hα]

theorem bilinear_modification_preserves_goodness_and_cone (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) {i j i' j' : σ} (hij : i ≠ j) (hi'i : i' ≠ i) (h_nej : i' ≠ j) (h_j_ne_i : j' ≠ i)
    (h_lt : j' ≠ j) (hi'j' : i' ≠ j') (h_place_height : b i' = b j') (χ : ZMod (p ^ n)) (E : σ → saturation_set → ZMod (p ^ n))
    (hE : proper_analytic_action_data fun ω α => E α ω) :
    (proper_analytic_action_data fun ω α => update_add_multiple_additive_combinatorics_sieve E i' j' χ α ω) ∧
      Cone.cone_module_from_family S n b (fun ω α => update_add_multiple_additive_combinatorics_sieve E i' j' χ α ω) = Cone.cone_module_from_family S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, cone_construction_additive_combinatorics_sieve S n b (update_add_multiple_additive_combinatorics_sieve E i' j' χ) i j s = cone_construction_additive_combinatorics_sieve S n b E i j s := by
  refine ⟨shifted_family_is_smooth hi'j' hE χ, cone_invariant_under_bilinear_modification S b hb hi'j' h_place_height χ E hE, fun s => ?_⟩
  unfold cone_construction_additive_combinatorics_sieve
  rw [bilinear_swap_independent_indices E hi'i h_nej h_j_ne_i]
  exact cone_invariant_under_bilinear_modification S b hb hi'j' h_place_height χ _ (shifted_family_is_smooth hij hE _)

theorem multi_index_bilinear_modification (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) {i j : σ} (hij : i ≠ j) (qs : List (σ × σ × ZMod (p ^ n)))
    (hoff : ∀ q ∈ qs, q.1 ≠ i ∧ q.1 ≠ j ∧ q.2.1 ≠ i ∧ q.2.1 ≠ j) (h_place_height : ∀ q ∈ qs, b q.1 = b q.2.1)
    (hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup) (E : σ → saturation_set → ZMod (p ^ n))
    (hE : proper_analytic_action_data fun ω α => E α ω) :
    let E' := qs.foldr (fun q F => update_add_multiple_additive_combinatorics_sieve F q.1 q.2.1 q.2.2) E
    (proper_analytic_action_data fun ω α => E' α ω) ∧ Cone.cone_module_from_family S n b (fun ω α => E' α ω) = Cone.cone_module_from_family S n b (fun ω α => E α ω) ∧
      ∀ s : ℤ, cone_construction_additive_combinatorics_sieve S n b E' i j s = cone_construction_additive_combinatorics_sieve S n b E i j s := by
  dsimp only
  induction qs with
  | nil => exact ⟨hE, rfl, fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.flatMap_cons] at hdisj
    have hq : q.1 ≠ q.2.1 := by
      have h1 := (List.nodup_append.1 hdisj).1
      simpa using h1
    obtain ⟨hU, hM, hL⟩ := ih (fun r hr => hoff r (List.mem_cons_of_mem q hr))
      (fun r hr => h_place_height r (List.mem_cons_of_mem q hr)) (List.nodup_append.1 hdisj).2.1
    obtain ⟨h1, h2, h3, h4⟩ := hoff q (List.mem_cons_self ..)
    obtain ⟨hU', hM', hL'⟩ := bilinear_modification_preserves_goodness_and_cone S b hb hij h1 h2 h3 h4 hq (h_place_height q (List.mem_cons_self ..)) q.2.2 _ hU
    simp only [List.foldr_cons]
    exact ⟨hU', hM'.trans hM, fun s => (hL' s).trans (hL s)⟩

end additive_combinatorics_sieve.Field
