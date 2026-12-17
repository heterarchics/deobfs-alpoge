module

public import Proofs.monotone_translation_bounds
public import Proofs.pi_submodule_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R}
open normed_smul_metric_space

private theorem chain_order_trichotomy {L : Type*} [valued_complete_lattice L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [Or.inr le_top, Or.inl bot_le, h]

namespace filtration_x
variable (C : M.filtration_x) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem quotient_norm_invariant (x : M.F) : fin_sum_inclusion (C.chain_module_map x) (C.chain_module_map V) = fin_sum_inclusion x V := by
  refine C.invariant_under_c_map_filtration_chain_constructions_3 x fun j a => ?_
  rcases hC j with h | h | ⟨b, h⟩ <;> rw [h]
  exacts [Or.inr le_top, Or.inl bot_le, (le_total a b).imp (V.anti ·) (V.anti ·)]

private theorem dist_inf_bound_with_lipschitz {x : M.F} {A : ℝ≥0} (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.chain_module_map x) (C.chain_module_map y) := by
  have hg : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a := fun j => by
    rcases hC j with h | h | ⟨a, h⟩
    exacts [⟨0, .inl h⟩, ⟨0, .inr (.inl h)⟩, ⟨a, .inr (.inr h)⟩]
  choose g hg using hg
  set s := Finset.univ.image g
  set W := step_function_structure_entropy_decomposition_determinant.comp _ (step_function_structure_entropy_decomposition_determinant.step_function_is_lipschitz_orthogonal_pair_lattice_steps_3 s (2 * A)) V
  have hxW : ∀ j a, C.c j ≤ (x ⊞₂ W).step a ∨ (x ⊞₂ W).step a ≤ C.c j := fun j a =>
    chain_order_trichotomy (hg j) (step_function_structure_entropy_decomposition_determinant.element_step_comparability s hx V (by simp [s]) a)
  have hW : ∀ j a, C.c j ≤ W.step a ∨ W.step a ≤ C.c j := fun j a =>
    chain_order_trichotomy (hg j) (step_function_structure_entropy_decomposition_determinant.comp_step_comparability _ V (g j) a)
  have height_product_bound_height_invariance_and_dependence (z : M.F) : C.chain_module_map (z ⊞₂ W) = C.chain_module_map z ⊞₂ C.chain_module_map W := by
    simpa [cone_map_eq_cofinite_map] using
      C.map_gen_x.equivariant_map_additive (x := z) (y := W) (by simpa [cone_map_eq_cofinite_map] using C.invariant_under_c_map_filtration_chain_constructions_3 z hW)
  have hn (z : M.F) : p_adic_norm_formula (C.chain_module_map z) = p_adic_norm_formula z := by simpa [cone_map_eq_cofinite_map] using C.map_gen_x.determinant_preserves_norm z
  have hdist : dist (x ⊞₂ W) (y ⊞₂ W) = dist (C.chain_module_map (x ⊞₂ W)) (C.chain_module_map (y ⊞₂ W)) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, hn, hn, hermitian_trace_form_symmetric (C.chain_module_map _),
      C.invariant_under_c_map_filtration_chain_constructions_3 _ hxW, hermitian_trace_form_symmetric]
  refine (step_function_structure_entropy_decomposition_determinant.inf_dist_bound_by_comp s (2 * A) V x y).trans ?_
  rw [hdist, height_product_bound_height_invariance_and_dependence, height_product_bound_height_invariance_and_dependence]
  simpa using shift_preserves_distance_orthogonal_shift_algebra (C.chain_module_map x) (C.chain_module_map W) (C.chain_module_map y) (C.chain_module_map W)

theorem dist_inf_bound_filtration_chain_constructions (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.chain_module_map x) (C.chain_module_map y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, A, -, hz, hxz⟩ := step_function_structure_entropy_decomposition_determinant.finite_step_dense_approximation x (half_pos hε)
  have hshift : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x z ≤
      ⨅ t : ℝ≥0, dist (z ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have h := shift_preserves_distance_orthogonal_shift_algebra x (t • V) z (t • V)
    rw [dist_self, add_zero] at h
    refine sub_le_iff_le_add.2 ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ t).trans ?_)
    linarith [dist_triangle (x ⊞₂ t • V) (z ⊞₂ t • V) (y ⊞₂ t • V)]
  linarith [C.dist_inf_bound_with_lipschitz hC hz y, dist_triangle (C.chain_module_map z) (C.chain_module_map x) (C.chain_module_map y),
    dist_comm x z, (by simpa [cone_map_eq_cofinite_map] using C.map_gen_x.determinant_lipschitz_one.dist_le_mul z x :
      dist (C.chain_module_map z) (C.chain_module_map x) ≤ dist z x)]
end filtration_x

theorem finite_step_chain_approximation {W : M.F} (hW : (Set.range W.step).Finite) :
    ∃ (C : M.filtration_x) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.chain_module_map W = C.step_function_of_vector v := by
  obtain ⟨n, β, hβ, htop, hrep⟩ := step_function_structure_entropy_decomposition_determinant.finite_step_strictly_monic_decomposition hW
  let c : Fin (n + 2) → M.Sub Unit := fun k => ⨆ i : Fin (n + 1), ⨆ _ : (k : ℕ) ≤ i, W.step (β i)
  have le_A_V_K : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (k : ℕ) ≤ i → W.step (β i) ≤ c k :=
    fun k i h => le_iSup₂ (f := fun (i : Fin (n + 1)) (_ : (k : ℕ) ≤ i) => W.step (β i)) i h
  have depth_properties_of_bounded_sequence : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (i : ℕ) ≤ k → c k ≤ W.step (β i) :=
    fun k i h => iSup₂_le fun i' h' => W.anti (hβ.monotone (Fin.le_def.2 (h.trans h')))
  let C : M.filtration_x :=
    { n := n + 1, c := c
      anti := fun k k' h =>
        iSup₂_mono' fun i hi => ⟨i, (Fin.le_def.1 h).trans hi, le_rfl⟩
      first := top_unique (htop ▸ le_A_V_K 0 0 (by simp))
      last := bot_unique (iSup₂_le fun i hi => by simp at hi; omega) }
  refine ⟨C, β, fun k => ?_, C.step_function_unique_by_bounds (fun j => depth_properties_of_bounded_sequence _ j (by simp)) fun j a h => ?_⟩
  · by_cases hk : (k : ℕ) ≤ n
    · refine Or.inr ⟨β ⟨k, by omega⟩, le_antisymm (depth_properties_of_bounded_sequence _ _ le_rfl) ?_⟩
      rw [hrep]
      exact iSup₂_le fun i hi => le_A_V_K k i (hβ.le_iff_le.1 hi)
    · exact Or.inl (bot_unique (iSup₂_le fun i hi => by omega))
  · rw [hrep a]
    exact iSup₂_le fun i hi => le_A_V_K _ i (by simpa using hβ.lt_iff_lt.1 (h.trans_le hi))

theorem epsilon_approximation_by_chain (V : M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : M.filtration_x) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.chain_module_map V) (C.step_function_of_vector v) < ε := by
  obtain ⟨W, hfin, hW, hVW⟩ := step_function_structure_entropy_decomposition_determinant.dense_step_approximation_step_function_convergence V hε
  obtain ⟨C, v, hC, hgr⟩ := finite_step_chain_approximation hfin
  refine ⟨C, v, fun j => (hC j).elim (.inr ∘ .inl) fun ⟨a, h⟩ => h ▸ hW a, ?_⟩
  rw [← hgr]
  simpa [filtration_x.cone_map_eq_cofinite_map] using (C.map_gen_x.determinant_lipschitz_one.dist_le_mul V W).trans_lt (by simpa using hVW)
end finite_strict_complete_distance

end entropy_decomposition_determinant
