module
public import Proofs.fixed_submodule_decomposition
import Proofs.step_function_lattice_metric
import Proofs.complete_metric_smul_module
import Proofs.step_function_operations
import Proofs.subobject_sup_inf_closure
import Proofs.convex_cone_partial_sums

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace generated_sublattice

variable {X : Type*} [valued_complete_lattice X]

def gen (C : Set X) : ℕ → Set X
  | 0 => {⊤, ⊥}
  | n + 1 => sInf '' 𝒫 (sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n))

theorem gen_finite {C : Set X} (hC : C.Finite) : ∀ n, (gen C n).Finite
  | 0 => ((Set.finite_singleton _).insert _)
  | n + 1 => (((hC.image2 _ (gen_finite hC n)).powerset.image _).powerset.image _)

theorem gen_subset_of_closed_set {𝒟 C : Set X} (hCf : C.Finite) (hC : C ⊆ 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟) (sup : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (sInf_minimalPrimes_equals_vanishingIdeal : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) : ∀ n, gen C n ⊆ 𝒟
  | 0 => by
    rintro _ (rfl | rfl)
    · exact top
    · exact bot
  | n + 1 => by
    have h2 : Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact inf a (hC ha) b (gen_subset_of_closed_set hCf hC top bot inf sup sInf_minimalPrimes_equals_vanishingIdeal n hb)
    have f2 := hCf.image2 (· ⊓ ·) (gen_finite hCf n)
    have h1 : sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨t, ht, rfl⟩
      exact sup t (f2.subset ht) (fun x hx => h2 (ht hx))
    have f1 := f2.powerset.image sSup
    rintro _ ⟨s, hs, rfl⟩
    exact sInf_minimalPrimes_equals_vanishingIdeal s (f1.subset hs) (fun x hx => h1 (hs hx))

theorem foldr_step_in_gen {C : Set X} :
    ∀ (l : List (step_function_structure_entropy_decomposition_determinant X)), (∀ x ∈ l, Set.range x.step ⊆ C) → ∀ a : ℝ,
      (l.foldr (· ⊞₂ ·) 0).step a ∈ gen C l.length
  | [], _, a => by
    rw [List.foldr_nil, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs <;> simp [gen]
  | x :: l, hl, a => by
    have ih := foldr_step_in_gen l (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hr : Set.range (l.foldr (· ⊞₂ ·) 0).step ⊆ gen C l.length := by
      rintro _ ⟨b, rfl⟩
      exact ih b
    have hx : Set.range x.step ⊆ C := hl x List.mem_cons_self
    have hm := step_function_structure_entropy_decomposition_determinant.step_of_addition_in_sInf_image x (l.foldr (· ⊞₂ ·) 0) a
    rw [List.foldr_cons, List.length_cons]
    exact Set.image_mono (Set.powerset_mono.2 (Set.image_mono (Set.powerset_mono.2
      (Set.image2_subset hx hr)))) hm

theorem scaled_step_range_subset (c : ℝ≥0) (S : X) :
    Set.range (c • step_function_structure_entropy_decomposition_determinant.lift_equiv S).step ⊆ insert ⊤ (insert ⊥ {S}) := by
  rintro _ ⟨b, rfl⟩
  by_cases hc : c = 0
  · rw [hc, step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.smul_zero_const, ← step_function_structure_entropy_decomposition_determinant.zero_eq_const_zero, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs <;> simp
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc, step_function_structure_entropy_decomposition_determinant.indicator_step_value]
    split_ifs <;> simp

end generated_sublattice

namespace finite_scaled_step_finiteness
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem finite_finset_of_scaled_steps {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (hT : ∀ j, h.W.sub_module_closure_inductive (T j)) :
    ∃ F : Finset (h.W.M.Sub Unit), (∀ U ∈ F, h.W.sub_module_closure_inductive U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), (span_of_finset_pairwise Finset.univ fun j => c j • step_function_structure_entropy_decomposition_determinant.lift_equiv (T j)).step a ∈ F := by
  classical
  set C : Set (h.W.M.Sub Unit) := insert ⊤ (insert ⊥ (Set.range T)) with h_c_def_3
  have hCf : C.Finite := ((Set.finite_range T).insert _).insert _
  have top : h.W.sub_module_closure_inductive (⊤ : h.W.M.Sub Unit) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen h.W.top_in
  have hsub : generated_sublattice.gen C k ⊆ {U | h.W.sub_module_closure_inductive U} := by
    refine generated_sublattice.gen_subset_of_closed_set hCf ?_ top (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit)
      (fun _ ha _ hb => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf ha hb) (fun s hs hs' => finite_strict_complete_distance.sup_closed_under_property hs hs')
      (fun s hs hs' => finite_strict_complete_distance.inf_closed_under_property hs hs') k
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact top
    · exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit
    · exact hT j
  refine ⟨(generated_sublattice.gen_finite hCf k).toFinset, fun U hU => hsub ((Set.Finite.mem_toFinset _).1 hU),
    fun c a => ?_⟩
  rw [Set.Finite.mem_toFinset]
  have hl : ∀ x ∈ (Finset.univ.toList.map fun j => c j • step_function_structure_entropy_decomposition_determinant.lift_equiv (T j)), Set.range x.step ⊆ C := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine (generated_sublattice.scaled_step_range_subset (c j) (T j)).trans ?_
    rintro _ (rfl | rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have key := generated_sublattice.foldr_step_in_gen _ hl a
  have hlen : (Finset.univ.toList.map fun j => c j • step_function_structure_entropy_decomposition_determinant.lift_equiv (T j)).length = k := by simp
  rw [hlen] at key
  exact key

end finite_scaled_step_finiteness

end additive_combinatorics_sieve.Field
