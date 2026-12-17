module
public import Proofs.uniform_zmod_outer_measure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.uniform_zmod_outer_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

def conditional_replacement {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) (X : saturation_set → ZMod r) (F : saturation_set → Γ) : saturation_set → Γ :=
  fun ω => if (X ω).val < s * u then ψ ((X ω).val % s) else F ω

theorem conditional_replacement_small_case {r : ℕ} {Γ : Type} {s u : ℕ} {ψ : ℕ → Γ} {X : saturation_set → ZMod r} {F : saturation_set → Γ} {ω : saturation_set}
    (h : (X ω).val < s * u) : conditional_replacement s u ψ X F ω = ψ ((X ω).val % s) := by
  simp [conditional_replacement, h]

theorem conditional_replacement_depends_on {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) {X : saturation_set → ZMod r} {F : saturation_set → Γ}
    {I J : Finset pair_index_type_entropy_decomposition_determinant} (hX : DependsOn X (I : Set pair_index_type_entropy_decomposition_determinant)) (hF : DependsOn F (J : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (conditional_replacement s u ψ X F) ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  intro x y h
  have hx : X x = X y := hX fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
  have hf : F x = F y := hF fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
  simp only [conditional_replacement, hx, hf]

theorem conditional_replacement_independent {r s u : ℕ} [NeZero r] {Γ : Type} [Fintype Γ] (hs : Fintype.card Γ = s)
    (transcendence_basis_implies_intermediate_field_generation : s * u ≤ r) {ψ : ℕ → Γ} (hψ : ∀ c, ∃ v, v < s ∧ ψ v = c ∧ ∀ v', v' < s → ψ v' = c → v' = v)
    {X : saturation_set → ZMod r} {F : saturation_set → Γ} (hX : proper_analytic_action_data X) (hF : proper_analytic_action_data F) (h_homogeneous_mul : Indep X F) :
    proper_analytic_action_data (conditional_replacement s u ψ X F) := by
  have hloc : Loc (pair_height_add X F) := hX.1.pair_height_add hF.1
  have hs0 : 0 < s := by
    obtain ⟨v, boolean_component_weight, _⟩ := hψ (F (fun _ => 0))
    omega
  refine ⟨hloc.pair_relation_base fun ω ω' h => ?_, fun c => ?_⟩
  · simp only [pair_height_add, Prod.mk.injEq] at h
    simp only [conditional_replacement, h.1, h.2]
  obtain ⟨v₀, hv₀, h_exists_30, huniq⟩ := hψ c
  have hB : Loc fun ω => s * u ≤ (X ω).val ∧ F ω = c :=
    hloc.pair_relation_base fun ω ω' h => by simp only [pair_height_add, Prod.mk.injEq] at h; simp only [h.1, h.2]
  have hsplit : probability_x (fun ω => conditional_replacement s u ψ X F ω = c) =
      probability_x (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) +
        probability_x (fun ω => s * u ≤ (X ω).val ∧ F ω = c) := by
    rw [← outer_measure_additive_disjoint_uniform_zmod_outer_measure hB fun ω h h' => by omega]
    apply probability_congr
    intro ω
    simp only [conditional_replacement]
    split_ifs with h
    · constructor
      · intro e
        exact Or.inl ⟨h, huniq _ (Nat.mod_lt _ hs0) e⟩
      · rintro (⟨_, e⟩ | ⟨h', _⟩)
        · rw [e, h_exists_30]
        · omega
    · constructor
      · intro e
        exact Or.inr ⟨by omega, e⟩
      · rintro (⟨h', _⟩ | ⟨_, e⟩)
        · exact absurd h' h
        · exact e
  have h1 : probability_x (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) = u / r := by
    rw [uniform_zmod_outer_measure_2 hX (fun v => v < s * u ∧ v % s = v₀)]
    congr 2
    rw [show (Finset.range r).filter (fun v => v < s * u ∧ v % s = v₀) =
        (Finset.range (s * u)).filter (fun v => v % s = v₀) by ext v; simp; omega]
    exact residue_class_count hv₀
  have h2 : probability_x (fun ω => s * u ≤ (X ω).val ∧ F ω = c) = ((r - s * u : ℕ) : ℝ) / r * (1 / s) := by
    rw [indep_prob_mul h_homogeneous_mul (fun x => s * u ≤ x.val) (· = c), uniform_zmod_above_threshold hX transcendence_basis_implies_intermediate_field_generation, hF.2 c, hs]
  rw [hsplit, h1, h2, hs, Nat.cast_sub transcendence_basis_implies_intermediate_field_generation]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
  field_simp
  push_cast
  ring

end additive_combinatorics_sieve.uniform_zmod_outer_measure
