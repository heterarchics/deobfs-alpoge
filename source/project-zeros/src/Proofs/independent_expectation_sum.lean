module
public import Proofs.shear_matrix_equidistribution
import Proofs.probabilistic_independence_bounds_5
import Proofs.probabilistic_independence_bounds_4
import Proofs.projection_norm_lipschitz
import Proofs.finset_sum_pair_ops
import Proofs.projection_renaming_subgroup
import Proofs.convex_set_binary_op
import Proofs.renaming_dependent_functions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.independence_expectation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

private theorem cone_independence {Θ : σ → Type} [∀ α, Fintype (Θ α)] {V : product_finite_type → ∀ α, Θ α} (hV : uniform_random_variable V) {b : σ}
    {s : Finset σ} (hb : b ∉ s) : Indep (fun ω => V ω b) (fun ω (β : s) => V ω β) := by
  obtain ⟨g, I, hd, not_indep_x⟩ := mutually_independent.cardinality_injection_bound ((indep_pi_iff (E := fun α ω => V ω α)).1 hV).2
  have h1 : DependsOn (loc_action g (fun ω => V ω b)) (I b : Set pair_index_type_entropy_decomposition_determinant) := not_indep_x b
  have h2 : DependsOn (loc_action g (fun ω (β : s) => V ω β)) ((s.biUnion I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro ω ω' h
    funext β
    exact not_indep_x β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (indep_of_disjoint_index_sets h1 h2 hdisj).loc_action g⁻¹
  rwa [← independent_family_measure.rename_mul, ← independent_family_measure.rename_mul, inv_mul_cancel] at hi

private theorem expectation_of_constant_zero {Θ : Type} (Z : product_finite_type → Θ) : preserves_truncation Z (0 : w.A.M.F) = 0 :=
  renaming_stabilizer_and_projections.projection_uniqueness (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2 (fixed_set_of_cocycle_nonempty_closed Z).1.zero (fun v _ => le_rfl) (norm_sq_eq_sq_norm _).ge

theorem expectation_of_sum_decomposes (y : σ → w.A.M.F) (X : product_finite_type → ∀ α, Γ α) (U : product_finite_type → ∀ α, Φ α)
    (h_x_le_u : uniform_random_variable fun ω α => (X ω α, U ω α))
    (hy : ∀ α, (y α).step_mean = 0 ∧ stabilizer_of_coloring (fun ω => (X ω α, U ω α)) (y α)) :
    preserves_truncation X (span_of_finset_pairwise Finset.univ y) = span_of_finset_pairwise Finset.univ fun α => preserves_truncation (fun ω => X ω α) (y α) := by
  classical
  have hV := (indep_pi_iff (E := fun α ω => (X ω α, U ω α))).1 h_x_le_u
  set z : σ → w.A.M.F := fun α => preserves_truncation (fun ω => X ω α) (y α) with hz
  have hfst : ∀ α, measurable_wrt (fun ω => X ω α) (fun ω => (X ω α, U ω α)) := fun α ω ω' e => congrArg Prod.fst e
  have h_13 : ∀ α, is_nonpositive_on_special_set (y α) ∧ stabilizer_of_coloring (fun ω => (X ω α, U ω α)) (y α) := fun α =>
    ⟨zero_implies_vanishing_under_hypothesis w.A.prod (hy α).1, (hy α).2⟩
  have h_kappa_in_set : ∀ α, is_nonpositive_on_special_set (z α) ∧ stabilizer_of_coloring (fun ω => (X ω α, U ω α)) (z α) := fun α =>
    ⟨zero_implies_vanishing_under_hypothesis w.A.prod (field_lifting_and_implicit_function.zero_component_preserved _ (hy α).1), (field_lifting_and_implicit_function.holds_for_shifted _ (y α)).mono (hfst α)⟩
  obtain ⟨K, hK, term_llixxv, -⟩ := exists_normed_set_containing_family hV.2 h_13
  obtain ⟨K', hK', h_convex_set_prop, convex_set_containing⟩ := exists_normed_set_containing_family hV.2 h_kappa_in_set
  have key : ∀ s : Finset σ, preserves_truncation (fun ω (β : s) => X ω β) (span_of_finset_pairwise s y) = span_of_finset_pairwise s z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [span_of_finset_pairwise] using expectation_of_constant_zero (w := w) (fun ω (β : (∅ : Finset σ)) => X ω β)
    | @insert b s hb ih =>
      rw [independent_sum_insert hK hb (fun i _ => term_llixxv i), independent_sum_insert hK' hb (fun i _ => h_convex_set_prop i)]
      have hc : preserves_truncation (fun ω (β : ↥(insert b s : Finset σ)) => X ω β) (y b ⊞₂ span_of_finset_pairwise s y) =
          preserves_truncation (shifted_pair (fun ω => X ω b) (fun ω (β : s) => X ω β)) (y b ⊞₂ span_of_finset_pairwise s y) := by
        refine barycenter_eq_of_equivalent (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only at e1 e2
          funext ⟨β, hβ⟩
          rcases Finset.mem_insert.1 hβ with h | h
          · subst h
            exact e1
          · exact congrFun e2 ⟨β, h⟩
        · refine Prod.ext ?_ ?_
          · exact congrFun e ⟨b, Finset.mem_insert_self b s⟩
          · funext β
            exact congrFun e ⟨β, Finset.mem_insert_of_mem β.2⟩
      rw [hc]
      have hind : Indep (fun ω => (X ω b, U ω b)) (fun ω (β : s) => (X ω β, U ω β)) :=
        cone_independence h_x_le_u hb
      have hfix : stabilizer_of_coloring (fun ω (β : s) => (X ω β, U ω β)) (span_of_finset_pairwise s y) := by
        intro g hg
        rw [smul_finite_sum]
        exact modular_pair_constructions.finset_sum_congr_modular_pair_constructions fun β hβ =>
          ((h_13 β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hd := dist_bound_independent_pair_projection hind (Z := fun ω => X ω b) (Z' := fun ω (β : s) => X ω β) (hfst b)
        (fun ω ω' e => funext fun β => congrArg Prod.fst (congrFun e β)) (h_13 b).2 hfix (h_13 b).1 (h_kappa_in_set b).1
      have hpr : proj_onto_set (preserves_truncation (fun ω (β : s) => X ω β) (span_of_finset_pairwise s y)) = 0 := by
        rw [ih]
        exact (zero_iff_projection_zero _).1 (convex_set_containing _ ((sc_butterfly_convolution.convex_set_implies_midpoint_closed hK').span_of_finset_pairwise fun i _ => h_convex_set_prop i))
      rw [hpr, show norm_from_origin (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
      have h2 := le_antisymm hd (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  have hu := key Finset.univ
  rw [← hu]
  refine barycenter_eq_of_equivalent (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
  · funext β
    exact congrFun e ⟨β, Finset.mem_univ β⟩
  · funext β
    exact congrFun e β

end spectral_character_approximation.matrix_word_data.independence_expectation
