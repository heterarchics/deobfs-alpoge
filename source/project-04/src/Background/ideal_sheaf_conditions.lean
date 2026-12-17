import Mathlib
import Background.stalk_ideal_germ
import Background.ideal_sheaf_conditions_2

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_condition_forward {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation W p I m Mem Z) :
    ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ ideal_sheaf_vanishing_set N μ) ∧ ideal_sheaf_relation_aux W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          ideal_sheaf_relation (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) := by
  cases h with
  | mk_3 h => exact Or.inl h
  | cubic_growth_dominance hm => exact Or.inr (Or.inl hm)
  | ideal_sheaf_rel M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points h_analytic_at_10 =>
      exact Or.inr (Or.inr (Or.inl ⟨M, N, μ, hI, hM, h_mu_bound_2, morphism_evaluation_at_points, h_analytic_at_10⟩))
  | localize U hU h_analytic_at_10 => exact Or.inr (Or.inr (Or.inr ⟨U, hU, h_analytic_at_10⟩))

theorem ideal_sheaf_condition_backward {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
      (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
        ((Z.support : Set ↥W) ⊆ ideal_sheaf_vanishing_set N μ) ∧ ideal_sheaf_relation_aux W p N μ Mem Z) ∨
      (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
        (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
        ∀ (z : ↥W) (hz : z ∈ Z.support),
          ideal_sheaf_relation (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
            ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :
    ideal_sheaf_relation W p I m Mem Z := by
  rcases h with h | h | ⟨M, N, μ, hI, hM, h_mu_bound_2, morphism_evaluation_at_points, h_analytic_at_10⟩ | ⟨U, hU, h_analytic_at_10⟩
  · exact ideal_sheaf_relation.mk_3 h
  · exact ideal_sheaf_relation.cubic_growth_dominance h
  · exact ideal_sheaf_relation.ideal_sheaf_rel M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points h_analytic_at_10
  · exact ideal_sheaf_relation.localize U hU h_analytic_at_10

theorem ideal_sheaf_condition_iff {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} :
    ideal_sheaf_relation W p I m Mem Z ↔
      (((Z.support : Set ↥W) ⊆ Mem) ∨ 2 ≤ m ∨
        (∃ M N : W.IdealSheafData, ∃ μ : ℕ, I = M * N ∧ ((M.support : Set ↥W) ⊆ Mem) ∧ m ≤ μ ∧
          ((Z.support : Set ↥W) ⊆ ideal_sheaf_vanishing_set N μ) ∧ ideal_sheaf_relation_aux W p N μ Mem Z) ∨
        (∃ U : ∀ z : ↥W, z ∈ Z.support → W.Opens,
          (∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz) ∧
          ∀ (z : ↥W) (hz : z ∈ Z.support),
            ideal_sheaf_relation (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
              ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))) :=
  ⟨ideal_sheaf_condition_forward, ideal_sheaf_condition_backward⟩

theorem ideal_sheaf_factorization_case {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ)
    (hI : I = M * N) (hM : (M.support : Set ↥W) = ∅) (h_mu_bound_2 : m ≤ μ)
    (morphism_evaluation_at_points : (Z.support : Set ↥W) ⊆ ideal_sheaf_vanishing_set N μ)
    (h_analytic_at_10 : ideal_sheaf_relation_aux W p N μ Mem Z) :
    ideal_sheaf_relation W p I m Mem Z := by
  refine ideal_sheaf_relation.ideal_sheaf_rel M N μ hI ?_ h_mu_bound_2 morphism_evaluation_at_points h_analytic_at_10
  rw [hM]
  exact Set.empty_subset Mem

private theorem ideal_sheaf_monotone_mem {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation W p I m Mem Z) :
    ∀ mem_set_x : Set ↥W, Mem ⊆ mem_set_x → ideal_sheaf_relation W p I m mem_set_x Z := by
  refine ideal_sheaf_relation.rec
    (motive_1 := fun W p I m Mem Z _ =>
      ∀ mem_set_x : Set ↥W, Mem ⊆ mem_set_x → ideal_sheaf_relation W p I m mem_set_x Z)
    (motive_2 := fun W p N μ Mem Z _ =>
      ∀ mem_set_x : Set ↥W, Mem ⊆ mem_set_x → ideal_sheaf_relation_aux W p N μ mem_set_x Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z hmem mem_set_x hsub
    exact ideal_sheaf_relation.mk_3 (Set.Subset.trans hmem hsub)
  · intro W p I m Mem Z hm mem_set_x _
    exact ideal_sheaf_relation.cubic_growth_dominance hm
  · intro W p I m Mem Z M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points _ ih mem_set_x hsub
    exact ideal_sheaf_relation.ideal_sheaf_rel M N μ hI (Set.Subset.trans hM hsub) h_mu_bound_2 morphism_evaluation_at_points (ih mem_set_x hsub)
  · intro W p I m Mem Z U hU _ ih mem_set_x hsub
    refine ideal_sheaf_relation.localize U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' mem_set_x) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z hmem mem_set_x hsub
    exact ideal_sheaf_relation_aux.mk_3 (Set.Subset.trans hmem hsub)
  · intro W p N μ Mem Z h_mu_bound_2 mem_set_x _
    exact ideal_sheaf_relation_aux.cubic_growth_dominance h_mu_bound_2
  · intro W p N μ Mem Z U hU _ ih mem_set_x hsub
    refine ideal_sheaf_relation_aux.ideal_sheaf_relation_aux_intro U hU ?_
    intro z hz
    exact ih z hz ((U z hz).ι.base ⁻¹' mem_set_x) (Set.preimage_mono hsub)
  · intro W p N μ Mem Z U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 _ ih mem_set_x hsub
    refine ideal_sheaf_relation_aux.main_iteration_to U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ?_ ?_
    · intro z hz geometric_sum_divisibility j_eq_inv_mul x hx
      exact ideal_sheaf_data_3 z hz geometric_sum_divisibility j_eq_inv_mul x fun hmem => hx (hsub hmem)
    · intro z hz geometric_sum_divisibility j_eq_inv_mul
      exact ih z hz geometric_sum_divisibility j_eq_inv_mul (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' mem_set_x)
        (Set.preimage_mono hsub)

theorem ideal_sheaf_mem_enlarge {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem mem_set_x : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ mem_set_x)
    (h : ideal_sheaf_relation W p I m Mem Z) :
    ideal_sheaf_relation W p I m mem_set_x Z := by
  exact ideal_sheaf_monotone_mem h mem_set_x hsub

private theorem monotone_in_mem {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation_aux W p N μ Mem Z) :
    ∀ mem_set_x : Set ↥W, Mem ⊆ mem_set_x → ideal_sheaf_relation_aux W p N μ mem_set_x Z := by
  refine @ideal_sheaf_relation_aux.rec k ‹Field k›
    (fun W p I m Mem Z _ => ∀ mem_set_x : Set ↥W, Mem ⊆ mem_set_x → ideal_sheaf_relation W p I m mem_set_x Z)
    (fun W p N μ Mem Z _ => ∀ mem_set_x : Set ↥W, Mem ⊆ mem_set_x → ideal_sheaf_relation_aux W p N μ mem_set_x Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ W p N μ Mem Z h
  · intro W p I m Mem Z hmem mem_set_x hs
    exact ideal_sheaf_relation.mk_3 (Set.Subset.trans hmem hs)
  · intro W p I m Mem Z hm mem_set_x _
    exact ideal_sheaf_relation.cubic_growth_dominance hm
  · intro W p I m Mem Z M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points _ ih mem_set_x hs
    exact ideal_sheaf_relation.ideal_sheaf_rel M N μ hI (Set.Subset.trans hM hs) h_mu_bound_2 morphism_evaluation_at_points (ih mem_set_x hs)
  · intro W p I m Mem Z U hU _ ih mem_set_x hs
    exact ideal_sheaf_relation.localize U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' mem_set_x) (Set.preimage_mono hs)
  · intro W p N μ Mem Z hmem mem_set_x hs
    exact ideal_sheaf_relation_aux.mk_3 (Set.Subset.trans hmem hs)
  · intro W p N μ Mem Z h_mu_bound_2 mem_set_x _
    exact ideal_sheaf_relation_aux.cubic_growth_dominance h_mu_bound_2
  · intro W p N μ Mem Z U hU _ ih mem_set_x hs
    exact ideal_sheaf_relation_aux.ideal_sheaf_relation_aux_intro U hU fun z hz =>
      ih z hz ((U z hz).ι.base ⁻¹' mem_set_x) (Set.preimage_mono hs)
  · intro W p N μ Mem Z U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 _ ih mem_set_x hs
    refine ideal_sheaf_relation_aux.main_iteration_to U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ?_ ?_
    · intro z hz geometric_sum_divisibility left_kernel_of_one_minus_eps x hx
      exact ideal_sheaf_data_3 z hz geometric_sum_divisibility left_kernel_of_one_minus_eps x fun hm => hx (hs hm)
    · intro z hz geometric_sum_divisibility left_kernel_of_one_minus_eps
      exact ih z hz geometric_sum_divisibility left_kernel_of_one_minus_eps (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' mem_set_x)
        (Set.preimage_mono hs)

theorem monotone_in_mem_v2 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem mem_set_x : Set ↥W} {Z : W.IdealSheafData} (hsub : Mem ⊆ mem_set_x)
    (h : ideal_sheaf_relation_aux W p N μ Mem Z) :
    ideal_sheaf_relation_aux W p N μ mem_set_x Z := by
  exact monotone_in_mem h mem_set_x hsub

end ideal_sheaf_smooth_resolution
