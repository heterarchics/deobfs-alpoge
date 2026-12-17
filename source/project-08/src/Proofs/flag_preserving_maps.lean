module

public import Proofs.filtration_swap_basis
public import Proofs.lattice_val_pair_ineq

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def permutation_agreement_data (p : M.W →ₗ[K] M.W) (c c' : pair_with_step_bound M) : Prop :=
  (∀ m, ∀ w ∈ (step_at_integer c.z m).submodule_of_sub, p w ∈ (step_at_integer c'.z m).submodule_of_sub) ∧ ∀ m, ∀ w ∈ (step_at_integer c.z' m).submodule_of_sub, p w ∈ (step_at_integer c'.z' m).submodule_of_sub

theorem permutation_agreement_data.swap {p : M.W →ₗ[K] M.W} {c c' : pair_with_step_bound M} (h : permutation_agreement_data p c c') : permutation_agreement_data p (swap c) (swap c') := h.symm

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.submodule_of_sub ↔ p w = 0) (lower_step_map : ∀ w, w - p w ∈ B.submodule_of_sub)
  {c c' : pair_with_step_bound M} (h : permutation_agreement_data p c c') (h' : permutation_agreement_data p c' c')

include ker h' in
private theorem trivial_submodule_image_equals_base : c'.pair_filter_map Unit B = B := by
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 ?_ (c'.pair_filter_map_preserves_measure _ B).ge
  rw [decomposition_of_operator]
  refine iSup_le fun m => submodule_le_imp_sub_le fun w hw => (ker w).2 (intersecting_filters_implies_zero (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := mem_sup_iff_exists_sub_submodule_lattice_operations_2.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht

include ker lower_step_map h h' in
private theorem chain_monotone_trivial {V : M.Sub Unit} (hV : B ≤ V) : c.pair_filter_map Unit V ≤ c'.pair_filter_map Unit V := by
  rw [decomposition_of_operator c]
  refine iSup_le fun m => submodule_le_imp_sub_le fun w hw => ?_
  obtain ⟨v, boolean_component_weight, ht⟩ := mem_sup_iff_exists_sub_submodule_lattice_operations_2.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (sub_unit_le_implies_mem ((trivial_submodule_image_equals_base ker h').ge.trans (c'.pair_filter_map_monotone _ hV)) (lower_step_map w)) ?_
  rw [decomposition_of_operator]
  refine sub_unit_le_implies_mem (le_iSup (fun m => ((V ⊓ step_at_integer c'.z m) ⊔ step_at_integer c'.z (m + 1)) ⊓ step_at_integer c'.z' (-m)) m) (mem_inf_iff_mem_both.2
    ⟨mem_sup_iff_exists_sub_submodule_lattice_operations_2.2 ⟨p v, mem_inf_iff_mem_both.2 ⟨?_, h.1 _ v boolean_component_weight.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ boolean_component_weight.1 (sub_unit_le_implies_mem hV (lower_step_map v))

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem lead_term_bound {E : M.Sub (Fin n)} (hE : E ≤ shift_join (step_at_integer c.z) n N) (h_k_exists_2 : E ≤ shift_join (step_at_integer c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := submodule_le_imp_sub_le fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (lead_membership_char hE).1 hw
  refine mem_sup_iff_exists_sub_submodule_lattice_operations_2.2 ⟨_, (lead_membership_char h_k_exists_2).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [weighted_sum_shifted_submodule_hilbert_sieve, weighted_sum_shifted_submodule_hilbert_sieve, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (intersecting_filters_implies_zero (c := c') (m := N - i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (subtract_component_advances_z_filter (shifted_submodule_membership.1 (h_k_exists_2 hx) i)))
      (h.1 _ _ (subtract_component_advances_z_filter (shifted_submodule_membership.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (component_in_zprime_filter c _ _)) (h'.2 _ _ (component_in_zprime_filter c' _ _))

include lower_step_map h in
private theorem measure_step_bound_with_meet (m : ℤ) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (step_at_integer c.z (m + 1) ⊓ step_at_integer c'.z m) - finite_strict_complete_distance.log_cubed_bound (M := M) (step_at_integer c.z (m + 1) ⊓ step_at_integer c'.z (m + 1)) ≤
      finite_strict_complete_distance.log_cubed_bound (M := M) (step_at_integer c'.z m ⊓ B) - finite_strict_complete_distance.log_cubed_bound (M := M) (step_at_integer c'.z (m + 1) ⊓ B) := by
  have anti : step_at_integer c'.z (m + 1) ≤ step_at_integer c'.z m := step_at_integer_antitone _ (by omega)
  have h₁ : step_at_integer c.z (m + 1) ⊓ step_at_integer c'.z m ≤ step_at_integer c.z (m + 1) ⊓ (step_at_integer c'.z (m + 1) ⊔ step_at_integer c'.z m ⊓ B) :=
    le_inf inf_le_left (submodule_le_imp_sub_le fun w hw => mem_sup_iff_exists_sub_submodule_lattice_operations_2.2 ⟨p w, h.1 _ w hw.1,
      mem_inf_iff_mem_both.2 ⟨Submodule.sub_mem _ hw.2 (sub_unit_le_implies_mem anti (h.1 _ w hw.1)), lower_step_map w⟩⟩)
  have h₂ := valued_lattice.val_meet_diff_le_val_diff (L := M.Sub Unit) (step_at_integer c.z (m + 1))
    (le_sup_left : step_at_integer c'.z (m + 1) ≤ step_at_integer c'.z (m + 1) ⊔ step_at_integer c'.z m ⊓ B)
  have h₃ := finite_strict_complete_distance.modular_law (step_at_integer c'.z (m + 1)) (step_at_integer c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [finite_strict_complete_distance.val_unfold] at h₂
  linarith [finite_strict_complete_distance.rank_mono_2 h₁]

include lower_step_map h in
private theorem cumulative_dimension_bound : finite_strict_complete_distance.log_cubed_bound (M := M) (shift_join (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) n N ⊓ shift_join (step_at_integer c.z) n (N + 1)) -
    finite_strict_complete_distance.log_cubed_bound (shift_join (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) n (N + 1)) ≤ finite_strict_complete_distance.log_cubed_bound B := by
  let F : ℕ → ℝ := fun i => finite_strict_complete_distance.log_cubed_bound (M := M) (step_at_integer c'.z (N + 1 - i) ⊓ B)
  have telescoping_valuation_bound : ∑ i : Fin n, (F (i + 1) - F i) ≤ finite_strict_complete_distance.log_cubed_bound B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i), Finset.sum_range_sub]
    linarith [finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (M := M) (step_at_integer c'.z (N + 1 - (0 : ℕ)) ⊓ B),
      finite_strict_complete_distance.rank_mono_2 (inf_le_right : step_at_integer c'.z (N + 1 - n) ⊓ B ≤ B)]
  refine le_trans ?_ telescoping_valuation_bound
  rw [shift_join, shift_join, shift_join, pi_submodule_inf_eq_inf, rank_iSup_family, rank_iSup_family, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti : step_at_integer c.z (N - i + 1) ≤ step_at_integer c.z (N - i) := step_at_integer_antitone _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact measure_step_bound_with_meet lower_step_map h _

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M)

include hg lower_step_map h in
private theorem lead_bound_by_B (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.rank_in_subset - finite_strict_complete_distance.log_cubed_bound (lead c (n + 1) N (submodule_map_by_matrix 𝔟 (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) g (n + 1) N)) ≤ finite_strict_complete_distance.log_cubed_bound B := by
  have full := hilbert_sieve_degree_difference 𝔟 (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) hg (N := N) (n := n)
    (by rw [step_at_integer_eq_bot_for_large_m c.int (by omega), bot_inf_eq]) (by rw [step_at_integer_eq_top_for_small_m c.int h₁, step_at_integer_eq_top_for_small_m c'.int h₁', inf_idem])
  have le : shift_join (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) (n + 1) (N + 1) ≤
      shift_join (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) (n + 1) N ⊓ shift_join (step_at_integer c.z) (n + 1) (N + 1) :=
    le_inf (shifted_submodule_antitone_decreasing ((step_at_integer_antitone _).inf (step_at_integer_antitone _)) _ _) (shifted_submodule_monotone fun _ => inf_le_left)
  have realized_L_lipschitz := valued_lattice.val_meet_diff_le_val_diff (L := M.Sub (Fin (n + 1))) (𝔟.taylor_series_at g (n + 1)) le
  rw [lead_dim_formula ((hilbert_sieve_le_sieve _ _).trans (shifted_submodule_monotone fun _ => inf_le_left)), submodule_map_by_matrix, inf_assoc]
  simp only [finite_strict_complete_distance.val_unfold, submodule_map_by_matrix] at realized_L_lipschitz full
  linarith [cumulative_dimension_bound (n := n + 1) (N := N) lower_step_map h]

include hg ker lower_step_map h h' in
private theorem relation_bound_two_B : valued_lattice.rel (𝔟.proj_map_x g c) (𝔟.proj_map_x g c') ≤ 2 * finite_strict_complete_distance.log_cubed_bound B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩ : ∃ (N : ℤ) (n : ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N - n ≤ -c.R ∧ N - n ≤ -c'.R :=
    ⟨c.R + c'.R, 2 * (c.R + c'.R), by omega⟩
  set E := submodule_map_by_matrix 𝔟 (fun m => step_at_integer c.z m ⊓ step_at_integer c'.z m) g (n + 1) N
  have hE : E ≤ submodule_map_by_matrix 𝔟 (step_at_integer c.z) g (n + 1) N := inf_le_inf_left _ (shifted_submodule_monotone fun _ => inf_le_left)
  have h_k_exists_2 : E ≤ submodule_map_by_matrix 𝔟 (step_at_integer c'.z) g (n + 1) N := inf_le_inf_left _ (shifted_submodule_monotone fun _ => inf_le_right)
  have hS : lead c (n + 1) N E ≤ lead_from_matrix 𝔟 g c := (lead_monotone_shifted_submodule_hilbert_sieve_2 hE).trans (lead_stabilizes 𝔟 hg h₀ (by omega)).le
  have hS' : lead c (n + 1) N E ≤ lead_from_matrix 𝔟 g c' ⊔ B :=
    (lead_term_bound ker h h' (hE.trans (hilbert_sieve_le_sieve _ _)) (h_k_exists_2.trans (hilbert_sieve_le_sieve _ _))).trans
      (sup_le_sup_right ((lead_monotone_shifted_submodule_hilbert_sieve_2 h_k_exists_2).trans (lead_stabilizes 𝔟 hg h₀' (by omega)).le) _)
  have first : valued_lattice.rel (𝔟.proj_map_x g c) ((swap c).pair_filter_map Unit (lead c (n + 1) N E)) ≤ finite_strict_complete_distance.log_cubed_bound B := by
    rw [valued_lattice.rel, basis_eq_swap_image, inf_eq_right.2 ((swap c).pair_filter_map_monotone _ hS), finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold,
      pair_with_step_bound.pair_filter_map_preserves_measure, pair_with_step_bound.pair_filter_map_preserves_measure, lead_from_matrix_dim 𝔟 hg]
    exact lead_bound_by_B lower_step_map h hg 𝔟 h₀ h₁ h₁'
  have second : valued_lattice.rel ((swap c).pair_filter_map Unit (lead c (n + 1) N E)) (𝔟.proj_map_x g c') ≤ finite_strict_complete_distance.log_cubed_bound B := by
    refine (valued_lattice.rel_mono_left_modular_lattice_metric_2 (((swap c).pair_filter_map_monotone _ hS').trans
      (chain_monotone_trivial ker lower_step_map h.swap h'.swap le_sup_right)) _).trans ?_
    rw [valued_lattice.rel, basis_eq_swap_image, inf_eq_right.2 ((swap c').pair_filter_map_monotone _ le_sup_left), finite_strict_complete_distance.val_unfold,
      finite_strict_complete_distance.val_unfold, pair_with_step_bound.pair_filter_map_preserves_measure, pair_with_step_bound.pair_filter_map_preserves_measure]
    linarith [finite_strict_complete_distance.modular_law (lead_from_matrix 𝔟 g c') B, finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (M := M) (lead_from_matrix 𝔟 g c' ⊓ B)]
  linarith [valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 (𝔟.proj_map_x g c) ((swap c).pair_filter_map Unit (lead c (n + 1) N E)) (𝔟.proj_map_x g c')]
end Projection

theorem distance_bound_four_B {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c c' : pair_with_step_bound M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    valued_lattice.join_meet_val_diff (𝔟.proj_map_x g c) (𝔟.proj_map_x g c') ≤ 4 * finite_strict_complete_distance.log_cubed_bound B := by
  have compl : IsCompl A.submodule_of_sub B.submodule_of_sub :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => mem_bot_sub_unit_to_submodule_iff.1 (sub_unit_le_implies_mem hAB.inf_eq_bot.le (mem_inf_iff_mem_both.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (mem_sup_sub_unit_to_submodule_iff.1 (sub_unit_le_implies_mem hAB.sup_eq_top.ge trivial))⟩
  let p := A.submodule_of_sub.projection B.submodule_of_sub compl
  have ker : ∀ w, w ∈ B.submodule_of_sub ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have lower_step_map : ∀ w, w - p w ∈ B.submodule_of_sub := Submodule.sub_projection_mem compl
  have carry : ∀ {S S' : M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.submodule_of_sub, p w ∈ S'.submodule_of_sub := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_sub_unit_to_submodule_iff.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (sub_unit_le_implies_mem e.le ha).1
  have h₁ : permutation_agreement_data p c c' :=
    ⟨fun m => carry (hs m _ (by simp [step_at_integer])) (he m).1, fun m => carry (hs m _ (by simp [step_at_integer])) (he m).2⟩
  have h₂ : permutation_agreement_data p c' c :=
    ⟨fun m => carry (hs m _ (by simp [step_at_integer])) (he m).1.symm, fun m => carry (hs m _ (by simp [step_at_integer])) (he m).2.symm⟩
  have h₃ : permutation_agreement_data p c c := ⟨fun m => carry (hs m _ (by simp [step_at_integer])) rfl, fun m => carry (hs m _ (by simp [step_at_integer])) rfl⟩
  have h₄ : permutation_agreement_data p c' c' := ⟨fun m => carry (hs m _ (by simp [step_at_integer])) rfl, fun m => carry (hs m _ (by simp [step_at_integer])) rfl⟩
  rw [valued_lattice.symmetric_rel_decomposition]
  linarith [relation_bound_two_B ker lower_step_map h₁ h₄ hg 𝔟, relation_bound_two_B ker lower_step_map h₂ h₃ hg 𝔟]

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
