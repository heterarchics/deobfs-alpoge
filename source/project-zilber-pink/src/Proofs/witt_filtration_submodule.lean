module
public import Proofs.shifted_submodule_sequence

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def ones_matrix (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem evaluation_at_empty_index_equals_sum_of_components {n : ℕ} (x : Fin n → M.W) : multiplicative_action_instance M.W (ones_matrix K n) x () = ∑ i, x i := by
  simp [mulVec_apply_x, ones_matrix]

variable (c : pair_with_step_bound M) (n : ℕ) (N : ℤ)

def sup_of_scaled_elements : M.Sub (Fin n) := holds_for_small_eta (fun m => approx_star c.z m ⊓ approx_star c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit :=
    ((S ⊔ holds_for_small_eta (approx_star c.z) n (N + 1)) ⊓ sup_of_scaled_elements c n N).map (ones_matrix K n)

def weighted_sum_shifted_submodule_hilbert_sieve (x : Fin n → M.W) : M.W := ∑ i : Fin n, probability_x c (N - i) (x i)

variable {c n N}

theorem coefficient_extraction_identity_shifted_submodule_hilbert_sieve (x : Fin n → M.W) (i : Fin n) : probability_x c (N - i) (weighted_sum_shifted_submodule_hilbert_sieve c n N x) =
    probability_x c (N - i) (x i) := by
  rw [weighted_sum_shifted_submodule_hilbert_sieve, map_sum, Finset.sum_eq_single i
    (fun j _ hj => projection_orthogonal c (fun h => hj (Fin.ext (by omega))) _) (by simp), projection_idempotent_shifted_submodule_hilbert_sieve]

theorem lead_monotone_shifted_submodule_hilbert_sieve_3 {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem membership_in_construction_characterization {x : Fin n → M.W} :
    x ∈ (holds_for_small_eta (approx_star c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (approx_star c.z (N - i + 1)).submodule_of_sub := by
  rw [shifted_submodule_membership]; simp only [add_sub_right_comm]

private theorem coefficient_vanishes_in_construction {x : Fin n → M.W} (hx : x ∈ (holds_for_small_eta (approx_star c.z) n (N + 1)).1) (i : Fin n) :
    probability_x c (N - i) (x i) = 0 :=
  carrier_mem_iff_vanishing_below.1 (membership_in_construction_characterization.1 hx i) _ (lt_add_one _)

private theorem shift_fix_on_valid {d : Fin n → M.W} (hd : d ∈ (sup_of_scaled_elements c n N).1) (i : Fin n) :
    probability_x c (N - i) (d i) = d i := by
  have h : d i ∈ (approx_star c.z (N - i) ⊓ approx_star c.z' (-(N - i))).submodule_of_sub := shifted_submodule_membership.1 hd i
  exact coeff_idempotent_on_intersection (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_inf_sub_unit_to_submodule_iff.1 h).1 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_inf_sub_unit_to_submodule_iff.1 h).2

private theorem shift_preserves_validity (x : Fin n → M.W) : (fun i : Fin n => probability_x c (N - i) (x i)) ∈ (sup_of_scaled_elements c n N).1 := by
  unfold sup_of_scaled_elements
  exact shifted_submodule_membership.2 fun i => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_inf_sub_unit_to_submodule_iff.2 ⟨pr_maps_to_D_X c _ _, projection_in_step_zprime c _ _⟩

private theorem weight_sum_formula_shifted_submodule_hilbert_sieve {d : Fin n → M.W} (hd : d ∈ (sup_of_scaled_elements c n N).1) :
    weighted_sum_shifted_submodule_hilbert_sieve c n N d = ∑ i, d i :=
  Finset.sum_congr rfl fun i _ => shift_fix_on_valid hd i

private theorem residual_in_bounded_set {x : Fin n → M.W} (hx : x ∈ (holds_for_small_eta (approx_star c.z) n N).1) :
    x - (fun i : Fin n => probability_x c (N - i) (x i)) ∈ (holds_for_small_eta (approx_star c.z) n (N + 1)).1 :=
  membership_in_construction_characterization.2 fun i => subtract_coeff_stays_in_next_submodule (shifted_submodule_membership.1 hx i)

variable {S : M.Sub (Fin n)} (hS : S ≤ holds_for_small_eta (approx_star c.z) n N)
include hS

theorem lead_membership_iff {w : M.W} : w ∈ (lead c n N S).submodule_of_sub ↔ ∃ x ∈ S.1, weighted_sum_shifted_submodule_hilbert_sieve c n N x = w := by
  rw [lead, matroid_structure_entropy_decomposition_determinant_4.Sub.map_sub_carrier_iff_exists_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hd⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.1 hy
    obtain ⟨s, hs, u, hu, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.1 hy
    refine ⟨s, hs, ?_⟩
    rw [evaluation_at_empty_index_equals_sum_of_components, ← weight_sum_formula_shifted_submodule_hilbert_sieve hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, map_add, coefficient_vanishes_in_construction hu i, add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => probability_x c (N - i) (x i), matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.2 ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.2
      ⟨x, hx, _, neg_mem (residual_in_bounded_set (hS hx)), by abel⟩, shift_preserves_validity x⟩, ?_⟩
    rw [evaluation_at_empty_index_equals_sum_of_components]
    rfl

theorem lead_measure_decomposition : finite_strict_complete_distance.theta_log_map (lead c n N S) =
    finite_strict_complete_distance.theta_log_map S - finite_strict_complete_distance.theta_log_map (M := M) (S ⊓ holds_for_small_eta (approx_star c.z) n (N + 1)) := by
  have existence_of_differentiable_determinant_function : (S ⊔ holds_for_small_eta (approx_star c.z) n (N + 1)) ⊓ sup_of_scaled_elements c n N ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (ones_matrix K n) ⊥ = ⊥ := by
    refine le_bot_iff.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun y hy => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 ?_)
    obtain ⟨hT, h0⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.1 hy
    have hd := (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.1 hT).2
    have hs : ∑ j, y j = 0 := (evaluation_at_empty_index_equals_sum_of_components (K := K) y).symm.trans (congrFun (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.1 h0) ())
    refine funext fun i => ?_
    show y i = 0
    rw [← shift_fix_on_valid hd i, ← coefficient_extraction_identity_shifted_submodule_hilbert_sieve, weight_sum_formula_shifted_submodule_hilbert_sieve hd, hs, map_zero]
  have hinf : (S ⊔ holds_for_small_eta (approx_star c.z) n (N + 1)) ⊓ sup_of_scaled_elements c n N ⊓ holds_for_small_eta (approx_star c.z) n (N + 1) = ⊥ := by
    refine le_bot_iff.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun y hy => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 (funext fun i => ?_))
    obtain ⟨hT, hy⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.1 hy
    rw [← shift_fix_on_valid (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.1 hT).2 i]
    exact coefficient_vanishes_in_construction hy i
  have hsup : (S ⊔ holds_for_small_eta (approx_star c.z) n (N + 1)) ⊓ sup_of_scaled_elements c n N ⊔ holds_for_small_eta (approx_star c.z) n (N + 1) =
      S ⊔ holds_for_small_eta (approx_star c.z) n (N + 1) := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le ?_ le_sup_right)
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun x hx => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.2 ⟨fun i => probability_x c (N - i) (x i),
      matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.2 ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff.2 ⟨x, hx, _, neg_mem (residual_in_bounded_set (hS hx)), by abel⟩,
        shift_preserves_validity x⟩, _, residual_in_bounded_set (hS hx), by abel⟩
  have h1 := finite_strict_complete_distance.rank_map_decomposition (ones_matrix K n) ((S ⊔ holds_for_small_eta (approx_star c.z) n (N + 1)) ⊓ sup_of_scaled_elements c n N)
  have h2 := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation ((S ⊔ holds_for_small_eta (approx_star c.z) n (N + 1)) ⊓ sup_of_scaled_elements c n N) (holds_for_small_eta (approx_star c.z) n (N + 1))
  have h3 := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation S (holds_for_small_eta (approx_star c.z) n (N + 1))
  rw [existence_of_differentiable_determinant_function, finite_strict_complete_distance.rank_bot_zero] at h1
  rw [hsup, hinf, finite_strict_complete_distance.rank_bot_zero] at h2
  rw [lead]
  linarith
omit hS

private theorem lead_congruence {n' : ℕ} {N' : ℤ} {A : M.Sub (Fin n)} {A' : M.Sub (Fin n')}
    (hA : A ≤ holds_for_small_eta (approx_star c.z) n N) (hA' : A' ≤ holds_for_small_eta (approx_star c.z) n' N')
    (h : ∀ w, (∃ x ∈ A.1, weighted_sum_shifted_submodule_hilbert_sieve c n N x = w) ↔ ∃ x ∈ A'.1, weighted_sum_shifted_submodule_hilbert_sieve c n' N' x = w) :
    lead c n N A = lead c n' N' A' :=
  le_antisymm (matroid_structure_entropy_decomposition_determinant_4.Sub.injective_order fun w hw => (lead_membership_iff hA').2 ((h w).1 ((lead_membership_iff hA).1 hw)))
    (matroid_structure_entropy_decomposition_determinant_4.Sub.injective_order fun w hw => (lead_membership_iff hA).2 ((h w).2 ((lead_membership_iff hA').1 hw)))

private theorem weight_cons_zero (x : Fin n → M.W) :
    weighted_sum_shifted_submodule_hilbert_sieve c (n + 1) (N + 1) (Fin.cons 0 x : Fin (n + 1) → M.W) = weighted_sum_shifted_submodule_hilbert_sieve c n N x := by
  rw [weighted_sum_shifted_submodule_hilbert_sieve, weighted_sum_shifted_submodule_hilbert_sieve, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one,
    add_sub_add_right_eq_sub]

private theorem weight_truncation (h : N - n < -(c.R : ℤ)) (y : Fin (n + 1) → M.W) :
    weighted_sum_shifted_submodule_hilbert_sieve c n N (multiplicative_action_instance M.W (trunc K n (n + 1)) y) = weighted_sum_shifted_submodule_hilbert_sieve c (n + 1) N y := by
  rw [trunc_cast_identity (Nat.le_succ n), weighted_sum_shifted_submodule_hilbert_sieve, weighted_sum_shifted_submodule_hilbert_sieve, Fin.sum_univ_castSucc, Fin.val_last,
      coeff_vanishes_below_neg_radius h, add_zero]
  rfl

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : integral_element_structure M)

def lead_from_matrix (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (main_result 𝔟 (approx_star c.z) g (2 * c.R + 1) c.R)

private theorem graded_bounded_intersection :
    main_result 𝔟 (approx_star c.z) g n N ⊓ holds_for_small_eta (approx_star c.z) n (N + 1) = main_result 𝔟 (approx_star c.z) g n (N + 1) := by
  rw [main_result, main_result, inf_assoc, inf_eq_right.2 (shifted_submodule_antitone_decreasing (step_at_integer_antitone c.z) n N)]

variable (hg : g.det ≠ 0)
include hg

theorem graded_module_measure (c : pair_with_step_bound M) : finite_strict_complete_distance.theta_log_map (lead_from_matrix 𝔟 g c) = 𝔟.rank_in_subset := by
  rw [lead_from_matrix, lead_measure_decomposition (hilbert_sieve_le_sieve 𝔟 (approx_star c.z)), graded_bounded_intersection]
  exact telescoping_step_equality 𝔟 (approx_star c.z) hg (step_eq_bot_above_range c.int (by omega)) (step_eq_top_below_range c.int (by omega))

private theorem lead_graded_stability (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (main_result 𝔟 (approx_star c.z) g (n + 1) (N + 1)) =
        lead c n N (main_result 𝔟 (approx_star c.z) g n N) := by
  refine lead_congruence (hilbert_sieve_le_sieve 𝔟 _) (hilbert_sieve_le_sieve 𝔟 _) fun w => ?_
  rw [bottom_step_map_identity 𝔟 (approx_star c.z) hg (step_eq_bot_above_range c.int (m := N + 1) (by omega))]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, by rw [cons_zero_shift_identity, weight_cons_zero]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, by rw [cons_zero_shift_identity, weight_cons_zero]⟩

private theorem lead_graded_stability_low (h : N - n < -(c.R : ℤ)) :
    lead c (n + 1) N (main_result 𝔟 (approx_star c.z) g (n + 1) N) = lead c n N (main_result 𝔟 (approx_star c.z) g n N) := by
  refine lead_congruence (hilbert_sieve_le_sieve 𝔟 _) (hilbert_sieve_le_sieve 𝔟 _) fun w => ?_
  rw [← top_step_trunc_identity 𝔟 (approx_star c.z) hg (step_eq_top_below_range c.int (m := N - n) h.le)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hy, weight_truncation h y⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact ⟨y, hy, (weight_truncation h y).symm⟩

theorem lead_graded_equals_module (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (main_result 𝔟 (approx_star c.z) g n N) =
    lead_from_matrix 𝔟 g c := by
  induction n generalizing N with
  | zero => omega
  | succ n ih =>
    rcases h₀.lt_or_eq with h | rfl
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by ring⟩
      rw [lead_graded_stability 𝔟 hg (n := n) (N := N') (by omega)]
      apply ih <;> omega
    · by_cases hn : n = 2 * c.R
      · subst hn
        rfl
      · rw [lead_graded_stability_low 𝔟 hg (n := n) (N := c.R) (by omega)]
        apply ih <;> omega

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
