module

public import Proofs.matrix_submodule_membership
import Proofs.submodule_relation_props

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace concentration_distance_and_product_bounds
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem sum_inl_reindex_eq_inl_comp (x : ι ⊕ κ → A.M.W) :
    multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [mulVec_apply_x, left_inclusion_matrix, matrix_map_int_to_ring]

omit [Fintype ι] in
theorem sum_elim_zero (z : κ → A.M.W) :
    multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  ext (i | k) <;> simp [mulVec_apply_x, right_inclusion_matrix, matrix_map_int_to_ring]

theorem matrix_is_isometry [DecidableEq κ] : (right_inclusion_matrix ι κ).transpose * right_inclusion_matrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, right_inclusion_matrix, Matrix.one_apply, Fintype.sum_sum_type, eq_comm]

theorem inl_eq_flat_bot (S : A.M.Sub (ι ⊕ κ)) : equiv_extension_pointwise_iff (left_inclusion_matrix ι κ) S = g_S_bound (right_inclusion_matrix ι κ) (flat S) := by
  ext x
  simp only [Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, Submodule.mem_bot, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, sum_inl_reindex_eq_inl_comp,
    sum_elim_zero]
  refine ⟨fun ⟨hx, h0⟩ => ⟨fun k => x (.inr k), ?_⟩, ?_⟩
  · have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      ext (i | k)
      exacts [by simpa [sum_inl_reindex_eq_inl_comp] using (congrFun h0 i).symm, rfl]
    exact ⟨e ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, (Submodule.mem_bot ℚ).2 (by rw [sum_inl_reindex_eq_inl_comp]; rfl)⟩

theorem matrix_map_injective_on_subspaces {T T' : A.M.Sub κ} (h : g_S_bound (right_inclusion_matrix ι κ) T = g_S_bound (right_inclusion_matrix ι κ) T') :
    T = T' := by
  classical
  have key (T : A.M.Sub κ) : g_S_bound (right_inclusion_matrix ι κ).transpose (g_S_bound (right_inclusion_matrix ι κ) T) = T := by
    rw [integer_map_map_comp, matrix_is_isometry, g_S_bound, rank_one_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  rw [← key T, h, key]

theorem rank_additivity_decomposition_matrix_rank_submodule_3 (S : A.M.Sub (ι ⊕ κ)) :
    finite_strict_complete_distance.theta_log_map S = finite_strict_complete_distance.theta_log_map (submodule_map_sum_elim_zero S) + finite_strict_complete_distance.theta_log_map (flat S) := by
  classical
  rw [finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) S]
  change _ + finite_strict_complete_distance.theta_log_map (equiv_extension_pointwise_iff (left_inclusion_matrix ι κ) S) = _
  rw [inl_eq_flat_bot, g_S_bound, rank_map_eq_of_split (s := matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ).transpose)
    (by rw [← map_matrix_mul_is_mul, matrix_is_isometry, rank_one_eq_one])]

theorem matrix_composition_commutes_with_map (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    equiv_extension_pointwise_iff s (g_S_bound t S) = g_S_bound t (equiv_extension_pointwise_iff (s * t) S) := by
  dsimp only [equiv_extension_pointwise_iff, g_S_bound]
  rw [map_matrix_mul_is_mul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq]

section section_start_44
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : left_inclusion_matrix ι κ' * p = left_inclusion_matrix ι κ) (h₂ : p * right_inclusion_matrix ι κ = right_inclusion_matrix ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem proj_left_invariant_under_matrix_map : submodule_map_sum_elim_zero (g_S_bound p S) = submodule_map_sum_elim_zero S := by
  show g_S_bound _ (g_S_bound p S) = g_S_bound _ S
  rw [integer_map_map_comp, h₁]

include h₂

theorem flat_of_matrix_map_decomposition : flat (g_S_bound p S) = g_S_bound q (flat S) := by
  apply matrix_map_injective_on_subspaces (ι := ι)
  rw [← inl_eq_flat_bot, matrix_composition_commutes_with_map, h₁, inl_eq_flat_bot, integer_map_map_comp, h₂, integer_map_map_comp]

theorem rank_difference_invariance :
    finite_strict_complete_distance.theta_log_map S - finite_strict_complete_distance.theta_log_map (g_S_bound p S) = finite_strict_complete_distance.theta_log_map (flat S) - finite_strict_complete_distance.theta_log_map (g_S_bound q (flat S)) := by
  rw [rank_additivity_decomposition_matrix_rank_submodule_3 S, rank_additivity_decomposition_matrix_rank_submodule_3 (g_S_bound p S), proj_left_invariant_under_matrix_map h₁, flat_of_matrix_map_decomposition h₁ h₂]
  ring

theorem prime_weight_inequality (ℓ : Nat.Primes) :
    A.local_relation_at_prime ℓ (left_inclusion_matrix ι κ) S + A.local_relation_at_prime ℓ q (flat S) ≤
      A.local_relation_at_prime ℓ (left_inclusion_matrix ι κ') (g_S_bound p S) + A.local_relation_at_prime ℓ p S := by
  classical
  have e := measure_mul_eq_add ℓ (left_inclusion_matrix ι κ') p S
  rw [h₁] at e
  rw [← e]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [inl_eq_flat_bot, inl_eq_flat_bot, flat_of_matrix_map_decomposition h₁ h₂, map_of_inverse ℓ matrix_is_isometry,
    map_of_inverse ℓ matrix_is_isometry, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h₂, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp,
    (A.pl ℓ).T.rel_map_left_inverse matrix_is_isometry]
  rfl

theorem general_weight_inequality :
    A.global_relation_ennreal (left_inclusion_matrix ι κ) S + A.global_relation_ennreal q (flat S) ≤ A.global_relation_ennreal (left_inclusion_matrix ι κ') (g_S_bound p S) + A.global_relation_ennreal p S := by
  exact sum_log_weighted_ineq fun ℓ => prime_weight_inequality h₁ h₂ S ℓ

end section_start_44

def option_sum_equiv_matrix_rank_submodule (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem matrix_product_identity_via_equiv (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    left_inclusion_matrix ι κ' * option_elim_matrix (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v) = left_inclusion_matrix ι κ := by
  classical
  ext i (i' | k)
  · simp [Matrix.mul_apply, left_inclusion_matrix, option_elim_matrix, option_sum_equiv_matrix_rank_submodule, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, left_inclusion_matrix, option_elim_matrix, option_sum_equiv_matrix_rank_submodule]

theorem matrix_commutation_via_equiv (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    option_elim_matrix (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v) * right_inclusion_matrix ι κ = right_inclusion_matrix ι κ' * option_elim_matrix e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | m <;> cases o <;> simp [Matrix.mul_apply, right_inclusion_matrix, option_elim_matrix, option_sum_equiv_matrix_rank_submodule]

theorem box_extend {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.mordell_weil_lattice_step κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S)
    (h : A.mordell_weil_lattice_step ι (submodule_map_sum_elim_zero S) a c X y) :
    ∃ X'', X' + A.global_relation_ennreal (left_inclusion_matrix ι κ) S + X ≤ X'' ∧
      A.mordell_weil_lattice_step (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  induction h' with
  | nil κ T a' c' =>
    obtain ⟨h0, hS⟩ := transfer_vanishing_under_equiv (Equiv.sumEmpty ι κ).symm (t := left_inclusion_matrix ι κ)
      (by
        ext i (j | j)
        · simp only [left_inclusion_matrix, equivalence_permutation_matrix]
          split_ifs <;> simp_all
        · exact isEmptyElim j) h
    refine ⟨X, by simp [h0], ?_⟩
    rw [add_zero]
    convert hS using 1 <;> ext (j | j) <;> first | rfl | exact isEmptyElim j
  | step e v T a' c' X' y' boolean_component_weight _ ih =>
    subst hT
    have h₁ := matrix_product_identity_via_equiv (ι := ι) e v
    have h₂ := matrix_commutation_via_equiv (ι := ι) e v
    obtain ⟨X₁, hX, hr⟩ := ih _ (flat_of_matrix_map_decomposition h₁ h₂ S).symm (by rwa [proj_left_invariant_under_matrix_map h₁])
    have key := mordell_weil_lattice_step.step (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v) S (Sum.elim a a')
      (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hk; exacts [(hk rfl).elim, boolean_component_weight k hk])
      (by convert hr using 1 <;> ext (i | k) <;> simp [option_sum_equiv_matrix_rank_submodule] <;> congr)
    have hn : option_sum_equiv_matrix_rank_submodule ι e none = .inr (e none) := rfl
    refine ⟨_, ?_, by
      convert key using 1; rw [hn, rank_difference_invariance h₁ h₂ S]; simp only [Sum.elim_inr]; ring⟩
    calc _ = (A.global_relation_ennreal (left_inclusion_matrix ι _) S + A.global_relation_ennreal (option_elim_matrix e v) (flat S)) + (X' + X) := by ring
      _ ≤ _ := add_le_add (general_weight_inequality h₁ h₂ S) le_rfl
      _ = _ + (X' + A.global_relation_ennreal (left_inclusion_matrix ι _) (g_S_bound (option_elim_matrix (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v)) S) + X) := by
        ring
      _ ≤ _ := add_le_add le_rfl hX

end concentration_distance_and_product_bounds
end entropy_decomposition_determinant
