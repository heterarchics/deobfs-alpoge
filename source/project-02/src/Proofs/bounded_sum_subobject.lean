module

public import Proofs.step_level_submodule

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]

theorem product_subobject_membership {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (singletons_iInf A).1 ↔ ∀ j, s j ∈ submodule_of_sub (A j) := pi_sub_mem_iff A s
theorem map_projection_membership {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ submodule_of_sub (S.map (mv_polynomial_var_image K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e : ∀ s : Fin n → M.W, base_tag_true M.W (mv_polynomial_var_image K n j) s = fun _ => s j := fun s =>
    entropy_decomposition_determinant.matrix_vecMul_of_selection_matrix (fun _ => j) (mv_polynomial_var_image K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [mem_constant_submodule_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem idempotent_valuation_preserved (X : integral_element_structure M) {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hu : u * u = u) (hX : ∀ e, (X.b e).filter_structure_shift_lift_convexity u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.truncation_submodule γ q).filter_structure_shift_lift_convexity u.1 := by
  refine (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_splits_iff_invariant hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st : (((X.b e).reindex_T (matrix_to_companion_matrix γ e)).map (trunc K q e)).filter_structure_shift_lift_convexity u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.2 (matroid_structure_entropy_decomposition_determinant_2.end_commutes_with_matrix_linear_combination u.1 _ s ▸ hX e _ hs), matroid_structure_entropy_decomposition_determinant_2.end_commutes_with_matrix_linear_combination u.1 _ s⟩
  have le : ((X.b e).reindex_T (matrix_to_companion_matrix γ e)).map (trunc K q e) ≤ X.truncation_submodule γ q :=
    le_iSup (fun e => ((X.b e).reindex_T (matrix_to_companion_matrix γ e)).map (trunc K q e)) e
  exact ((matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_splits_iff_invariant hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))

theorem subsequence_membership_via_arithmetic_index (X : integral_element_structure M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (good_tuple_structure_truncated_gauge_approximation.pull r (X.truncation_submodule γ) n).1) (scaled_chain_ratio_function : Fin m → Fin n)
    (hix : ∀ b, (scaled_chain_ratio_function b : ℕ) = r * b + ρ) : (fun b => s (scaled_chain_ratio_function b)) ∈ (X.truncation_submodule γ m).1 := by
  have hr : 0 < r := by omega
  have hL : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt : ∀ b : Fin ((n + r - 1 - ρ) / r), r * b + ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.1 ((iInf_le (fun ρ : Fin r => (X.truncation_submodule γ _).reindex_T (indicator_one K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [entropy_decomposition_determinant.matrix_vecMul_of_selection_matrix (fun b => (⟨_, lt b⟩ : Fin n)) (indicator_one K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.map_trunc_compatibility_filtration_winding_number_lattice_2 hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [entropy_decomposition_determinant.matrix_vecMul_of_selection_matrix (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)

theorem integer_division_comparison {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)

namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
variable {F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I} {x : I → ℤ}
theorem homogeneous_eval_membership_relation.membership_in_step_infimum {c : matrix_step_filtration_foundations.pair_with_step_bound M} {f : I → ℤ} (hc : F.homogeneous_eval_membership_relation c f) (X : integral_element_structure M) (γ : Matrix (Fin 2) (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ submodule_of_sub (X.stab_sup_pi γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.truncation_submodule γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ submodule_of_sub (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have e₁ : ∀ i : Fin (2 * c.R + 1), c.z.step (c.R - i + if (i : ℕ) < j then 1 else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.borel_step]; congr 1; split_ifs <;> simp
  have e₂ : c.z.step (c.R - j + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by rw [← hc.borel_step]; simp
  have e₃ : c.z'.step (j - c.R) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by rw [← hc.chain_backward_step_eq_level_set]; simp
  simp only [integral_element_structure.stab_sup_pi, e₁, e₂, e₃, mem_inf_iff_mem_both, mem_sup_sub_unit_to_submodule_iff, map_projection_membership]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, frame_derivative_formula, e⟩, hy⟩
    have hj := product_subobject_membership.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, product_subobject_membership.1 hs', ?_⟩
    rw [← F.mem_submodule_iff_fixed.1 hy, ← e, map_add, proj_zero_on_disjoint frame_derivative_formula (B := {k | f k ≤ c.R - (j : ℕ)}) (by tiles), add_zero]
    exact proj_agree_on_submodule hj (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, product_subobject_membership.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R - (j : ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (proj_mem_closure_of_transfer hj (by tiles)), ?_⟩, proj_mem_closure_of_transfer hj (by tiles)⟩
    have := F.central_proj_split Set.univ {k | f k = c.R - (j : ℕ)} (s j)
    rw [Set.univ_inter, central_proj_univ] at this
    exact add_neg_eq_iff_eq_add.2 this.symm

variable (F x) in
def bounded_sum_sub (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ singletons_iInf fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    singletons_iInf fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    singletons_iInf fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem bounded_sum_membership {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ submodule_of_sub (F.bounded_sum_sub x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ submodule_of_sub (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, frame_derivative_formula, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_sup_mem_iff.1 ht
    refine ⟨s, hs, product_subobject_membership.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.mem_submodule_iff_fixed.1 (product_subobject_membership.1 ht' i), Pi.add_apply, map_add,
      proj_zero_on_disjoint (product_subobject_membership.1 frame_derivative_formula i) (B := {k | x k ≤ R - (i : ℕ)}) (by tiles), add_zero]
    exact proj_agree_on_submodule (product_subobject_membership.1 hs' i) (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_sup_mem_iff.2 ⟨s, ⟨hs, product_subobject_membership.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R - (i : ℕ)}ᶜ) (s i), product_subobject_membership.2 fun i =>
        Submodule.neg_mem _ (proj_mem_closure_of_transfer (hs' i) (by tiles)), funext fun i => ?_⟩,
      product_subobject_membership.2 fun i => proj_mem_closure_of_transfer (hs' i) (by tiles)⟩, funext fun _ => ?_⟩
    swap
    · exact (mulVec_apply_x _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.central_proj_split Set.univ {k | x k = R - (i : ℕ)} (s i)
    rw [Set.univ_inter, central_proj_univ] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem bounded_sum_satisfies_bound {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (left_kernel_of_one_minus_eps : ∀ m, J.filter_structure_shift_lift_convexity (F.p {k | h k = m})) :
    F.common_fixed_set h (F.bounded_sum_sub x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := bounded_sum_membership.1 hw
  refine bounded_sum_membership.2 ⟨_, left_kernel_of_one_minus_eps m s hs, fun i => proj_mem_closure_of_transfer (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, central_proj_compose, Set.inter_comm]

theorem bounded_sum_val_bound {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : integral_element_structure M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    val (F.bounded_sum_sub x R (X.truncation_submodule γ _)) ≤ X.rank_in_subset := by
  obtain ⟨c, rfl, hc⟩ := F.adjoin_root_element_decomposition hx
  rw [← integral_element_structure.swap_image_rank_one hγ X c, ← F.val_of_sort_preserved (-x)]
  refine valued_lattice.val_monotone_modular_lattice_metric_2 (sort_le_subunit_criterion fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := bounded_sum_membership.1 hz
  have comp : ∀ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)}
      (∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i)) = F.p {k | x k = c.R - (i : ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => proj_zero_on_disjoint (F.proj_mem_submodule _ _) ?_) (by simp), central_proj_compose, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    tiles
  by_cases hn : |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j : Fin (2 * c.R + 1) := ⟨(n + c.R).toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = n + c.R := Int.toNat_of_nonneg (by omega)
    refine sub_unit_le_implies_mem (le_iSup _ j) ((hc.membership_in_step_infimum X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact proj_zero_implies_mem_closure (hs' i) ((comp i).symm.trans (proj_zero_on_disjoint hz' (by tiles))) (by tiles)
      · simpa using hs' i
    · exact (comp j).symm.trans (proj_agree_on_submodule hz' (by tiles))
  · rw [proj_zero_on_disjoint hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _

theorem pull_smul_commutes {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : integral_element_structure M) (Λ : chain_threshold_structure K) (s₀ : OnePoint K) {w : I → ℤ}
    (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c fun k => Λ.q * x k + w k) :
    (X.pull Λ).proj_map_2 (one_point_to_matrix_matrix_step_filtration_foundations s₀) c = F.full_step_window_sub (-x) (F.full_step_window_sub w (F.bounded_sum_sub x R (X.truncation_submodule (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s₀)) _))) := by
  have det : ∀ s : OnePoint K, (one_point_to_matrix_matrix_step_filtration_foundations s).det ≠ 0 := fun s => by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, Λ.q = r + 1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.adjoin_root_element_decomposition (f := fun k => Λ.q * x k + w k) (R := Λ.q * R + r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [integral_element_structure.proj_map_z_equiv_invariance (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine valued_lattice.val_antisymm (iSup_le fun j => submodule_le_imp_sub_le fun y hy => ?_) ?_
  swap
  · rw [val_of_sort_preserved, val_of_sort_preserved, finite_strict_complete_distance.val_unfold ((X.pull Λ).proj_map_2 _ _), integral_element_structure.swap_image_rank_one (det s₀), (X.pull_scales Λ).1]
    exact bounded_sum_val_bound hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.membership_in_step_infimum _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩ : ∃ b₀ ρ : ℕ, ρ < Λ.q ∧ (j : ℕ) = Λ.q * b₀ + ρ :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = r - ρ := ⟨_, rfl⟩
  have tag_of : ∀ b : ℕ, (d.R : ℤ) - (Λ.q * b + ρ : ℕ) = Λ.q * (R - b) + u := fun b => by rw [hR, hu]; push_cast; ring
  have lex : ∀ (a v : ℤ) k, u ≤ v → v ≤ u + 1 → (Λ.q * a + v ≤ Λ.q * x k + w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => integer_division_comparison (by omega) (by omega) (hw k).1 (hw k).2
  have top : {k | Λ.q * x k + w k = d.R - (j : ℕ)} = {k | x k = R - b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R - b₀) u k le_rfl (by omega)
    have h₂ := lex (R - b₀) (u + 1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, tag_of]
    omega
  rw [top]
  by_cases hb : b₀ < 2 * R + 1
  swap
  · rw [proj_zero_on_disjoint (F.mem_submodule_iff_fixed.2 (F.central_proj_univ _)) (B := {k | x k = R - b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt : ∀ b : Fin (2 * R + 1), Λ.q * b + ρ < 2 * d.R + 1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let scaled_chain_ratio_function : Fin (2 * R + 1) → Fin (2 * d.R + 1) := fun b => ⟨_, lt b⟩
  have hf : ∀ b : Fin (2 * R + 1), s (scaled_chain_ratio_function b) ∈ submodule_of_sub (F.E {k | (R : ℤ) - (b : ℕ) < x k ∨
      (R : ℤ) - (b : ℕ) = x k ∧ u + (if (b : ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine sub_unit_le_implies_mem (closure_monotone_central_idempotent_projection fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (scaled_chain_ratio_function b))
    have e : (scaled_chain_ratio_function b : ℕ) < j ↔ (b : ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, scaled_chain_ratio_function, tag_of, add_assoc] using hk
  rw [integral_element_structure.pull_lattice_eq_scaled_pull] at hs
  have left_kernel_of_one_minus_eps := subsequence_membership_via_arithmetic_index X (det _) hρ (m := 2 * R + 1) (by rw [hR]; nlinarith) hs scaled_chain_ratio_function fun _ => rfl
  have h₁ := projection_in_sort (f := w) (n := u)
    ((bounded_sum_membership (x := x)).2 ⟨_, left_kernel_of_one_minus_eps, fun b => sub_unit_le_implies_mem (closure_monotone_central_idempotent_projection (by intro; tiles)) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => proj_mem_closure_of_transfer (hf b) (by split_ifs <;> tiles))
  have h₂ := projection_in_sort (f := -x) (n := -(R - b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [central_proj_compose]; exact proj_mem_closure_of_transfer (hf b) (by split_ifs <;> tiles))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), central_proj_compose, central_proj_compose] at h₂
  · rw [show j = scaled_chain_ratio_function ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [proj_agree_on_submodule (F.mem_submodule_iff_fixed.2 (F.central_proj_univ _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R - b₀ ∧ w k = u})] at h₂
    tiles
  · have : (b : ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [central_proj_compose, central_proj_compose]
    exact proj_zero_on_disjoint (hf b) (by tiles)
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
