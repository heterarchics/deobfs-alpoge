module

public import Proofs.balanced_partition_entropy
import Proofs.lattice_weight_antitone
import Proofs.agreement_on_index_sets
import Proofs.density_selection_orbit

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {I I' J : Finset Nat_index_type} {j : ℕ}

def evaluation_continuity_factorization.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : evaluation_continuity_factorization J j) : evaluation_continuity_factorization I j × evaluation_continuity_factorization I' j :=
  (ω.lift_to_power h, ω.lift_to_power h')

theorem evaluation_continuity_factorization.split_map_injective (h : I ⊆ J) (h' : I' ⊆ J) (left_kernel_of_one_minus_eps : J ⊆ I ∪ I') :
    Function.Injective (evaluation_continuity_factorization.split h h' : evaluation_continuity_factorization J j → _) := by
  intro ω ω' e
  simp only [evaluation_continuity_factorization.split, Prod.mk.injEq] at e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (left_kernel_of_one_minus_eps n.2) with hn | hn
  exacts [congrArg (·.1 i ⟨n, hn⟩) e.1, congrArg (·.1 i ⟨n, hn⟩) e.2]

private theorem evaluation_continuity_factorization.map_eq_iff_pointwise_relation {Y : tree_node_tree_pullback_submodule Nat_index_type} {ω ω' : evaluation_continuity_factorization I j} :
    ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y ↔ ∀ i, Y (extend_fin_fun I (ω.1 i)) (extend_fin_fun I (ω'.1 i)) := by
  simp only [funext_iff, evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence, mk_word, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => ⟨fun e => (e _).2 (Y.refl' _),
    fun e _ => ⟨Y.trans' (Y.symm' e), Y.trans' e⟩⟩

theorem evaluation_continuity_factorization.eval_inf_decomposition_indexed_norm_entropy_fiber_3 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : tree_node_tree_pullback_submodule Nat_index_type} (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I')
    (ω ω' : evaluation_continuity_factorization J j) :
    ω.approximation_step_frobenius_approximation_convergence (Y ⊓ Y') = ω'.approximation_step_frobenius_approximation_convergence (Y ⊓ Y') ↔
      (ω.lift_to_power h).approximation_step_frobenius_approximation_convergence Y = (ω'.lift_to_power h).approximation_step_frobenius_approximation_convergence Y ∧ (ω.lift_to_power h').approximation_step_frobenius_approximation_convergence Y' = (ω'.lift_to_power h').approximation_step_frobenius_approximation_convergence Y' := by
  rw [← evaluation_continuity_factorization.restriction_agreement_iff h hY, ← evaluation_continuity_factorization.restriction_agreement_iff h' hY']
  simp only [evaluation_continuity_factorization.map_eq_iff_pointwise_relation, ← forall_and]
  exact forall_congr' fun _ => Setoid.inf_iff_and

private theorem card_image_inf_bound (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : tree_node_tree_pullback_submodule Nat_index_type} (hY : Y.is_pull_family I)
    (hY' : Y'.is_pull_family I') :
    #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y ⊓ Y') : evaluation_continuity_factorization J j → vanishing_on_fh J j)) ≤
      #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y : evaluation_continuity_factorization I j → vanishing_on_fh I j)) *
        #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y' : evaluation_continuity_factorization I' j → vanishing_on_fh I' j)) := by
  let P := fun ω : evaluation_continuity_factorization J j => ((ω.lift_to_power h).approximation_step_frobenius_approximation_convergence Y, (ω.lift_to_power h').approximation_step_frobenius_approximation_convergence Y')
  have hP : Function.FactorsThrough (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y ⊓ Y')) P :=
    fun ⦃_ _⦄ e => (evaluation_continuity_factorization.eval_inf_decomposition_indexed_norm_entropy_fiber_3 h h' hY hY' _ _).2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend P (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y ⊓ Y')) fun _ _ => ∅) ?_
  intro x hx
  obtain ⟨ω, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  exact ⟨P ω, by simp [P], hP.extend_apply _ ω⟩

private theorem card_image_positive (hj : #I ≤ j) (Y : tree_node_tree_pullback_submodule Nat_index_type) :
    (0 : ℝ) < #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y : evaluation_continuity_factorization I j → vanishing_on_fh I j)) := by
  obtain ⟨ω⟩ := evaluation_continuity_factorization.omega_S_nonempty hj
  exact_mod_cast card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ ω)⟩

theorem entropy_union_disjoint_bounds (I I' : Finset Nat_index_type) (hd : Disjoint I I') :
    ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : tree_node_tree_pullback_submodule Nat_index_type, Y.is_pull_family I → Y'.is_pull_family I' →
      entropy_of_partition (Y ⊓ Y') (I ∪ I') j ≤ entropy_of_partition Y I j + entropy_of_partition Y' I' j ∧
      entropy_of_partition Y I j + entropy_of_partition Y' I' j ≤ entropy_of_partition (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C₁, h₁⟩ := measure_approximation_bound I
  obtain ⟨C₂, h₂⟩ := measure_approximation_bound I'
  obtain ⟨C₃, h₃⟩ := measure_approximation_bound (I ∪ I')
  refine ⟨C₁ + C₂ + C₃, fun j left_kernel_of_one_minus_eps Y Y' hY hY' => ?_⟩
  have hI := (card_le_card subset_union_left).trans left_kernel_of_one_minus_eps
  have hI' := (card_le_card subset_union_right).trans left_kernel_of_one_minus_eps
  refine ⟨?_, ?_⟩
  · have := card_image_inf_bound (j := j) subset_union_left subset_union_right hY hY'
    unfold entropy_of_partition
    rw [← Real.log_mul (card_image_positive hI Y).ne' (card_image_positive hI' Y').ne']
    exact Real.log_le_log (card_image_positive left_kernel_of_one_minus_eps _) (by exact_mod_cast this)
  · obtain ⟨-, b₁⟩ := abs_le.1 (h₁ Y j hI)
    obtain ⟨-, b₂⟩ := abs_le.1 (h₂ Y' j hI')
    obtain ⟨a₃, -⟩ := abs_le.1 (h₃ (Y ⊓ Y') j left_kernel_of_one_minus_eps)
    rw [weight_additive_disjoint hd hY hY', mul_add] at a₃
    linarith

private theorem entropy_of_full_index : entropy_of_partition (rescaled_eta I) I j = fiber_weighted_sum I j := by
  have inj : Function.Injective (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (rescaled_eta I) : evaluation_continuity_factorization I j → vanishing_on_fh I j) := by
    refine fun ω ω' e => Subtype.ext (funext fun i => funext fun n => ?_)
    have e' : (fun n : I => extend_fin_fun I (ω.1 i) n) = fun n : I => extend_fin_fun I (ω'.1 i) n :=
      evaluation_continuity_factorization.map_eq_iff_pointwise_relation.1 e i
    simpa [extend_fin_fun] using congrFun e' n
  rw [entropy_of_partition, fiber_weighted_sum, card_image_of_injective _ inj, card_univ]

private theorem entropy_upper_bound_indexed_norm_entropy_fiber (hj : #I ≤ j) (Y : tree_node_tree_pullback_submodule Nat_index_type) : entropy_of_partition Y I j ≤ fiber_weighted_sum I j :=
  Real.log_le_log (card_image_positive hj Y) (by exact_mod_cast card_image_le.trans_eq card_univ)

private theorem card_positive_indexed_norm_entropy_fiber (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (evaluation_continuity_factorization I j) := by
  have := evaluation_continuity_factorization.omega_S_nonempty hj
  exact_mod_cast Fintype.card_pos

private theorem card_functions_upper_bound_via_map : Fintype.card (evaluation_continuity_factorization I j) ≤ Fintype.card (indexed_fin_tuple I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : evaluation_continuity_factorization I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_product_bound_indexed_norm_entropy_fiber (hd : Disjoint I I') :
    ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (evaluation_continuity_factorization I j) * Fintype.card (evaluation_continuity_factorization I' j) : ℝ) ≤
      (2 ^ j) ^ c * Fintype.card (evaluation_continuity_factorization (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := entropy_union_disjoint_bounds I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have left_kernel_of_one_minus_eps : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans left_kernel_of_one_minus_eps
  have hI' := (card_le_card subset_union_right).trans left_kernel_of_one_minus_eps
  have key := (hC j left_kernel_of_one_minus_eps (rescaled_eta I) (rescaled_eta I') le_rfl le_rfl).2
  rw [entropy_of_full_index, entropy_of_full_index] at key
  have hle := entropy_upper_bound_indexed_norm_entropy_fiber left_kernel_of_one_minus_eps (rescaled_eta I ⊓ rescaled_eta I')
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have h_exists_7 : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * j * Real.log 2 := by
    have hX : (j + 1 : ℝ) ≤ 4 * (j * Real.log 2) := by nlinarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1),
      mul_le_mul_of_nonneg_left hX (abs_nonneg C),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * |C|)) (by positivity : (0 : ℝ) ≤ j * Real.log 2)]
  have hW := card_positive_indexed_norm_entropy_fiber left_kernel_of_one_minus_eps
  rw [← Real.log_le_log_iff (mul_pos (card_positive_indexed_norm_entropy_fiber hI) (card_positive_indexed_norm_entropy_fiber hI')) (by positivity),
    Real.log_mul (card_positive_indexed_norm_entropy_fiber hI).ne' (card_positive_indexed_norm_entropy_fiber hI').ne',
    Real.log_mul (by positivity) hW.ne', Real.log_pow, Real.log_pow]
  unfold fiber_weighted_sum at key hle
  linarith

open Classical in
theorem balanced_group_action_existence (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (left_kernel_of_one_minus_eps : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j →
      ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (evaluation_continuity_factorization J j) ≤
        lo * (Fintype.card (evaluation_continuity_factorization I j) * Fintype.card (evaluation_continuity_factorization I' j)) ∧
      (hi : ℝ) * (Fintype.card (evaluation_continuity_factorization I j) * Fintype.card (evaluation_continuity_factorization I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (evaluation_continuity_factorization J j) ∧
      ∀ (a : evaluation_continuity_factorization I j) (a' : evaluation_continuity_factorization I' j),
        #{c | ∃ ω : evaluation_continuity_factorization J j, ((g c).1 • ω.lift_to_power h, (g c).2 • ω.lift_to_power h') = (a, a')} ∈
          Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := Subset.antisymm left_kernel_of_one_minus_eps (union_subset h h')
  obtain ⟨c, hc⟩ := card_product_bound_indexed_norm_entropy_fiber hd
  set D := Fintype.card (indexed_fin_tuple I) * Fintype.card (indexed_fin_tuple I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have union_card_bound : #(I ∪ I') ≤ j := by omega
  have hI := (card_le_card subset_union_left).trans union_card_bound
  have hI' := (card_le_card subset_union_right).trans union_card_bound
  have hW := card_positive_indexed_norm_entropy_fiber union_card_bound
  set N : ℝ := Fintype.card (evaluation_continuity_factorization I j) * Fintype.card (evaluation_continuity_factorization I' j)
  have hN : 0 < N := mul_pos (card_positive_indexed_norm_entropy_fiber hI) (card_positive_indexed_norm_entropy_fiber hI')
  set p : ℝ := Fintype.card (evaluation_continuity_factorization (I ∪ I') j) / N
  have h_prime_contains : p * N = Fintype.card (evaluation_continuity_factorization (I ∪ I') j) := div_mul_cancel₀ _ hN.ne'
  have hp0 : 0 < p := div_pos hW hN
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  have hε : (1 : ℝ) / 2 ^ j < 1 :=
    (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have h_nonneg_product_15 : N ≤ (D : ℝ) ^ 2 ^ j := by
    simp only [N]
    exact_mod_cast (Nat.mul_le_mul (card_functions_upper_bound_via_map (I := I) (j := j))
      (card_functions_upper_bound_via_map (I := I') (j := j))).trans_eq (mul_pow _ _ _).symm
  have hp : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]; push_cast; exact hc j (by omega)
  have hm := orbit_density_selection.log_bound_for_power hk hN h_nonneg_product_15 hp
  push_cast at hm
  obtain ⟨g, hg⟩ := orbit_density_selection.product_density_selection (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨evaluation_continuity_factorization.split h h', evaluation_continuity_factorization.split_map_injective h h' left_kernel_of_one_minus_eps⟩) (p := p) (ε := 1 / 2 ^ j)
    (by rw [card_map, card_univ]; exact h_prime_contains) (by positivity) hε.le
    (m := (2 ^ j) ^ (c + D + 5)) (by push_cast; exact hm)
  set q : ℝ := ((2 ^ j) ^ (c + D + 5) : ℕ) * p with hq
  have zero_character_bounded_denominator : 0 < q := mul_pos (by positivity) hp0
  refine ⟨_, ⌈(1 - 1 / 2 ^ j) * q⌉₊, ⌊(1 + 1 / 2 ^ j) * q⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (by linarith) zero_character_bounded_denominator), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · calc _ = (1 - 1 / 2 ^ j) * q * N := by rw [hq, ← h_prime_contains]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hN.le
  · calc _ ≤ (1 + 1 / 2 ^ j) * q * N :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) zero_character_bounded_denominator.le)) hN.le
      _ = _ := by rw [hq, ← h_prime_contains]; ring
  · simpa [evaluation_continuity_factorization.split] using hg (a, a')

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
