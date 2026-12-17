module

public import Proofs.frobenius_ghost_decomp
public import Proofs.arithmetic_progression_measure

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') {ϱ : ℕ}

def truncated_counting_function (ϱ f : ℕ) (x : iteration_data (chain_threshold_structure.iterated_frobenius K p) M) (i : ℕ) : ℝ :=
  sum_val_inf (fun n => (choose_valuation_data p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (iteration_data.val_preserving_map_choice (f + i) (0 : K) (choose_valuation_data p h (f + i) 0 ϱ) x)

theorem main_covering_bound_submodule_filtration_floor_decomposition {I : Type} [Fintype I] {e c : matrix_step_filtration_foundations.pair_with_step_bound M} {Γ Γ₀ Γ₁ : Set ℝ} (C : refined_local_solution_data e α α' ϱ Γ I)
    (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α) (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α') {f i₀ i i' : ℕ} {τ : ℤ → ℝ}
    (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) (hc : compatible_triple e c fun m => choose_valuation_data p h (f + i) (τ m) ϱ) {X : integral_element_structure M}
    (hX : X.bdd_above_condition) (hXe : ∀ u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.map_algEndo u ≤ S) →
      ∀ q, (X.b q).map_algEndo u ≤ X.b q)
    (g₀ : exists_floor_interval (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, exists_floor_interval (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : exists_floor_interval (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ} (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀)
    (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁) (b₀ : val (C.E (C.fin_le_prefix Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.fin_le_prefix Γ₁ δ₁)) ≤ β) :
    valued_lattice.discr_abs_ge_one (iteration_data.val_preserving_map_choice (f + i') (0 : K) (choose_valuation_data p h (f + i') 0 ϱ) (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX))
      ((choose_valuation_data p h (f + i') 0 ϱ).pair_filter_map Unit (iteration_data.val_preserving_map_choice (f + i) (0 : K) c (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (truncated_counting_function h ϱ f (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX) i' - truncated_counting_function h ϱ f (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX) i₀) := by
  have pos : ∀ n, 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos
  have hN : (1 : ℝ) ≤ p ^ f := by exact_mod_cast pos f
  have zero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have product_at_index_definition := (set_inclusion_under_power_submodule_filtration_floor_decomposition_2 p f i₀).trans g₀
  have hx := C.floor_power_scaled_bound (p := p) f
  have lie_algebra_data := C.bounded_function_construction h h₁ h₂ f i₀ (g₀.trans s₀)
  have aeval_support_subset_expansion := C.bounded_function_construction h h₁ h₂ f i' g'
  have h_floor_partition_transfer := C.floor_partition_property_filtration_floor_partition_transfer_2 h h₁ h₂ f zero (product_at_index_definition.trans s₀)
  have rep := C.lift_partition_through_sequence hc (f := fun m k => ⌊p ^ (f + i) * C.a k + τ m⌋) fun k =>
    C.floor_partition_property_filtration_floor_partition_transfer_2 h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, h_chain_3⟩ := C.exists_chain_representing_any_f fun k =>
    (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + slice_function (p ^ i) (τ (C.m k)) (p ^ f * C.a k)
  have of_target : valued_lattice.discr_abs_ge_one (iteration_data.val_preserving_map_choice (f + i) (0 : K) d (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX))
      (iteration_data.val_preserving_map_choice (f + i) (0 : K) c (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX)) ≤ 4 * val (C.E (C.fin_le_prefix Γ₀ δ₀)) := by
    rw [ghost_map_pull_commute, ghost_map_pull_commute]
    refine C.distance_bound_four_B h_chain_3 rep (fun k hk => ?_) _ (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero)
    rw [← C.floor_decomposition_outside_excluded hN (pos i) (hτ _) product_at_index_definition hδ₀ hk]
    congr 1
    push_cast; ring
  have eval_with_bound : C.common_fixed_set C.m (C.bounded_sum_sub (fun k => ⌊(p : ℝ) ^ f * C.a k⌋) (ϱ * p ^ f) (X.cons_derivations (one_point_to_matrix_matrix_step_filtration_foundations (0 : K)) _)) :=
    orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.bounded_sum_satisfies_bound fun m => idempotent_valuation_preserved X (by rw [C.central_idempotent_mul, Set.inter_self])
      (fun q => sub_mem_iff_le.2 (hXe _ (C.lift_preserves m) q)) _ _
  have core := C.weighted_bound_inequality_submodule_filtration_floor_decomposition (x := fun k => ⌊(p : ℝ) ^ f * C.a k⌋) eval_with_bound
    (s := Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (c' := fun k => (p ^ i' : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + slice_function (p ^ i') 0 (p ^ f * C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.correction_term_order_transfer hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.correction_term_order_transfer hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps : (fun n : ℤ => (choose_valuation_data p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p : ℝ) ^ f * C.a k⌋) k} := funext fun n => by
    simp only [(h_floor_partition_transfer n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.ghost_map_decomposition_submodule_filtration_floor_decomposition p hx f i₀ hX (fun k => capped_floor_range (pos _) le_rfl _) lie_algebra_data,
    ← orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.ghost_map_decomposition_submodule_filtration_floor_decomposition p hx f i' hX (fun k => capped_floor_range (pos _) le_rfl _) aeval_support_subset_expansion,
    ← orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.ghost_map_decomposition_submodule_filtration_floor_decomposition p hx f i hX (fun k => capped_floor_range (pos _) (hτ _).1 _) h_chain_3, ← steps] at core
  have card : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) = 2 * (ϱ * p ^ f : ℕ) + 1 := by
    rw [Int.card_Icc, show ((ϱ * p ^ f : ℕ) : ℤ) + 1 - -(ϱ * p ^ f : ℕ) = (2 * (ϱ * p ^ f) + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [aeval_support_subset_expansion.pair_filter_map, truncated_counting_function, truncated_counting_function]
  have L : (0 : ℝ) ≤ 2 * (ϱ * p ^ f : ℕ) + 1 := by positivity
  refine (valued_lattice.triangle_inequality_relation _ _ _).trans ((add_le_add core ((C.diameter_nonexpansive _ _ _).trans of_target)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]

theorem eventually_small_distance (ϱ f : ℕ) {X : integral_element_structure M} (hX : X.bdd_above_condition) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : matrix_step_filtration_foundations.pair_with_step_bound M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.map_algEndo u ≤ S) → ∀ q, (X.b q).map_algEndo u ≤ X.b q) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α' → compatible_triple e c (fun m => choose_valuation_data p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        valued_lattice.discr_abs_ge_one (iteration_data.val_preserving_map_choice j' (0 : K) (choose_valuation_data p h j' 0 ϱ) (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX))
          ((choose_valuation_data p h j' 0 ϱ).pair_filter_map Unit (iteration_data.val_preserving_map_choice j (0 : K) c (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX))) ≤ η := by
  have bdd : BddAbove (Set.range (truncated_counting_function h ϱ f (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => sum_val_inf_le_card_mul _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, truncated_counting_function h ϱ f (iteration_data.gen (chain_threshold_structure.iterated_frobenius K p) f X hX) i)
    (show 0 < η / 4 by positivity))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1) := ⟨_, rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hβ : 0 < η / 2 / L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := exists_chart_structure α α' ϱ (finite_hits_in_interval (q_pow_pos p (f + i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := prime_power_inverse_eventually_small p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin : ∀ a b, ((⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, exists_floor_interval (p ^ (f + i)) (τ m)) ∩ Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => finite_hits_in_interval (q_pow_pos p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := exists_chart_structure α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := prime_power_inverse_eventually_small p hδ₁
  filter_upwards [eventually_ge_atTop (f + i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := elim_2 p h ϱ e h₁ h₂ (Γ := exists_floor_interval (p ^ (f + i')) 0 ∪ (exists_floor_interval (p ^ (f + i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, exists_floor_interval (p ^ (f + i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (finite_hits_in_interval (q_pow_pos p _) _ _ _).union ((finite_hits_in_interval (q_pow_pos p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := exists_floor_interval (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := exists_floor_interval (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, exists_floor_interval (p ^ (f + i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := exists_floor_interval (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := exists_floor_interval (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, exists_floor_interval (p ^ (f + i)) (τ m)))
  refine (main_covering_bound_submodule_filtration_floor_decomposition h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => exists_floor_interval (p ^ (f + i)) (τ m)) (abs_le.1 (C.m_leq_D_n k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
