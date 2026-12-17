module

public import Proofs.frobenius_iterate_decomposition
public import Proofs.measure_strip_step_bound

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') {ϱ : ℕ}

def truncated_counting_function (ϱ f : ℕ) (x : transfer_structure_embedding_tower_proportionality (chain_threshold_structure.main_conclusion_under_induction K p) M) (i : ℕ) : ℝ :=
  sum_val_inf (fun n => (choose_valuation_data p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice (f + i) (0 : K) (choose_valuation_data p h (f + i) 0 ϱ) x)

theorem bounded_difference_estimate_submodule_filtration_floor_decomposition {I : Type} [Fintype I] {e c : matrix_step_filtration_foundations.pair_with_step_bound M} {Γ Γ₀ Γ₁ : Set ℝ}
    (C : refined_local_solution_data e α α' ϱ Γ I) (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α) (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α')
    {f i₀ i i' : ℕ} {τ : ℤ → ℝ} (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1)
    (hc : compatible_triple e c fun m => choose_valuation_data p h (f + i) (τ m) ϱ) {X : integral_element_structure M} (hX : X.bdd_above_condition)
    (hXe : ∀ u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.sub_map_by_endomorphism u ≤ S) →
      ∀ q, (X.b q).sub_map_by_endomorphism u ≤ X.b q)
    (g₀ : scaled_product_sum (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, scaled_product_sum (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : scaled_product_sum (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ}
    (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀) (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁)
    (b₀ : val (C.E (C.congr_ae_exp Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.congr_ae_exp Γ₁ δ₁)) ≤ β) :
    valued_lattice.D1_lt_d (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice (f + i') (0 : K) (choose_valuation_data p h (f + i') 0 ϱ) (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX))
      ((choose_valuation_data p h (f + i') 0 ϱ).chain_equals Unit
        (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice (f + i) (0 : K) c (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (truncated_counting_function h ϱ f (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX) i' -
          truncated_counting_function h ϱ f (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX) i₀) := by
  have hN : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
  have hp : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have cast : ∀ n, (p : ℝ) ^ (f + n) = (p : ℝ) ^ f * ((p ^ n : ℕ) : ℝ) := fun n => by
    push_cast; ring
  let x : I → ℤ := fun k => ⌊(p : ℝ) ^ f * C.a k⌋
  let w₀ : I → ℤ := fun k => slice_function (p ^ i₀) 0 ((p : ℝ) ^ f * C.a k)
  let w : I → ℤ := fun k => slice_function (p ^ i) (τ (C.m k)) ((p : ℝ) ^ f * C.a k)
  let w' : I → ℤ := fun k => slice_function (p ^ i') 0 ((p : ℝ) ^ f * C.a k)
  have hx : ∀ k, |x k| ≤ (ϱ * p ^ f : ℕ) := C.floor_power_bound_filtration_floor_partition_transfer (p := p) f
  have hY : C.common_eigenspace_of_embedding C.m (C.bounded_sum_sub x (ϱ * p ^ f) (X.cons_vector (one_point_matrix_matrix_step_filtration_foundations (0 : K)) _)) :=
    orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.energy_bound_for_construction fun n => preserves_idempotent X (by rw [orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.P_mul_eq_P_inter, Set.inter_self])
      (fun q => stable_iff_map_le.2 (hXe _ (C.transitive_via n) q)) _ _
  have r' := C.digit_expansion_membership h h₁ h₂ f i' g'
  obtain ⟨c₂, hc₂⟩ := C.integer_seq_has_cover fun k => (p ^ i : ℕ) * x k + w k
  have e₀ := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.decomposition_with_bounds p (w := w₀) hx f i₀ hX (fun k => range_submodule_filtration_floor_decomposition (hp i₀) le_rfl _)
    (C.digit_expansion_membership h h₁ h₂ f i₀ (g₀.trans s₀))
  have e' := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.decomposition_with_bounds p (w := w') hx f i' hX (fun k => range_submodule_filtration_floor_decomposition (hp i') le_rfl _) r'
  have e₂ := orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.decomposition_with_bounds p (w := w) hx f i hX (fun k => range_submodule_filtration_floor_decomposition (hp i) (hτ _).1 _) hc₂
  have h_basis_ext := C.limit_partition_transfer (f := fun m k => ⌊(p : ℝ) ^ (f + i) * C.a k + τ m⌋) hc fun k =>
      C.floor_partition_property_filtration_floor_partition_transfer_3 h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  have Z_satisfies_relation := C.step_distance_bound_by_compl hc₂ h_basis_ext (fun k hk =>
      (C.floor_decomposition_outside_dense hN (hp i) (hτ _) ((set_inclusion_under_power_submodule_filtration_floor_decomposition_3 p f i₀).trans g₀) hδ₀ hk).symm.trans
        (by congr 1; rw [cast]; ring)) (X.pull (frobenius_power_element K p i)) (γ := one_point_matrix_matrix_step_filtration_foundations (0 : K))
    (by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_3])
  simp only [← gen_pull_identity p f i hX, e₂] at Z_satisfies_relation
  have h_choose_valuation : ∀ n : ℤ, (choose_valuation_data p h f 0 ϱ).z'.step n = C.E {k | n ≤ (-x) k} := fun n => by
    simpa [x, le_neg (a := n)] using (C.floor_partition_property_filtration_floor_partition_transfer_3 h h₁ h₂ f (θ := 0) ⟨le_rfl, one_pos⟩
      ((set_inclusion_under_power_submodule_filtration_floor_decomposition_3 p f i').trans g')).step_backward_equals_lower_level_set (-n)
  have core := C.weighted_sum_bound_via_shifts (w₀ := w₀) (w := w) (w' := w') hY
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg (x k)).trans_le (hx k))))
    (c' := fun k => (p ^ i' : ℕ) * x k + w' k)
    (fun k l e => by simp only [x] at e ⊢; simp only [e, add_le_add_iff_left])
    (C.floor_function_monotone_transfer hN (hp i) (hp i') (θ := τ) (θ' := fun _ => 0) (fun _ => ⟨le_rfl, one_pos⟩)
      (fun k => by rw [← cast]; exact g₁ k) hδ₁)
    (C.floor_function_monotone_transfer hN (hp i₀) (hp i) (Γ₀ := Γ₀) (θ := fun _ => 0) (θ' := τ) hτ
      (fun _ => by rw [← cast]; exact g₀) hδ₀)
  have hcard : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) =
      2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1 := by
    rw [Int.card_Icc]; norm_cast; omega
  rw [hcard] at core
  simp only [truncated_counting_function, h_choose_valuation]
  rw [r'.chain_equals, e', e₀]
  refine (valued_lattice.edist_triangle_inequality _ _ _).trans
    ((add_le_add core ((C.dist_diam_le_dist _ _ _).trans Z_satisfies_relation)).trans ?_)
  nlinarith [(by positivity : (0 : ℝ) ≤ (ϱ * p ^ f : ℕ))]

theorem eventual_small_difference (ϱ f : ℕ) {X : integral_element_structure M} (hX : X.bdd_above_condition) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : matrix_step_filtration_foundations.pair_with_step_bound M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.sub_map_by_endomorphism u ≤ S) →
        ∀ q, (X.b q).sub_map_by_endomorphism u ≤ X.b q) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α' → compatible_triple e c (fun m => choose_valuation_data p h j (τ m) ϱ) →
        ∀ᶠ j' in atTop,
        valued_lattice.D1_lt_d (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j' (0 : K) (choose_valuation_data p h j' 0 ϱ) (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX))
          ((choose_valuation_data p h j' 0 ϱ).chain_equals Unit (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j (0 : K) c (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX))) ≤
            η := by
  have z_sub_x_ne_zero : 0 < η / 8 := by positivity
  obtain ⟨i₀, hi₀⟩ := (frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop
    (f := truncated_counting_function h ϱ f (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX)) fun i => by
      unfold truncated_counting_function sum_val_inf; exact Finset.sum_nonneg fun n _ => valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 _)
    (sub_lt_self _ z_sub_x_ne_zero)).exists
  have ev := eventually_lt_of_limsup_lt (f := atTop) (lt_add_of_pos_right _ z_sub_x_ne_zero)
    (isBoundedUnder_of (u := truncated_counting_function h ϱ f (transfer_structure_embedding_tower_proportionality.gen (chain_threshold_structure.main_conclusion_under_induction K p) f X hX))
      ⟨_, fun i => sum_subunit_bound _ _ _⟩)
  obtain ⟨β, hβ, h_final_3⟩ := exists_pos_mul_lt (half_pos hη) (8 + 16 * (2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1))
  have degree_ne_infinite := irrational_set_intersection_finite (q_pow_pos p (f + i₀)) 0 (-(ϱ : ℝ)) (ϱ + 1)
  obtain ⟨δ₀, hδ₀, hb₀⟩ := exists_phi_range_eq α α' ϱ degree_ne_infinite hβ
  obtain ⟨i₁, hi₁⟩ := prime_power_reciprocal_tends_zero p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ : ∃ i, j = f + i := ⟨j - f, by omega⟩
  obtain ⟨Γ₁, vanishing_eventually, g₁⟩ : ∃ Γ₁ : Set ℝ, (Γ₁ ∩ Set.Icc (-(ϱ : ℝ)) (ϱ + 1)).Finite ∧
      ∀ m : ℤ, |m| ≤ e.R → scaled_product_sum ((p : ℝ) ^ (f + i)) (τ m) ⊆ Γ₁ :=
    ⟨⋃ m ∈ Finset.Icc (-(e.R : ℤ)) e.R, scaled_product_sum ((p : ℝ) ^ (f + i)) (τ m), by
      rw [Set.iUnion₂_inter]
      exact (Finset.finite_toSet _).biUnion fun m _ => irrational_set_intersection_finite (q_pow_pos p _) _ _ _,
      fun m hm => Set.subset_iUnion₂_of_subset m (Finset.mem_Icc.2 (abs_le.1 hm)) subset_rfl⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := exists_phi_range_eq α α' ϱ vanishing_eventually hβ
  obtain ⟨i₂, hi₂⟩ := prime_power_reciprocal_tends_zero p hδ₁
  filter_upwards [eventually_ge_atTop (f + max i₂ i₀), (tendsto_sub_atTop_nat f).eventually ev]
    with j' hj' hu'
  obtain ⟨i', rfl⟩ : ∃ i', j' = f + i' := ⟨j' - f, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hu'
  obtain ⟨I, _, ⟨C⟩⟩ := euclidean_realization_existence p h ϱ e h₁ h₂ (Γ := scaled_product_sum ((p : ℝ) ^ (f + i')) 0 ∪
    scaled_product_sum ((p : ℝ) ^ (f + i₀)) 0 ∪ Γ₁) (.subset (by
      simp only [Set.union_inter_distrib_right]
      exact ((irrational_set_intersection_finite (q_pow_pos p _) 0 _ _).union degree_ne_infinite).union vanishing_eventually)
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl (by linarith))))
  refine (bounded_difference_estimate_submodule_filtration_floor_decomposition h C h₁ h₂ hτ hc hX hXe subset_rfl (fun k => g₁ _ (C.m_leq_D_n k))
    (fun _ ht => .inl (.inl ht)) (fun _ ht => .inl (.inr ht)) (fun _ ht => .inr ht)
    (hi₁ i (by omega)) (hi₂ i' (by omega)) (hb₀ e _ I C fun _ ht => .inl (.inr ht))
    (hb₁ e _ I C fun _ ht => .inr ht)).trans ?_
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
