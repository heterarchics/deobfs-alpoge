module

public import Proofs.adherence_kernel_valuation
public import Proofs.entropy_gaussian_kernel_identities

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {I : Finset Nat_index_type} {x : path_x Nat_index_type} {j : ℕ}

theorem entropy_log_card_bound_delta_kernel_encoding (Y : tree_node_tree_pullback_submodule Nat_index_type) : entropy_of_partition Y I j ≤ 2 ^ j * Real.log (Fintype.card (indexed_fin_tuple I)) := by
  have hc : (univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (I := I) (j := j) Y)).card ≤ Fintype.card (indexed_fin_tuple I) ^ 2 ^ j :=
    (card_image_le.trans_eq card_univ).trans ((Fintype.card_subtype_le _).trans_eq (by simp))
  have hl := Real.log_pow (Fintype.card (indexed_fin_tuple I) : ℝ) (2 ^ j)
  push_cast at hl
  rw [entropy_of_partition, ← hl]
  obtain h | h := Nat.eq_zero_or_pos (univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (I := I) (j := j) Y)).card
  · rw [h, Nat.cast_zero, Real.log_zero]; exact_mod_cast Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hc)

private theorem summation_by_parts_discrete {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ (f := fun i => e i * L i.castSucc),
    Fin.sum_univ_castSucc (f := fun i => e i * L i.succ)]
  simp only [h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero, Fin.succ_castSucc]

def basis_matrix_lift {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : weighted_family (Fin (N i)) :=
  fiber_weight_sum (Fin (N i)) (fun α => if α ≤ i then e α * log_ratio_expr j else 0)
    (-(e i * log_ratio_expr j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem monotone_encoding_with_log_bound (hx : is_valid_indexed_element I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧
    (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : evaluation_continuity_factorization I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (indexed_fin_tuple I))) ∧
      (canonical_energy_state I j x).structure_dominance_transitive_closure ((weighted_family.iInf_mem_x (basis_matrix_lift e N j)).preimage_2 f) ∧
      (weighted_family.pair_bounded _).structure_dominance_transitive_closure ((weighted_family.iInf_mem_x (basis_matrix_lift 0 N j)).preimage_2 f) := by
  obtain ⟨n, e, he, he0, hE⟩ := isometric_Lp_embedding fun _ => kernel_elements_positive (x := x)
  have hP : x.is_admissible_path_admissible_path_inner_product := ⟨I, hx.2⟩
  let Y : Fin (n + 2) → tree_node_tree_pullback_submodule Nat_index_type := Fin.snoc (x ∘ e) ⊤
  have h_continuous_ext : ∀ m : Fin (n + 1), Y m.castSucc = x (e m) := fun m => by simp [Y]
  have eval_option_bound : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a => rw [h_continuous_ext, h_continuous_ext]; exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have log_height_nonneg : Y 0 = ⊥ := by rw [← Fin.castSucc_zero, h_continuous_ext, he0, hx.1.2 0 le_rfl]
  refine ⟨n + 1, e, he.monotone, fun i => he0 ▸ he.monotone (Fin.zero_le i), fun j hj => ?_⟩
  obtain ⟨N, f, hN, hf⟩ := exists_extension_mod_p_pow hj Y eval_option_bound (log_height_nonneg ▸ bot_le) (by simp [Y])
  have norm_from_origin_bound_4 : ∀ Z : tree_node_tree_pullback_submodule Nat_index_type, 0 ≤ entropy_of_partition Z I j := fun _ => Real.log_natCast_nonneg _
  refine ⟨N, f, fun i => ?_, relation_from_weight_and_data (option_rec I j x (common_energy_set_of_element x))
    ((delta_function_structure.iInf_mem_x fun i => identity_delta_kernel_encoding _ _ _).preimage_2 f) ?_ ?_ ?_, relation_from_weight_and_data (delta_function_structure.pair_bounded _)
    ((delta_function_structure.iInf_mem_x fun i => identity_delta_kernel_encoding _ _ _).preimage_2 f) (fun _ => Or.inl rfl)
    (fun _ β β' h => f.injective (funext fun i => h ⟨i, none⟩ rfl)) ?_⟩
  · rw [hN]; linarith [norm_from_origin_bound_4 (Y i.succ), entropy_log_card_bound_delta_kernel_encoding (I := I) (j := j) (Y i.castSucc)]
  · rintro (_ | ⟨u, hu⟩)
    · exact Or.inl rfl
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    exact Or.inr ⟨⟨α.succ, some α.succ⟩, by simp [weighted_family.preimage_2, weighted_family.iInf_mem_x, basis_matrix_lift, fiber_weight_sum, canonical_energy_state, extended_state_with_energy_construction]⟩
  · rintro (_ | ⟨u, hu⟩) β β' h
    · exact f.injective (funext fun i => h ⟨i, none⟩ rfl)
    obtain ⟨α, -, rfl⟩ := mem_image.1 (hE ▸ hu)
    show evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence _ β = evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence _ β'
    rw [← h_continuous_ext]
    refine (hf _ β β').2 fun i hi => h ⟨i, some α.succ⟩ ?_
    simp [weighted_family.preimage_2, weighted_family.iInf_mem_x, basis_matrix_lift, fiber_weight_sum, canonical_energy_state, extended_state_with_energy_construction, Fin.castSucc_le_castSucc_iff.1 hi]
  · have hs := summation_by_parts_discrete e he0 (fun m => entropy_of_partition (Y m) I j) (by simp [Y, top_element_measure_zero])
    simp only [h_continuous_ext] at hs
    show -weighted_integral x I j ≤ ∑ i, -(e i * log_ratio_expr j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [partition_sum_formula hP e he he0 (hE ▸ x_has_min_set hP), ← hs, mul_sum, ← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [Fintype.card_fin, hN, h_continuous_ext]; ring)
  · simp [weighted_family.preimage_2, weighted_family.iInf_mem_x, basis_matrix_lift, fiber_weight_sum, weighted_family.pair_bounded]

private theorem conditional_product_in_interval {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ)
    (i α : Fin n) : (if α ≤ i then e α * log_ratio_expr j else 0) ∈ Set.Icc 0 (e i * log_ratio_expr j) := by
  have hw := (positivity_entropy_determinant_bounds j).le
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) hw, mul_le_mul_of_nonneg_right (he h) hw⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) hw⟩

private theorem exponential_product_bound_for_monotone_sequences (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ}
    {e e' : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (coroot_commutes_with_other_e : Monotone e')
    (k_nonneg : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ} [Nonempty (∀ i, Fin (N i))] {C : ℝ}
    (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (shifted_pair s (weighted_family.iInf_mem_x (basis_matrix_lift e N j)) (weighted_family.iInf_mem_x (basis_matrix_lift e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (gaussian_kernel_product_submultiplicative F hs.le hG (fun i => identity_delta_kernel_encoding _ _ _) fun i => identity_delta_kernel_encoding _ _ _).trans
    (prod_le_prod₀ (fun i _ => flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := ⟨Classical.arbitrary (∀ i, Fin (N i)) i⟩
  have hw := (positivity_entropy_determinant_bounds j).le
  refine (gaussian_kernel_exponential_bound F (mul_nonneg (h0 i) hw) (mul_nonneg (k_nonneg i) hw) (conditional_product_in_interval he h0 j i)
    (conditional_product_in_interval coroot_commutes_with_other_e k_nonneg j i) hs hG).trans ?_
  rw [Real.exp_le_exp, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ hG.le
  have hsq : (e' i * log_ratio_expr j - e i * log_ratio_expr j) ^ 2 = (e' i - e i) ^ 2 * (2 / 2 ^ j) := by
    rw [← sub_mul, mul_pow, sq_eq_two_pow_neg]
  have hN' : Real.log (N i) / 2 ^ j ≤ C := by rw [div_le_iff₀ (by positivity)]; linarith [hN i]
  calc _ = (e' i - e i) ^ 2 / (2 * s) * (Real.log (N i) / 2 ^ j) := by
        rw [hsq]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN' (by positivity)

private theorem uniform_exponential_moment_bound (F : Flat) (hx : is_valid_indexed_element I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ B, ∀ j, #I ≤ j → (shifted_pair s (weighted_family.pair_bounded _) (canonical_energy_state I j x)).ex F G ≤ B ∧
      (shifted_pair s (canonical_energy_state I j x) (weighted_family.pair_bounded _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, hfr⟩ := monotone_encoding_with_log_bound hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (indexed_fin_tuple I)) / G),
    fun j hj => ?_⟩
  obtain ⟨N, f, hN, hp, hq⟩ := hfr j hj
  have : Nonempty (∀ i, Fin (N i)) := have := evaluation_continuity_factorization.omega_S_nonempty hj; ⟨f (Classical.arbitrary _)⟩
  constructor
  · refine ((bilinear_form_congr hq hp).dominates_ex_le F hG).trans ((gaussian_kernel_equivariance F f _ _).trans_le ?_)
    exact (exponential_product_bound_for_monotone_sequences F hs hG monotone_const (fun _ => le_rfl) he h0 hN).trans_eq (by simp)
  · refine ((bilinear_form_congr hp hq).dominates_ex_le F hG).trans ((gaussian_kernel_equivariance F f _ _).trans_le ?_)
    exact (exponential_product_bound_for_monotone_sequences F hs hG he h0 monotone_const (fun _ => le_rfl) hN).trans_eq (by simp)

theorem eventually_bounded_ex (F : Flat) {x y : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (hy : is_valid_indexed_element I y) {s : ℝ}
    (hs : 0 < s) : ∃ B, ∀ᶠ j in atTop, (shifted_pair s (canonical_energy_state I j y) (canonical_energy_state I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := uniform_exponential_moment_bound F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := uniform_exponential_moment_bound F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := add_composition_decompose (s / 2) (s / 2) (canonical_energy_state I j y) (canonical_energy_state I j x)
  rw [add_halves] at h
  refine (h.dominates_ex_le F hs).trans ?_
  rw [flat_instance_indexed_norm_entropy_fiber.mul_ex_multiplicative, shift_invariant_ex]
  exact mul_le_mul (hB j hj).1 (hB' j hj).2 (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 _ _ _)
    ((flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 _ _ _).trans (hB j hj).1)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
