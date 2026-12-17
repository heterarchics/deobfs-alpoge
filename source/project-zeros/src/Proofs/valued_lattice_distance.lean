module

public import Proofs.floor_shift_function
public import Proofs.submodule_rank_shift
public import Proofs.step_function_bounds
public import Proofs.step_function_ceil_2

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space MeasureTheory

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace lattice_valuation_step_helpers

theorem val_sub_inf_le {L : Type*} [valued_complete_lattice L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ valued_lattice.D1_lt_d Z Y := by
  have m := valued_lattice.val_add_modular S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := valued_lattice.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := valued_lattice.strict.monotone inf_le_left
  unfold valued_lattice.D1_lt_d
  linarith

theorem Ioc_membership_unique {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end lattice_valuation_step_helpers

open lattice_valuation_step_helpers step_function_submodule_bounds in
theorem main_lower_bound_dist (hM : M.top_val = 1) (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b)
    (htop : ∀ x ≤ -κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊤)
    (hbot : ∀ x > κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊥) {z : M.F} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) {q : ℕ} (hq : 2 * pair_relation_def ≤ q) :
    ((q : ℝ) - (2 * pair_relation_def : ℕ)) * dimension_difference g pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))) z ≤
      √(q : ℝ) * dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (swap_sum_components c g hg hκ b pair_relation_def θ q) := by
  classical
  have h_pos_zero_two : ∀ n : ℕ, 2 * pair_relation_def ≤ n → n ≤ q →
      dimension_difference g pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))) z ≤
        valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((swap_sum_components c g hg hκ b pair_relation_def θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := val_sub_inf_le (Z := (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ))
      (step_lower_bound_by_discrete_sum c hg hκ hb h_ceil_bound_13 hθ theta_shift_ne_zero htop hn hnq)
    rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold] at h
    have hc := rank_difference_preserved_under_map (M := M) (k := n - 2 * pair_relation_def) (q := q) (by omega)
      (submodule_from_matrix_and_basis g pair_relation_def b fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))) (reverse_window_sequence z pair_relation_def)
    rw [← step_of_shifted_at_integer hz hn hnq] at hc
    unfold dimension_difference
    linarith
  have hint := step_function_structure_entropy_decomposition_determinant.integral_step_distance_bound (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (swap_sum_components c g hg hκ b pair_relation_def θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a) ((swap_sum_components c g hg hκ b pair_relation_def θ q).step a) =
        valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((swap_sum_components c g hg hκ b pair_relation_def θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [step_depends_only_on_ceil_step_function_submodule_bounds hz q a, step_depends_only_on_ceil c hg hκ b pair_relation_def θ q a, hc, Int.cast_natCast]
  have h_finite_set_3 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a) ((swap_sum_components c g hg hκ b pair_relation_def θ q).step a) =
        valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((swap_sum_components c g hg hκ b pair_relation_def θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a) ((swap_sum_components c g hg hκ b pair_relation_def θ q).step a) :=
    fun a => sub_nonneg.2 (valued_lattice.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * pair_relation_def) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (Ioc_membership_unique ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * pair_relation_def) q,
      valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((swap_sum_components c g hg hκ b pair_relation_def θ q).step (n : ℝ)) ≤
        ∫ a, valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a) ((swap_sum_components c g hg hκ b pair_relation_def θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => h_finite_set_3 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * pair_relation_def) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * pair_relation_def : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have ideal_restriction_norm_bound : ((q : ℝ) - (2 * pair_relation_def : ℕ)) * dimension_difference g pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * pair_relation_def) q,
        valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((swap_sum_components c g hg hκ b pair_relation_def θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact h_pos_zero_two n (by omega) hn.2
  have top_val_eq : entropy_decomposition_determinant.top_val (M.Sub (Fin q)) = q := by
    rw [finite_strict_complete_distance.entropy_sub_fintype_card, hM]
    simp
  calc _ ≤ _ := ideal_restriction_norm_bound
    _ ≤ _ := hsum
    _ ≤ √(entropy_decomposition_determinant.top_val (M.Sub (Fin q))) * dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (swap_sum_components c g hg hκ b pair_relation_def θ q) := hint.2
    _ = _ := by rw [top_val_eq]

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds
