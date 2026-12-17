module

public import Proofs.clipped_linear_map
public import Proofs.shifted_step_cost
public import Proofs.submodule_rank_shift
public import Proofs.step_function_bounds
public import Proofs.step_join_preservation
public import Proofs.submodule_step_bound
public import Proofs.frobenius_submodule_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction.step_function_evaluation_ceil

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem le_nat_iff_ceil_le_nat (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem le_int_iff_ceil_le_int (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem step_function_of_nat_vector (q : ℕ) (a : ℝ) :
    (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step a = singletons_iInf fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [truncate_sequence_matrix_step_filtration_foundations, pi_submodule, step_function_props.step_eval_eq, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, sub_nonpos]

theorem step_eq_at_ceil_step_function_evaluation_ceil_2 (q : ℕ) (a : ℝ) :
    (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step a = (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [step_function_of_nat_vector, step_function_of_nat_vector]
  simp only [le_nat_iff_ceil_le_nat a]

theorem formula_step_function_evaluation_ceil (κ : ℝ) (b pair_relation_def : ℕ) (θ x : ℝ) :
    clipped_linear_map κ b pair_relation_def θ x = (((b : ℤ) * ⌊min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b⌋ : ℤ) : ℝ) := by
  unfold clipped_linear_map
  push_cast
  ring

theorem step_as_sup_of (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b pair_relation_def : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (compose_with_clipped_linear c g hg hκ b pair_relation_def θ q).step a = ⨆ t ∈ {t | a ≤ clipped_linear_map κ b pair_relation_def θ t}, (c.step t).truncation_submodule g q := by
  simp only [compose_with_clipped_linear, step_function_structure_entropy_decomposition_determinant.comp_step_formula, step_function_structure_matrix_step_filtration_foundations.truncation_submodule, step_function_props.step_eval_eq]

theorem step_eq_at_ceil_step_function_evaluation_ceil_3 (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b pair_relation_def : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (compose_with_clipped_linear c g hg hκ b pair_relation_def θ q).step a = (compose_with_clipped_linear c g hg hκ b pair_relation_def θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [step_as_sup_of, step_as_sup_of]
  simp only [Set.mem_setOf_eq, formula_step_function_evaluation_ceil, le_int_iff_ceil_le_int a]

theorem step_eq_at_ceil_step_function_evaluation_ceil_4 (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b pair_relation_def : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step a = (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  step_rounding_join_preservation.step_rounding_preserved_under_join (step_eq_at_ceil_step_function_evaluation_ceil_2 q) (step_eq_at_ceil_step_function_evaluation_ceil_3 c hg hκ b pair_relation_def θ q) a

theorem lower_bound_step (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (θ : ℝ) {q n : ℕ} (hn : 2 * pair_relation_def ≤ n) (hnq : n ≤ q) :
    mapped_submodule_with_step q pair_relation_def (n - 2 * pair_relation_def) (submodule_from_matrix_and_basis g pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ)))) ≤
      (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step (n : ℝ) := by
  have h_nonneg_expression : κ ≠ 0 := hκ.ne'
  have h_exponent_pos : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ clipped_linear_map κ b pair_relation_def θ t → (c.step t).truncation_submodule g q ≤ (compose_with_clipped_linear c g hg hκ b pair_relation_def θ q).step x := by
    intro t x hx
    rw [step_as_sup_of]
    exact le_iSup₂_of_le t hx le_rfl
  have h_step_eq_top : ∀ x : ℝ, x < 0 → (compose_with_clipped_linear c g hg hκ b pair_relation_def θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h_top := (c.truncation_submodule g hg q).top
    simp only [step_function_structure_matrix_step_filtration_foundations.truncation_submodule, step_function_props.step_eval_eq] at h_top
    rw [← h_top]
    exact iSup_le fun t => hxi t x (hx.le.trans (clipped_linear_map_nonneg κ b pair_relation_def θ t))
  have h_pos_zero_two : ∀ i ∈ multiples_up_to_bound pair_relation_def b, i ≤ 2 * pair_relation_def ∧ clipped_linear_map κ b pair_relation_def θ (κ * ((i : ℝ) - pair_relation_def - θ)) = i := by
    intro i hi
    simp only [multiples_up_to_bound, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, transfer_prop_a⟩, rfl⟩ := hi
    have diophantine_approximation_property_holds_integral_extension_auto : k * b ≤ 2 * pair_relation_def :=
      calc k * b ≤ (2 * pair_relation_def / b) * b := Nat.mul_le_mul_right _ transfer_prop_a
        _ ≤ 2 * pair_relation_def := Nat.div_mul_le_self _ _
    refine ⟨diophantine_approximation_property_holds_integral_extension_auto, ?_⟩
    have hle : ((k * b : ℕ) : ℝ) ≤ 2 * (pair_relation_def : ℝ) := by exact_mod_cast diophantine_approximation_property_holds_integral_extension_auto
    unfold clipped_linear_map
    rw [mul_div_cancel_left₀ _ h_nonneg_expression]
    have h0 : ((k * b : ℕ) : ℝ) - pair_relation_def - θ + pair_relation_def + θ = ((k * b : ℕ) : ℝ) := by ring
    rw [h0, max_eq_left (Nat.cast_nonneg _), min_eq_left hle]
    have h3 : ((k * b : ℕ) : ℝ) / b = (k : ℝ) := by
      rw [div_eq_iff h_exponent_pos.ne']
      push_cast
      ring
    rw [h3, Int.floor_natCast]
    push_cast
    ring
  have hU : (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) ≤ (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step (n : ℝ) := by
    show _ ≤ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ compose_with_clipped_linear c g hg hκ b pair_relation_def θ q).step (n : ℝ)
    rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [h_step_eq_top (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ multiples_up_to_bound pair_relation_def b, ((c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g i).map
      (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ (n - i)) i q) ≤ (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨norm_inv_two_i_complex_le_one, hri⟩ := h_pos_zero_two i hi
    have opaque_X_property_from_group_data : i ≤ n := norm_inv_two_i_complex_le_one.trans hn
    have left_kernel_of_one_minus_eps := bottom_submodule_matrix_step_bounds.matrix_basis_map_bound (c.step (κ * ((i : ℝ) - pair_relation_def - θ))) hg opaque_X_property_from_group_data hnq
    have hC := submodule_map_step_bound.map_submodule_bound ((c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g i) (n - i) q
    have complement_exists_2 : (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) ≤ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).anti (by push_cast [opaque_X_property_from_group_data]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g q ⊓ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step (n : ℝ) := by
      show _ ≤ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ compose_with_clipped_linear c g hg hκ b pair_relation_def θ q).step (n : ℝ)
      rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [opaque_X_property_from_group_data]
      linarith
    calc _ ≤ ((truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g q) ⊓
          (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (left_kernel_of_one_minus_eps.trans (le_of_eq (sup_comm _ _))) hC
      _ = (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - pair_relation_def - θ))).truncation_submodule g q ⊓
          (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ complement_exists_2
      _ ≤ _ := sup_le hU hJC
  unfold mapped_submodule_with_step
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff]
  unfold submodule_from_matrix_and_basis
  refine iSup₂_le fun i hi => ?_
  have norm_inv_two_i_complex_le_one := (h_pos_zero_two i hi).1
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp,
    cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * pair_relation_def + (2 * pair_relation_def - i) = n - i by omega]
  exact hV i hi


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

end spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction.step_function_evaluation_ceil

namespace spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space MeasureTheory spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

open step_function_evaluation_ceil in
theorem main_lower_bound_dist (hM : M.top_val = 1) (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b)
    {z : M.F} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) {q : ℕ} (hq : 2 * pair_relation_def ≤ q) :
    ((q : ℝ) - (2 * pair_relation_def : ℕ)) * dimension_difference g pair_relation_def b (shifted_step_sequence c κ pair_relation_def θ) z ≤
      √(q : ℝ) * dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q) := by
  show ((q : ℝ) - (2 * pair_relation_def : ℕ)) * dimension_difference g pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))) z ≤ _
  classical
  have h_pos_zero_two : ∀ n : ℕ, 2 * pair_relation_def ≤ n → n ≤ q →
      dimension_difference g pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))) z ≤
        valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := val_sub_inf_le (Z := (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ))
      (lower_bound_step c hg hκ hb θ hn hnq)
    rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold] at h
    have hc := rank_difference_preserved_under_map (M := M) (k := n - 2 * pair_relation_def) (q := q) (by omega)
      (submodule_from_matrix_and_basis g pair_relation_def b fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))) (reverse_window_sequence z pair_relation_def)
    rw [← step_of_shifted_at_integer hz hn hnq] at hc
    unfold dimension_difference
    linarith
  have hint := step_function_structure_entropy_decomposition_determinant.integral_step_distance_bound (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a) ((add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step a) =
        valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [step_depends_only_on_ceil_step_function_submodule_bounds hz q a, step_eq_at_ceil_step_function_evaluation_ceil_4 c hg hκ b pair_relation_def θ q a, hc, Int.cast_natCast]
  have h_finite_set_3 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a) ((add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step a) =
        valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a) ((add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step a) :=
    fun a => sub_nonneg.2 (valued_lattice.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * pair_relation_def) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (Ioc_membership_unique ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * pair_relation_def) q,
      valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step (n : ℝ)) ≤
        ∫ a, valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a) ((add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => h_finite_set_3 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * pair_relation_def) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * pair_relation_def : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have ideal_restriction_norm_bound : ((q : ℝ) - (2 * pair_relation_def : ℕ)) * dimension_difference g pair_relation_def b (fun i => c.step (κ * ((i : ℝ) - pair_relation_def - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * pair_relation_def) q,
        valued_lattice.D1_lt_d ((truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (n : ℝ)) ((add_zero_to_composed_map c g hg hκ b pair_relation_def θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact h_pos_zero_two n (by omega) hn.2
  have top_val_eq : entropy_decomposition_determinant.top_val (M.Sub (Fin q)) = q := by
    rw [finite_strict_complete_distance.entropy_sub_fintype_card, hM]
    simp
  calc _ ≤ _ := ideal_restriction_norm_bound
    _ ≤ _ := hsum
    _ ≤ √(entropy_decomposition_determinant.top_val (M.Sub (Fin q))) * dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q) := hint.2
    _ = _ := by rw [top_val_eq]

end spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction
