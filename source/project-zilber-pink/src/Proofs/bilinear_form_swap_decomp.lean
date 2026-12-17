import Proofs.inductive_prop_chain
import Proofs.matrix_update_pairing
import Proofs.matrix_update_approximation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace inductive_hypothesis_prop

section Weights

variable {n : ℕ} {σ : Type} [DecidableEq σ]

def indicator_function_bilinear_form_swap_decomposition (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

def bilinear_form_double_sum_kernel [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up σ n κ x y * b y

def weighted_partial_sum_bilinear_form_swap_decomposition (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)

theorem bilinear_form_add_right_bilinear_form_swap_decomposition [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    bilinear_form_double_sum_kernel κ a (b + b') = bilinear_form_double_sum_kernel κ a b + bilinear_form_double_sum_kernel κ a b' := by
  simp only [bilinear_form_double_sum_kernel, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem bilinear_form_smul_add_right [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    bilinear_form_double_sum_kernel κ (θ • b + r) e = θ * bilinear_form_double_sum_kernel κ b e + bilinear_form_double_sum_kernel κ r e := by
  simp only [bilinear_form_double_sum_kernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem bilinear_form_indicator_kernel_identity [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    bilinear_form_double_sum_kernel κ r (indicator_function_bilinear_form_swap_decomposition q) = κ * weighted_partial_sum_bilinear_form_swap_decomposition r q.1 q.2 := by
  simp only [bilinear_form_double_sum_kernel, indicator_function_bilinear_form_swap_decomposition, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [weighted_partial_sum_bilinear_form_swap_decomposition, measure_minkowski_constructions.inner_product_of_Z_up, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [measure_minkowski_constructions.inner_product_of_Z_up, hρ]
  · simp

omit [DecidableEq σ] in
theorem weighted_partial_sum_zero_index_identity (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    weighted_partial_sum_bilinear_form_swap_decomposition r ρ 0 = (tag_of (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [weighted_partial_sum_bilinear_form_swap_decomposition, tag_of]

omit [DecidableEq σ] in
theorem weighted_partial_sum_succ (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    weighted_partial_sum_bilinear_form_swap_decomposition r ρ (k + 1) = weighted_partial_sum_bilinear_form_swap_decomposition r ρ k + (tag_of (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [weighted_partial_sum_bilinear_form_swap_decomposition, tag_of, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1), min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring

theorem swap_zero_index_indicator_identity (α γ : σ) (h : 0 < n) :
    indicator_pair_def α γ (⟨0, h⟩ : Fin n) = indicator_function_bilinear_form_swap_decomposition (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [indicator_pair_def, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff]

theorem swap_succ_index {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    indicator_pair_def α γ (⟨k + 1, h⟩ : Fin n) = indicator_function_bilinear_form_swap_decomposition (α, ⟨k + 1, h⟩) + indicator_function_bilinear_form_swap_decomposition (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [indicator_pair_def, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [indicator_pair_def, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff, hl]
    · simp [indicator_pair_def, indicator_function_bilinear_form_swap_decomposition, hl, hl']

theorem bilinear_form_swap_symmetry_bilinear_form_swap_decomposition [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ) (j : Fin n)
    (hj : tag_of (fun i => r (α, i)) j = tag_of (fun i => r (γ, i)) j) :
    bilinear_form_double_sum_kernel κ r (indicator_pair_def α γ j) = bilinear_form_double_sum_kernel κ r (indicator_pair_def γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [swap_zero_index_indicator_identity, swap_zero_index_indicator_identity, bilinear_form_indicator_kernel_identity, bilinear_form_indicator_kernel_identity]
    simp only [weighted_partial_sum_zero_index_identity]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [swap_succ_index hαγ, swap_succ_index hαγ.symm, bilinear_form_add_right_bilinear_form_swap_decomposition, bilinear_form_add_right_bilinear_form_swap_decomposition,
      bilinear_form_indicator_kernel_identity, bilinear_form_indicator_kernel_identity, bilinear_form_indicator_kernel_identity, bilinear_form_indicator_kernel_identity]
    simp only [weighted_partial_sum_succ]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring

theorem swap_alpha_prefix_sum {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    tag_of (fun i => indicator_pair_def α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold tag_of
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [indicator_pair_def, hαγ, hi]) (by simp)]
  simp [indicator_pair_def]

theorem swap_gamma_prefix_sum {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    tag_of (fun i => indicator_pair_def α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold tag_of
  cases k with
  | zero => simp [indicator_pair_def, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [indicator_pair_def, hαγ.symm]
      omega) (by simp)]
    simp [indicator_pair_def, hαγ.symm]

theorem prefix_sum_linear (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    tag_of (fun i => θ * f i + g i) m = θ * tag_of f m + tag_of g m := by
  simp only [tag_of, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem prefix_sum_recursive (f : Fin n → ℝ≥0) (i : Fin n) : tag_of f i = f i + tag_of f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have boolean_component_weight : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [tag_of, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]


theorem decomposition_with_swap {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : interleave_condition (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • indicator_pair_def X Y j + r ∧
      (∀ m, tag_of (fun i => r (Y, i)) m ≤ tag_of (fun i => r (X, i)) m) ∧
      tag_of (fun i => r (X, i)) j = tag_of (fun i => r (Y, i)) j := by
  set e := indicator_pair_def X Y j with he
  set θ : ℝ≥0 := tag_of (fun i => a (X, i)) j - tag_of (fun i => a (Y, i)) j with hθ
  have h_theta_eq : (θ : ℝ) = tag_of (fun i => a (X, i)) j - tag_of (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, indicator_pair_def]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := prefix_sum_recursive (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have reduction_coordinate_height_dichotomy := NNReal.coe_le_coe.2 h4
      push_cast at h5 reduction_coordinate_height_dichotomy ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := prefix_sum_recursive (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have reduction_coordinate_height_dichotomy := NNReal.coe_le_coe.2 h4
      push_cast at h5 reduction_coordinate_height_dichotomy ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have h_pos_zero_two : ∀ ρ m, (tag_of (fun i => a (ρ, i)) m : ℝ) = θ * tag_of (fun i => e (ρ, i)) m + tag_of (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := prefix_sum_linear θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) := funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := h_pos_zero_two X m
    have h2 := h_pos_zero_two Y m
    rw [he, swap_alpha_prefix_sum hXY] at h1
    rw [he, swap_gamma_prefix_sum hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases h_m_le_j : m ≤ (j : ℕ)
      · have h_m_eq_j : m = j := by omega
        rw [ite_eq_left h_m_le_j] at h1
        subst h_m_eq_j
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right h_m_le_j] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := h_pos_zero_two X j
    have h2 := h_pos_zero_two Y j
    rw [he, swap_alpha_prefix_sum hXY, ite_eq_left le_rfl] at h1
    rw [he, swap_gamma_prefix_sum hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith

end Weights


section Frames

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] {Z : A → saturation_set → ZMod (p ^ n)}

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
theorem unit_scaled_matrix_preserves_condition {M : Matrix σ A (witt_vector_over_Zp p)} (hM : matrix_factorization_of_submodule M) (v : σ → witt_vector_over_Zp p) (boolean_component_weight : ∀ α, IsUnit (v α)) :
    matrix_factorization_of_submodule (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (boolean_component_weight α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0) (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold matrix_factorization_of_submodule
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
theorem elem_matrix_update_row_eq {M : Matrix σ A (witt_vector_over_Zp p)} {X Y : σ} (hXY : X ≠ Y) (d : witt_vector_over_Zp p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : witt_vector_over_Zp p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : witt_vector_over_Zp p)) Y d α * M α l) Y +
          ((p : witt_vector_over_Zp p) ^ 0 * 1) • (Matrix.of fun α l => Function.update (fun _ => (1 : witt_vector_over_Zp p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]

omit [NeZero p] [Fintype σ] in
theorem update_const_is_unit {Y : σ} {d : witt_vector_over_Zp p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : witt_vector_over_Zp p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]

omit [NeZero p] [Fintype A] [DecidableEq A] in
theorem row_update_preserves_condition {M : Matrix σ A (witt_vector_over_Zp p)} (hM : matrix_factorization_of_submodule M) {X Y : σ} (hXY : X ≠ Y) {d : witt_vector_over_Zp p}
    (hd : IsUnit d) : matrix_factorization_of_submodule (M.updateRow Y (d • M Y + M X)) := by
  rw [elem_matrix_update_row_eq hXY d]
  exact sieve_bilinear_intersection_axioms.embedding_exists.row_update_preserves_condition (unit_scaled_matrix_preserves_condition hM _ (update_const_is_unit hd)) (Ne.symm hXY) _

theorem height_invariant_under_row_update (hr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) {M : Matrix σ A (witt_vector_over_Zp p)}
    (hM : matrix_factorization_of_submodule M) {X Y : σ} (hXY : X ≠ Y) {d : witt_vector_over_Zp p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, tag_of (fun i => b (Y, i)) m ≤ tag_of (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [elem_matrix_update_row_eq hXY d, hr.apply_equiv_x Z _ b Y X 0 1 (Ne.symm hXY) one_point_weighted_sum_probabilistic_independence_bounds (unit_scaled_matrix_preserves_condition hM _ (update_const_is_unit hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ one_point_weighted_sum_probabilistic_independence_bounds hM (update_const_is_unit hd)

theorem height_invariant_under_swap_row_update (hr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) {M : Matrix σ A (witt_vector_over_Zp p)}
    (hM : matrix_factorization_of_submodule M) {X Y : σ} (hXY : X ≠ Y) {d : witt_vector_over_Zp p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, tag_of (fun i => b (Y, i)) m ≤ tag_of (fun i => b (X, i)) m) :
    ξ Z (single_swap_matrix_update X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q => b (Equiv.swap X Y q.1, q.2) := by
  have hH : matrix_factorization_of_submodule (single_swap_matrix_update X Y d M) := sieve_bilinear_intersection_axioms.amalgamation_step.matrix_construction_preserves_property (coefficient_support_property.sum_elim_injective_of_ne hXY) d hM
  rw [← height_invariant_under_row_update hr one_point_weighted_sum_probabilistic_independence_bounds hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ one_point_weighted_sum_probabilistic_independence_bounds (row_update_preserves_condition hM hXY hd) fun q hq => absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, single_swap_matrix_update, matrix_sum_elim_construction, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, single_swap_matrix_update, matrix_sum_elim_construction, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, single_swap_matrix_update, matrix_sum_elim_construction, h1, Equiv.swap_apply_of_ne_of_ne h2 h1, Ne.symm h2]
  · funext q
    simp

theorem height_product_identity_row_update (hr : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) {M : Matrix σ A (witt_vector_over_Zp p)}
    (hM : matrix_factorization_of_submodule M) {X Y : σ} (hXY : X ≠ Y) {d : witt_vector_over_Zp p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, tag_of (fun i => r (Y, i)) m ≤ tag_of (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : tag_of (fun i => r (X, i)) j = tag_of (fun i => r (Y, i)) j) :
    fin_sum_inclusion (ξ Z M r) (ξ Z (single_swap_matrix_update X Y d M) (indicator_pair_def X Y j)) = bilinear_form_double_sum_kernel κ r (indicator_pair_def X Y j) := by
  have he : ∀ m, tag_of (fun i => indicator_pair_def X Y j (Y, i)) m ≤ tag_of (fun i => indicator_pair_def X Y j (X, i)) m := by
    intro m
    rw [swap_alpha_prefix_sum hXY, swap_gamma_prefix_sum hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => indicator_pair_def X Y j (Equiv.swap X Y q.1, q.2)) = indicator_pair_def Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [indicator_pair_def, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [indicator_pair_def, hXY, Ne.symm hXY]
      · simp [indicator_pair_def, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [height_invariant_under_swap_row_update hr one_point_weighted_sum_probabilistic_independence_bounds hM hXY hd he, hswap, ← height_invariant_under_row_update hr one_point_weighted_sum_probabilistic_independence_bounds hM hXY hd hr₁,
    hr.gram Z _ r _ one_point_weighted_sum_probabilistic_independence_bounds (row_update_preserves_condition hM hXY hd)]
  exact (bilinear_form_swap_symmetry_bilinear_form_swap_decomposition κ r hXY j hr₂).symm

end Frames

end inductive_hypothesis_prop

open Classical in
theorem inductive_hypothesis_prop_instance : inductive_hypothesis_prop := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c one_point_weighted_sum_probabilistic_independence_bounds hw hinj hI hP
  obtain ⟨B₀, effective_transfer_property_holds, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, matrix_factorization_of_submodule (matrix_sum_elim_construction top bot t w) := fun t => sieve_bilinear_intersection_axioms.amalgamation_step.matrix_construction_preserves_property hinj t hw
  have swap_preserves_fiber : ∀ (t : witt_vector_over_Zp p) {M : Matrix σ A (witt_vector_over_Zp p)}, matrix_factorization_of_submodule M → matrix_factorization_of_submodule (single_swap_matrix_update (top β) (bot β) t M) :=
    fun t _ hM => sieve_bilinear_intersection_axioms.amalgamation_step.matrix_construction_preserves_property (coefficient_support_property.sum_elim_injective_of_ne hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := indicator_pair_def (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, indicator_pair_def]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have h_swap_eq_sum : ∀ t, ξ Z (matrix_sum_elim_construction top bot t w) e = ξ Z (single_swap_matrix_update (top β) (bot β) t w) e := fun t =>
    coefficient_support_property.xi_agree_on_S hr one_point_weighted_sum_probabilistic_independence_bounds S (hframe t) (swap_preserves_fiber t hw) (coefficient_support_property.eq_on_support hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 effective_transfer_property_holds h (Finset.mem_insert_self _ _)
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ t, ξ Z (matrix_sum_elim_construction top bot t w) (θ • e) = θ • ξ Z (matrix_sum_elim_construction top bot t w) e := fun t =>
    hr.smul Z _ θ e one_point_weighted_sum_probabilistic_independence_bounds (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, aeval_scaling_homogeneous_norm_and_integral_dependence]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (h_swap_eq_sum s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra h_teichmuller_zero
    apply ht
    rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, aeval_scaling_homogeneous_norm_and_integral_dependence]
    exact congrArg (θ • ·) ((hB t h_teichmuller_zero _ (WittVector.teichmuller_coeff_zero p t)).1.trans (h_swap_eq_sum _).symm)
  have eigenvalue_equation_for_P_e : (θ • c).digit_weighted_with_piecewise_gamma ≤ θ * (lift_sum_formula n κ (fun i => e (top β, i)) - lift_sum_formula n κ fun i => e (bot β, i)) := by
    have h : (θ • c).digit_weighted_with_piecewise_gamma = θ * c.digit_weighted_with_piecewise_gamma := by
      simp [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.digit_weighted_with_piecewise_gamma, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have pm_intertwining : top_bot_entropy_difference κ top bot (θ • e) =
      θ * (lift_sum_formula n κ (fun i => e (top β, i)) - lift_sum_formula n κ fun i => e (bot β, i)) := by
    unfold top_bot_entropy_difference
    rw [Finset.sum_eq_single β]
    · simp only [measure_minkowski_constructions.lift_sum_formula, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ kernel_nonzero
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact kernel_nonzero (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact kernel_nonzero (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [measure_minkowski_constructions.lift_sum_formula, h1, h2]
    · simp
  have boolean_component_weight : ∀ v, fin_sum_inclusion (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) e) ≤
      c.derivation_image (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) := by
    intro v
    set u : witt_vector_over_Zp p := (N v : witt_vector_over_Zp p) with hu
    set M := matrix_sum_elim_construction top bot u w with hM
    obtain ⟨lattice_height_bound, r, hθ₁, hsplit, hr₁, hr₂⟩ := inductive_hypothesis_prop.decomposition_with_swap hXY (hI β) j
    have existence_special_eigenvector : embed_zmod_to_algebraic_closure (N v : ZMod p) = ((u.coeff 0 : probabilistic_independence_bounds.positive_valuation_set p) : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) := by
      simp only [embed_zmod_to_algebraic_closure, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 effective_transfer_property_holds h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have last_component_5 := hB _ huB u rfl
    have h_red : p_adic_norm_formula (ξ Z M e) ^ 2 = inductive_hypothesis_prop.bilinear_form_double_sum_kernel κ e e := by
      rw [← norm_sq_eq_sq_norm]
      exact hr.gram Z M e e one_point_weighted_sum_probabilistic_independence_bounds (hframe u)
    have h_norm_sq_eq_bilinear : p_adic_norm_formula (ξ Z w e) ^ 2 = inductive_hypothesis_prop.bilinear_form_double_sum_kernel κ e e := by
      rw [← norm_sq_eq_sq_norm]
      exact hr.gram Z w e e one_point_weighted_sum_probabilistic_independence_bounds hw
    have norm_eq_3 : p_adic_norm_formula c = p_adic_norm_formula (ξ Z M e) := by
      rw [← matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 c ((u.coeff 0 : probabilistic_independence_bounds.positive_valuation_set p) : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)), last_component_5.1, hM, h_swap_eq_sum]
    have hcon : inductive_hypothesis_prop.bilinear_form_double_sum_kernel κ e e ≤ c.derivation_image (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z M e) := by
      rw [← h_norm_sq_eq_bilinear, existence_special_eigenvector, hM, h_swap_eq_sum]
      exact last_component_5.2
    have hlip := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z c (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z M e) (lattice_height_bound • ξ Z M e)
    have hdist : dist (ξ Z M e) (lattice_height_bound • ξ Z M e) = (1 - lattice_height_bound) * p_adic_norm_formula (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - lattice_height_bound := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (lattice_height_bound • ξ Z M e) ^ 2 = ((1 - lattice_height_bound) * p_adic_norm_formula (ξ Z M e)) ^ 2 := by
        rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (norm_nonneg_normed_cone_structure_3 _)) two_ne_zero).1 h2
    have hcst : fin_sum_inclusion (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (probabilistic_independence_bounds.positive_valuation_set p) p) (ξ Z M r)) c = inductive_hypothesis_prop.bilinear_form_double_sum_kernel κ r e := by
      refine tendsto_nhds_unique (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.projection_tendsto _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2 ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : probabilistic_independence_bounds.positive_valuation_set p => (t : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra h_teichmuller_zero
        apply hx
        have h_not_mem_b0 : t ∉ B₀ := fun h => h_teichmuller_zero (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => h_teichmuller_zero (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := coefficient_support_property.xi_agree_on_S hr one_point_weighted_sum_probabilistic_independence_bounds S (swap_preserves_fiber (t' - u) (hframe u)) (swap_preserves_fiber t' hw)
          (coefficient_support_property.shift_on_support hinj β t' u w) he0
        beta_reduce
        rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_projection_identity, (hB t h_not_mem_b0 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (inductive_hypothesis_prop.height_product_identity_row_update hr one_point_weighted_sum_probabilistic_independence_bounds (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = lattice_height_bound • ξ Z M e ⊞₂ ξ Z M r := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r one_point_weighted_sum_probabilistic_independence_bounds (hframe u), hr.smul Z _ lattice_height_bound e one_point_weighted_sum_probabilistic_independence_bounds (hframe u)]
    have height_product_bound_height_invariance_and_dependence := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.height_subadditivity_limit c (embed_zmod_to_algebraic_closure (N v : ZMod p)) (lattice_height_bound • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at height_product_bound_height_invariance_and_dependence
    have hip : fin_sum_inclusion (ξ Z M a) (ξ Z M e) = lattice_height_bound * inductive_hypothesis_prop.bilinear_form_double_sum_kernel κ e e + inductive_hypothesis_prop.bilinear_form_double_sum_kernel κ r e := by
      rw [hr.gram Z M a e one_point_weighted_sum_probabilistic_independence_bounds (hframe u)]
      conv_lhs => rw [hsplit]
      exact inductive_hypothesis_prop.bilinear_form_smul_add_right κ lattice_height_bound e r e
    have hsq : (1 - (lattice_height_bound : ℝ)) * p_adic_norm_formula (ξ Z M e) * p_adic_norm_formula (ξ Z M e) = (1 - lattice_height_bound) * inductive_hypothesis_prop.bilinear_form_double_sum_kernel κ e e := by
      rw [mul_assoc, ← sq, h_red]
    rw [hdist, norm_eq_3, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, fin_sum_inclusion (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) (θ • e)) ≤
      (θ • c).derivation_image (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) := by
    intro v
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence, inner_smul_right_normed_cone_structure, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties]
    exact mul_le_mul_of_nonneg_left (boolean_component_weight v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
