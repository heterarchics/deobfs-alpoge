module

public import Proofs.discrepancy_weighted_sums
import Proofs.measure_update_invariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open cone_framework

private theorem weight_growth_inequalities {R : ultrafilter_growth_data} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.sequence_growth_bounds w) (hw' : R.sequence_growth_bounds w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.sequence_growth_bounds (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.sequence_growth_bounds (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have left_kernel_of_one_minus_eps := (ultrafilter_growth_data.ultrafilter_J_tendsto_atTop (R := R)).eventually_ge_atTop 1
  have pairwise_smul_image : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    left_kernel_of_one_minus_eps.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨measure_update_invariance.squeeze_property hw hw' ?_, measure_update_invariance.squeeze_property hw hw' ?_, ?_, ?_⟩
  · filter_upwards [pairwise_smul_image, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [pairwise_smul_image, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [left_kernel_of_one_minus_eps, pairwise_smul_image, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [left_kernel_of_one_minus_eps, hu, pairwise_smul_image, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
theorem partition_function_update_invariance (hn : 0 < R.n) {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.indexed_family_independence Z z) {α γ : σ} (kernel_nonzero : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.sequence_growth_bounds fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.submodule_x (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := measure_update_invariance.ultrafilter_limit_preservation morphism_evaluation_at_points kernel_nonzero h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact measure_update_invariance.measure_invariant_under_update W hn h morphism_evaluation_at_points kernel_nonzero hP hw
  | inf u => exact measure_update_invariance.measure_invariance_under_update W hn h morphism_evaluation_at_points kernel_nonzero hP hw

private theorem partition_function_linear_update_invariance (hn : 0 < R.n) {u : ℕ → ℕ} (h : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < (place_type_measure_minkowski_constructions.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → indexed_integer_family_abbrev} {v} (hV : R.indexed_family_independence V v) {α γ ξ : σ} (alpha_ne_gamma : α ≠ γ) (h_alpha_ne_xi : α ≠ ξ)
    (h_neq : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) (T_r_determine_point : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + card_le_pow_self u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, weight_growth, h_weight_growth, h_growth_ineq⟩ := weight_growth_inequalities (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have h_seq_growth : R.sequence_growth_bounds fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : interleave_condition (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [T_r_determine_point] using hw
  have levels : ∀ l, tag_of (fun j => w (α, j)) l ≤ tag_of (fun j => w (ξ, j)) l := fun l => by simp only [T_r_determine_point, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : integer_sequences) i ≠ 0 := by simp
  have decay_preserved := measure_update_invariance.decay_preserved_under_row_update hV h_alpha_ne_xi (χ := -1) (by simpa [hξ] using h_weight_growth)
  have h_decay_preserved := measure_update_invariance.decay_preserved_under_row_update hV alpha_ne_gamma (χ := card_le_pow_self u) (by simpa using h_growth_ineq)
  set V₁ := Function.update V α (V α + (-1 : integer_sequences) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + card_le_pow_self u • V γ) with hV₂
  have size₁ : R.distribution_approximation ((1 : integer_sequences) • V α + (-1 : integer_sequences) • V ξ) (v α) := by simpa [hV₁] using decay_preserved.implies_pointwise α
  have size₂ : R.distribution_approximation (V α + card_le_pow_self u • V γ) (v α) := by simpa [hV₂] using h_decay_preserved.implies_pointwise α
  have fg_implies_finite_span := (good_tuple_structure_truncated_gauge_approximation.is_good_family_intro decay_preserved).upper_unipotent_3x3 h_neq (β := 1) (χ := card_le_pow_self u) (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) one
    ⟨_, by simpa using (measure_update_invariance.ultrafilter_limit_preservation (u := u) decay_preserved h_neq h.1 hd hx h_seq_growth).X_plus_u_smul_Y_height ()⟩
  rw [one_smul] at fg_implies_finite_span
  set V₃ := Function.update V₁ ξ (V₁ ξ + card_le_pow_self u • V₁ γ) with hV₃
  have sum : (1 : integer_sequences) • V₃ α + (1 : integer_sequences) • V₃ ξ = V α + card_le_pow_self u • V γ := by
    simp [hV₃, hV₁, h_alpha_ne_xi, h_alpha_ne_xi.symm, alpha_ne_gamma.symm]
  have last : Function.update V₃ α (V α + card_le_pow_self u • V γ) = Function.update V₂ ξ (V₂ ξ + card_le_pow_self u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, h_alpha_ne_xi.symm, alpha_ne_gamma.symm, Function.update_comm h_alpha_ne_xi]
  have h_update_invariance := W.K_update_invariance V α ξ 1 (-1) w h_alpha_ne_xi (good_tuple_structure_truncated_gauge_approximation.is_good_family_intro hV).1 hV.independence_implies (ultrafilter_growth_data.const_ultrafilter_limit_independence 1)
    (ultrafilter_growth_data.const_ultrafilter_limit_independence (-1)) one ⟨_, size₁⟩ levels
  have k_update_invariance := W.K_update_invariance V₃ α ξ 1 1 w h_alpha_ne_xi fg_implies_finite_span.1 fg_implies_finite_span.2 (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at h_update_invariance
  rw [sum, last] at k_update_invariance
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + card_le_pow_self u • V₂ γ)) w) :=
        (W.partition_function_update_invariance hn h hd h_decay_preserved h_neq hx h_seq_growth w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [k_update_invariance]
    _ = W.ν _ (W.K V₁ w) := W.partition_function_update_invariance hn h hd decay_preserved h_neq hx h_seq_growth w hw'
    _ = W.ν _ (W.K V w) := by rw [h_update_invariance]

theorem tower_property_from_weight_bounds (hn : 0 < R.n) {u : ℕ → ℕ} (h : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < (place_type_measure_minkowski_constructions.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.sequence_growth_bounds w) (hw' : R.sequence_growth_bounds w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tocone_framework.field_lifting_and_implicit_function (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y kernel_nonzero morphism_evaluation_at_points hα hγ _ hy
  subst hα hγ
  obtain ⟨dist_approx, -, -, h_growth_ineq⟩ := weight_growth_inequalities (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.tocone_framework.distance_bound_via_approximation_data_indexed_family_kernel h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := ultrafilter_growth_data.exists_independent_family_with_extension_property morphism_evaluation_at_points.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => dist_approx
  have indexed_family_indep := hX (fun δ _ x => x δ) z morphism_evaluation_at_points
  have h_merge_vectors := measure_update_invariance.decay_preserved_under_row_update indexed_family_indep (α := .inl α) (γ := .inl γ) (by simpa) (χ := card_le_pow_self u) (by simpa using h_growth_ineq)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + card_le_pow_self u • V (.inl γ)) with hV'
  have fg_implies_finite_span := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro indexed_family_indep
  have height_fintype_bind_le := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h_merge_vectors
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have a_vanishes_outside : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + card_le_pow_self u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, height_fintype_bind_le, fg_implies_finite_span, W.p_adic_property_univ hn h hd _ _ h_merge_vectors fun _ => trivial,
    W.p_adic_property_univ hn h hd _ _ indexed_family_indep fun _ => trivial, ?_, W.K_embedding_invariance V _ A fg_implies_finite_span.1 fg_implies_finite_span.2 a_vanishes_outside, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.K_embedding_invariance V' _ A height_fintype_bind_le.1 height_fintype_bind_le.2 a_vanishes_outside, restrict]
    rfl
  · rw [W.tocone_framework.kernel_single_coordinate_decompose height_fintype_bind_le (.inr l) fun j => y (α, j), W.tocone_framework.kernel_single_coordinate_decompose fg_implies_finite_span (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.tocone_framework.kernel_single_coordinate_decompose height_fintype_bind_le (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [normed_lattice_class.rep_norm_squared, W.tocone_framework.K_inner_product_formula (good_tuple_structure_truncated_gauge_approximation.is_good_family_intro (h_merge_vectors.implies_pointwise (.inr l))), Fintype.sum_unique]
  · refine (W.tocone_framework.K_inner_product_formula height_fintype_bind_le _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (partition_function_linear_update_invariance W hn h hd indexed_family_indep (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end main_structure_measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions
