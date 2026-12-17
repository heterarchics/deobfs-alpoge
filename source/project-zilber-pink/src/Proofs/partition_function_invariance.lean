module
public import Proofs.coprime_approximation_distance
import Proofs.valuation_invariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open cone_framework

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
theorem partition_function_update_invariance (hn : 0 < R.n) {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → indexed_integer_family_abbrev} {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) {α γ : σ} (kernel_nonzero : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.sequence_growth_bounds fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.four_point_cayley_matrix (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := measure_update_invariance.filter_limit_comparison_with_log_bound one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact measure_update_invariance.finite_valuation_invariance_under_update W hn h one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero hP hw
  | inf u => exact measure_update_invariance.infinite_valuation_invariance_under_update W hn h one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero hP hw

private theorem log_inequality_growth_bounds {u : ℕ → ℕ} {w y : ℕ → ℝ} (hw : R.sequence_growth_bounds w) (hy : R.sequence_growth_bounds y)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.sequence_growth_bounds (fun i => y i + 2 * Real.log (R.J i)) ∧
      R.sequence_growth_bounds (fun i => y i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (y i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (y i) ≤ Real.exp (w i) := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 0 ≤ Real.log (R.J i) ∧ 0 < (u i : ℝ) ∧
      0 ≤ Real.log (u i) ∧ y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i := by
    filter_upwards [ultrafilter_growth_data.tendsto_R_J_atTop.eventually_ge_atTop 1, hu, h2] with i hJi hui h2i
    have hu1 : (1 : ℝ) ≤ u i := by exact_mod_cast le_trans (by norm_num) hui
    exact ⟨by linarith, Real.log_nonneg hJi, by linarith, Real.log_nonneg hu1, h2i⟩
  refine ⟨measure_update_invariance.squeeze_property_for_filter_limit hw hy ?_, measure_update_invariance.squeeze_property_for_filter_limit hw hy ?_, ?_, ?_⟩
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨j_squared_eq_neg_one, hl, _, hl', h⟩
    rw [← Real.exp_log j_squared_eq_neg_one, ← Real.exp_add, Real.exp_log j_squared_eq_neg_one]
    exact Real.exp_le_exp.mpr (by linarith)
  · filter_upwards [hb] with i ⟨j_squared_eq_neg_one, hl, hu0, hl', h⟩
    have e : R.J i * u i * Real.exp (y i) = Real.exp (Real.log (R.J i) + Real.log (u i) + y i) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log j_squared_eq_neg_one, Real.exp_log hu0]
    exact e ▸ Real.exp_le_exp.mpr (by linarith)

private theorem unit_satisfies_bounded_rank_factorization : R.subexponential_growth_ultrafilter_limit_independence (1 : integer_sequences) := ⟨0, Eventually.of_forall fun i => by simp⟩

private theorem weight_invariance_under_update (hn : 0 < R.n) {u : ℕ → ℕ} (h : (transcendental_witness.fin u).base_change_data R)
    (hd : 0 < (transcendental_witness.fin u).depth R) {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → indexed_integer_family_abbrev}
    {v : ι → ℕ → ℝ} (hV : R.indexed_family_independence V v) {α γ ξ : ι} (hαγ : α ≠ γ) (h_alpha_ne_xi : α ≠ ξ) (ne_gamma : ξ ≠ γ)
    (hξ : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    (y : ι × Fin R.n → ℝ≥0) (hI : interleave_condition (fun j => y (α, j)) fun j => y (γ, j))
    (hy : ∀ j, y (ξ, j) = y (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + ring_hom_agreement_on_vanishing_elements u • V γ)) y) = W.ν (.fin u) (W.K V y) := by
  obtain ⟨-, -, j_le_exp_t, weight_growth_bound_2⟩ := log_inequality_growth_bounds (u := u) (hV.2.1 α) (hV.2.1 γ) h.1 h2
  have h_intro_125 : R.sequence_growth_bounds fun i => v ξ i + Real.log (u i) :=
    measure_update_invariance.squeeze_property_for_filter_limit (hV.2.1 α) (hV.2.1 γ) (by
      filter_upwards [hξ, h2, ultrafilter_growth_data.tendsto_R_J_atTop.eventually_ge_atTop 1, h.1] with i h_inv_in_g h2i hJi hui
      have := Real.log_nonneg hJi
      have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast le_trans (by norm_num) hui)
      constructor <;> linarith)
  have h_lift_preserves_pair : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log ((transcendental_witness.fin u).u i) + Real.log (R.J i) ≤ v γ i := hξ.and h1
  have transfer_holds : interleave_condition (fun j => y (ξ, j)) fun j => y (γ, j) := by simpa only [hy] using hI
  have h_pos_zero_two : ∀ l, tag_of (fun j => y (α, j)) l ≤ tag_of (fun j => y (ξ, j)) l := fun l => by
    simp only [hy, le_refl]
  have kernel_nonzero : ∀ᶠ i in (R.U : Filter ℕ), (1 : integer_sequences) i ≠ 0 := Eventually.of_forall fun i => one_ne_zero
  set V₂ := Function.update V α (V α + ring_hom_agreement_on_vanishing_elements u • V γ) with hv_def_2
  set V₁ := Function.update V α (V α + (-1 : integer_sequences) • V ξ) with hv_def
  have hV₂ : R.indexed_family_independence V₂ v :=
    measure_update_invariance.row_update_preserves_bound hV hαγ (by filter_upwards [weight_growth_bound_2] with i hi; simpa [ring_hom_agreement_on_vanishing_elements] using hi)
  have hV₁ : R.indexed_family_independence V₁ v :=
    measure_update_invariance.row_update_preserves_bound hV h_alpha_ne_xi (by filter_upwards [j_le_exp_t, hξ] with i hi h_inv_in_g; simpa [h_inv_in_g] using hi)
  have h_update : V₂ ξ = V ξ := Function.update_of_ne h_alpha_ne_xi.symm _ _
  have h_v2_eq_v : V₂ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have h_v1_eq_v : V₁ ξ = V ξ := Function.update_of_ne h_alpha_ne_xi.symm _ _
  have h_update_eq : V₁ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have A_succ2_E1 := partition_function_update_invariance W hn h hd hV₂ ne_gamma h_lift_preserves_pair h_intro_125 y transfer_holds
  have lie_adjugation_intertwining := partition_function_update_invariance W hn h hd hV₁ ne_gamma h_lift_preserves_pair h_intro_125 y transfer_holds
  set V₃ := Function.update V₁ ξ ((transcendental_witness.fin u).four_point_cayley_matrix (V₁ ξ) (V₁ γ)) with hv3_def
  have h_iterated_bounds : compatible_family_truncated_gauge_approximation R V₃ := by
    have hs : R.equidistribution_bound_probabilistic_independence_bounds (V₁ ξ + ring_hom_agreement_on_vanishing_elements u • V₁ γ) fun i => v γ i + Real.log (u i) :=
      ultrafilter_growth_data.height_data_structure_ultrafilter_limit_independence.shifted_linear_combination_property (measure_update_invariance.filter_limit_comparison_with_log_bound hV₁ ne_gamma h.1 hd h_lift_preserves_pair h_intro_125) ()
    have := compatible_family_truncated_gauge_approximation.apply_equiv_x (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV₁) ne_gamma unit_satisfies_bounded_rank_factorization kernel_nonzero ⟨_, by rw [one_smul]; exact hs⟩
    rwa [one_smul] at this
  have hsum : (V α + (-1 : integer_sequences) • V ξ) + (V ξ + ring_hom_agreement_on_vanishing_elements u • V γ) = V α + ring_hom_agreement_on_vanishing_elements u • V γ := by
    funext i ω
    change (V α i ω + (-1 : ℤ) * V ξ i ω) + (V ξ i ω + (u i : ℤ) * V γ i ω) =
      V α i ω + (u i : ℤ) * V γ i ω
    ring
  have h_potential_sum_eq : V₃ α + V₃ ξ = V₂ α := by
    rw [hv3_def, Function.update_self, Function.update_of_ne h_alpha_ne_xi, h_v1_eq_v, h_update_eq, hv_def, Function.update_self,
      hv_def_2, Function.update_self]
    exact hsum
  have E2 := W.tocone_framework.entropy_update_invariance V₃ α ξ 1 1 y h_alpha_ne_xi h_iterated_bounds.1 h_iterated_bounds.2 unit_satisfies_bounded_rank_factorization unit_satisfies_bounded_rank_factorization kernel_nonzero
    ⟨v α, by rw [one_smul, one_smul, h_potential_sum_eq]; exact hV₂.sum_satisfies α⟩ h_pos_zero_two
  have key : Function.update V₃ α ((1 : integer_sequences) • V₃ α + (1 : integer_sequences) • V₃ ξ) =
      Function.update V₂ ξ ((transcendental_witness.fin u).four_point_cayley_matrix (V₂ ξ) (V₂ γ)) := by
    rw [one_smul, one_smul, h_potential_sum_eq, h_update, h_v2_eq_v]
    funext β
    by_cases hβα : β = α
    · subst hβα; simp [Function.update_of_ne h_alpha_ne_xi]
    · by_cases beta_eq_xi : β = ξ
      · subst beta_eq_xi; simp [V₃, h_v1_eq_v, h_update_eq, Function.update_of_ne h_alpha_ne_xi.symm]
      · simp [V₃, V₁, V₂, Function.update_of_ne beta_eq_xi, Function.update_of_ne hβα]
  have weight_decomposition_proximity : W.K V₁ y = W.K V y := by
    have := W.tocone_framework.entropy_update_invariance V α ξ 1 (-1) y h_alpha_ne_xi (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV).1 (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV).2
      unit_satisfies_bounded_rank_factorization ⟨0, Eventually.of_forall fun i => by simp⟩ kernel_nonzero
      ⟨v α, by have := hV₁.sum_satisfies α; rwa [hv_def, Function.update_self, ← one_smul integer_sequences (V α)] at this⟩ h_pos_zero_two
    rwa [one_smul] at this
  rw [← A_succ2_E1, ← key, E2, lie_adjugation_intertwining, weight_decomposition_proximity]

theorem tower_existence_from_log_growth_bounds (hn : 0 < R.n) {u : ℕ → ℕ} (h : (transcendental_witness.fin u).base_change_data R) (hd : 0 < (transcendental_witness.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.sequence_growth_bounds w) (hw' : R.sequence_growth_bounds w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tocone_framework.matrix_reduction_relation (.fin u) Set.univ w w' := by
  obtain ⟨hx, -, -, weight_growth_bound_2⟩ := log_inequality_growth_bounds (u := u) hw hw' h.1 h2
  intro σ _ _ Z z α γ y kernel_nonzero one_point_weighted_sum_probabilistic_independence_bounds h_z_pow_eq_2 h_coord_satisfies _ hI
  subst h_z_pow_eq_2 h_coord_satisfies
  change W.ν (.fin u) (W.K (Function.update Z α (Z α + ring_hom_agreement_on_vanishing_elements u • Z γ)) y) = W.ν (.fin u) (W.K Z y)
  refine dist_le_zero.mp (cone_framework.distance_bound_via_approximation W.tocone_framework h _ _ 0
    (Real.sqrt (∑ j : Fin R.n, ∑ j' : Fin R.n,
      (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, ring_hom_ext_via_adic_hausdorff⟩ := ultrafilter_growth_data.exists_indep_family_sum_elim (τ := Fin m) one_point_weighted_sum_probabilistic_independence_bounds.1
    (w := fun _ i => z γ i + 2 * Real.log (R.J i)) fun _ => hx
  have hV := ring_hom_ext_via_adic_hausdorff (fun β _ v => v β) z one_point_weighted_sum_probabilistic_independence_bounds
  have hαγ : (Sum.inl α : σ ⊕ Fin m) ≠ Sum.inl γ := fun e => kernel_nonzero (Sum.inl_injective e)
  set V' := Function.update (Sum.elim Z X) (Sum.inl α)
    (Sum.elim Z X (Sum.inl α) + ring_hom_agreement_on_vanishing_elements u • Sum.elim Z X (Sum.inl γ)) with h_def_v_prime
  have hV' : R.indexed_family_independence V' _ :=
    measure_update_invariance.row_update_preserves_bound hV hαγ (by filter_upwards [weight_growth_bound_2] with i hi; simpa [ring_hom_agreement_on_vanishing_elements] using hi)
  have hF := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV
  have hF' := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV'
  set A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun β => y (β, p.2)) (fun _ => 0) p.1
  set B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 :=
    fun l p => if p.1 = Sum.inr l then y (α, p.2) else 0 with b_def
  have hA : ∀ {Y : σ ⊕ Fin m → indexed_integer_family_abbrev}, compatible_family_truncated_gauge_approximation R Y → W.K Y A = W.K (Y ∘ Sum.inl) y := fun hY => by
    rw [W.tocone_framework.entropy_invariant_under_embedding_reindex _ Function.Embedding.inl A hY.1 hY.2 (by
      rintro ⟨β | l, j⟩ hβ
      · exact absurd ⟨β, rfl⟩ hβ
      · rfl)]
    rfl
  have h_vprime_update : V' ∘ Sum.inl = Function.update Z α (Z α + ring_hom_agreement_on_vanishing_elements u • Z γ) := by
    funext β
    rw [h_def_v_prime, Function.comp_apply]
    by_cases hβ : β = α
    · subst hβ
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne fun e => hβ (Sum.inl_injective e), Function.update_of_ne hβ]
      rfl
  have hip : ∀ l l', fin_sum_inclusion (W.K V' (B l)) (W.K V' (B l')) = if l = l' then
      ∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)
      else 0 := fun l l' => by
    rw [cone_framework.kernel_inner_product_formula_indexed_family_kernel W.tocone_framework hF']
    split_ifs with hl
    · subst hl
      rw [Finset.sum_eq_single (Sum.inr l) (fun δ _ hδ => by simp [B, hδ]) (by simp)]
      simp [B]
    · refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      by_cases hδ : δ = Sum.inr l
      · subst hδ; simp [B, hl]
      · simp [B, hδ]
  refine ⟨σ ⊕ Fin m, inferInstance, V', Sum.elim Z X, A, A, B, B, hF', hF,
    prime_depth_property_univ W hn h hd V' _ hV' fun _ => Set.mem_univ _,
    prime_depth_property_univ W hn h hd _ _ hV fun _ => Set.mem_univ _,
    by rw [hA hF', h_vprime_update], by rw [hA hF]; rfl, fun l => ?_, fun l => ?_, fun l l' hll' => ?_, fun l => ?_⟩
  ·
    refine cone_framework.kernel_depends_on_support W.tocone_framework hF' hF (B l) ?_
    rintro β ⟨j, hj⟩
    have hβ : β = Sum.inr l := by
      by_contra hβ
      simp [B, hβ] at hj
    rw [hβ, h_def_v_prime, Function.update_of_ne Sum.inr_ne_inl]
  · have hsq := hip l l
    rw [ite_eq_left rfl, ← normed_lattice_class.norm_sq_of_G_eq_j_times_v] at hsq
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  · change fin_sum_inclusion _ _ = 0
    rw [hip, ite_eq_right hll']
  · rw [h_def_v_prime, weight_invariance_under_update W hn h hd hV hαγ Sum.inl_ne_inr Sum.inr_ne_inl (ξ := Sum.inr l)
      (Eventually.of_forall fun i => rfl) h1 h2 _ (by simpa [A, B] using hI) (fun j => by simp [A, B]),
      dist_self]
end main_structure_measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions
