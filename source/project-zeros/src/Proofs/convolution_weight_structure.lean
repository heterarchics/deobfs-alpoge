module

public import Proofs.weight_function_core_map
public import Proofs.cone_family_admissibility
public import Proofs.weighted_entropy_defs
public import Proofs.additive_combinatorics_sieve_9
public import Proofs.cone_cross_entropy_bound
public import Proofs.cone_decomposition_validity
public import Proofs.cone_algebra_closure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

private theorem wt_decomposition_as_sum_of_singles (ρ₀ : ℝ≥0) :
    (∑ i ∈ Finset.range r, ∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0)) + ρ₀ • 1 =
      wt ρ₀ := by
  classical
  funext α
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, wt]
  congr 1
  have hk : ∀ i, (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
      (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0) α) =
      if (α.2 : ℕ) ≤ i then 1 else 0 := by
    intro i
    split_ifs with h
    · rw [Finset.sum_eq_single (α.1, ⟨α.2, h⟩)]
      · simp
      · rintro ⟨a, b⟩ _ kernel_nonzero_2
        rw [Pi.single_apply, ite_eq_right_iff]
        rintro rfl
        exact absurd rfl kernel_nonzero_2
      · simp
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact absurd k.2.2 h
  simp only [hk]
  rw [Finset.sum_boole]
  have : (Finset.range r).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem convolution_weight_identity {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (ρ₀ : ℝ≥0)
    (A : product_finite_type → ∀ α, ZMod (Q α)) (hA : uniform_random_variable A) :
    span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction W fun o => restrict_zmod_family i (A o)) ⊞₂ ρ₀ • kernel_quotient_path_construction W A =
      matrix_patch W (fun α o => A o α) (wt ρ₀) := by
  classical
  have hI : mutually_independent (fun α o => A o α) := spectral_character_approximation.admissible_system_maps.independent_implies hA
  have hL : ∀ α, Loc (fun o => A o α) := fun α => hA.1.comp fun x => x α
  have height_bound_bilinear : (fun i => kernel_quotient_path_construction W fun o => restrict_zmod_family i (A o)) = fun i =>
      matrix_patch W (fun α o => A o α) (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) 1) := by
    funext i
    exact injective_family_expansion W hK hI hL (fun k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (k.1, k.2.1))
      (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; rw [Subtype.ext h2])
  have cubic_diophantine_bound_for_helper_fn : kernel_quotient_path_construction W A = matrix_patch W (fun α o => A o α) 1 := (scale_one_gives_second W hI hL).symm
  rw [height_bound_bilinear, linearity_additive_combinatorics_sieve W hK hI hL, cubic_diophantine_bound_for_helper_fn, ← weighted_sum_smul_linearity, ← pair_quantity_additive W hK hI hL, wt_decomposition_as_sum_of_singles]

private theorem scalar_mul_preserves_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0) : decreasing_truncated_sequence_prop n (c • a) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h3 m μ) (by positivity)
  · rw [Pi.smul_apply, h4 m hm, _root_.smul_zero]

private theorem disjoint_separating_sets {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {m : ℕ} [NeZero m]
    {E : product_finite_type → Φ × Fin (r + 1) → ZMod m} {A : product_finite_type → ∀ α, ZMod (Q α)} (h : uniform_random_variable (shifted_pair E A))
    (x y : Φ × Fin (r + 1) → W.M.F) (hx : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (fun o => E o α) (x α))
    (hy : ∀ α, is_nonpositive_on_special_set (y α) ∧ stabilizer_of_coloring (fun o => A o α) (y α)) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ α, y α ∈ 𝒦 := by
  classical
  let Γ : (Φ × Fin (r + 1)) ⊕ (Φ × Fin (r + 1)) → Type := Sum.elim (fun _ => ZMod m) fun α => ZMod (Q α)
  let _ : ∀ s, Fintype (Γ s) := fun s => Sum.rec (motive := fun s => Fintype (Γ s))
    (fun _ => (inferInstance : Fintype (ZMod m))) (fun α => (inferInstance : Fintype (ZMod (Q α)))) s
  let Z : ∀ s, product_finite_type → Γ s := fun s => Sum.rec (motive := fun s => product_finite_type → Γ s) (fun α o => E o α) (fun α o => A o α) s
  let e : (Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α)) ≃ ∀ s, Γ s := (Equiv.sumPiEquivProdPi Γ).symm
  have hU : uniform_random_variable fun o s => Z s o := by
    have h' := independent_family_measure.indep_equiv_map h e
    convert h' using 1
    funext o s
    cases s <;> rfl
  have hI : mutually_independent Z := ((indep_pi_iff (E := Z)).1 hU).2
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := W) hI
    (x := fun s => Sum.rec (motive := fun _ => W.M.F) x y s)
    (fun s => Sum.rec (motive := fun s => is_nonpositive_on_special_set (Sum.rec (motive := fun _ => W.M.F) x y s) ∧
      stabilizer_of_coloring (Z s) (Sum.rec (motive := fun _ => W.M.F) x y s)) hx hy s)
  exact ⟨𝒦, cone_indep_bounds, fun α => hmem (Sum.inl α), fun α => hmem (Sum.inr α)⟩

theorem convolution_shift_invariance_core_map_bounds (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, decreasing_truncated_sequence_prop n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (F : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (A : product_finite_type → ∀ α, ZMod (Q α))
    (hI : mutually_independent (fun α => shifted_pair (fun o => F o α) (fun o => A o α)))
    (hU : ∀ α, uniform_random_variable (shifted_pair (fun o => F o α) (fun o => A o α)))
    (κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ n)) :
    span_of_finset_pairwise Finset.univ (fun α => mollifier_function_construction (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂
        matrix_patch (w.core P).W' (fun α o => A o α) (wt ρ₀) =
      span_of_finset_pairwise Finset.univ (fun α => mollifier_function_construction (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α) ⊞₂
        matrix_patch (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  set W := (w.core P).W'
  have hV : uniform_random_variable fun o α => (F o α, A o α) :=
    (indep_pi_iff (E := fun α => shifted_pair (fun o => F o α) (fun o => A o α))).2 ⟨hU, hI⟩
  let perm_cond_apply : (∀ α, ZMod ((P : ℕ) ^ n) × ZMod (Q α)) ≃ (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun v => (fun α => (v α).1, fun α => (v α).2), invFun := fun q α => (q.1 α, q.2 α),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_analytic_4 : uniform_random_variable (shifted_pair F A) := independent_family_measure.indep_equiv_map hV perm_cond_apply
  let pointwise_eq_of_set_family : (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (∀ α, ZMod (Q α)) ≃
      (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun q => (fun α => q.1 α + κ α (q.2 α), q.2),
      invFun := fun q => (fun α => q.1 α - κ α (q.2 α), q.2),
      left_inv := fun q => by ext <;> simp, right_inv := fun q => by ext <;> simp }
  have subalgebra_le_e : uniform_random_variable (shifted_pair (fun o α => F o α + κ α (A o α)) A) := independent_family_measure.indep_equiv_map h_analytic_4 pointwise_eq_of_set_family
  have hypothesis_name_2 : ∀ {E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, uniform_random_variable (shifted_pair E A) → ∀ α, uniform_random_variable fun o => E o α :=
    fun hE α => ((indep_pi_iff (E := fun α o => _)).1 (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).1).1 α
  have hL : ∀ α, Loc fun o => A o α := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hU α)).2.1.1
  have embed_extended_into_augmented : ∀ α, is_nonpositive_on_special_set (kernel_quotient_path_construction W fun o => A o α) ∧ stabilizer_of_coloring (fun o => A o α) (kernel_quotient_path_construction W fun o => A o α) :=
    fun α => ⟨loc_implies_of_construction (hL α), W_Z_satisfies_predicate (hL α)⟩
  have existence_special_eigenvector : ∀ {E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, uniform_random_variable (shifted_pair E A) → ∀ α,
      is_nonpositive_on_special_set (mollifier_function_construction S n (wt ρ₀ α • g α) fun o => E o α) ∧
        stabilizer_of_coloring (fun o => E o α) (mollifier_function_construction S n (wt ρ₀ α • g α) fun o => E o α) :=
    fun hE α => (S.cone_nonempty_and_members_in_E (hypothesis_name_2 hE α)).2 _ (Cone.cone_construction_forms_cone S (scalar_mul_preserves_bound (hst α) _))
  obtain ⟨K₁, hK₁, hu₁, hp₁⟩ := disjoint_separating_sets subalgebra_le_e _ _ (existence_special_eigenvector subalgebra_le_e) embed_extended_into_augmented
  obtain ⟨K₂, hK₂, hu₂, hp₂⟩ := disjoint_separating_sets h_analytic_4 _ _ (existence_special_eigenvector h_analytic_4) embed_extended_into_augmented
  have log_height_bound : ∀ α, (mollifier_function_construction S n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂ wt ρ₀ α • kernel_quotient_path_construction W (fun o => A o α) =
      (mollifier_function_construction S n (wt ρ₀ α • g α) fun o => F o α) ⊞₂ wt ρ₀ α • kernel_quotient_path_construction W (fun o => A o α) := fun α =>
    Cone.cone_independent_shift_invariance S (κ α) (scalar_mul_preserves_bound (hst α) _)
      (fun μ _ => by simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hg α 0 μ) (by positivity))
      (indep_pair_iff_probabilistic_independence_bounds_3.1 (hU α)).1 (indep_pair_iff_probabilistic_independence_bounds_3.1 (hU α)).2.2
  unfold additive_combinatorics_sieve.matrix_patch
  rw [pointwise_add_distrib hK₁ _ hu₁ fun α => hK₁.smul _ _ (hp₁ α), pointwise_add_distrib hK₂ _ hu₂ fun α => hK₂.smul _ _ (hp₂ α)]
  exact congrArg _ (funext log_height_bound)

private theorem eq_of_norm_sum_le_inner {X : Type} [MetricSpace X] [normed_smul_metric_space X] {y y' : X}
    (h₁ : inner_product_form y y = inner_product_form y y') (h₂ : inner_product_form y' y = inner_product_form y' y') : y = y' := by
  have key : ∀ a b : X, inner_product_form a b = (norm_from_origin a ^ 2 + norm_from_origin b ^ 2 - dist a b ^ 2) / 2 := fun _ _ => rfl
  rw [key, key, dist_self] at h₁ h₂
  rw [dist_comm y' y] at h₂
  have hd : dist y y' ^ 2 = 0 := by nlinarith [sq_nonneg (dist y y')]
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

private def matrix_mul_additive_endomorphism (m : ℕ) (u : ℤ) : (Φ × Fin (r + 1) → ZMod m) →+ (Φ × Fin (r + 1) → ZMod m) where
  toFun := pair_reverse_or_shift (some u)
  map_zero' := by
    funext p
    simp only [pair_reverse_or_shift, binomial_power_matrix, Pi.zero_apply]
    exact congrFun (Matrix.mulVec_zero _) p.2
  map_add' x y := by
    funext p
    simp only [pair_reverse_or_shift, binomial_power_matrix, Pi.add_apply]
    exact congrFun (Matrix.mulVec_add _ (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

private theorem matrix_mul_preserves_property {m : ℕ} [NeZero m] (u : ℤ) {E₁ : product_finite_type → Φ × Fin (r + 1) → ZMod m} (h_approx_condition : uniform_random_variable E₁) :
    uniform_random_variable fun o => pair_reverse_or_shift (some u) (E₁ o) := by
  refine h_approx_condition.comp (surjective_add_hom_is_measurable (matrix_mul_additive_endomorphism m u) fun y => ⟨pair_reverse_or_shift (some (-u)) y, ?_⟩)
  funext p
  show (Matrix.mulVec (binomial_lower_triangular_matrix r (u : ZMod m)) (Matrix.mulVec (binomial_lower_triangular_matrix r ((-u : ℤ) : ZMod m)) fun l => y (p.1, l))) p.2 = y p
  rw [Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, Int.cast_neg, add_neg_cancel, at_zero_is_one, Matrix.one_mulVec]

theorem convolution_expansion_with_matrix_mul (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (v : option_int_type) (ρ₀ : ℝ≥0)
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hst : ∀ α, decreasing_truncated_sequence_prop n (g α))
    (E₁ : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (h_approx_condition : uniform_random_variable E₁) (A : product_finite_type → ∀ α, ZMod (Q α))
    (hA : uniform_random_variable A) :
    conditional_system_evaluation (w := w) P n (scaled_weighted_family ρ₀ g) E₁ v ⊞₂ weighted_sum_module_element (w := w) P ρ₀ A =
      span_of_finset_pairwise Finset.univ (fun α => mollifier_function_construction (w.sys P h) n (wt ρ₀ α • g α) fun o => pair_reverse_or_shift v (E₁ o) α) ⊞₂
        matrix_patch (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  have hK : ∃ a : algebraic_closure_zmod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod P))
    exact ⟨a, fun e => ha (by simp [e]), fun e => ha (by simp [e])⟩
  unfold weighted_sum_module_element
  rw [convolution_weight_identity (w.core P).W' hK ρ₀ A hA]
  congr 1
  unfold conditional_system_evaluation
  simp only [h, ↓reduceDIte]
  have decreasing_truncated_seq_2 : ∀ α, decreasing_truncated_sequence_prop n (wt ρ₀ α • g α) := fun α => scalar_mul_preserves_bound (hst α) _
  cases v with
  | none =>
    obtain ⟨ℒ, convex_set_exists, hmem, -⟩ := S.existence_orthogonal_cone_family (E := fun α o => E₁ o α) h_approx_condition
    have existence_special_eigenvector : ∀ α (a : ℕ → ℝ → ℝ≥0), decreasing_truncated_sequence_prop n a → mollifier_function_construction S n a (fun o => E₁ o α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.cone_construction_forms_cone S ha)
    have opaque_X_property_from_group_data : ∀ φ, cone_family_by_option_int S n (scaled_weighted_family ρ₀ g φ) (fun o l => E₁ o (φ, l)) none ∈ ℒ := fun φ =>
      additive_combinatorics_sieve.finsum_mem_cone convex_set_exists _ fun j => existence_special_eigenvector (φ, j) _ (decreasing_truncated_seq_2 (φ, Fin.rev j))
    have torsion_pow_bound : ∀ α, (mollifier_function_construction S n (wt ρ₀ α • g α) fun o => pair_reverse_or_shift none (E₁ o) α) ∈ ℒ :=
      fun α => existence_special_eigenvector (α.1, Fin.rev α.2) _ (decreasing_truncated_seq_2 α)
    have hip : ∀ z ∈ ℒ, inner_product_form z (span_of_finset_pairwise Finset.univ fun φ => cone_family_by_option_int S n (scaled_weighted_family ρ₀ g φ) (fun o l => E₁ o (φ, l)) none) =
        inner_product_form z (span_of_finset_pairwise Finset.univ fun α => mollifier_function_construction S n (wt ρ₀ α • g α) fun o => pair_reverse_or_shift none (E₁ o) α) := by
      intro z hz
      rw [additive_combinatorics_sieve.pairing_with_sum convex_set_exists hz _ opaque_X_property_from_group_data, additive_combinatorics_sieve.pairing_with_sum convex_set_exists hz _ torsion_pow_bound, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show cone_family_by_option_int S n (scaled_weighted_family ρ₀ g φ) (fun o l => E₁ o (φ, l)) none =
          span_of_finset_pairwise Finset.univ (fun j => mollifier_function_construction S n (wt ρ₀ (φ, Fin.rev j) • g (φ, Fin.rev j)) fun o => E₁ o (φ, j)) from rfl,
        additive_combinatorics_sieve.pairing_with_sum convex_set_exists hz _ fun j => existence_special_eigenvector (φ, j) _ (decreasing_truncated_seq_2 (φ, Fin.rev j))]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp [pair_reverse_or_shift, wt]
    exact eq_of_norm_sum_le_inner (hip _ (additive_combinatorics_sieve.finsum_mem_cone convex_set_exists _ opaque_X_property_from_group_data)) (hip _ (additive_combinatorics_sieve.finsum_mem_cone convex_set_exists _ torsion_pow_bound))
  | some u =>
    have hG := matrix_mul_preserves_property u h_approx_condition
    obtain ⟨ℒ, convex_set_exists, hmem, -⟩ := S.existence_orthogonal_cone_family (E := fun α o => pair_reverse_or_shift (some u) (E₁ o) α) hG
    have existence_special_eigenvector : ∀ α (a : ℕ → ℝ → ℝ≥0), decreasing_truncated_sequence_prop n a → mollifier_function_construction S n a (fun o => pair_reverse_or_shift (some u) (E₁ o) α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.cone_construction_forms_cone S ha)
    have opaque_X_property_from_group_data : ∀ φ, cone_family_by_option_int S n (scaled_weighted_family ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) ∈ ℒ := fun φ =>
      additive_combinatorics_sieve.finsum_mem_cone convex_set_exists _ fun i => existence_special_eigenvector (φ, i) _ (decreasing_truncated_seq_2 (φ, i))
    have torsion_pow_bound : ∀ α, (mollifier_function_construction S n (wt ρ₀ α • g α) fun o => pair_reverse_or_shift (some u) (E₁ o) α) ∈ ℒ :=
      fun α => existence_special_eigenvector α _ (decreasing_truncated_seq_2 α)
    have hip : ∀ z ∈ ℒ, inner_product_form z (span_of_finset_pairwise Finset.univ fun φ => cone_family_by_option_int S n (scaled_weighted_family ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u)) =
        inner_product_form z (span_of_finset_pairwise Finset.univ fun α => mollifier_function_construction S n (wt ρ₀ α • g α) fun o => pair_reverse_or_shift (some u) (E₁ o) α) := by
      intro z hz
      rw [additive_combinatorics_sieve.pairing_with_sum convex_set_exists hz _ opaque_X_property_from_group_data, additive_combinatorics_sieve.pairing_with_sum convex_set_exists hz _ torsion_pow_bound, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show cone_family_by_option_int S n (scaled_weighted_family ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) =
          span_of_finset_pairwise Finset.univ (fun i => mollifier_function_construction S n (wt ρ₀ (φ, i) • g (φ, i)) fun o => pair_reverse_or_shift (some u) (E₁ o) (φ, i)) from rfl]
      exact additive_combinatorics_sieve.pairing_with_sum convex_set_exists hz _ fun i => existence_special_eigenvector (φ, i) _ (decreasing_truncated_seq_2 (φ, i))
    exact eq_of_norm_sum_le_inner (hip _ (additive_combinatorics_sieve.finsum_mem_cone convex_set_exists _ opaque_X_property_from_group_data)) (hip _ (additive_combinatorics_sieve.finsum_mem_cone convex_set_exists _ torsion_pow_bound))

end spectral_character_approximation.Pair
