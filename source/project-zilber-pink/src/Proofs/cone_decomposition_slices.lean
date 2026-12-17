module
public import Proofs.cone_evaluation_decomposition
import Proofs.finset_sum_pairing_identities
import Proofs.independence_factorization
import Proofs.uniform_random_variable_equiv
import Proofs.equidistribution_independence
import Proofs.add_circle_log_map
import Proofs.equidistribution_relabeling
import Proofs.p_adic_grid_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0} {F : saturation_set → σ → ZMod (p ^ n)}

private theorem exists_cone_decomposition (hF : proper_analytic_action_data F) : ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧
    (∀ α x, Cone (S.def_dense_subspace_set n (fun ω => F ω α)) x → x ∈ ℒ) ∧ (∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring F x) ∧
    ∀ α α' x x', α ≠ α' → Cone (S.def_dense_subspace_set n (fun ω => F ω α)) x → Cone (S.def_dense_subspace_set n (fun ω => F ω α')) x' →
      fin_sum_inclusion x x' = 0 :=
  S.existence_orthogonal_cone_family (E := fun α ω => F ω α) hF

omit [W.IsDense] in
private theorem slice_preserves_validity (hF : proper_analytic_action_data F) (α : σ) : proper_analytic_action_data fun ω => F ω α :=
  ((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 α

omit [W.IsDense] in
private theorem dist_sq_expansion_cone_evaluation_decomposition (x y : W.M.F) : dist x y ^ 2 = fin_sum_inclusion x x + fin_sum_inclusion y y - 2 * fin_sum_inclusion x y := by
  simp only [fin_sum_inclusion, dist_self]
  ring

private def decode_equiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def sum_arrow_equiv_prod_arrow_cone_evaluation_decomposition : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private theorem difference_preserves_validity {E E' : saturation_set → σ → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add E E')) (α : σ) :
    proper_analytic_action_data (pair_height_add (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem distinct_slices_difference_valid (hF : proper_analytic_action_data F) {α γ : σ} (hαγ : α ≠ γ) :
    proper_analytic_action_data (pair_height_add (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

private def foldr_update {α γ : σ} (hαγ : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) where
  toFun x := Function.update x α (β * x α + c * x γ)
  invFun x := Function.update x α ((β⁻¹ : (ZMod (p ^ n))ˣ) * (x α - c * x γ))
  left_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]

omit [W.IsDense] in
private theorem norm_sq_eq_sq_norm (x : W.M.F) : fin_sum_inclusion x x = p_adic_norm_formula x ^ 2 := by
  simp only [fin_sum_inclusion, dist_self]
  ring

private theorem entropy_real_part : (inverse_measure_on_Ico p).real Set.univ = Real.log p := by
  have h1 : (inverse_measure_on_Ico p).real Set.univ = ((inverse_measure_on_Ico p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  have nonvanishing_log_representation : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, embedding_homomorphism_construction.log_pushforward_of_Ico, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, zero_add, sub_zero, ENNReal.toReal_ofReal nonvanishing_log_representation]

theorem transform_preserves_validity (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) : eqv_and_measurable_structure (cone_module_from_family S n A) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · simp only [cone_module_from_family, smul_finite_sum]
    exact finite_sum_congruence_scaled_grid_lattice_3 fun α _ => (cone_construction_is_cone S (hA α)).eqv g _ (slice_preserves_validity hE α)
  · obtain ⟨ℒ, convex_set_exists, hmem, hN, -⟩ := exists_cone_decomposition S hE
    exact (hN _ (convex_set_exists.finsum_mem_cone fun α _ => hmem α _ (cone_construction_forms_cone S (hA α)))).1

theorem transform_output_property (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hF : proper_analytic_action_data F) : stabilizer_of_coloring F (cone_module_from_family S n A F) := by
  obtain ⟨ℒ, convex_set_exists, hmem, hN, -⟩ := exists_cone_decomposition S hF
  exact (hN _ (convex_set_exists.finsum_mem_cone fun α _ => hmem α _ (cone_construction_forms_cone S (hA α)))).2

theorem additive_homomorphism_cone_pairing_decomposition (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hB : ∀ α, decreasing_truncated_sequence_prop n (B α)) (hF : proper_analytic_action_data F) :
    cone_module_from_family S n (A + B) F = cone_module_from_family S n A F ⊞₂ cone_module_from_family S n B F := by
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := exists_cone_decomposition S hF
  refine Eq.trans ?_ (convex_set_exists.finset_sum_distributes_over_binary_op (fun α _ => hmem α _ (cone_construction_forms_cone S (hA α))) fun α _ => hmem α _ (cone_construction_forms_cone S (hB α)))
  exact finite_sum_congruence_scaled_grid_lattice_3 fun α _ => P_additive_on_kernel S (hA α) (hB α) (slice_preserves_validity hF α)

theorem smul_rational_approximation_construction (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (t : ℝ≥0) (hF : proper_analytic_action_data F) :
    cone_module_from_family S n (t • A) F = t • cone_module_from_family S n A F := by
  simp only [cone_module_from_family, scalar_mul_diameter]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun α _ => cone_construction_smul S (hA α) t (slice_preserves_validity hF α)

theorem transform_inner_product_formula (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hB : ∀ α, decreasing_truncated_sequence_prop n (B α)) (hF : proper_analytic_action_data F) :
    fin_sum_inclusion (cone_module_from_family S n A F) (cone_module_from_family S n B F) = ∑ α, inner_product_of_Z_up p n (A α) (B α) := by
  obtain ⟨ℒ, convex_set_exists, hmem, -, h_trace_zero⟩ := exists_cone_decomposition S hF
  simp only [cone_module_from_family]
  rw [convex_set_exists.pairing_of_sums_expansion (fun α _ => hmem α _ (cone_construction_forms_cone S (hA α))) fun α _ => hmem α _ (cone_construction_forms_cone S (hB α))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => h_trace_zero α β _ _ (Ne.symm hβ) (cone_construction_forms_cone S (hA α)) (cone_construction_forms_cone S (hB β)))
    (by simp)]
  exact cone_inner_product_formula S (hA α) (hB α) (slice_preserves_validity hF α)

theorem transform_distance_formula_cone_evaluation_decomposition (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hB : ∀ α, decreasing_truncated_sequence_prop n (B α)) (hF : proper_analytic_action_data F) :
    dist (cone_module_from_family S n A F) (cone_module_from_family S n B F) ^ 2 = ∑ α, defect_log p n (A α) (B α) := by
  rw [dist_sq_expansion_cone_evaluation_decomposition, transform_inner_product_formula S hA hA hF, transform_inner_product_formula S hB hB hF, transform_inner_product_formula S hA hB hF, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα := slice_preserves_validity hF α
  rw [← cone_distance_squared_formula S (hA α) (hB α) hα, dist_sq_expansion_cone_evaluation_decomposition, cone_inner_product_formula S (hA α) (hA α) hα, cone_inner_product_formula S (hB α) (hB α) hα,
    cone_inner_product_formula S (hA α) (hB α) hα]

theorem sum_type_decomposition {τ : Type} [Fintype τ] [DecidableEq τ] {A : σ ⊕ τ → ℕ → ℝ → ℝ≥0}
    {F : saturation_set → σ ⊕ τ → ZMod (p ^ n)} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hF : proper_analytic_action_data F) :
    cone_module_from_family S n A F = cone_module_from_family S n (fun α => A (Sum.inl α)) (fun ω α => F ω (Sum.inl α)) ⊞₂
      cone_module_from_family S n (fun α => A (Sum.inr α)) (fun ω α => F ω (Sum.inr α)) := by
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := exists_cone_decomposition S hF
  have hu : ∀ α, mollifier_function_construction S n (A α) (fun ω => F ω α) ∈ ℒ := fun α => hmem α _ (cone_construction_forms_cone S (hA α))
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  simp only [cone_module_from_family]
  rw [huniv, convex_set_exists.sum_disjoint_union_cone_finite_sum (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hu i),
    convex_set_exists.sum_embedding_map _ (fun i _ => hu _), convex_set_exists.sum_embedding_map _ (fun i _ => hu _)]
  rfl

theorem p_power_update_invariance (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ support_interval p, A α (m + i) μ ≤ A γ m μ) (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (hF : proper_analytic_action_data F) :
    cone_module_from_family S n A (fun ω => Function.update (F ω) α (β * F ω α + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * F ω γ)) =
      cone_module_from_family S n A F := by
  set c : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (i : ℕ) * χ with hc
  have hF' : proper_analytic_action_data fun ω => foldr_update hαγ β c (F ω) := hF.comp (equiv_is_measurable _)
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := exists_cone_decomposition S hF
  obtain ⟨ℒ', cone_decomp, tau_maps_into_o, -, -⟩ := exists_cone_decomposition S hF'
  have hγ' : (fun ω => foldr_update hαγ β c (F ω) γ) = fun ω => F ω γ :=
    funext fun ω => Function.update_of_ne hαγ.symm _ _
  have hα' : (fun ω => foldr_update hαγ β c (F ω) α) = fun ω => (β : ZMod (p ^ n)) * F ω α + c * F ω γ :=
    funext fun ω => Function.update_self _ _ _
  show span_of_finset_pairwise Finset.univ (fun j => mollifier_function_construction S n (A j) fun ω => foldr_update hαγ β c (F ω) j) =
    span_of_finset_pairwise Finset.univ fun j => mollifier_function_construction S n (A j) fun ω => F ω j
  rw [cone_decomp.fin2_sum_eq_binary_op hαγ (fun j => tau_maps_into_o j _ (cone_construction_forms_cone S (hA j))), convex_set_exists.fin2_sum_eq_binary_op hαγ (fun j => hmem j _ (cone_construction_forms_cone S (hA j)))]
  congr 1
  · rw [hα', hγ']
    exact cone_shift_invariance_cone_evaluation_decomposition S (hA α) (hA γ) i h β χ (distinct_slices_difference_valid hF hαγ)
  · exact finite_sum_congruence_scaled_grid_lattice_3 fun j hj => by
      rw [show (fun ω => foldr_update hαγ β c (F ω) j) = fun ω => F ω j from
        funext fun ω => Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) _ _]

theorem cone_monotone_in_A (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hB : ∀ α, decreasing_truncated_sequence_prop n (B α))
    (h : ∀ α i, ∀ μ ∈ support_interval p, A α i μ ≤ B α i μ) : Le (cone_module_from_family S n A) (cone_module_from_family S n B) := by
  intro E E' h_idempotent
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := exists_cone_decomposition S (F := fun ω => decode_equiv (E ω, E' ω))
    (h_idempotent.comp (equiv_is_measurable decode_equiv))
  obtain ⟨ℒ', cone_decomp, tau_maps_into_o, -, -⟩ := exists_cone_decomposition S (F := fun ω => sum_arrow_equiv_prod_arrow_cone_evaluation_decomposition (E ω, E' ω))
    (h_idempotent.comp (equiv_is_measurable sum_arrow_equiv_prod_arrow_cone_evaluation_decomposition))
  refine (convex_set_exists.finset_sum_distributes_over_binary_op (s := Finset.univ) (u := fun α => mollifier_function_construction S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => mollifier_function_construction S n (B α) fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (cone_construction_forms_cone S (hA α)))
    (fun α _ => hmem (Sum.inr α) _ (cone_construction_forms_cone S (hB α)))).symm.trans (Eq.trans ?_ (cone_decomp.finset_sum_distributes_over_binary_op
    (u := fun α => mollifier_function_construction S n (A α) fun ω => E ω α) (v := fun α => mollifier_function_construction S n (B α) fun ω => E' ω α)
    (fun α _ => tau_maps_into_o (Sum.inl α) _ (cone_construction_forms_cone S (hA α))) (fun α _ => tau_maps_into_o (Sum.inr α) _ (cone_construction_forms_cone S (hB α)))))
  exact finite_sum_congruence_scaled_grid_lattice_3 fun α _ => cone_monotonicity_cone_evaluation_decomposition S (hA α) (hB α) (h α) _ _ (difference_preserves_validity h_idempotent α)

theorem cone_bounded_by_scalar_cone_evaluation_decomposition_2 (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ support_interval p, A α 0 μ ≤ ϱ) :
    Le (cone_module_from_family S n A) fun F => ϱ • gamma_condition W F := by
  intro E E' h_idempotent
  have h_k_exists_3 : proper_analytic_action_data E' := by
    have := h_idempotent.comp (surjective_add_hom_is_measurable (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
      fun x => ⟨(0, x), rfl⟩)
    exact this
  have h_kernel_bound_4 : gamma_condition W E' = span_of_finset_pairwise Finset.univ fun α => gamma_condition W fun ω => E' ω α :=
    indep_conditional_expectation_factorization (e := fun α ω => E' ω α) h_k_exists_3 Finset.univ fun ω ω' => by simp [funext_iff]
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := exists_cone_decomposition S (F := fun ω => decode_equiv (E ω, E' ω))
    (h_idempotent.comp (equiv_is_measurable decode_equiv))
  obtain ⟨ℒ', cone_decomp, tau_maps_into_o, -, -⟩ := exists_cone_decomposition S (F := fun ω => sum_arrow_equiv_prod_arrow_cone_evaluation_decomposition (E ω, E' ω))
    (h_idempotent.comp (equiv_is_measurable sum_arrow_equiv_prod_arrow_cone_evaluation_decomposition))
  show cone_module_from_family S n A (fun ω => E ω + E' ω) ⊞₂ ϱ • gamma_condition W E' = cone_module_from_family S n A E ⊞₂ ϱ • gamma_condition W E'
  rw [h_kernel_bound_4, scalar_mul_diameter]
  refine (convex_set_exists.finset_sum_distributes_over_binary_op (s := Finset.univ) (u := fun α => mollifier_function_construction S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => ϱ • gamma_condition W fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (cone_construction_forms_cone S (hA α)))
    (fun α _ => convex_set_exists.smul ϱ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))).symm.trans
    (Eq.trans ?_ (cone_decomp.finset_sum_distributes_over_binary_op (u := fun α => mollifier_function_construction S n (A α) fun ω => E ω α)
    (v := fun α => ϱ • gamma_condition W fun ω => E' ω α) (fun α _ => tau_maps_into_o (Sum.inl α) _ (cone_construction_forms_cone S (hA α)))
    (fun α _ => cone_decomp.smul ϱ _ (tau_maps_into_o (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))))
  exact finite_sum_congruence_scaled_grid_lattice_3 fun α _ => cone_bounded_by_scalar_cone_evaluation_decomposition_3 S (hA α) (h α) _ _ (difference_preserves_validity h_idempotent α)

theorem cone_lipschitz_in_F (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ support_interval p, A α 0 μ ≤ ϱ)
    {F₁ F₂ : saturation_set → σ → ZMod (p ^ n)} (h₁ : proper_analytic_action_data F₁) (h₂ : proper_analytic_action_data F₂) :
    dist (cone_module_from_family S n A F₁) (cone_module_from_family S n A F₂) ≤ 4 * ϱ * √(H fun ω => F₁ ω - F₂ ω) := by
  simpa using cell_lifting_data (transform_preserves_validity S hA).eqv (iff_not_succ.1 (cone_bounded_by_scalar_cone_evaluation_decomposition_2 S hA h)) h₁ h₂

theorem cone_norm_bound (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ support_interval p, A α 0 μ ≤ ϱ) (hF : proper_analytic_action_data F) :
    p_adic_norm_formula (cone_module_from_family S n A F) ≤ ϱ * √(Fintype.card σ * n * Real.log p) := by
  have hL := entropy_real_part (p := p)
  have nonvanishing_log_representation : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hb : ∀ α i μ, (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i) μ : ℝ) ≤ ϱ := by
    intro α i μ
    have hanti : Antitone fun m => A α m μ := antitone_nat_of_succ_le fun m => (hA α).2.2.1 m μ
    by_cases hμ : μ ∈ support_interval p
    · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator, hμ, if_true]
      exact NNReal.coe_le_coe.2 ((hanti (Nat.zero_le i)).trans (h α μ hμ))
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator, hμ]
  have hg : ∀ α, inner_product_of_Z_up p n (A α) (A α) ≤ n * ((ϱ : ℝ) ^ 2 * Real.log p) := by
    intro α
    have hi : ∀ i, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i)) ≤ (ϱ : ℝ) ^ 2 * Real.log p := by
      intro i
      have hc : ∫ _μ, ((ϱ : ℝ) ^ 2) ∂inverse_measure_on_Ico p = (ϱ : ℝ) ^ 2 * Real.log p := by
        simp only [integral_const, smul_eq_mul, ← measureReal_def, hL]
        ring
      rw [← hc]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
        (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
      have := hb α i μ
      have h0 := NNReal.coe_nonneg (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A α i) μ)
      dsimp only
      nlinarith
    calc inner_product_of_Z_up p n (A α) (A α) ≤ ∑ _i ∈ Finset.range n, (ϱ : ℝ) ^ 2 * Real.log p :=
          Finset.sum_le_sum fun i _ => hi i
      _ = n * ((ϱ : ℝ) ^ 2 * Real.log p) := by simp
  have hpos : 0 ≤ (Fintype.card σ : ℝ) * n * Real.log p := by positivity
  have hsq : p_adic_norm_formula (cone_module_from_family S n A F) ^ 2 ≤ ((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos, ← norm_sq_eq_sq_norm, transform_inner_product_formula S hA hA hF]
    calc ∑ α, inner_product_of_Z_up p n (A α) (A α) ≤ ∑ _α : σ, n * ((ϱ : ℝ) ^ 2 * Real.log p) :=
          Finset.sum_le_sum fun α _ => hg α
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  calc p_adic_norm_formula (cone_module_from_family S n A F) = √(p_adic_norm_formula (cone_module_from_family S n A F) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (by positivity)

end additive_combinatorics_sieve.Cone
