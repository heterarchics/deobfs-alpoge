module
public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding
public import Proofs.cone_sequence_construction
public import Proofs.cone_pairing_nonnegativity
public import Proofs.normalized_coefficient_cover
public import Proofs.cone_distance_bounds_2
public import Proofs.local_contribution_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.local_contribution_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}

private theorem convex_combination_coefficient (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 X) (additive_combinatorics_sieve.Cone.truncate_at_j 1 Y) i = additive_combinatorics_sieve.Cone.truncate_at_j 1 ((r - (i : ℕ)) • X + Y) := by
  funext m
  simp only [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j]
  split_ifs <;> simp

private theorem convex_combination_integrable {X Y : ℝ → ℝ≥0} (hX : measurable_bounded_def X) (hY : measurable_bounded_def Y) :
    all_satisfy_predicate 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 X) (additive_combinatorics_sieve.Cone.truncate_at_j 1 Y)) := by
  intro i
  rw [convex_combination_coefficient]
  obtain ⟨hXm, inductive_hypothesis_statement_inductive_bound_existence, hBX⟩ := hX
  obtain ⟨eval_option_bound, sl3_matrix_instance, h_sl3_instance⟩ := hY
  refine additive_combinatorics_sieve.Cone.cone_unit_satisfies ((hXm.const_smul _).add eval_option_bound) ⟨(r - (i : ℕ)) • inductive_hypothesis_statement_inductive_bound_existence + sl3_matrix_instance, fun μ => ?_⟩ le_rfl
  simp only [Pi.add_apply, Pi.smul_apply]
  exact add_le_add (by gcongr; exact hBX μ) (h_sl3_instance μ)

private theorem cone_metric_nonneg (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ additive_combinatorics_sieve.Cone.defect_log p n a b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem sum_decomposition_cone_indicator {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) {a : mono_data r}
    (f : Fin (r + 1) → ℝ → ℝ≥0) (ha : ∀ i, a i = additive_combinatorics_sieve.Cone.truncate_at_j 1 (f i)) (i : Fin (r + 1)) :
    ∑ k, scalar_multiple_of_set_sequence (normalized_coefficient a (μ k)) (U k) i =
      additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, (f i (μ k) / (μ k).toNNReal) • combined_subspace (U k)) := by
  funext m x
  simp only [Finset.sum_apply, scalar_multiple_of_set_sequence, normalized_coefficient, ha, additive_combinatorics_sieve.Cone.truncate_at_j]
  split_ifs <;> simp [Finset.sum_apply]

private theorem scaled_sum_linearity {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) (X Y : ℝ → ℝ≥0) (k : ℕ) :
    ∑ j, ((k • X + Y) (μ j) / (μ j).toNNReal) • combined_subspace (U j) =
      k • ∑ j, (X (μ j) / (μ j).toNNReal) • combined_subspace (U j) + ∑ j, (Y (μ j) / (μ j).toNNReal) • combined_subspace (U j) := by
  funext x
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_div, add_mul, mul_div_assoc, mul_assoc]

private theorem approximation_by_open_cover (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hω : ∀ v, measurable_bounded_def (ω v)) (hc : ∀ v, measurable_bounded_def (c v)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (U : κ → Set ℝ) (a b : OnePoint (ZMod p) → κ → ℝ≥0),
      (∀ k, IsOpen (U k) ∧ U k ⊆ open_interval_one_to_p p ∧ ∃ lam : ℝ≥0, valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace (U k)) lam) ∧
      Pairwise (Function.onFun Disjoint U) ∧
      (∀ v, ∑ i, additive_combinatorics_sieve.Cone.defect_log p 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) i)
        (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, a v k • combined_subspace (U k))) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, b v k • combined_subspace (U k))) i) ≤ δ) ∧
      (∀ v, additive_combinatorics_sieve.Cone.defect_log p 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, a v k • combined_subspace (U k))) ≤ δ) ∧
      (∀ v, additive_combinatorics_sieve.Cone.defect_log p 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, b v k • combined_subspace (U k))) ≤ δ) := by
  let A : Fin 3 × OnePoint (ZMod p) → mono_data r := fun j =>
    if j.1 = 0 then linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω j.2)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c j.2))
    else if j.1 = 1 then fun _ => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω j.2) else fun _ => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c j.2)
  have h_poly_coeff_nonneg : ∀ v, A (0, v) = linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) := fun v => by
    simp [A]
  have hA1 : ∀ v, A (1, v) = fun _ => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v) := fun v => by simp [A]
  have hA2 : ∀ v, A (2, v) = fun _ => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v) := fun v => by simp [A]
  have hst : ∀ {X : ℝ → ℝ≥0}, measurable_bounded_def X → additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 X) := fun hX =>
    additive_combinatorics_sieve.Cone.cone_unit_satisfies hX.1 hX.2 le_rfl
  have hA : ∀ j, all_satisfy_predicate 1 (A j) := by
    rintro ⟨t, v⟩
    fin_cases t
    · simp only [Fin.zero_eta]; rw [h_poly_coeff_nonneg]; exact convex_combination_integrable (hω v) (hc v)
    · simp only [Fin.mk_one]; rw [hA1]; exact fun _ => hst (hω v)
    · rw [show ((⟨2, by omega⟩ : Fin 3), v) = ((2 : Fin 3), v) from rfl, hA2]; exact fun _ => hst (hc v)
  obtain ⟨κ, hκ, U, μ, hU, hdisj, -, -, happ⟩ := field_large_sieve_bound_2 (p := p) hW A hA hδ
  refine ⟨κ, hκ, U, fun v k => ω v (μ k) / (μ k).toNNReal, fun v k => c v (μ k) / (μ k).toNNReal,
    hU, hdisj, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · beta_reduce
    have h := happ (0, v)
    have e : ∀ i, ∑ k, scalar_multiple_of_set_sequence (normalized_coefficient (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v))) (μ k)) (U k) i =
        linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • combined_subspace (U k)))
          (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • combined_subspace (U k))) i := fun i => by
      rw [sum_decomposition_cone_indicator U μ (fun i => (r - (i : ℕ)) • ω v + c v) (fun i => convex_combination_coefficient _ _ i),
        convex_combination_coefficient, scaled_sum_linearity]
    rw [h_poly_coeff_nonneg] at h
    simp only [e] at h
    exact h
  · beta_reduce
    have h := happ (1, v)
    have e : ∀ i, ∑ k, scalar_multiple_of_set_sequence (normalized_coefficient (fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (μ k)) (U k) i =
        additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • combined_subspace (U k)) := fun i =>
      sum_decomposition_cone_indicator U μ (fun _ => ω v) (fun _ => rfl) i
    rw [hA1] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := cone_metric_nonneg (p := p) 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v))
      (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • combined_subspace (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith
  · beta_reduce
    have h := happ (2, v)
    have e : ∀ i, ∑ k, scalar_multiple_of_set_sequence (normalized_coefficient (fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) (μ k)) (U k) i =
        additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • combined_subspace (U k)) := fun i =>
      sum_decomposition_cone_indicator U μ (fun _ => c v) (fun _ => rfl) i
    rw [hA2] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := cone_metric_nonneg (p := p) 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v))
      (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • combined_subspace (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith

omit [Fact p.Prime] in
private theorem nonneg_linear_combination_indicator (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ open_interval_one_to_p p) (a : κ → ℝ≥0) : measurable_bounded_def (∑ k, a k • combined_subspace (U k)) := by
  refine ⟨?_, ∑ k, a k * (p : ℝ≥0), fun μ => ?_⟩
  · have h := Finset.measurable_sum (f := fun k => a k • combined_subspace (U k)) Finset.univ fun k _ =>
      (measurable_real_toNNReal.indicator (hU k).1.measurableSet).const_smul (a k)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, combined_subspace]
  gcongr
  by_cases h : μ ∈ U k
  · have h' := (hU k).2 h
    rw [hW.1 p] at h'
    rw [Set.indicator_of_mem h, Real.toNNReal_le_iff_le_coe]
    exact_mod_cast h'.2.le
  · rw [Set.indicator_of_notMem h]
    exact bot_le

private theorem product_nonneg (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (j : ℕ) :
    0 ≤ bound p r N ω c j :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fact p.Prime] in
private theorem sub_distributive_cone_pairing_nonnegativity (f g : ℝ → ℝ≥0) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f - g) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g := by
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator, Pi.sub_apply]
  split_ifs <;> simp

omit [W.IsDense] in
private theorem congruence_mod {n : ℕ} {a b : mono_data r} (h : ∀ i m, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i m) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i m))
    (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (v : option_int_type) : cone_family_by_option_int S n a Z v = cone_family_by_option_int S n b Z v := by
  have hc : ∀ (c d : ℕ → ℝ → ℝ≥0), (∀ m, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (d m)) → ∀ E : product_finite_type → ZMod (p ^ n),
      additive_combinatorics_sieve.mollifier_function_construction S n c E = additive_combinatorics_sieve.mollifier_function_construction S n d E := by
    intro c d hcd E
    have e : ∀ m, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m - c (m + 1)) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (d m - d (m + 1)) := fun m => by
      rw [sub_distributive_cone_pairing_nonnegativity, sub_distributive_cone_pairing_nonnegativity, hcd, hcd]
    simp only [additive_combinatorics_sieve.mollifier_function_construction, e]
  have hm : ∀ (c d : mono_data r), (∀ i m, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i m) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (d i m)) →
      ∀ E : product_finite_type → Fin (r + 1) → ZMod (p ^ n), additive_combinatorics_sieve.Cone.cone_module_from_family S n c E = additive_combinatorics_sieve.Cone.cone_module_from_family S n d E := by
    intro c d hcd E
    simp only [additive_combinatorics_sieve.Cone.cone_module_from_family]
    congr 1
    funext i
    exact hc _ _ (hcd i) _
  cases v with
  | none => exact hm _ _ (fun i m => h (Fin.rev i) m) _
  | some v => exact hm _ _ h _

omit [Fact p.Prime] in
private theorem commutes_with_cone_pair (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 X) (additive_combinatorics_sieve.Cone.truncate_at_j 1 Y) i m) =
      additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p X)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p Y)) i m) := by
  funext μ
  simp only [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
private theorem preserves_nonneg (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) :
    measurable_bounded_def (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.indicator (by rw [hW.1 p]; exact measurableSet_Ioo), B, fun μ => ?_⟩
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator]
  split_ifs with h
  · rw [hW.1 p] at h
    exact hB ⟨μ, ⟨h.1.le, h.2⟩, rfl⟩
  · exact bot_le

private theorem bound_invariant_under (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) 0 =
      bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ω v)))
        (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v))) 0 := by
  unfold bound
  refine setIntegral_congr_fun (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => ?_
  simp [additive_combinatorics_sieve.Cone.cone_scaled_sum, additive_combinatorics_sieve.Cone.truncate_at_j, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]

private theorem perturbation_bound_cone_pairing_nonnegativity (N : Finset (OnePoint (ZMod p))) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → option_int_type)
    (y : OnePoint (ZMod p) → W.M.F) (s : OnePoint (ZMod p)) {a a' : OnePoint (ZMod p) → mono_data r}
    (ha : ∀ v, all_satisfy_predicate 1 (a v)) (ha' : ∀ v, all_satisfy_predicate 1 (a' v)) {δ : ℝ}
    (h : ∀ v, ∑ i, additive_combinatorics_sieve.Cone.defect_log p 1 (a v i) (a' v i) ≤ δ) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (a v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) ≤
      norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (a' v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) + N.card * √δ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (embedding_zmod_evaluation (p := p) ι r) := cone_separation_and_measure.construction_cone_separation_and_measure_2
  have hd : dist (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (a v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s)
      (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (a' v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) ≤ N.card * √δ := by
    refine (dense_module_embedding.sum_map_lipschitz N _ _ s).trans ?_
    calc ∑ v ∈ N, dist (cone_family_by_option_int S 1 (a v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) (cone_family_by_option_int S 1 (a' v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v)
        ≤ ∑ _v ∈ N, √δ := Finset.sum_le_sum fun v _ => by
          refine (op_lipschitz _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          have e := binomial_matrix_interpolation_properties.dist_sq_cone_sum S one_point_weighted_sum_probabilistic_independence_bounds (ha v) (ha' v) (ℓ v)
          rw [← Real.sqrt_sq dist_nonneg, e]
          exact Real.sqrt_le_sqrt (h v)
      _ = N.card * √δ := by simp
  have e1 : ∀ x : W.M.F, norm_from_origin x = dist x 0 := fun x => rfl
  rw [e1, e1]
  linarith [dist_triangle (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (a v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s)
    (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (a' v) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) 0]

private theorem le_of_forall_eps {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ δ : ℝ, 0 < δ → a ≤ b + C * δ) :
    a ≤ b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := by positivity
  have h1 := h _ hδ
  have h2 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem core_construction (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_bounded_def (ω v)) (hc : ∀ v, measurable_bounded_def (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v)
    {Δ : Type} {Z' : product_finite_type → Δ} (hZ' : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).is_compatible_with Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)))
                     (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) 0 +
        norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
  set F := norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)))
        (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) with hF
  set G := bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) 0 with hG
  set Y := norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 with hY
  have hF0 : 0 ≤ F := dist_nonneg
  have h_min_spec : 0 ≤ G := product_nonneg N _ _ 0
  have log_height_nonneg : 0 ≤ Y := sq_nonneg _
  set K : ℝ := 4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have key : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y + ((1 + ε) * (1 + ε⁻¹) * K + (1 + ε⁻¹) * (N.card : ℝ) ^ 2) * δ := by
    intro ε hε δ hδ
    obtain ⟨κ, _, U, a, b, hU, hdisj, hT, hA, hB⟩ := approximation_by_open_cover (r := r) hW ω c hω hc hδ
    have hA' : ∀ v, measurable_bounded_def (∑ k, a v k • combined_subspace (U k)) := fun v =>
      nonneg_linear_combination_indicator hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (a v)
    have hB' : ∀ v, measurable_bounded_def (∑ k, b v k • combined_subspace (U k)) := fun v =>
      nonneg_linear_combination_indicator hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (b v)
    have h1 := perturbation_bound_cone_pairing_nonnegativity S N ι ℓ y s
      (a := fun v => linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)))
      (a' := fun v => linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, a v k • combined_subspace (U k)))
        (additive_combinatorics_sieve.Cone.truncate_at_j 1 (∑ k, b v k • combined_subspace (U k))))
      (fun v => convex_combination_integrable (hω v) (hc v)) (fun v => convex_combination_integrable (hA' v) (hB' v)) hT
    have h2 := squared_bound_cone_pairing_nonnegativity S hW U hU hdisj N a b ι ℓ hℓ hZ' hy s
    have h3 := bound_perturbation_inequality (r := r) hW N hω hc hA' hB' hA hB hε
    have h4 := (pow_le_pow_left₀ hF0 h1 2).trans (square_sum_inequality _ _ hε)
    have h5 : ((N.card : ℝ) * √δ) ^ 2 = (N.card : ℝ) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [h5] at h4
    have epsilon_minus_one_mem : 0 ≤ 1 + ε := by linarith
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h2 epsilon_minus_one_mem
    have h7 := mul_le_mul_of_nonneg_left h3 epsilon_minus_one_mem
    linarith
  have step : ∀ ε : ℝ, 0 < ε → F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y := fun ε hε => by
    have h_epsilon_eq_inv : 0 ≤ 1 + ε⁻¹ := by have := inv_pos.2 hε; linarith
    exact le_of_forall_eps (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_epsilon_eq_inv) hK0)
      (mul_nonneg h_epsilon_eq_inv (sq_nonneg _))) (key ε hε)
  have h_nat_degree_lt : 0 ≤ 3 * G + Y := by linarith
  refine le_of_forall_eps h_nat_degree_lt fun ε hε => ?_
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have exponential_inverse_for_level_two : min ε 1 ≤ ε := min_le_left _ _
  have h := step _ hm0
  have z_sub_x_ne_zero := mul_le_mul_of_nonneg_right exponential_inverse_for_level_two h_nat_degree_lt
  have h_sub_ne_zero := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hm0.le h_min_spec)
  linarith

theorem main_bound_with_hypothesis (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_bdd_above_on_Ico p (ω v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v)
    {Δ : Type} {Z' : product_finite_type → Δ} (hZ' : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).is_compatible_with Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)))
                     (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (fun v => additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)) 0 +
        norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
  have hL : (fun v => cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (ω v)) (additive_combinatorics_sieve.Cone.truncate_at_j 1 (c v)))
        (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) = (fun v => cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ω v)))
        (additive_combinatorics_sieve.Cone.truncate_at_j 1 (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v)))) (embedding_zmod_evaluation ι r) (ℓ v) ⊞₂ y v) := funext fun v => by
    rw [congruence_mod S (commutes_with_cone_pair (ω v) (c v))]
  rw [hL, bound_invariant_under hW N ω c]
  exact core_construction S hW N _ _ (fun v => preserves_nonneg hW (hω v)) (fun v => preserves_nonneg hW (hc v)) ι ℓ hℓ hZ' hy s

end spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
