module

public import Proofs.cone_decomposition_validity
public import Proofs.cone_construction_properties
public import Proofs.cone_inner_product_bound
public import Proofs.cone_independent_decomposition
public import Proofs.bilinear_form_variance

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.finite_index_sum_cone_inner_product
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space additive_combinatorics_sieve

def step_at_integer {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) : ℕ → ℝ → ℝ≥0 := ∑ l ∈ C, a (l, τ)

theorem sum_over_finite_index_set_unfold {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) (m : ℕ) (μ : ℝ) :
    step_at_integer a C τ m μ = ∑ l ∈ C, a (l, τ) m μ := by
  simp [step_at_integer, Finset.sum_apply]

theorem sum_monotone_in_index_set {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : C ⊆ C') (τ : T) (m : ℕ)
    (μ : ℝ) : step_at_integer a C τ m μ ≤ step_at_integer a C' τ m μ := by
  rw [sum_over_finite_index_set_unfold, sum_over_finite_index_set_unfold]
  exact Finset.sum_le_sum_of_subset h

theorem sum_additive_over_disjoint_union {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : Disjoint C C')
    (τ : T) : step_at_integer a (C ∪ C') τ = step_at_integer a C τ + step_at_integer a C' τ := by
  simp only [step_at_integer]
  exact Finset.sum_union h

theorem from_bounded_monotone {n : ℕ} {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i))
    (C : Finset κ) (τ : T) : decreasing_truncated_sequence_prop n (step_at_integer a C τ) := by
  unfold step_at_integer
  induction C using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := ha (k, τ)
    obtain ⟨g1, ⟨B, hB⟩, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (eta2_over_eta3_cubed m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, analytic_zeta_polynomial_dependence_result m hm, add_zero]

theorem a_measurable {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {Y : product_finite_type → σ → ZMod m}
    (h : uniform_random_variable Y) (α : σ) : uniform_random_variable fun ω => Y ω α :=
  ((indep_pi_iff (E := fun α ω => Y ω α)).1 h).1 α

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

include S in
theorem cone_inner_product_zero_for_admissible [NeZero (p ^ n)] {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) {c : ℕ → ℝ → ℝ≥0}
    (hc : decreasing_truncated_sequence_prop n c) : additive_combinatorics_sieve.Cone.cross_sum_p_adic p n 0 c = 0 := by
  have h0 : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rw [← additive_combinatorics_sieve.Cone.cone_inner_product_formula S h0 hc hE, additive_combinatorics_sieve.Cone.P_zero_eq_zero S hE, zero_cone_shift_subtraction_properties]

include S in
theorem cone_inner_product_distributes_over_sum [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (C : Finset κ) (τ : T)
    {c : ℕ → ℝ → ℝ≥0} (hc : decreasing_truncated_sequence_prop n c) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (step_at_integer a C τ) c = ∑ l ∈ C, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (l, τ)) c := by
  induction C using Finset.induction_on with
  | empty => simpa [step_at_integer] using cone_inner_product_zero_for_admissible S hE hc
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have h := additive_combinatorics_sieve.bilinear_form_additivity_additive_combinatorics_sieve (p := p) (ha (k, τ)) (from_bounded_monotone a ha s τ) hc
    have he : step_at_integer a (insert k s) τ = fun i μ => a (k, τ) i μ + step_at_integer a s τ i μ := by
      funext i μ
      simp [step_at_integer, Finset.sum_insert hk, Finset.sum_apply]
    rw [he]
    exact h

include S in
theorem cone_inner_product_of_disjoint_families [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) (h_trace_zero : ∀ k l τ, k ≠ l → additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (k, τ)) (a (l, τ)) = 0)
    {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (C C' : Finset κ) (τ : T) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (step_at_integer a C τ) (step_at_integer a C' τ) = ∑ l ∈ C ∩ C', additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (l, τ)) (a (l, τ)) := by
  rw [cone_inner_product_distributes_over_sum S a ha hE C τ (from_bounded_monotone a ha C' τ), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [additive_combinatorics_sieve.bilinear_form_symmetry_additive_combinatorics_sieve, cone_inner_product_distributes_over_sum S a ha hE C' τ (ha (l, τ))]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem l h fun l' _ kernel_nonzero_2 => h_trace_zero l' l τ kernel_nonzero_2
  · exact Finset.sum_eq_zero fun l' hl' => h_trace_zero l' l τ fun e => h (e ▸ hl')

theorem cone_inner_product_bilinear_expansion [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i))
    (h_trace_zero : ∀ k l τ, k ≠ l → additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → product_finite_type → ZMod (p ^ n)} (hE : ∀ τ, uniform_random_variable (E τ)) {Y : product_finite_type → κ × T → ZMod (p ^ n)} (hY : uniform_random_variable Y)
    (C C' : κ × T → Finset κ) :
    inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (C α) α.2) Y) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun α => step_at_integer a (C' α) α.2) Y) =
      ∑ α : κ × T, ∑ l ∈ C α ∩ C' α, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (a (l, α.2)) (a (l, α.2)) := by
  rw [additive_combinatorics_sieve.Cone.transform_inner_product_formula S (fun α => from_bounded_monotone a ha _ _) (fun α => from_bounded_monotone a ha _ _) hY]
  exact Finset.sum_congr rfl fun α _ => cone_inner_product_of_disjoint_families S a ha h_trace_zero (hE α.2) _ _ _

include S in
theorem cone_energy_distributes_over_sum [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (C : Finset κ) (τ : T) :
    additive_combinatorics_sieve.Cone.top_val p n (step_at_integer a C τ) = ∑ l ∈ C, additive_combinatorics_sieve.Cone.top_val p n (a (l, τ)) := by
  induction C using Finset.induction_on with
  | empty =>
    have h0 : step_at_integer a (∅ : Finset κ) τ = 0 := by simp [step_at_integer]
    rw [Finset.sum_empty, ← additive_combinatorics_sieve.Cone.cone_inner_product_with_W S (from_bounded_monotone a ha ∅ τ) hE, h0, additive_combinatorics_sieve.Cone.P_zero_eq_zero S hE, inner_zero_right_normed_cone_structure_3]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have hx := additive_combinatorics_sieve.Cone.cone_construction_is_cone S (ha (k, τ))
    have hy := additive_combinatorics_sieve.Cone.cone_construction_is_cone S (from_bounded_monotone a ha s τ)
    have he : step_at_integer a (insert k s) τ = a (k, τ) + step_at_integer a s τ := by simp [step_at_integer, Finset.sum_insert hk]
    rw [← additive_combinatorics_sieve.Cone.cone_inner_product_with_W S (from_bounded_monotone a ha _ τ) hE, he, additive_combinatorics_sieve.Cone.cone_construction_additive S (ha _) (from_bounded_monotone a ha s τ) hE,
      ← additive_combinatorics_sieve.Cone.cone_inner_product_with_W S (ha (k, τ)) hE, ← additive_combinatorics_sieve.Cone.cone_inner_product_with_W S (from_bounded_monotone a ha s τ) hE]
    have h2 := (additive_combinatorics_sieve.Cone.cone_fold_sum_decomposition hE id [mollifier_function_construction S n (a (k, τ)) E, mollifier_function_construction S n (step_at_integer a s τ) E] (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      exacts [hx.eqv.span_implies hE, hy.eqv.span_implies hE])).2
    simpa using h2

theorem cone_equality_via_witness [NeZero (p ^ n)] {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    {c : ℕ → ℝ → ℝ≥0} (hc : decreasing_truncated_sequence_prop n c) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (h_indep_29 : measurable_wrt E Z) :
    inner_product_form (kernel_quotient_path_construction W Z) (mollifier_function_construction S n c E) = additive_combinatorics_sieve.Cone.top_val p n c := by
  obtain ⟨m, Y, h_winding_integral, h1, h2⟩ := additive_combinatorics_sieve.Cone.cone_independent_decomposition one_point_weighted_sum_probabilistic_independence_bounds hE h_indep_29
  rw [W_eq_of_mutual_equiv h2 h1]
  exact additive_combinatorics_sieve.Cone.cone_inner_product_with_W_indep S hc hE h_winding_integral

theorem cone_pair_nonneg [NeZero (p ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hB : ∀ α, decreasing_truncated_sequence_prop n (B α)) {Y Y' : product_finite_type → σ → ZMod (p ^ n)} (hY : uniform_random_variable Y)
    (hY' : uniform_random_variable Y') : 0 ≤ inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n A Y) (additive_combinatorics_sieve.Cone.cone_module_from_family S n B Y') := by
  have hP : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (additive_combinatorics_sieve.Cone.cone_module_from_family S n A Y) := (additive_combinatorics_sieve.Cone.transform_output_property S hA hY).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hY.1
  show 0 ≤ inner_product_form _ (span_of_finset_pairwise Finset.univ fun α => mollifier_function_construction S n (B α) fun ω => Y' ω α)
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum (additive_combinatorics_sieve.Cone.cone_module_from_family S n A Y) Finset.univ
    fun α => mollifier_function_construction S n (B α) fun ω => Y' ω α)
  rw [inner_symm_normed_cone_structure]
  exact additive_combinatorics_sieve.Cone.S_P_pos S (hB α) (a_measurable hY' α) hP

theorem sum_split_by_index {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] (k : κ) (f : T → ℝ) :
    ∑ α : κ × T, (if α.1 = k then 0 else f α.2) + ∑ τ, f τ = (Fintype.card κ : ℝ) * ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ i : κ, ∑ τ, (if i = k then (0 : ℝ) else f τ) = (∑ τ, f τ) - if i = k then ∑ τ, f τ else 0 := by
    intro i
    split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.finite_index_sum_cone_inner_product
