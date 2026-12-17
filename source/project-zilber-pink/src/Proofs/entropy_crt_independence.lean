module
public import Proofs.weighted_entropy_sections
public import Proofs.mod_reduction_gauss_sum
public import Proofs.rational_approximation
public import Proofs.zmod_lift_equidistribution
public import Proofs.product_barycenter_decomp
public import Proofs.kernel_pair_expansion
public import Proofs.residual_pairing_vanishing
public import Proofs.independence_factorization
public import Proofs.amfm_process_factors

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.amfm_entropy_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve

theorem distance_monotonicity_under_map (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (a b : w.A.M.F) :
    fin_sum_inclusion a b ≤ fin_sum_inclusion (w.A.field_map P a) (w.A.field_map P b) := by
  have h1 := dist_sq_expansion_normed_cone_structure a b
  have h2 := dist_sq_expansion_normed_cone_structure (w.A.field_map P a) (w.A.field_map P b)
  rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at h2
  have h3 := w.dist_nonexpanding_under P a b
  have h4 := dist_nonneg (x := w.A.field_map P a) (y := w.A.field_map P b)
  nlinarith

theorem map_commutes_with_tower_amfm_entropy_decomposition (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) {Γ : Type} {Z : saturation_set → Γ} (h : Loc Z) :
    w.A.field_map P (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) = gamma_condition (w.A.res P) Z :=
  w.A.res_map_compatibility P (kernel_quotient_valid h)

theorem loc_invariant_closed_under_addition {Y : Type} [MulAction (↥equiv_relabeling_as_monodromy_matrix) Y] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
    [IsIsometricSMul (↥equiv_relabeling_as_monodromy_matrix) Y] [SMulCommClass (↥equiv_relabeling_as_monodromy_matrix) ℝ≥0 Y] {Γ : Type} {Z : saturation_set → Γ} {x y : Y}
    (hx : probabilistic_independence_bounds.stabilizer_of_coloring Z x) (hy : probabilistic_independence_bounds.stabilizer_of_coloring Z y) : probabilistic_independence_bounds.stabilizer_of_coloring Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_add_distributive, hx g hg, hy g hg]

theorem loc_invariant_closed_under_smul {Y : Type} [MulAction (↥equiv_relabeling_as_monodromy_matrix) Y] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
    [IsIsometricSMul (↥equiv_relabeling_as_monodromy_matrix) Y] [SMulCommClass (↥equiv_relabeling_as_monodromy_matrix) ℝ≥0 Y] {Γ : Type} {Z : saturation_set → Γ} {x : Y}
    (hx : probabilistic_independence_bounds.stabilizer_of_coloring Z x) (c : ℝ≥0) : probabilistic_independence_bounds.stabilizer_of_coloring Z (c • x) := by
  intro g hg
  rw [smul_comm g c x, hx g hg]

theorem inverse_action_cancellation {Γ : Type} (g : ↥equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action g⁻¹ (loc_action g Z) = Z := by
  funext ω
  simp [loc_action, Equiv.Perm.inv_def]

theorem distinct_indices_independent_amfm_entropy_decomposition {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, saturation_set → Γ j} (h : mutually_independent Z)
    {a b : ι} (hab : a ≠ b) : Indep (Z a) (Z b) := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_disjoint_pair
  have h1 := (indep_of_disjoint_index_sets (hI a) (hI b) (hd hab)).loc_action g⁻¹
  rwa [inverse_action_cancellation, inverse_action_cancellation] at h1

theorem CRT_component_independence {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, saturation_set → ZMod (q α)} {P n : ℕ} [NeZero P] {p_adic_condition : saturation_set → Fin n → σ → ZMod P}
    (h_ratio_le : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition)) (α : σ) :
    proper_analytic_action_data (X α) ∧ proper_analytic_action_data (evaluate_family_at_index p_adic_condition α) ∧ Indep (X α) (evaluate_family_at_index p_adic_condition α) := by
  obtain ⟨hX, hW, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_ratio_le
  have w_continuous_on : proper_analytic_action_data fun ω β => evaluate_family_at_index p_adic_condition β ω :=
    independent_family_measure.equiv_preserves_valid_config hW (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P)
  refine ⟨(indep_pi_iff.mp hX).1 α, (indep_pi_iff.mp w_continuous_on).1 α, hi.mono (fun ω ω' h => congrFun h α) ?_⟩
  intro ω ω' h
  funext k
  simp only [evaluate_family_at_index, h]

theorem CRT_shift_sum_independence {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, saturation_set → ZMod (q α)} {P n : ℕ} [NeZero P] {p_adic_condition : saturation_set → Fin n → σ → ZMod P}
    (h_ratio_le : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition)) (α : σ) :
    proper_analytic_action_data (fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k) ∧
      Indep (X α) (fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k) := by
  obtain ⟨_, applied, hi⟩ := CRT_component_independence h_ratio_le α
  have h := Indep.apply_equiv_x applied hi.symm fun x => Equiv.addLeft (fun _ : Fin n => (((x.val : ℕ) : ℤ) : ZMod P))
  exact ⟨h.1, h.2.symm⟩

variable (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

omit [∀ α, NeZero (v α)] in
theorem equivalence_preserves_loc_invariance (S : ∀ α, (saturation_set → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, saturation_set → ZMod (q α)}
    {P n : ℕ} [NeZero P] {p_adic_condition : saturation_set → Fin n → σ → ZMod P} (h_ratio_le : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition)) (β : σ) :
    probabilistic_independence_bounds.stabilizer_of_coloring (pair_height_add (X β) (evaluate_family_at_index p_adic_condition β)) (combine_amfm_terms w Ω v S X p_adic_condition β) := by
  obtain ⟨h_witness_72, h_bound_96, _⟩ := CRT_component_independence h_ratio_le β
  have hB1 : measurable_wrt (X β) (pair_height_add (X β) (evaluate_family_at_index p_adic_condition β)) := fun ω ω' h => congrArg Prod.fst h
  have etale_lifting_3 : measurable_wrt (evaluate_family_at_index p_adic_condition β) (pair_height_add (X β) (evaluate_family_at_index p_adic_condition β)) := fun ω ω' h => congrArg Prod.snd h
  have p_adic_instances : measurable_wrt (mod_reduction_by_division (Ω β) (v β) (X β)) (pair_height_add (X β) (evaluate_family_at_index p_adic_condition β)) := fun ω ω' h => by
    have h1 : X β ω = X β ω' := congrArg Prod.fst h
    simp only [mod_reduction_by_division, h1]
  refine loc_invariant_closed_under_addition (loc_invariant_closed_under_addition (((hS β).span_implies h_witness_72).mono hB1) (loc_invariant_closed_under_smul ((W_Z_satisfies_predicate ?_).mono p_adic_instances) _))
    ((W_Z_satisfies_predicate h_bound_96.1).mono etale_lifting_3)
  exact h_witness_72.1.pair_relation_base fun ω ω' h => by simp only [mod_reduction_by_division, h]

omit [∀ α, NeZero (v α)] in
theorem entropy_bound_via_global_sum (S : ∀ α, (saturation_set → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    {X : ∀ α, saturation_set → ZMod (q α)} {P n : ℕ} [NeZero P] {p_adic_condition : saturation_set → Fin n → σ → ZMod P}
    (h_ratio_le : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition)) (α : σ) {Γ : Type} {Z : saturation_set → Γ}
    (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z (pair_height_add (X α) (evaluate_family_at_index p_adic_condition α))) :
    fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) (combine_amfm_terms w Ω v S X p_adic_condition α) ≤
      fin_sum_inclusion (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X p_adic_condition)) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
  rw [hermitian_trace_form_symmetric (span_of_finset_pairwise Finset.univ _)]
  refine le_trans (le_of_eq ?_) (pairing_finset_sum _ _ _)
  rw [Finset.sum_eq_single α]
  · intro β _ hβ
    have hind : Indep (pair_height_add (X β) (evaluate_family_at_index p_adic_condition β)) Z :=
      (distinct_indices_independent_amfm_entropy_decomposition (joint_independence_from_slice h_ratio_le) hβ).mono (fun _ _ h => h) one_point_weighted_sum_probabilistic_independence_bounds
    rw [hermitian_trace_form_symmetric]
    exact (indep_conditional_expectation_orthogonality hind (equivalence_preserves_loc_invariance w S hS h_ratio_le β)).2
  · intro h
    exact absurd (Finset.mem_univ α) h

omit [∀ α, NeZero (v α)] in
theorem entropy_lower_bound_log_P (S : ∀ α, (saturation_set → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, saturation_set → ZMod (q α)}
    {P n : ℕ} [NeZero P] {p_adic_condition : saturation_set → Fin n → σ → ZMod P} (h_ratio_le : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition)) (α : σ) :
    ((n : ℝ) - 2) * Real.log P ≤
      fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k) (combine_amfm_terms w Ω v S X p_adic_condition α) := by
  obtain ⟨h_analytic_at, applied, h_crt⟩ := CRT_component_independence h_ratio_le α
  obtain ⟨_, hTi⟩ := CRT_shift_sum_independence h_ratio_le α
  have poly_inequality : measurable_wrt (mod_reduction_by_division (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [mod_reduction_by_division, h]
  have h_eval_ne_prob : measurable_wrt (real_span_lie P (inv_apply_2 (X α))) (X α) := fun ω ω' h => by simp only [real_span_lie, inv_apply_2, h]
  have h1 : fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k) (S α (X α)) = 0 := by
    rw [hermitian_trace_form_symmetric]
    exact (indep_conditional_expectation_orthogonality hTi ((hS α).span_implies h_analytic_at)).2
  have h2 : fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k)
      ((n : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) = 0 := by
    rw [inner_smul_right_normed_cone_structure, (indep_pair_map_add_and_orthogonal (hTi.symm.mono (fun _ _ h => h) poly_inequality)).2, mul_zero]
  have h3 : ((n : ℝ) - 2) * Real.log P ≤ fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k)
      (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index p_adic_condition α)) := by
    rw [hermitian_trace_form_symmetric]
    exact entropy_shift_lower_bound _ applied (h_analytic_at.1.pair_relation_base h_eval_ne_prob) (h_crt.symm.mono (fun _ _ h => h) h_eval_ne_prob)
  have h4 := additive_pairing (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k) (S α (X α))
    ((n : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
  have h5 := additive_pairing (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k)
    (S α (X α) ⊞₂ (n : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index p_adic_condition α))
  unfold combine_amfm_terms
  linarith

theorem entropy_lower_bound_log_v (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (saturation_set → ZMod (q α)) → w.A.M.F)
    {X : ∀ α, saturation_set → ZMod (q α)} {P n : ℕ} [NeZero P] {p_adic_condition : saturation_set → Fin n → σ → ZMod P}
    (h_ratio_le : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition)) (α : σ) {κ₁ : ℝ}
    (hpos : -κ₁ ≤ fin_sum_inclusion (S α (X α)) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))) :
    (n : ℝ) * Real.log (v α) - κ₁ ≤
      fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (combine_amfm_terms w Ω v S X p_adic_condition α) := by
  obtain ⟨h_analytic_at, applied, h_crt⟩ := CRT_component_independence h_ratio_le α
  have poly_inequality : measurable_wrt (mod_reduction_by_division (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [mod_reduction_by_division, h]
  have deriv_u_eq_one := lift_preserves_property_single (hq α) h_analytic_at
  have hH : H (mod_reduction_by_division (Ω α) (v α) (X α)) = Real.log (v α) := by rw [deriv_u_eq_one.H, ZMod.card]
  have h1 := hermitian_trace_form_symmetric (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (S α (X α))
  have h2 : fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
      ((n : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) = n * Real.log (v α) := by
    rw [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, norm_sq_W_eq_H deriv_u_eq_one.1, hH]
    simp
  have h3 : fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index p_adic_condition α)) = 0 :=
    (indep_pair_map_add_and_orthogonal (h_crt.mono poly_inequality (fun _ _ h => h))).2
  have h4 := additive_pairing (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (S α (X α))
    ((n : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
  have h5 := additive_pairing (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
    (S α (X α) ⊞₂ (n : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index p_adic_condition α))
  unfold combine_amfm_terms
  linarith

omit [∀ α, NeZero (q α)] in
theorem convex_combination_decomposition {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    [∀ α, NeZero (q α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, saturation_set → ZMod (q α)} {P n : ℕ} [NeZero P]
    {p_adic_condition : saturation_set → Fin n → σ → ZMod P} (h_ratio_le : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition)) (s_iota_equals_s_e_iota : σ → ℝ≥0) :
    convex_combination_probabilistic_independence_bounds_3 W (lift_to_indexed_zmod P n Ω v X p_adic_condition) (Sum.elim (fun p => 1 - s_iota_equals_s_e_iota p.2) fun α => (n : ℝ≥0) * (1 - s_iota_equals_s_e_iota α)) =
      span_of_finset_pairwise Finset.univ fun α => (1 - s_iota_equals_s_e_iota α) • gamma_condition W (fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - s_iota_equals_s_e_iota α)) • gamma_condition W (mod_reduction_by_division (Ω α) (v α) (X α)) := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, -, -⟩ := factorization_equidistribution hq h_ratio_le
  have hL := one_point_weighted_sum_probabilistic_independence_bounds.1
  have key : ∀ α, convex_combination_probabilistic_independence_bounds_3 W (lift_to_indexed_zmod P n Ω v X p_adic_condition) ((1 - s_iota_equals_s_e_iota α) • ∑ k : Fin n, Pi.single (Sum.inl (k, α)) 1 +
      Pi.single (Sum.inr α) ((n : ℝ≥0) * (1 - s_iota_equals_s_e_iota α))) =
      (1 - s_iota_equals_s_e_iota α) • gamma_condition W (fun ω k => real_span_lie P (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - s_iota_equals_s_e_iota α)) • gamma_condition W (mod_reduction_by_division (Ω α) (v α) (X α)) := by
    intro α
    rw [pair_quantity_additive W hK one_point_weighted_sum_probabilistic_independence_bounds hL, weighted_sum_smul_linearity, weighted_sum_single_index,
      ← injective_family_expansion W hK one_point_weighted_sum_probabilistic_independence_bounds hL (fun k : Fin n => Sum.inl (k, α)) (fun a b h => by simpa using h)]
    rfl
  simp_rw [← key]
  rw [linearity_additive_combinatorics_sieve W hK one_point_weighted_sum_probabilistic_independence_bounds hL]
  congr 1
  funext i
  rcases i with ⟨k, β⟩ | β
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
    rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [Finset.sum_apply, Pi.single_apply]

theorem main_entropy_inequality_amfm_entropy_decomposition (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (saturation_set → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, proper_analytic_action_data X → (S α X).step_mean = 0) {X : ∀ α, saturation_set → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} (hn : 1 ≤ n) {p_adic_condition : saturation_set → Fin n → σ → ZMod (P : ℕ)} (h_ratio_le : proper_analytic_action_data (pair_height_add (fun ω α => X α ω) p_adic_condition))
    (s_iota_equals_s_e_iota : σ → ℝ≥0) (hsi : ∀ α, s_iota_equals_s_e_iota α ≤ 1) {T κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T)
    (hpos : ∀ α (Δ : Type) (Z : saturation_set → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ fin_sum_inclusion (S α (X α)) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z)) :
    ∑ α, (1 - (s_iota_equals_s_e_iota α : ℝ)) * (((n : ℝ) - 2) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α) - 2 * n * κ₁) ≤
      fin_sum_inclusion (w.A.field_map P (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X p_adic_condition)))
        (convex_combination_probabilistic_independence_bounds_3 (w.A.res P) (lift_to_indexed_zmod (P : ℕ) n Ω v X p_adic_condition)
          (Sum.elim (fun p => 1 - s_iota_equals_s_e_iota p.2) fun α => (n : ℝ≥0) * (1 - s_iota_equals_s_e_iota α))) := by
  classical
  have hK : ∃ a : algebraic_closure_zmod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha⟩
  rw [convex_combination_decomposition (w.A.res P) hK hq h_ratio_le s_iota_equals_s_e_iota]
  refine le_trans ?_ (pairing_finset_sum _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨h_analytic_at, _, _⟩ := CRT_component_independence h_ratio_le α
  have h_exp_growth := (CRT_shift_sum_independence h_ratio_le α).1.1
  have deriv_u_eq_one := lift_preserves_property_single (hq α) h_analytic_at
  have h_radial_scaling_diff : measurable_wrt (fun ω k => real_span_lie (P : ℕ) (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k) (pair_height_add (X α) (evaluate_family_at_index p_adic_condition α)) :=
    fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : evaluate_family_at_index p_adic_condition α ω = evaluate_family_at_index p_adic_condition α ω' := congrArg Prod.snd h
      simp only [real_span_lie, inv_apply_2, h1, h2]
  have h_proper_analytic_3 : measurable_wrt (mod_reduction_by_division (Ω α) (v α) (X α)) (pair_height_add (X α) (evaluate_family_at_index p_adic_condition α)) := fun ω ω' h => by
    have h1 : X α ω = X α ω' := congrArg Prod.fst h
    simp only [mod_reduction_by_division, h1]
  have h_intro_88 : H (mod_reduction_by_division (Ω α) (v α) (X α)) ≤ T := by
    rw [deriv_u_eq_one.H, ZMod.card]
    refine le_trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))) ?_) (hT α)
    have sym_implies : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have hP : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have : v α ≤ (P : ℕ) * q α := by
      rw [hq α]
      calc v α ≤ Ω α * v α := Nat.le_mul_of_pos_left _ sym_implies
        _ ≤ (P : ℕ) * (Ω α * v α) := Nat.le_mul_of_pos_left _ hP
    exact_mod_cast this
  have main_hypothesis_bundle_instance := distance_monotonicity_under_map w P (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X p_adic_condition))
    (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => real_span_lie (P : ℕ) (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k)
  have height_of_pair_u_one := distance_monotonicity_under_map w P (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X p_adic_condition))
    (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
  rw [map_commutes_with_tower_amfm_entropy_decomposition w P h_exp_growth] at main_hypothesis_bundle_instance
  rw [map_commutes_with_tower_amfm_entropy_decomposition w P deriv_u_eq_one.1] at height_of_pair_u_one
  have hb1 := entropy_bound_via_global_sum w (Ω := Ω) (v := v) S hS h_ratio_le α h_radial_scaling_diff
  have hb2 := entropy_bound_via_global_sum w (Ω := Ω) (v := v) S hS h_ratio_le α h_proper_analytic_3
  have hc1 := entropy_lower_bound_log_P w (Ω := Ω) (v := v) S hS h_ratio_le α
  have norm_inv_two_complex_le_one := entropy_lower_bound_log_v w hq S h_ratio_le α (n := n) (p_adic_condition := p_adic_condition) (hpos α _ _ deriv_u_eq_one.1 h_intro_88)
  have hb := additive_pairing (w.A.field_map P (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X p_adic_condition)))
    ((1 - s_iota_equals_s_e_iota α) • gamma_condition (w.A.res P) fun ω k => real_span_lie (P : ℕ) (inv_apply_2 (X α)) ω + evaluate_family_at_index p_adic_condition α ω k)
    (((n : ℝ≥0) * (1 - s_iota_equals_s_e_iota α)) • gamma_condition (w.A.res P) (mod_reduction_by_division (Ω α) (v α) (X α)))
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure] at hb
  refine le_trans ?_ hb
  have hs : ((1 - s_iota_equals_s_e_iota α : ℝ≥0) : ℝ) = 1 - (s_iota_equals_s_e_iota α : ℝ) := by rw [NNReal.coe_sub (hsi α), NNReal.coe_one]
  have pfaffian_as_determinant_of_submatrix : (((n : ℝ≥0) * (1 - s_iota_equals_s_e_iota α) : ℝ≥0) : ℝ) = n * (1 - (s_iota_equals_s_e_iota α : ℝ)) := by
    rw [NNReal.coe_mul, hs, NNReal.coe_natCast]
  rw [hs, pfaffian_as_determinant_of_submatrix]
  have h0 : 0 ≤ 1 - (s_iota_equals_s_e_iota α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hsi α)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := mul_le_mul_of_nonneg_left (le_trans hc1 (le_trans hb1 main_hypothesis_bundle_instance)) h0
  have e2 := mul_le_mul_of_nonneg_left (le_trans norm_inv_two_complex_le_one (le_trans hb2 height_of_pair_u_one)) (mul_nonneg quadratic_form_real_part_nonnegativity h0)
  have g_inverse_lipschitz := mul_nonneg (mul_nonneg h0 quadratic_form_real_part_nonnegativity) hκ₁
  nlinarith

end additive_combinatorics_sieve.amfm_entropy_decomposition
