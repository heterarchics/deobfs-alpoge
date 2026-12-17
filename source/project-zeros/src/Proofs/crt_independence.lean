module
public import Proofs.weighted_entropy_defs
public import Proofs.mod_reduction_gauss_sum
public import Proofs.rational_approximation_projection
public import Proofs.zmod_lift_independence
public import Proofs.product_barycenter_decomposition
public import Proofs.additive_combinatorics_sieve_9
public import Proofs.residual_pairing_vanishing
public import Proofs.independence_factorization
public import Proofs.amfm_process_factors

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.amfm_entropy_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve

theorem monotonicity_under_prime_map (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (a b : w.A.M.F) :
    inner_product_form a b ≤ inner_product_form (w.A.field_map P a) (w.A.field_map P b) := by
  have h1 := dist_sq_expansion_normed_cone_structure a b
  have h2 := dist_sq_expansion_normed_cone_structure (w.A.field_map P a) (w.A.field_map P b)
  rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at h2
  have h3 := w.dist_nonexpanding_under P a b
  have h4 := dist_nonneg (x := w.A.field_map P a) (y := w.A.field_map P b)
  nlinarith

theorem map_commutes_with_tower_amfm_entropy_decomposition (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) {Γ : Type} {Z : product_finite_type → Γ} (h : Loc Z) :
    w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) = kernel_quotient_path_construction (w.A.res P) Z :=
  w.A.res_map_compatibility P (kernel_quotient_valid h)

theorem loc_invariant_closed_under_addition {Y : Type} [MulAction (↥equiv_relabeling_as_monodromy_matrix) Y] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
    [IsIsometricSMul (↥equiv_relabeling_as_monodromy_matrix) Y] [SMulCommClass (↥equiv_relabeling_as_monodromy_matrix) ℝ≥0 Y] {Γ : Type} {Z : product_finite_type → Γ} {x y : Y}
    (hx : probabilistic_independence_bounds.stabilizer_of_coloring Z x) (hy : probabilistic_independence_bounds.stabilizer_of_coloring Z y) : probabilistic_independence_bounds.stabilizer_of_coloring Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_add_distributive, hx g hg, hy g hg]

theorem loc_invariant_closed_under_smul {Y : Type} [MulAction (↥equiv_relabeling_as_monodromy_matrix) Y] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
    [IsIsometricSMul (↥equiv_relabeling_as_monodromy_matrix) Y] [SMulCommClass (↥equiv_relabeling_as_monodromy_matrix) ℝ≥0 Y] {Γ : Type} {Z : product_finite_type → Γ} {x : Y}
    (hx : probabilistic_independence_bounds.stabilizer_of_coloring Z x) (c : ℝ≥0) : probabilistic_independence_bounds.stabilizer_of_coloring Z (c • x) := by
  intro g hg
  rw [smul_comm g c x, hx g hg]

theorem group_action_cancel {Γ : Type} (g : ↥equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_action g⁻¹ (loc_action g Z) = Z := by
  funext ω
  simp [loc_action, Equiv.Perm.inv_def]

theorem distinct_indices_independent_amfm_entropy_decomposition {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, product_finite_type → Γ j} (h : mutually_independent Z)
    {a b : ι} (hab : a ≠ b) : Indep (Z a) (Z b) := by
  obtain ⟨g, I, hd, hI⟩ := h.cardinality_injection_bound
  have h1 := (indep_of_disjoint_index_sets (hI a) (hI b) (hd hab)).loc_action g⁻¹
  rwa [group_action_cancel, group_action_cancel] at h1

theorem CRT_component_independence {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, product_finite_type → ZMod (q α)} {P n : ℕ} [NeZero P] {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P}
    (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) (α : σ) :
    uniform_random_variable (X α) ∧ uniform_random_variable (evaluate_family_at_index valuation_and_derivative_properties α) ∧ Indep (X α) (evaluate_family_at_index valuation_and_derivative_properties α) := by
  obtain ⟨hX, hW, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_ratio_le
  have w_continuous_on : uniform_random_variable fun ω β => evaluate_family_at_index valuation_and_derivative_properties β ω :=
    independent_family_measure.indep_equiv_map hW (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P)
  refine ⟨(indep_pi_iff.mp hX).1 α, (indep_pi_iff.mp w_continuous_on).1 α, hi.mono (fun ω ω' h => congrFun h α) ?_⟩
  intro ω ω' h
  funext k
  simp only [evaluate_family_at_index, h]

theorem CRT_shift_sum_independence {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, product_finite_type → ZMod (q α)} {P n : ℕ} [NeZero P] {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P}
    (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) (α : σ) :
    uniform_random_variable (fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k) ∧
      Indep (X α) (fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k) := by
  obtain ⟨_, applied_2, hi⟩ := CRT_component_independence h_ratio_le α
  have h := Indep.rel_update applied_2 hi.symm fun x => Equiv.addLeft (fun _ : Fin n => (((x.val : ℕ) : ℤ) : ZMod P))
  exact ⟨h.1, h.2.symm⟩

variable (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

omit [∀ α, NeZero (v α)] in
theorem equivalence_preserves_loc_invariance (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, product_finite_type → ZMod (q α)}
    {P n : ℕ} [NeZero P] {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) (β : σ) :
    probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair (X β) (evaluate_family_at_index valuation_and_derivative_properties β)) (combine_amfm_terms w Ω v S X valuation_and_derivative_properties β) := by
  obtain ⟨h_witness_59, h_bound_103, _⟩ := CRT_component_independence h_ratio_le β
  have hB1 : measurable_wrt (X β) (shifted_pair (X β) (evaluate_family_at_index valuation_and_derivative_properties β)) := fun ω ω' h => congrArg Prod.fst h
  have etale_lifting_3 : measurable_wrt (evaluate_family_at_index valuation_and_derivative_properties β) (shifted_pair (X β) (evaluate_family_at_index valuation_and_derivative_properties β)) := fun ω ω' h => congrArg Prod.snd h
  have p_adic_instances : measurable_wrt (mod_reduction_by_division (Ω β) (v β) (X β)) (shifted_pair (X β) (evaluate_family_at_index valuation_and_derivative_properties β)) := fun ω ω' h => by
    have h1 : X β ω = X β ω' := congrArg Prod.fst h
    simp only [mod_reduction_by_division, h1]
  refine loc_invariant_closed_under_addition (loc_invariant_closed_under_addition (((hS β).span_implies h_witness_59).mono hB1) (loc_invariant_closed_under_smul ((W_Z_satisfies_predicate ?_).mono p_adic_instances) _))
    ((W_Z_satisfies_predicate h_bound_103.1).mono etale_lifting_3)
  exact h_witness_59.1.pair_relation_base fun ω ω' h => by simp only [mod_reduction_by_division, h]

omit [∀ α, NeZero (v α)] in
theorem entropy_bound_via_global_sum (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    {X : ∀ α, product_finite_type → ZMod (q α)} {P n : ℕ} [NeZero P] {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P}
    (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) (α : σ) {Γ : Type} {Z : product_finite_type → Γ}
    (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z (shifted_pair (X α) (evaluate_family_at_index valuation_and_derivative_properties α))) :
    inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) ≤
      inner_product_form (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
  rw [inner_symm_normed_cone_structure (span_of_finset_pairwise Finset.univ _)]
  refine le_trans (le_of_eq ?_) (pairing_finset_sum _ _ _)
  rw [Finset.sum_eq_single α]
  · intro β _ hβ
    have hind : Indep (shifted_pair (X β) (evaluate_family_at_index valuation_and_derivative_properties β)) Z :=
      (distinct_indices_independent_amfm_entropy_decomposition (joint_independence_from_slice h_ratio_le) hβ).mono (fun _ _ h => h) one_point_weighted_sum_probabilistic_independence_bounds
    rw [inner_symm_normed_cone_structure]
    exact (indep_conditional_expectation_orthogonality hind (equivalence_preserves_loc_invariance w S hS h_ratio_le β)).2
  · intro h
    exact absurd (Finset.mem_univ α) h

omit [∀ α, NeZero (v α)] in
theorem entropy_lower_bound_log_P (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, product_finite_type → ZMod (q α)}
    {P n : ℕ} [NeZero P] {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) (α : σ) :
    ((n : ℝ) - 2) * Real.log P ≤
      inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k) (combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) := by
  obtain ⟨h_analytic_at, applied_2, h_crt⟩ := CRT_component_independence h_ratio_le α
  obtain ⟨_, hTi⟩ := CRT_shift_sum_independence h_ratio_le α
  have poly_inequality : measurable_wrt (mod_reduction_by_division (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [mod_reduction_by_division, h]
  have h_eval_ne_prob : measurable_wrt (slice_by_fixed_q P (lift_vec_to_O (X α))) (X α) := fun ω ω' h => by simp only [slice_by_fixed_q, lift_vec_to_O, h]
  have h1 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k) (S α (X α)) = 0 := by
    rw [inner_symm_normed_cone_structure]
    exact (indep_conditional_expectation_orthogonality hTi ((hS α).span_implies h_analytic_at)).2
  have h2 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k)
      ((n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) = 0 := by
    rw [inner_smul_right_normed_cone_structure, (indep_pair_map_add_and_orthogonal (hTi.symm.mono (fun _ _ h => h) poly_inequality)).2, mul_zero]
  have h3 : ((n : ℝ) - 2) * Real.log P ≤ inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k)
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α)) := by
    rw [inner_symm_normed_cone_structure]
    exact entropy_shift_lower_bound _ applied_2 (h_analytic_at.1.pair_relation_base h_eval_ne_prob) (h_crt.symm.mono (fun _ _ h => h) h_eval_ne_prob)
  have h4 := additive_pairing (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k) (S α (X α))
    ((n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
  have h5 := additive_pairing (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k)
    (S α (X α) ⊞₂ (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α))
  unfold combine_amfm_terms
  linarith

theorem entropy_lower_bound_log_v (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F)
    {X : ∀ α, product_finite_type → ZMod (q α)} {P n : ℕ} [NeZero P] {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P}
    (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) (α : σ) {κ₁ : ℝ}
    (hpos : -κ₁ ≤ inner_product_form (S α (X α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))) :
    (n : ℝ) * Real.log (v α) - κ₁ ≤
      inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) := by
  obtain ⟨h_analytic_at, applied_2, h_crt⟩ := CRT_component_independence h_ratio_le α
  have poly_inequality : measurable_wrt (mod_reduction_by_division (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [mod_reduction_by_division, h]
  have deriv_u_eq_one := lift_preserves_property_single (hq α) h_analytic_at
  have hH : H (mod_reduction_by_division (Ω α) (v α) (X α)) = Real.log (v α) := by rw [deriv_u_eq_one.H, ZMod.card]
  have h1 := inner_symm_normed_cone_structure (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (S α (X α))
  have h2 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
      ((n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) = n * Real.log (v α) := by
    rw [inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, norm_sq_W_eq_H deriv_u_eq_one.1, hH]
    simp
  have h3 : inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α)) = 0 :=
    (indep_pair_map_add_and_orthogonal (h_crt.mono poly_inequality (fun _ _ h => h))).2
  have h4 := additive_pairing (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (S α (X α))
    ((n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
  have h5 := additive_pairing (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
    (S α (X α) ⊞₂ (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α))
  unfold combine_amfm_terms
  linarith

omit [∀ α, NeZero (q α)] in
theorem convex_combination_decomposition {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    [∀ α, NeZero (q α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, product_finite_type → ZMod (q α)} {P n : ℕ} [NeZero P]
    {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) (pointwise_sum_lift : σ → ℝ≥0) :
    matrix_patch W (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties) (Sum.elim (fun p => 1 - pointwise_sum_lift p.2) fun α => (n : ℝ≥0) * (1 - pointwise_sum_lift α)) =
      span_of_finset_pairwise Finset.univ fun α => (1 - pointwise_sum_lift α) • kernel_quotient_path_construction W (fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - pointwise_sum_lift α)) • kernel_quotient_path_construction W (mod_reduction_by_division (Ω α) (v α) (X α)) := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, -, -⟩ := factorization_equidistribution hq h_ratio_le
  have hL := one_point_weighted_sum_probabilistic_independence_bounds.1
  have key : ∀ α, matrix_patch W (lift_to_indexed_zmod P n Ω v X valuation_and_derivative_properties) ((1 - pointwise_sum_lift α) • ∑ k : Fin n, Pi.single (Sum.inl (k, α)) 1 +
      Pi.single (Sum.inr α) ((n : ℝ≥0) * (1 - pointwise_sum_lift α))) =
      (1 - pointwise_sum_lift α) • kernel_quotient_path_construction W (fun ω k => slice_by_fixed_q P (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - pointwise_sum_lift α)) • kernel_quotient_path_construction W (mod_reduction_by_division (Ω α) (v α) (X α)) := by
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

theorem main_entropy_inequality_amfm_entropy_decomposition (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, uniform_random_variable X → (S α X).step_mean = 0) {X : ∀ α, product_finite_type → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} (hn : 1 ≤ n) {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod (P : ℕ)} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties))
    (pointwise_sum_lift : σ → ℝ≥0) (hsi : ∀ α, pointwise_sum_lift α ≤ 1) {T κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T)
    (hpos : ∀ α (Δ : Type) (Z : product_finite_type → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ inner_product_form (S α (X α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)) :
    ∑ α, (1 - (pointwise_sum_lift α : ℝ)) * (((n : ℝ) - 2) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α) - 2 * n * κ₁) ≤
      inner_product_form (w.A.field_map P (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties)))
        (matrix_patch (w.A.res P) (lift_to_indexed_zmod (P : ℕ) n Ω v X valuation_and_derivative_properties)
          (Sum.elim (fun p => 1 - pointwise_sum_lift p.2) fun α => (n : ℝ≥0) * (1 - pointwise_sum_lift α))) := by
  classical
  have hK : ∃ a : algebraic_closure_zmod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha⟩
  rw [convex_combination_decomposition (w.A.res P) hK hq h_ratio_le pointwise_sum_lift]
  refine le_trans ?_ (pairing_finset_sum _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨h_analytic_at, _, _⟩ := CRT_component_independence h_ratio_le α
  have h_exp_growth := (CRT_shift_sum_independence h_ratio_le α).1.1
  have deriv_u_eq_one := lift_preserves_property_single (hq α) h_analytic_at
  have h_radial_scaling_diff : measurable_wrt (fun ω k => slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k) (shifted_pair (X α) (evaluate_family_at_index valuation_and_derivative_properties α)) :=
    fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : evaluate_family_at_index valuation_and_derivative_properties α ω = evaluate_family_at_index valuation_and_derivative_properties α ω' := congrArg Prod.snd h
      simp only [slice_by_fixed_q, lift_vec_to_O, h1, h2]
  have h_proper_analytic_11 : measurable_wrt (mod_reduction_by_division (Ω α) (v α) (X α)) (shifted_pair (X α) (evaluate_family_at_index valuation_and_derivative_properties α)) := fun ω ω' h => by
    have h1 : X α ω = X α ω' := congrArg Prod.fst h
    simp only [mod_reduction_by_division, h1]
  have h_intro_37 : H (mod_reduction_by_division (Ω α) (v α) (X α)) ≤ T := by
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
  have height_eq_one_when_in_ring := monotonicity_under_prime_map w P (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties))
    (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k)
  have height_of_pair_u_one := monotonicity_under_prime_map w P (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties))
    (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
  rw [map_commutes_with_tower_amfm_entropy_decomposition w P h_exp_growth] at height_eq_one_when_in_ring
  rw [map_commutes_with_tower_amfm_entropy_decomposition w P deriv_u_eq_one.1] at height_of_pair_u_one
  have hb1 := entropy_bound_via_global_sum w (Ω := Ω) (v := v) S hS h_ratio_le α h_radial_scaling_diff
  have hb2 := entropy_bound_via_global_sum w (Ω := Ω) (v := v) S hS h_ratio_le α h_proper_analytic_11
  have hc1 := entropy_lower_bound_log_P w (Ω := Ω) (v := v) S hS h_ratio_le α
  have norm_inv_two_complex_le_one := entropy_lower_bound_log_v w hq S h_ratio_le α (n := n) (valuation_and_derivative_properties := valuation_and_derivative_properties) (hpos α _ _ deriv_u_eq_one.1 h_intro_37)
  have hb := additive_pairing (w.A.field_map P (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties)))
    ((1 - pointwise_sum_lift α) • kernel_quotient_path_construction (w.A.res P) fun ω k => slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α)) ω + evaluate_family_at_index valuation_and_derivative_properties α ω k)
    (((n : ℝ≥0) * (1 - pointwise_sum_lift α)) • kernel_quotient_path_construction (w.A.res P) (mod_reduction_by_division (Ω α) (v α) (X α)))
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure] at hb
  refine le_trans ?_ hb
  have hs : ((1 - pointwise_sum_lift α : ℝ≥0) : ℝ) = 1 - (pointwise_sum_lift α : ℝ) := by rw [NNReal.coe_sub (hsi α), NNReal.coe_one]
  have pfaffian_as_determinant_of_submatrix : (((n : ℝ≥0) * (1 - pointwise_sum_lift α) : ℝ≥0) : ℝ) = n * (1 - (pointwise_sum_lift α : ℝ)) := by
    rw [NNReal.coe_mul, hs, NNReal.coe_natCast]
  rw [hs, pfaffian_as_determinant_of_submatrix]
  have h0 : 0 ≤ 1 - (pointwise_sum_lift α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hsi α)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := mul_le_mul_of_nonneg_left (le_trans hc1 (le_trans hb1 height_eq_one_when_in_ring)) h0
  have e2 := mul_le_mul_of_nonneg_left (le_trans norm_inv_two_complex_le_one (le_trans hb2 height_of_pair_u_one)) (mul_nonneg quadratic_form_real_part_nonnegativity h0)
  have eval_rename_sum_inr_eq_aeval_map := mul_nonneg (mul_nonneg h0 quadratic_form_real_part_nonnegativity) hκ₁
  nlinarith

end additive_combinatorics_sieve.amfm_entropy_decomposition
