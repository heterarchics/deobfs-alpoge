module
public import Proofs.weighted_entropy_defs
public import Proofs.mod_reduction_gauss_sum
public import Proofs.rational_approximation_projection
public import Proofs.zmod_lift_independence
public import Proofs.product_barycenter_decomposition
public import Proofs.additive_combinatorics_sieve_9
public import Proofs.residual_pairing_vanishing
public import Proofs.fiber_cardinality_sieve
public import Proofs.independence_factorization

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.amfm_entropy_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve

def evaluate_family_at_index {σ : Type} {P n : ℕ} (valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P) (α : σ) : product_finite_type → Fin n → ZMod P :=
  fun ω k => valuation_and_derivative_properties ω k α

def combine_amfm_terms (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} {q : σ → ℕ} (Ω v : σ → ℕ) {P n : ℕ} (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F)
    (X : ∀ α, product_finite_type → ZMod (q α)) (valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P) (α : σ) : w.A.M.F :=
  (S α (X α) ⊞₂ (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) ⊞₂
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α)


theorem amfm_closed_under_addition {Y : Type} [MulAction (↥equiv_relabeling_as_monodromy_matrix) Y] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
    [IsIsometricSMul (↥equiv_relabeling_as_monodromy_matrix) Y] [SMulCommClass (↥equiv_relabeling_as_monodromy_matrix) ℝ≥0 Y] {Γ : Type} {Z : product_finite_type → Γ} {x y : Y}
    (hx : probabilistic_independence_bounds.stabilizer_of_coloring Z x) (hy : probabilistic_independence_bounds.stabilizer_of_coloring Z y) : probabilistic_independence_bounds.stabilizer_of_coloring Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_add_distributive, hx g hg, hy g hg]

theorem amfm_closed_under_scaling {Y : Type} [MulAction (↥equiv_relabeling_as_monodromy_matrix) Y] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
    [IsIsometricSMul (↥equiv_relabeling_as_monodromy_matrix) Y] [SMulCommClass (↥equiv_relabeling_as_monodromy_matrix) ℝ≥0 Y] {Γ : Type} {Z : product_finite_type → Γ} {x : Y} (c : ℝ≥0)
    (hx : probabilistic_independence_bounds.stabilizer_of_coloring Z x) : probabilistic_independence_bounds.stabilizer_of_coloring Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem amfm_map_factor {Γ Δ : Type} (Z : product_finite_type → Γ) (f : Γ → Δ) : measurable_wrt (f ∘ Z) Z := by
  intro ω ω' h
  simp only [Function.comp_apply, h]

theorem amfm_join_first_factor {Γ Δ : Type} (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (shifted_pair Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).1

theorem amfm_join_second_factor {Γ Δ : Type} (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (shifted_pair Z Z') := by
  intro ω ω' h
  exact (Prod.ext_iff.mp h).2

theorem reindex_family_preserves_property {σ : Type} {Γ : σ → Type} (Z : ∀ α, product_finite_type → Γ α) (α : σ) :
    measurable_wrt (Z α) (fun ω β => Z β ω) := by
  intro ω ω' h
  exact congrFun h α

theorem scalar_mul_sum_distributes {Y : Type} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {κ : Type} (c : ℝ≥0) (s : Finset κ)
    (u : κ → Y) : c • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => c • u i := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_dist_add, ih]

theorem swap_preserves_amfm_entropy_decomposition {σ : Type} [Fintype σ] [DecidableEq σ] {P n : ℕ} [NeZero P] {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P}
    (hW : uniform_random_variable valuation_and_derivative_properties) : uniform_random_variable fun ω α => evaluate_family_at_index valuation_and_derivative_properties α ω := by
  have := hW.comp (equiv_is_valid (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P))
  exact this

theorem local_zero {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ : Type} {Z : product_finite_type → Γ} (h : Loc Z) :
    (kernel_quotient_path_construction W Z).step_mean = 0 := (W.F_d_vanishes (kernel_quotient_valid h)).1

variable (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem block_2 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, uniform_random_variable X → (S α X).step_mean = 0) {X : ∀ α, product_finite_type → ZMod (q α)} {P n : ℕ} [NeZero P]
    {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) :
    (span_of_finset_pairwise Finset.univ (fun α => S α (X α)) ⊞₂
        (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant valuation_and_derivative_properties =
      span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties) := by
  classical
  obtain ⟨fderiv_input, h_tendsto_3, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_ratio_le
  obtain ⟨proper_analytic_action_4, hXI⟩ := indep_pi_iff.mp fderiv_input
  have hB := joint_independence_from_slice h_ratio_le
  have log_l_bound : ∀ α, Loc (X α) := hXI.1
  have h_f_property : ∀ α, measurable_wrt (mod_reduction_by_division (Ω α) (v α) (X α)) (X α) := fun α =>
    amfm_map_factor (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_lv_zero : ∀ α, Loc (mod_reduction_by_division (Ω α) (v α) (X α)) := fun α =>
    (log_l_bound α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_field_cond_2 : mutually_independent fun α => mod_reduction_by_division (Ω α) (v α) (X α) :=
    injective_map_composition hXI fun α x => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_dvd_factor, h_weight_bounded_3⟩ := indep_pi_iff.mp (swap_preserves_amfm_entropy_decomposition h_tendsto_3)
  have h_height_bound_17 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω) =
      span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)) := by
    rw [← scale_one_gives_second w.A.toadmissible_structure_entropy_decomposition_determinant h_field_cond_2 h_lv_zero]
    simp only [matrix_patch, Pi.one_apply, one_smul]
  have h_remaining_6 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant valuation_and_derivative_properties = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α) := by
    have h := scale_one_gives_second w.A.toadmissible_structure_entropy_decomposition_determinant h_weight_bounded_3 h_weight_bounded_3.1
    simp only [matrix_patch, Pi.one_apply, one_smul] at h
    rw [h]
    refine W_eq_of_mutual_equiv ?_ ?_
    · intro ω ω' h
      funext k α
      exact congrFun (congrFun h α) k
    · intro ω ω' h
      funext α k
      exact congrFun (congrFun h k) α
  rw [h_height_bound_17, h_remaining_6, scalar_mul_sum_distributes]
  have h_galois_action : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X α) (S α (X α)) := fun α => (hS α).span_implies (proper_analytic_action_4 α)
  have h_fixing_subgroup_fixes : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X α) ((n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) :=
    fun α => amfm_closed_under_scaling _ ((W_Z_satisfies_predicate (h_lv_zero α)).mono (h_f_property α))
  have h1 := (product_dist_and_barycenter w.A hXI (x := fun α => S α (X α))
    (x' := fun α => (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
    (fun α => ⟨h_galois_action α, hS0 α _ (proper_analytic_action_4 α)⟩)
    (fun α => ⟨h_fixing_subgroup_fixes α, by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, local_zero _ (h_lv_zero α), mul_zero]⟩)).2.2
  rw [h1]
  have h2 := (product_dist_and_barycenter w.A hB
    (x := fun α => S α (X α) ⊞₂ (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
    (x' := fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α))
    (fun α => ⟨(amfm_closed_under_addition (h_galois_action α) (h_fixing_subgroup_fixes α)).mono (amfm_join_first_factor _ _), by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hS0 α _ (proper_analytic_action_4 α), step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, local_zero _ (h_lv_zero α)]; simp⟩)
    (fun α => ⟨(W_Z_satisfies_predicate (h_weight_bounded_3.1 α)).mono (amfm_join_second_factor _ _), local_zero _ (h_weight_bounded_3.1 α)⟩)).2.2
  rw [h2]
  rfl

theorem main_variance_formula (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, uniform_random_variable X → (S α X).step_mean = 0) {X : ∀ α, product_finite_type → ZMod (q α)} {P n : ℕ} [NeZero P]
    {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod P} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) :
    norm_from_origin (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties)) ^ 2 = ∑ α, (norm_from_origin (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * inner_product_form (S α (X α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) + n * Real.log P) := by
  classical
  obtain ⟨fderiv_input, h_tendsto_3, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_ratio_le
  obtain ⟨proper_analytic_action_4, hXI⟩ := indep_pi_iff.mp fderiv_input
  have hB := joint_independence_from_slice h_ratio_le
  have log_l_bound : ∀ α, Loc (X α) := hXI.1
  have h_f_property : ∀ α, measurable_wrt (mod_reduction_by_division (Ω α) (v α) (X α)) (X α) := fun α =>
    amfm_map_factor (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_lv_zero : ∀ α, Loc (mod_reduction_by_division (Ω α) (v α) (X α)) := fun α =>
    (log_l_bound α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_dvd_factor, h_weight_bounded_3⟩ := indep_pi_iff.mp (swap_preserves_amfm_entropy_decomposition h_tendsto_3)
  have h_orthogonal_6 : ∀ α, measurable_wrt (evaluate_family_at_index valuation_and_derivative_properties α) valuation_and_derivative_properties := fun α ω ω' h => by
    funext k
    simp only [evaluate_family_at_index, h]
  have ideal_choice : ∀ α, Indep (X α) (evaluate_family_at_index valuation_and_derivative_properties α) := fun α => hI.mono (reindex_family_preserves_property X α) (h_orthogonal_6 α)
  have h_galois_action : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X α) (S α (X α)) := fun α => (hS α).span_implies (proper_analytic_action_4 α)
  have h_fixing_subgroup_fixes : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X α) ((n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) :=
    fun α => amfm_closed_under_scaling _ ((W_Z_satisfies_predicate (h_lv_zero α)).mono (h_f_property α))
  have h_reindex : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair (X α) (evaluate_family_at_index valuation_and_derivative_properties α)) (combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) ∧
      (combine_amfm_terms w Ω v S X valuation_and_derivative_properties α).step_mean = 0 := fun α =>
    ⟨amfm_closed_under_addition ((amfm_closed_under_addition (h_galois_action α) (h_fixing_subgroup_fixes α)).mono (amfm_join_first_factor _ _))
      ((W_Z_satisfies_predicate (h_weight_bounded_3.1 α)).mono (amfm_join_second_factor _ _)), by
      unfold combine_amfm_terms
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hS0 α _ (proper_analytic_action_4 α), step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, local_zero _ (h_lv_zero α),
        local_zero _ (h_weight_bounded_3.1 α)]
      simp⟩
  have h := (product_dist_and_barycenter w.A hB h_reindex h_reindex).2.1
  rw [← norm_sq_eq_sq_norm, h]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [norm_sq_eq_sq_norm]
  unfold combine_amfm_terms
  have h0 := (indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (ideal_choice α) (amfm_closed_under_addition (h_galois_action α) (h_fixing_subgroup_fixes α))).2
  have e1 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) ^ 2 = Real.log (v α) := by
    rw [norm_sq_W_eq_H (h_lv_zero α), uniform_random_variable.H (lift_preserves_property_single (hq α) (proper_analytic_action_4 α)), ZMod.card]
  have e2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α)) ^ 2 = n * Real.log P := by
    rw [norm_sq_W_eq_H (h_weight_bounded_3.1 α), uniform_random_variable.H (h_dvd_factor α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow]
  rw [norm_sq_expansion, norm_sq_expansion, h0, norm_smul_nnreal, inner_smul_right_normed_cone_structure]
  simp only [NNReal.coe_natCast]
  rw [mul_pow, e1, e2]
  ring

theorem main_distance_bound_amfm_entropy_decomposition (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, uniform_random_variable X → (S α X).step_mean = 0) {X : ∀ α, product_finite_type → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} {valuation_and_derivative_properties : product_finite_type → Fin n → σ → ZMod (P : ℕ)} (h_ratio_le : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties)) {T τ σ₀ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (h_scaling : τ ≤ 1 / 4)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : product_finite_type → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (shift_label (X α) (κ ∘ Z)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (S α (X α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ σ₀)
    (k : Fin n) (g : ↥equiv_relabeling_as_monodromy_matrix) (hg : (∀ α, loc_action g (X α) = shift_label (X α) fun ω => ((valuation_and_derivative_properties ω k α).val : ℤ)) ∧ loc_action g valuation_and_derivative_properties = valuation_and_derivative_properties) :
    dist (g • span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties)) (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties)) ≤
      √(Fintype.card σ : ℝ) * (σ₀ + n * (2 * entropy_growth_bound (2 * τ) T)) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨fderiv_input, h_tendsto_3, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_ratio_le
  obtain ⟨proper_analytic_action_4, hXI⟩ := indep_pi_iff.mp fderiv_input
  have hB := joint_independence_from_slice h_ratio_le
  have log_l_bound : ∀ α, Loc (X α) := hXI.1
  have h_f_property : ∀ α, measurable_wrt (mod_reduction_by_division (Ω α) (v α) (X α)) (X α) := fun α =>
    amfm_map_factor (X α) fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_lv_zero : ∀ α, Loc (mod_reduction_by_division (Ω α) (v α) (X α)) := fun α =>
    (log_l_bound α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  obtain ⟨h_dvd_factor, h_weight_bounded_3⟩ := indep_pi_iff.mp (swap_preserves_amfm_entropy_decomposition h_tendsto_3)
  have h_orthogonal_6 : ∀ α, measurable_wrt (evaluate_family_at_index valuation_and_derivative_properties α) valuation_and_derivative_properties := fun α ω ω' h => by
    funext k
    simp only [evaluate_family_at_index, h]
  have ideal_choice : ∀ α, Indep (X α) (evaluate_family_at_index valuation_and_derivative_properties α) := fun α => hI.mono (reindex_family_preserves_property X α) (h_orthogonal_6 α)
  have h_galois_action : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X α) (S α (X α)) := fun α => (hS α).span_implies (proper_analytic_action_4 α)
  have h_fixing_subgroup_fixes : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (X α) ((n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) :=
    fun α => amfm_closed_under_scaling _ ((W_Z_satisfies_predicate (h_lv_zero α)).mono (h_f_property α))
  have h_reindex : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair (X α) (evaluate_family_at_index valuation_and_derivative_properties α)) (combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) ∧
      (combine_amfm_terms w Ω v S X valuation_and_derivative_properties α).step_mean = 0 := fun α =>
    ⟨amfm_closed_under_addition ((amfm_closed_under_addition (h_galois_action α) (h_fixing_subgroup_fixes α)).mono (amfm_join_first_factor _ _))
      ((W_Z_satisfies_predicate (h_weight_bounded_3.1 α)).mono (amfm_join_second_factor _ _)), by
      unfold combine_amfm_terms
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hS0 α _ (proper_analytic_action_4 α), step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, local_zero _ (h_lv_zero α),
        local_zero _ (h_weight_bounded_3.1 α)]
      simp⟩
  set joint_eigenvector : σ → product_finite_type → ℤ := fun α ω => ((valuation_and_derivative_properties ω k α).val : ℤ) with aeval_sum_elim_eq
  set c : ℝ := σ₀ + n * (2 * entropy_growth_bound (2 * τ) T) with hc
  have h_monomial_in : ∀ α, loc_action g (evaluate_family_at_index valuation_and_derivative_properties α) = evaluate_family_at_index valuation_and_derivative_properties α := fun α => by
    funext ω k
    have h := congrFun hg.2 ω
    simp only [loc_action, evaluate_family_at_index, Function.comp_apply] at h ⊢
    exact congrFun (congrFun h k) α
  have h_matrix_inverse : ∀ α, Indep (X α) (joint_eigenvector α) := fun α =>
    (ideal_choice α).mono (fun _ _ h => h) (amfm_map_factor (evaluate_family_at_index valuation_and_derivative_properties α) fun c => ((c k).val : ℤ))
  have h_lintegral_tsum : ∀ α, uniform_random_variable (shift_label (X α) (joint_eigenvector α)) := fun α =>
    (Indep.rel_update (proper_analytic_action_4 α) (ideal_choice α) fun c => Equiv.addRight ((((c k).val : ℤ)) : ZMod (q α))).1
  have h_shift_measurable : ∀ α, measurable_wrt (shift_label (X α) (joint_eigenvector α)) (shifted_pair (X α) (evaluate_family_at_index valuation_and_derivative_properties α)) := fun α ω ω' h => by
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    simp only [shift_label, joint_eigenvector] at h1 h2 ⊢
    rw [h1, show valuation_and_derivative_properties ω k α = valuation_and_derivative_properties ω' k α from congrFun h2 k]
  have h_measurable_7 : ∀ α, measurable_wrt (mod_reduction_by_division (Ω α) (v α) (shift_label (X α) (joint_eigenvector α))) (shift_label (X α) (joint_eigenvector α)) := fun α =>
    amfm_map_factor _ fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have h_shift_label : ∀ α, Loc (shift_label (X α) (joint_eigenvector α)) := fun α => (hB.1 α).comp fun p : ZMod (q α) × (Fin n → ZMod P) =>
    p.1 + (((p.2 k).val : ℤ) : ZMod (q α))
  have h_mod_reduction_loc : ∀ α, Loc (mod_reduction_by_division (Ω α) (v α) (shift_label (X α) (joint_eigenvector α))) := fun α =>
    (h_shift_label α).comp fun x : ZMod (q α) => ((x.val / Ω α : ℕ) : ZMod (v α))
  have hswap : ∀ α, combine_amfm_terms w Ω v S X valuation_and_derivative_properties α = (S α (X α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α)) ⊞₂
      (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)) := fun α => by
    unfold combine_amfm_terms
    have h := (dist_add_indep_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (ideal_choice α).symm (loc_implies_of_construction (h_weight_bounded_3.1 α)) (W_Z_satisfies_predicate (h_weight_bounded_3.1 α))
      (h_galois_action α) (h_fixing_subgroup_fixes α)).2
    rw [op_commutativity, h, op_commutativity (kernel_quotient_path_construction _ _)]
  have h_combine_amfm : ∀ α, g • combine_amfm_terms w Ω v S X valuation_and_derivative_properties α = (S α (shift_label (X α) (joint_eigenvector α)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α)) ⊞₂
      (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (shift_label (X α) (joint_eigenvector α))) := fun α => by
    have h_val_lt_one_6 : loc_action g (mod_reduction_by_division (Ω α) (v α) (X α)) = mod_reduction_by_division (Ω α) (v α) (loc_action g (X α)) := rfl
    rw [hswap, smul_add_distributive, smul_add_distributive, smul_comm, W_equivariance g (h_weight_bounded_3.1 α), W_equivariance g (h_lv_zero α), h_monomial_in, hS α g (X α) (proper_analytic_action_4 α), h_val_lt_one_6,
      hg.1 α]
  have h_stabilizer_fixed_pt_16 : ∀ α, probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair (X α) (evaluate_family_at_index valuation_and_derivative_properties α)) (g • combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) ∧
      (g • combine_amfm_terms w Ω v S X valuation_and_derivative_properties α).step_mean = 0 := fun α => by
    rw [h_combine_amfm]
    refine ⟨amfm_closed_under_addition (amfm_closed_under_addition (((hS α).span_implies (h_lintegral_tsum α)).mono (h_shift_measurable α))
      ((W_Z_satisfies_predicate (h_weight_bounded_3.1 α)).mono (amfm_join_second_factor _ _))) (amfm_closed_under_scaling _ (((W_Z_satisfies_predicate (h_mod_reduction_loc α)).mono (h_measurable_7 α)).mono
      (h_shift_measurable α))), ?_⟩
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hS0 α _ (h_lintegral_tsum α), step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, local_zero _ (h_mod_reduction_loc α),
      local_zero _ (h_weight_bounded_3.1 α)]
    simp
  have house_one_le_one_house_function_and_theta_polynomials : ∀ α, dist (g • combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) (combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) ≤ c := fun α => by
    rw [h_combine_amfm, hswap]
    have h1 : dist (S α (shift_label (X α) (joint_eigenvector α)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α))
        (S α (X α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α)) ≤ σ₀ :=
      hshift α (Fin n → ZMod P) (evaluate_family_at_index valuation_and_derivative_properties α) (fun c => ((c k).val : ℤ)) (ideal_choice α) (h_weight_bounded_3.1 α)
        (le_of_eq (by rw [uniform_random_variable.H (h_dvd_factor α), Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
          Real.log_pow]))
        (fun c => ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (c k)⟩)
    have hpr : probability_x (fun ω => mod_reduction_by_division (Ω α) (v α) (shift_label (X α) (joint_eigenvector α)) ω ≠ mod_reduction_by_division (Ω α) (v α) (X α) ω) ≤ τ :=
      le_trans (independent_zmod_discrepancy_bound (hq α) (proper_analytic_action_4 α) (h_matrix_inverse α) (B := ((P : ℕ) : ℝ))
        (fun ω => ⟨Int.natCast_nonneg _, by simp only [joint_eigenvector, Int.cast_natCast]; exact_mod_cast ZMod.val_lt _⟩))
        (hτ α)
    have hP1 : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have sym_implies : 1 ≤ Ω α := Nat.pos_of_ne_zero fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    have h_val_pos : (v α : ℝ) ≤ (P : ℕ) * q α := by
      have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ sym_implies
      exact_mod_cast le_trans this (Nat.le_mul_of_pos_left _ hP1)
    have cons_le_sum_pairs : (0 : ℝ) < v α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have g_nonzero_tau : 0 ≤ τ := le_trans (by positivity) (hτ α)
    have valuation_subring_integral : 0 ≤ T := le_trans (Real.log_nonneg (by
      have : (1 : ℝ) ≤ v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
      linarith)) (hT α)
    have log_place_lower_bound : Real.log (Fintype.card (ZMod (v α))) ≤ T := by
      rw [ZMod.card]
      exact le_trans (Real.log_le_log cons_le_sum_pairs h_val_pos) (hT α)
    have h2 : dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (shift_label (X α) (joint_eigenvector α))))
        (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) ≤ 2 * entropy_growth_bound τ T :=
      local_zeta_distance_bound w.A.toadmissible_structure_entropy_decomposition_determinant (h_mod_reduction_loc α) (h_lv_zero α) hpr (by linarith) log_place_lower_bound
    have hmono : entropy_growth_bound τ T ≤ entropy_growth_bound (2 * τ) T := by
      unfold entropy_growth_bound
      apply Real.sqrt_le_sqrt
      have := Real.binEntropy_strictMonoOn.monotoneOn ⟨g_nonzero_tau, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : τ ≤ 2 * τ)
      nlinarith
    calc _ ≤ dist (S α (shift_label (X α) (joint_eigenvector α)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α))
          (S α (X α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (evaluate_family_at_index valuation_and_derivative_properties α)) +
          dist ((n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (shift_label (X α) (joint_eigenvector α))))
            ((n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) := op_lipschitz _ _ _ _
      _ ≤ c := by
        rw [normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_natCast]
        have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_left (le_trans h2 (by linarith : 2 * entropy_growth_bound τ T ≤ 2 * entropy_growth_bound (2 * τ) T)) quadratic_form_real_part_nonnegativity
        linarith
  have hd := (product_dist_and_barycenter w.A hB h_stabilizer_fixed_pt_16 h_reindex).1
  rw [smul_finite_sum]
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have : dist (span_of_finset_pairwise Finset.univ fun α => g • combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties)) ^ 2
        = 0 := by rw [hd]; simp
    have h0 : dist (span_of_finset_pairwise Finset.univ fun α => g • combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties))
        = 0 := (pow_eq_zero_iff two_ne_zero).mp this
    rw [h0, Fintype.card_eq_zero]
    simp
  · have hc0 : 0 ≤ c := le_trans dist_nonneg (house_one_le_one_house_function_and_theta_polynomials α₀)
    have hsq : dist (span_of_finset_pairwise Finset.univ fun α => g • combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) (span_of_finset_pairwise Finset.univ (combine_amfm_terms w Ω v S X valuation_and_derivative_properties)) ^ 2
        ≤ (Fintype.card σ : ℝ) * c ^ 2 := by
      rw [hd]
      calc ∑ α, dist (g • combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) (combine_amfm_terms w Ω v S X valuation_and_derivative_properties α) ^ 2 ≤ ∑ _α : σ, c ^ 2 :=
            Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (house_one_le_one_house_function_and_theta_polynomials α) 2
        _ = (Fintype.card σ : ℝ) * c ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Real.sqrt_sq hc0, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq

end additive_combinatorics_sieve.amfm_entropy_decomposition
