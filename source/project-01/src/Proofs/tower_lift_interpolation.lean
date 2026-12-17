module

public import Proofs.iterative_good_step_sequence
import Proofs.zmod_gauss_sum_reduction
import Proofs.lift_convex_combination_bound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

def matrix_patch {n : ℕ} (x y : reduction_structure_residue_map_module_structure W n) (α : ℝ≥0) : reduction_structure_residue_map_module_structure W n := fun E => (1 - α) • x E ⊞₂ α • y E
abbrev reduction_structure_residue_map_module_structure.mul {n : ℕ} (c : ℝ≥0) (x : reduction_structure_residue_map_module_structure W n) : reduction_structure_residue_map_module_structure W n := fun E => c • x E

structure algebraic_cocycle_data (D : dense_data_structure W) (n : ℕ) (η l : ℝ) where
  G : ℕ → reduction_structure_residue_map_module_structure W n
  f : ℕ → reduction_structure_residue_map_module_structure W n
  q : ℕ → reduction_structure_residue_map_module_structure W n
  S_G_at_zero_is_zero : ∀ E, G 0 E = 0
  S_G_is : ∀ j ≤ n, eqv_and_measurable_structure (G j)
  cocycle_well_defined : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  S_G_unit_scaling_invariant : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, proper_analytic_action_data E → G j (fun ω => β * E ω) = G j E
  g_monotone_in_gamma : ∀ j j', j ≤ j' → j' ≤ n → Le (G j) (G j')
  g_bounded_by_lambda_W : ∀ j ≤ n, Le (G j) (algebraic_zeros_property W)
  S_G_dense_approximation_value : ∀ j ≤ n, ∀ E, proper_analytic_action_data E → inner_product_def (algebraic_zeros_property W E) (G j E) = j * eval_option_pl_u η ∧ hermitian_norm (G j E) ^ 2 = j * eval_option_pl_u η
  S_G_relation : ∀ j ≤ n, ∀ E, proper_analytic_action_data E →
    witt_congruence_pair (taylor_expand_map W n E) (G j E) (digit_weighted_sum D n (fun i => if i < j then interval_indicator_probabilistic_independence_bounds_2 η l else 0) E)
  shifted_proper_analytic : ∀ j < n, ∀ L L', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  lifted_G_satisfies_condition : ∀ j < n, eqv_and_measurable_structure (f j)
  lifted_G_le_W : ∀ j < n, Le (f j) (algebraic_zeros_property W)
  norm_sq_eq_log_p : ∀ j < n, ∀ E, proper_analytic_action_data E → hermitian_norm (f j E) ^ 2 = Real.log p + j * eval_option_pl_u η
  h_cocycle_well_def : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  lifted_G_le_itself : ∀ j < n, Le (f j) (f j)
  lifted_G_additive_shift : ∀ j < n, ∀ L L', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  cocycle_le : ∀ j < n, Le (G (j + 1)) (f j)
  h_eqv_measurable : ∀ j < n, eqv_and_measurable_structure (q j)
  q_congruence : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  unit_of_q_unit : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, proper_analytic_action_data E → q j (fun ω => β * E ω) = q j E
  q_le_self : ∀ j < n, Le (q j) (q j)
  q_bounded_by_operator_norm : ∀ j < n, Le (q j) fun E => lattice_structure η l • algebraic_zeros_property W E
  cocycle_norm_bound : ∀ j < n, ∀ E, proper_analytic_action_data E → hermitian_norm (q j E) ≤ 2 * l * √(n + 1)
  cocycle_action : ∀ j < n, ∀ L L', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ lattice_structure η l • G j L' = q j L ⊞₂ lattice_structure η l • G j L'
  lift_interpolation_properties : ∀ j < n, ∀ α ≤ 1, eqv_and_measurable_structure (matrix_patch (G j) (G (j + 1)) α) ∧ Le (matrix_patch (G j) (G (j + 1)) α) (algebraic_zeros_property W) ∧
    Le (G j) (matrix_patch (G j) (G (j + 1)) α)
  lift_interpolation_inner_product : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, proper_analytic_action_data E →
    inner_product_def (matrix_patch (G j) (G (j + 1)) α E) (matrix_patch (G j) (G (j + 1)) α' E) = (j + α * α') * eval_option_pl_u η
  lift_interpolation_congruence : ∀ j < n, ∀ α ≤ 1, ∀ L L', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L') →
    matrix_patch (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = matrix_patch (G j) (G (j + 1)) α L ⊞₂ G j L'
  lift_output_integrality : ∀ j < n, ∀ α ≤ 1, ∀ E E', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') → moment_bound_double_factorial (matrix_patch (G j) (G (j + 1)) α E) ∧ moment_bound_double_factorial (q j E) ∧
    moment_bound_double_factorial (matrix_patch (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ moment_bound_double_factorial (q j E ⊞₂ lattice_structure η l • G j E')
  lift_sum_decomposition : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    let X := approximation_step_frobenius_approximation_convergence (reduction_structure_residue_map_module_structure.mul l.toNNReal x) (reduction_structure_residue_map_module_structure.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : product_finite_type → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z → (∀ v ∈ C, stabilizer_of_fixed_point Z (y v)) →
      map_fiber_function p C (fun v => X v ⊞₂ y v) s = map_fiber_function p C X s ⊞₂ map_fiber_function p C y s) ∧
    is_nonpositive_on_special_set (map_fiber_function p (small_primes_finset p) X (6 : ZMod p)) ∧
    step_indicator_diff_orthogonal_pair_lattice_steps W (root_element η l) (map_fiber_function p (small_primes_finset p) X (6 : ZMod p)) = approximation_step_frobenius_approximation_convergence (q j) (reduction_structure_residue_map_module_structure.mul (lattice_structure η l) (G j)) E₁ E₂ (6 : ZMod p)
  lift_q_distance_bound : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → eqv_and_measurable_structure (closed_under W l.toNNReal (reduction_structure_residue_map_module_structure.mul ρ (q j))) ∧ ∀ E, proper_analytic_action_data E →
    dist (closed_under W l.toNNReal (reduction_structure_residue_map_module_structure.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  cocycle_shift_bound : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : product_finite_type → ZMod (p ^ n), proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') →
    proj_onto_config_range E (c • algebraic_zeros_property W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  lift_sum_approximation_bound : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    2 * Real.exp (eval_option_pl_u η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • approximation_step_frobenius_approximation_convergence (matrix_patch (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    hermitian_norm (map_fiber_function p C x s) ^ 2 = C.card ^ 2 * hermitian_norm (x s) ^ 2 - 2 * C.card * α * lo η l * (hi_embedding η l - lo η l) +
      (hi_embedding η l ^ 2 - lo η l ^ 2) ∧
    dist (map_fiber_function p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_embedding η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • map_fiber_function p C x s)
      (approximation_step_frobenius_approximation_convergence (matrix_patch (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (matrix_patch (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * eval_option_pl_u η) / C.card
  lift_sum_phi_distance_bound : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) → 3 ≤ C.card →
    let Φ := approximation_step_frobenius_approximation_convergence (q j) (reduction_structure_residue_map_module_structure.mul (lattice_structure η l) (G j)) E₁ E₂
    dist (map_fiber_function p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(eval_option_pl_u η)

open main_step_subset_bound in
private theorem step_finite_decomposition.le_pow_two_mono [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) (T : step_finite_decomposition D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : Le ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact main_step_subset_bound.le_pow_two_mono hn (T.good j).flat
  | succ i hi ih =>
    obtain ⟨O, hG', -⟩ := T.step i
    have hi' := i.le_succ.trans hn
    have step := main_step_subset_bound.le_pow_two_mono hn ((O.lift_one_zero_succ h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [up_transitivity i.le_succ hn] at step
    exact Le.trans (up_preserves_property_lift_interpolation_and_zmod_reduction_2 (hi.trans hi') (T.good j).Z_equiv).eqv (up_preserves_property_lift_interpolation_and_zmod_reduction_2 hi' (T.good i).Z_equiv)
      (up_preserves_property_lift_interpolation_and_zmod_reduction_2 hn (T.good (i + 1)).Z_equiv).eqv (ih hi') step
namespace main_step_subset_bound
variable {j n : ℕ}
private theorem interpolation_commutes_with_lift (x y : reduction_structure_residue_map_module_structure W j) (α : ℝ≥0) : matrix_patch (x.up n) (y.up n) α = (matrix_patch x y α).up n := rfl
private theorem scalar_mul_commutes_with_lift (c : ℝ≥0) (x : reduction_structure_residue_map_module_structure W j) : reduction_structure_residue_map_module_structure.mul c (x.up n) = (reduction_structure_residue_map_module_structure.mul c x).up n := rfl

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j} {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l) (hG : good_basis_data D η l j G)
  (hj : j + 1 ≤ n) {G' q x : reduction_structure_residue_map_module_structure W (j + 1)} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}
include h hG hj
private theorem lift_congruence_invariance {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← up_transitivity j.le_succ hj G]
  exact up_preserves_additive_shift_identity (y := reduction_structure_residue_map_module_structure.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE
private theorem lift_preserves_lift_interpolation_and_zmod_reduction {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) :
    moment_bound_double_factorial (x.up n E₁) ∧ moment_bound_double_factorial (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← up_transitivity j.le_succ hj G]
  exact hx.lift_output_integrality h hG (O.lift_at_zero h hG ϱ) (pairwise_exponential_sum_preserved_under_reduction hj hj hE)
private theorem lift_interpolation_existence (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • interval_indicator_probabilistic_independence_bounds_2 η l) x ∧ matrix_patch (G.up n) (G'.up n) α = x.up n :=
  ⟨_, lift_convex_combination_lift_interpolation_and_zmod_reduction_2 h hG hG' hα, by rw [← up_transitivity j.le_succ hj G, interpolation_commutes_with_lift]; rfl⟩

variable (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G') (hq : O.Lift (lattice_structure η l) (teichmuller_product η l) q)
section section_name_40
variable {α α' : ℝ≥0} (hα : α ≤ 1)
include hG' hα
private theorem lift_interpolation_properties : eqv_and_measurable_structure (matrix_patch (G.up n) (G'.up n) α) ∧ Le (matrix_patch (G.up n) (G'.up n) α) (algebraic_zeros_property W) ∧
    Le (G.up n) (matrix_patch (G.up n) (G'.up n) α) := by
  obtain ⟨x, hx, e⟩ := lift_interpolation_existence h hG hj hG' hα
  rw [e, ← up_transitivity j.le_succ hj G]
  exact ⟨up_preserves_property_lift_interpolation_and_zmod_reduction_2 hj hx.Z_equiv, up_preserves_le_lift_interpolation_and_zmod_reduction_3 hj hx.Z_equiv.eqv (by simpa only [one_smul] using hx.le),
    le_pow_two_mono hj ((O.lift_one_zero_succ h hG).mono h hG hx le_rfl fun _ _ => zero_le)⟩
private theorem lift_interpolation_inner_product (hα' : α' ≤ 1) (hE : proper_analytic_action_data E₁) :
    inner_product_def (matrix_patch (G.up n) (G'.up n) α E₁) (matrix_patch (G.up n) (G'.up n) α' E₁) = (j + α * α') * eval_option_pl_u η := by
  rw [← up_transitivity j.le_succ hj G]
  exact distance_convex_combination_formula h hG hG' hα hα' (exponential_sum_preserved_under_reduction hj hE)
private theorem lift_interpolation_congruence (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) :
    matrix_patch (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = matrix_patch (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  obtain ⟨x, hx, e⟩ := lift_interpolation_existence h hG hj hG' hα
  simpa only [one_smul, e] using lift_congruence_invariance h hG hj hx hE
include hq in
private theorem lift_output_integrality (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) : moment_bound_double_factorial (matrix_patch (G.up n) (G'.up n) α E₁) ∧ moment_bound_double_factorial (q.up n E₁) ∧
    moment_bound_double_factorial (matrix_patch (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ moment_bound_double_factorial (q.up n E₁ ⊞₂ lattice_structure η l • G.up n E₂) := by
  obtain ⟨x, hx, e⟩ := lift_interpolation_existence h hG hj hG' hα
  have sub := lift_preserves_lift_interpolation_and_zmod_reduction h hG hj hx hE
  rw [one_smul, ← e] at sub
  exact ⟨sub.1, (lift_preserves_lift_interpolation_and_zmod_reduction h hG hj hq hE).1, sub.2, (lift_preserves_lift_interpolation_and_zmod_reduction h hG hj hq hE).2⟩
private theorem lift_sum_approximation_bound (C : Finset (OnePoint (ZMod p))) (s) (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂))
    (hC : 2 * Real.exp (eval_option_pl_u η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • approximation_step_frobenius_approximation_convergence (matrix_patch (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    hermitian_norm (map_fiber_function p C x s) ^ 2 = C.card ^ 2 * hermitian_norm (x s) ^ 2 - 2 * C.card * α * lo η l * (hi_embedding η l - lo η l) +
      (hi_embedding η l ^ 2 - lo η l ^ 2) ∧
    dist (map_fiber_function p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_embedding η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • map_fiber_function p C x s) (approximation_step_frobenius_approximation_convergence (matrix_patch (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (matrix_patch (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * eval_option_pl_u η) / C.card := by
  rw [← up_transitivity j.le_succ hj G, interpolation_commutes_with_lift, interpolation_commutes_with_lift, interpolation_commutes_with_lift, up_commutes_with_lift_interpolation_and_zmod_reduction_2 hj, up_commutes_with_lift_interpolation_and_zmod_reduction_2 hj]
  exact hG'.lift_unit_scale_construction h hG (pairwise_exponential_sum_preserved_under_reduction hj hj hE) C hα hC s
end section_name_40

include hq
include hG' in
private theorem lift_sum_decomposition {x : reduction_structure_residue_map_module_structure W n} (hx : x = (lift_one_plus G).up n ∨ x = G'.up n) (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) :
    let X := approximation_step_frobenius_approximation_convergence (reduction_structure_residue_map_module_structure.mul l.toNNReal x) (reduction_structure_residue_map_module_structure.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : product_finite_type → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z → (∀ v ∈ C, stabilizer_of_fixed_point Z (y v)) →
      map_fiber_function p C (fun v => X v ⊞₂ y v) s = map_fiber_function p C X s ⊞₂ map_fiber_function p C y s) ∧
    is_nonpositive_on_special_set (map_fiber_function p (small_primes_finset p) X (6 : ZMod p)) ∧ step_indicator_diff_orthogonal_pair_lattice_steps W (root_element η l) (map_fiber_function p (small_primes_finset p) X (6 : ZMod p)) =
      approximation_step_frobenius_approximation_convergence (q.up n) (reduction_structure_residue_map_module_structure.mul (lattice_structure η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', rfl, hx'⟩ : ∃ x' : reduction_structure_residue_map_module_structure W (j + 1), x = x'.up n ∧ (x' = lift_one_plus G ∨ x' = G') :=
    hx.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨S, hS, hA, lift⟩ := existence_measurable_support h hG hG' hx'
  have u := pairwise_exponential_sum_preserved_under_reduction hj hj hE
  have low : measurable_wrt (computable_pair_computable_function_closure_5_2 (subgroup_map p (j + 1) ∘ E₁) (subgroup_map p (j + 1) ∘ E₂)) (computable_pair_computable_function_closure_5_2 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (subgroup_map p (j + 1) a.1, subgroup_map p (j + 1) a.2)) e
  rw [← up_transitivity j.le_succ hj G, scalar_mul_commutes_with_lift _ x', scalar_mul_commutes_with_lift l.toNNReal (G.up _), scalar_mul_commutes_with_lift (lattice_structure η l), up_commutes_with_lift_interpolation_and_zmod_reduction_2 hj, up_commutes_with_lift_interpolation_and_zmod_reduction_2 hj]
  exact ⟨fun Z y C s morphism_evaluation_at_points hy => lift.lift_additivity_over_finset h hG u C (morphism_evaluation_at_points.mono low fun _ _ e => e) y hy s, lift_evaluation_identity_lift_interpolation_and_zmod_reduction h hG hq hS hA lift u⟩
private theorem lift_q_distance_bound {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (of_target : ∀ L, proper_analytic_action_data L →
      dist (closed_under W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    eqv_and_measurable_structure (closed_under W l.toNNReal (reduction_structure_residue_map_module_structure.mul ρ (q.up n))) ∧ ∀ E, proper_analytic_action_data E →
      dist (closed_under W l.toNNReal (reduction_structure_residue_map_module_structure.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have eqv : Eqv (reduction_structure_residue_map_module_structure.mul ρ q) := hq.Z_equiv.eqv.smul ρ
  rw [scalar_mul_commutes_with_lift]
  refine ⟨⟨is_equivariant (eqv.comp (lift_map_is_injective hj)) _, fun E hE => ?_⟩, fun E hE => ?_⟩ <;> rw [up_commutes_with_lift_interpolation_and_zmod_reduction_3 hj eqv _ hE]
  exacts [(O.lift_scaling_bound_probabilistic_independence_bounds_2 h hG hq hρ).Z_equiv.phi_satisfies_property _ (exponential_sum_preserved_under_reduction hj hE), of_target _ (exponential_sum_preserved_under_reduction hj hE)]
private theorem lift_sum_phi_distance_bound (C : Finset (OnePoint (ZMod p))) (s) (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := approximation_step_frobenius_approximation_convergence (q.up n) (reduction_structure_residue_map_module_structure.mul (lattice_structure η l) (G.up n)) E₁ E₂
    dist (map_fiber_function p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(eval_option_pl_u η) := by
  rw [← up_transitivity j.le_succ hj G, scalar_mul_commutes_with_lift, up_commutes_with_lift_interpolation_and_zmod_reduction_2 hj]
  exact hq.lift_scaled_construction h hG (pairwise_exponential_sum_preserved_under_reduction hj hj hE) C hC s
end main_step_subset_bound

end entropy_decomposition_determinant.probabilistic_independence_bounds
