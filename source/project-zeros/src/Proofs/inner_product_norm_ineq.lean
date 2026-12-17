module

public import Proofs.p_adic_cone_construction
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.inner_product_normed_cone
import Proofs.coboundary_measure_algebra
import Proofs.convex_finsum_properties
import Proofs.independence_factorization
import Proofs.kernel_equivariance_local
import Proofs.independent_rename_partition
import Proofs.independent_family_props
import Proofs.modular_pair_splitting
import Proofs.vojta_zmod_two_decomposition
import Proofs.convex_cone_partial_sums
import Proofs.normed_cone_structure
import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation.inner_product_norm_inequalities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

private theorem norm_sq_eq_inner_self_inner_product_norm_inequalities (x : X) : norm_from_origin x ^ 2 = inner_product_form x x := by
  unfold inner_product_form; rw [dist_self]; ring

private theorem inner_product_symm (x y : X) : inner_product_form x y = inner_product_form y x := by
  unfold inner_product_form; rw [dist_comm]; ring

private theorem dist_add_right_le_inner_product_norm_inequalities (u v w : X) : dist (u ⊞₂ w) (v ⊞₂ w) ≤ dist u v := by
  have := op_lipschitz u w v w; rw [dist_self] at this; linarith

private theorem dist_add_left_le (u v w : X) : dist (w ⊞₂ u) (w ⊞₂ v) ≤ dist u v := by
  have := op_lipschitz w u w v; rw [dist_self] at this; linarith

private theorem norm_smul_sq (a : ℝ≥0) (x : X) : norm_from_origin (a • x) ^ 2 = (a : ℝ) ^ 2 * norm_from_origin x ^ 2 := by
  rw [norm_sq_eq_inner_self_inner_product_norm_inequalities, norm_sq_eq_inner_self_inner_product_norm_inequalities, smul_invariant_dist]; ring

private theorem norm_smul_le_x (a : ℝ≥0) (x : X) : norm_from_origin (a • x) ≤ a * norm_from_origin x := by
  have h := norm_smul_sq a x
  have h1 := norm_nonneg_normed_cone_structure_3 (a • x)
  have h2 : 0 ≤ (a : ℝ) * norm_from_origin x := mul_nonneg a.2 (norm_nonneg_normed_cone_structure_3 x)
  nlinarith [sq_nonneg (norm_from_origin (a • x) - a * norm_from_origin x), sq_nonneg (norm_from_origin (a • x) + a * norm_from_origin x)]

private theorem dist_le_norm_add_norm_2 (x y : X) : dist x y ≤ norm_from_origin x + norm_from_origin y := by
  unfold norm_from_origin; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]

end Cone

section constrained_pair_type
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ : Type}

private theorem inner_product_additivity_inner_product_norm_inequalities {B : partition_block} {Z : product_finite_type → Γ} {α β : W.M.F} (hα : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W Z) (B.tag_negate W) α)
    (hβ : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W Z) (B.tag_negate W) β) (hαβ : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W Z) (B.tag_negate W) (α ⊞₂ β)) :
    inner_product_form (α ⊞₂ β) (kernel_quotient_path_construction W Z) = inner_product_form α (kernel_quotient_path_construction W Z) + inner_product_form β (kernel_quotient_path_construction W Z) := by
  have h1 := additive_pairing (kernel_quotient_path_construction W Z) α β
  have h2 := additive_pairing (B.tag_negate W) α β
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at hα hβ hαβ
  rw [inner_product_symm (kernel_quotient_path_construction W Z) α, inner_product_symm (kernel_quotient_path_construction W Z) β, inner_product_symm (kernel_quotient_path_construction W Z) (α ⊞₂ β)] at h1
  rw [inner_product_symm (B.tag_negate W) α, inner_product_symm (B.tag_negate W) β, inner_product_symm (B.tag_negate W) (α ⊞₂ β)] at h2
  linarith

private theorem scalar_mul_preserves_vanishing {Z : product_finite_type → Γ} {y : W.M.F} (hy : stabilizer_of_coloring Z y) (t : ℝ≥0) : stabilizer_of_coloring Z (t • y) :=
  fun g hg => by rw [smul_comm, hy g hg]

private theorem box_addition_associativity {B : partition_block} {Z : product_finite_type → Γ} (hB : B.Is Z) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {α β : W.M.F}
    (hα : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W Z) (B.tag_negate W) α) (hβ : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W Z) (B.tag_negate W) β) (t : ℝ≥0) :
    (α ⊞₂ β) ⊞₂ t • kernel_quotient_path_construction W Z = α ⊞₂ (β ⊞₂ t • kernel_quotient_path_construction W Z) := by
  set F := kernel_quotient_path_construction W Z
  have hF : normed_smul_metric_space.valid_params_probabilistic_independence_bounds F (B.tag_negate W) F := truncation_cone_approximation.coboundary_measure_membership hB (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds)
  have hαβ := truncation_cone_approximation.coboundary_measure_closed_under_box_sum hB one_point_weighted_sum_probabilistic_independence_bounds hα hβ
  have h_bound_g2_j : normed_smul_metric_space.valid_params_probabilistic_independence_bounds F (B.tag_negate W) (β ⊞₂ t • F) := truncation_cone_approximation.coboundary_measure_closed_under_box_sum hB one_point_weighted_sum_probabilistic_independence_bounds hβ (truncation_cone_approximation.coboundary_measure_membership hB (scalar_mul_preserves_vanishing (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds) t))
  have e1 := inner_product_additivity_inner_product_norm_inequalities hα hβ hαβ
  have place_ideal : norm_from_origin ((α ⊞₂ β) ⊞₂ t • F) ^ 2 = norm_from_origin α ^ 2 + norm_from_origin β ^ 2 + 2 * inner_product_form α β + (t : ℝ) ^ 2 * norm_from_origin F ^ 2 +
      2 * t * (inner_product_form α F + inner_product_form β F) := by
    rw [norm_sq_expansion, norm_sq_expansion, norm_smul_sq, inner_smul_right_normed_cone_structure, e1]; ring
  have nR : norm_from_origin (α ⊞₂ (β ⊞₂ t • F)) ^ 2 = norm_from_origin α ^ 2 + norm_from_origin β ^ 2 + 2 * inner_product_form α β + (t : ℝ) ^ 2 * norm_from_origin F ^ 2 +
      2 * t * (inner_product_form α F + inner_product_form β F) := by
    rw [norm_sq_expansion, norm_sq_expansion, norm_smul_sq, inner_smul_right_normed_cone_structure, truncation_cone_approximation.coboundary_measure_linearity hB one_point_weighted_sum_probabilistic_independence_bounds hα hβ t]; ring
  have p1 : inner_product_form ((α ⊞₂ β) ⊞₂ t • F) α = norm_from_origin α ^ 2 + inner_product_form α β + t * inner_product_form α F := by
    rw [inner_product_symm, truncation_cone_approximation.coboundary_measure_linearity hB one_point_weighted_sum_probabilistic_independence_bounds hα hαβ t, inner_product_identities.inner_op_left]
  have p2 : inner_product_form ((α ⊞₂ β) ⊞₂ t • F) (β ⊞₂ t • F) =
      norm_from_origin β ^ 2 + inner_product_form α β + t * (inner_product_form α F + inner_product_form β F) + t * (inner_product_form β F + t * norm_from_origin F ^ 2) := by
    have a_le_t_minus_invR_times_J_with_Q : inner_product_form (α ⊞₂ β) β = norm_from_origin β ^ 2 + inner_product_form α β := by
      rw [inner_product_symm, op_commutativity, inner_product_identities.inner_op_left, inner_product_symm β α]
    rw [inner_product_symm, truncation_cone_approximation.coboundary_measure_linearity hB one_point_weighted_sum_probabilistic_independence_bounds h_bound_g2_j hαβ t, inner_product_symm (β ⊞₂ t • F) (α ⊞₂ β), truncation_cone_approximation.coboundary_measure_linearity hB one_point_weighted_sum_probabilistic_independence_bounds hαβ hβ t,
      a_le_t_minus_invR_times_J_with_Q, e1, inner_product_symm (β ⊞₂ t • F) F, truncation_cone_approximation.coboundary_measure_linearity hB one_point_weighted_sum_probabilistic_independence_bounds hF hβ t, inner_product_symm F β, ← norm_sq_eq_inner_self_inner_product_norm_inequalities F]
  exact inner_product_identities.op_characterization_sq (le_of_eq (by rw [place_ideal, nR])) (le_of_eq (by rw [nR, p1, p2]; ring))

end constrained_pair_type

section Vars

private theorem indep_map_bijective {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} (h : uniform_random_variable E) (f : Γ → Δ) (g : Δ → Γ)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : uniform_random_variable fun ω => f (E ω) :=
  independent_family_measure.indep_equiv_map h ⟨f, g, hgf, hfg⟩

end Vars

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem group_action_preserves_norm_group_action_properties_3 (g : equiv_relabeling_as_monodromy_matrix) (x : W.M.F) : norm_from_origin (g • x) = norm_from_origin x := by
  unfold norm_from_origin
  calc dist (g • x) 0 = dist (g • x) (g • (0 : W.M.F)) := by rw [smul_zero_eq_zero_indexed_family_kernel_3]
    _ = dist x 0 := _root_.dist_smul g x 0

theorem main_variance_bound_inner_product_norm_inequalities (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b α))
    {K : ℝ≥0} (h_derivative_bound_2 : ∀ α i, ∀ μ ∈ open_interval_one_to_p p, b α i μ ≤ K) {h : (product_finite_type → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : approx_pair_shift_probabilistic_independence_bounds_2 δ (additive_combinatorics_sieve.Cone.cone_module_from_family S n b) h) (hl₂ : approx_pair_shift_probabilistic_independence_bounds_2 δ h fun E => K • kernel_quotient_path_construction W E)
    (h₀ : ∀ E : product_finite_type → σ → ZMod (p ^ n), uniform_random_variable E → norm_from_origin (proj_onto_set (h E)) ≤ δ)
    {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    norm_from_origin (h E) ^ 2 - inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) (h E) ≤
      K * (inner_product_form (h E) (kernel_quotient_path_construction W E) - inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) (kernel_quotient_path_construction W E)) +
        9 * δ * (K * norm_from_origin (kernel_quotient_path_construction W E) + norm_from_origin (h E) + norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n b E) + δ) := by
  set q := additive_combinatorics_sieve.Cone.cone_module_from_family S n b
  have hq : eqv_and_measurable_structure q := additive_combinatorics_sieve.Cone.transform_preserves_validity S hb
  obtain ⟨Z, -, -, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := exists_power_r_divisors ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) ∅
  set A : product_finite_type → σ → ZMod (p ^ n) := fun ω => (Z ω).1
  set X : product_finite_type → σ → ZMod (p ^ n) := fun ω => (Z ω).2
  set L : product_finite_type → σ → ZMod (p ^ n) := fun ω => A ω + X ω
  set A' : product_finite_type → σ → ZMod (p ^ n) := fun ω => -A ω with def_a_prime
  have h_mul_le_16 : uniform_random_variable (shifted_pair A X) := one_point_weighted_sum_probabilistic_independence_bounds
  have h_analytic_2 : uniform_random_variable (shifted_pair X A) :=
    indep_map_bijective h_mul_le_16 (fun c => (c.2, c.1)) (fun c => (c.2, c.1)) (fun _ => rfl) (fun _ => rfl)
  have log_l_bound : uniform_random_variable (shifted_pair L X) :=
    indep_map_bijective h_mul_le_16 (fun c => (c.1 + c.2, c.2)) (fun c => (c.1 - c.2, c.2)) (fun c => by simp) (fun c => by simp)
  have h_proper_analytic_26 : uniform_random_variable (shifted_pair A' L) :=
    indep_map_bijective h_mul_le_16 (fun c => (-c.1, c.1 + c.2)) (fun c => (-c.1, c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have a_jl_decomposition : uniform_random_variable (shifted_pair A L) :=
    indep_map_bijective h_mul_le_16 (fun c => (c.1, c.1 + c.2)) (fun c => (c.1, -c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have pi_pow_mem_A : uniform_random_variable A := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_mul_le_16).1
  have prob_indep_bound_2 : uniform_random_variable X := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_mul_le_16).2.1
  have h_basis_ext_2 : uniform_random_variable L := (indep_pair_iff_probabilistic_independence_bounds_3.mp log_l_bound).1
  have prob_indep : uniform_random_variable A' := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_proper_analytic_26).1
  have indep_l_x : Indep L X := (indep_pair_iff_probabilistic_independence_bounds_3.mp log_l_bound).2.2
  have h_indep_26 : Indep L A' := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_proper_analytic_26).2.2.symm
  have h_indep_4 : Indep A L := (indep_pair_iff_probabilistic_independence_bounds_3.mp a_jl_decomposition).2.2
  have h_measurable : measurable_wrt A' A := fun ω ω' e => by simp only [def_a_prime, e]
  have measurable_wrt_proof_2 : measurable_wrt A A' := fun ω ω' e => by simpa [def_a_prime] using e
  have h_analytic_4 : kernel_quotient_path_construction W A = kernel_quotient_path_construction W A' := W_eq_of_mutual_equiv measurable_wrt_proof_2 h_measurable
  have stabilizer_holds : stabilizer_of_coloring L (q L) := hq.eqv.span_implies h_basis_ext_2
  have h_nonpositive_7 : is_nonpositive_on_special_set (q L) := hq.apply_satisfies L h_basis_ext_2
  have h_witness_3_2 : stabilizer_of_coloring L (h L) := hh.span_implies h_basis_ext_2
  have stabilizer_sum_mem : stabilizer_of_coloring X (h X) := hh.span_implies prob_indep_bound_2
  have h_stabilizer_norm : stabilizer_of_coloring A' (h A') := hh.span_implies prob_indep
  have h_stabilizer_8 : stabilizer_of_coloring A' (K • kernel_quotient_path_construction W A) := scalar_mul_preserves_vanishing (h_analytic_4 ▸ W_Z_satisfies_predicate prob_indep.1) K
  obtain ⟨bound_q_P, hgA⟩ := modular_pair_constructions.equiv_basis_exists hE pi_pow_mem_A
  obtain ⟨defect_function, g_in_closure⟩ := modular_pair_constructions.equiv_basis_exists hE h_basis_ext_2
  obtain ⟨is_nodal_root, h_g_lt_exp_add_one⟩ := modular_pair_constructions.equiv_basis_exists hE prob_indep
  have theta_term_vanishing_ideal_cone_geometry : ∀ (g : equiv_relabeling_as_monodromy_matrix) (E' : product_finite_type → σ → ZMod (p ^ n)), loc_action g E = E' → q E' = g • q E :=
    fun g E' e => by rw [← e]; exact (hq.eqv g E hE).symm
  have eval_two_hom_construction : ∀ (g : equiv_relabeling_as_monodromy_matrix) (E' : product_finite_type → σ → ZMod (p ^ n)), loc_action g E = E' → h E' = g • h E :=
    fun g E' e => by rw [← e]; exact (hh g E hE).symm
  have fiber_measure_def : ∀ (g : equiv_relabeling_as_monodromy_matrix) (E' : product_finite_type → σ → ZMod (p ^ n)), loc_action g E = E' → kernel_quotient_path_construction W E' = g • kernel_quotient_path_construction W E :=
    fun g E' e => by rw [← e]; exact (W_equivariance g hE.1).symm
  set diophantine_approx_class := dist (q E) (K • kernel_quotient_path_construction W E) with h_norm_bound_18
  have hD : dist (q A) (K • kernel_quotient_path_construction W A) = diophantine_approx_class := by
    rw [theta_term_vanishing_ideal_cone_geometry bound_q_P A hgA, fiber_measure_def bound_q_P A hgA, ← smul_comm, _root_.dist_smul]
  obtain ⟨B₁, hB₁, h_indep_block_2⟩ := uniform_random_variable.indep_implies_exists_basis h_basis_ext_2 indep_l_x
  obtain ⟨B₂, hB₂, h_indep_block⟩ := uniform_random_variable.indep_implies_exists_basis h_basis_ext_2 h_indep_26
  obtain ⟨B₃, h_b3_exists, h_block_exists⟩ := uniform_random_variable.indep_implies_exists_basis pi_pow_mem_A h_indep_4
  have h_coboundary_mem := truncation_cone_approximation.coboundary_measure_membership hB₁ stabilizer_holds
  have h_coboundary_meas := truncation_cone_approximation.coboundary_measure_membership_alt hB₁ (stabilizer_of_coloring.sqrt_2 stabilizer_sum_mem h_indep_block_2)
  have coboundary_measure_mem := truncation_cone_approximation.coboundary_measure_membership hB₂ stabilizer_holds
  have nat_deg_le_zero := truncation_cone_approximation.coboundary_measure_membership_alt hB₂ (stabilizer_of_coloring.sqrt_2 h_stabilizer_norm h_indep_block)
  have h_coboundary_measure := truncation_cone_approximation.coboundary_measure_membership hB₂ h_witness_3_2
  have h_coboundary_measure_2 := truncation_cone_approximation.coboundary_measure_membership_alt hB₂ (stabilizer_of_coloring.sqrt_2 h_stabilizer_8 h_indep_block)
  have bilinear_subadditivity := truncation_cone_approximation.coboundary_measure_closed_under_box_sum hB₂ h_basis_ext_2.1 coboundary_measure_mem nat_deg_le_zero
  have h_bilinear_subadd := truncation_cone_approximation.coboundary_measure_closed_under_box_sum hB₂ h_basis_ext_2.1 h_coboundary_measure h_coboundary_measure_2
  have h_coboundary := truncation_cone_approximation.coboundary_measure_membership_alt h_b3_exists (stabilizer_of_coloring.sqrt_2 stabilizer_holds h_block_exists)
  have coboundary_mem := truncation_cone_approximation.coboundary_measure_membership h_b3_exists (h_stabilizer_norm.mono h_measurable)
  have coboundary_membership := truncation_cone_approximation.coboundary_measure_membership_alt h_b3_exists (stabilizer_of_coloring.sqrt_2 h_witness_3_2 h_block_exists)
  have bilin_subadd := truncation_cone_approximation.coboundary_measure_closed_under_box_sum h_b3_exists pi_pow_mem_A.1 h_coboundary coboundary_mem
  have a1 : (q L ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L = q L ⊞₂ (h X ⊞₂ K • kernel_quotient_path_construction W L) := box_addition_associativity hB₁ h_basis_ext_2.1 h_coboundary_mem h_coboundary_meas K
  have a2 : (q L ⊞₂ h A') ⊞₂ K • kernel_quotient_path_construction W L = q L ⊞₂ (h A' ⊞₂ K • kernel_quotient_path_construction W L) := box_addition_associativity hB₂ h_basis_ext_2.1 coboundary_measure_mem nat_deg_le_zero K
  have t1 : dist (h A' ⊞₂ K • kernel_quotient_path_construction W L) (h X ⊞₂ K • kernel_quotient_path_construction W L) ≤ δ := by
    have e : (fun ω => A' ω + L ω) = X := funext fun ω => neg_add_cancel_left _ _
    have := hl₂ A' L h_proper_analytic_26
    rw [e] at this
    rw [dist_comm]; exact this
  have t2 : dist (q L ⊞₂ h X) (q A ⊞₂ h X) ≤ δ := hl₁ A X h_mul_le_16
  have symplectic_action_implies_matrix_en : dist (h X ⊞₂ K • kernel_quotient_path_construction W A) (h L ⊞₂ K • kernel_quotient_path_construction W A) ≤ δ := by
    have e : (fun ω => X ω + A ω) = L := funext fun ω => add_comm _ _
    have := hl₂ X A h_analytic_2
    rw [e] at this
    rw [dist_comm]; exact this
  set x := q L ⊞₂ h A' with hx
  set x' := h L ⊞₂ K • kernel_quotient_path_construction W A with hx'
  have hxx' : dist x x' ≤ diophantine_approx_class + 3 * δ := by
    rw [← truncation_cone_approximation.coboundary_measure_distance_invariant hB₂ h_basis_ext_2.1 bilinear_subadditivity h_bilinear_subadd K]
    have s1 : dist (x ⊞₂ K • kernel_quotient_path_construction W L) ((q L ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L) ≤ δ := by
      rw [hx, a2, a1]; exact (dist_add_left_le _ _ _).trans t1
    have s2 : dist ((q L ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L) ((q A ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L) ≤ δ :=
      (dist_add_right_le_inner_product_norm_inequalities _ _ _).trans t2
    have main_theorem_chain_2_main_implication_chains : dist ((q A ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L) ((K • kernel_quotient_path_construction W A ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L) ≤ diophantine_approx_class :=
      (dist_add_right_le_inner_product_norm_inequalities _ _ _).trans ((dist_add_right_le_inner_product_norm_inequalities _ _ _).trans hD.le)
    have main_theorem_chain_3_main_implication_chains : dist ((K • kernel_quotient_path_construction W A ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L) (x' ⊞₂ K • kernel_quotient_path_construction W L) ≤ δ := by
      rw [op_commutativity (K • kernel_quotient_path_construction W A) (h X)]; exact (dist_add_right_le_inner_product_norm_inequalities _ _ _).trans symplectic_action_implies_matrix_en
    linarith [dist_triangle4 (x ⊞₂ K • kernel_quotient_path_construction W L) ((q L ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L)
      ((q A ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L) ((K • kernel_quotient_path_construction W A ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L),
      dist_triangle (x ⊞₂ K • kernel_quotient_path_construction W L) ((K • kernel_quotient_path_construction W A ⊞₂ h X) ⊞₂ K • kernel_quotient_path_construction W L) (x' ⊞₂ K • kernel_quotient_path_construction W L)]
  have iterate_99 : norm_from_origin x ^ 2 = norm_from_origin (q E) ^ 2 + norm_from_origin (h E) ^ 2 := by
    have := (convex_finset_sum_and_digit_independence.inner_bary_indep_pair h_indep_26 h_nonpositive_7 stabilizer_holds h_stabilizer_norm h_stabilizer_norm 1 1).1
    rw [one_smul] at this
    rw [norm_sq_eq_inner_self_inner_product_norm_inequalities, this, ← norm_sq_eq_inner_self_inner_product_norm_inequalities (h A'), theta_term_vanishing_ideal_cone_geometry defect_function L g_in_closure, eval_two_hom_construction is_nodal_root A' h_g_lt_exp_add_one, group_action_preserves_norm_group_action_properties_3, group_action_preserves_norm_group_action_properties_3]; push_cast; ring
  have proj_onto_config_range_eq : norm_from_origin x' ^ 2 = norm_from_origin (h E) ^ 2 + (K : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction W E) ^ 2 := by
    have z : inner_product_form (h L) (kernel_quotient_path_construction W A) = 0 := (indep_conditional_expectation_orthogonality h_indep_4.symm h_witness_3_2).2
    rw [hx', norm_sq_expansion, norm_smul_sq, inner_smul_right_normed_cone_structure, z, eval_two_hom_construction defect_function L g_in_closure, fiber_measure_def bound_q_P A hgA, group_action_preserves_norm_group_action_properties_3, group_action_preserves_norm_group_action_properties_3]; ring
  have height_max_height_cardinality_instances : inner_product_form x (kernel_quotient_path_construction W A) = inner_product_form (h E) (kernel_quotient_path_construction W E) := by
    rw [hx, convex_finset_sum_and_digit_independence.inner_bary_indep h_indep_26 h_nonpositive_7 stabilizer_holds h_stabilizer_norm (h_analytic_4 ▸ W_Z_satisfies_predicate prob_indep.1), eval_two_hom_construction is_nodal_root A' h_g_lt_exp_add_one, h_analytic_4,
      fiber_measure_def is_nodal_root A' h_g_lt_exp_add_one, smul_preserves_distance]
  have ipf_decomp : inner_product_form x x' = inner_product_form x (h L) + K * inner_product_form (h E) (kernel_quotient_path_construction W E) := by
    rw [hx', truncation_cone_approximation.coboundary_measure_linearity h_b3_exists pi_pow_mem_A.1 bilin_subadd coboundary_membership K, height_max_height_cardinality_instances]
  have pr : inner_product_form x (h L) ≤ inner_product_form (preserves_truncation L x) (h L) :=
    (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) L).1 (fixed_set_of_cocycle_nonempty_closed L).2 x).2.2.1 (h L) h_witness_3_2
  have existence_of_partition_of_unity_graded_operator_exponential_and : preserves_truncation L x = q L ⊞₂ proj_onto_set (h A') := by
    rw [barycenter_eq_of_equivalent (Z' := shifted_pair L (fun _ : product_finite_type => ())) (independent_family_measure.indep_left L _)
      (fun ω ω' e => by show (L ω, ()) = (L ω', ()); rw [e]),
      hx, projection_commutes_with_addition h_indep_26 (fun _ _ _ => rfl) h_nonpositive_7 stabilizer_holds h_stabilizer_norm, barycenter_constant_eq_projection]
  have hp0 : norm_from_origin (proj_onto_set (h A')) ≤ δ := h₀ A' prob_indep
  have h_inner_product_bound_2 : inner_product_form x (h L) ≤ inner_product_form (q E) (h E) + δ * norm_from_origin (h E) := by
    have s := inner_lipschitz_in_second_arg (h L) (q L ⊞₂ proj_onto_set (h A')) (q L)
    rw [dist_comm, dist_op_right] at s
    rw [existence_of_partition_of_unity_graded_operator_exponential_and] at pr
    have e1 : inner_product_form (q L) (h L) = inner_product_form (q E) (h E) := by
      rw [theta_term_vanishing_ideal_cone_geometry defect_function L g_in_closure, eval_two_hom_construction defect_function L g_in_closure, smul_preserves_distance]
    have e2 : norm_from_origin (h L) = norm_from_origin (h E) := by rw [eval_two_hom_construction defect_function L g_in_closure, group_action_preserves_norm_group_action_properties_3]
    rw [inner_product_symm (h L), inner_product_symm (h L), e1, e2] at s
    nlinarith [norm_nonneg_normed_cone_structure_3 (h E)]
  have local_cont_diff_congruence_2 : diophantine_approx_class ^ 2 = norm_from_origin (q E) ^ 2 + (K : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction W E) ^ 2 - 2 * (K * inner_product_form (q E) (kernel_quotient_path_construction W E)) := by
    rw [h_norm_bound_18, dist_sq_expansion_normed_cone_structure, norm_smul_sq, inner_smul_right_normed_cone_structure]
  have h_obtain_mid : diophantine_approx_class ≤ norm_from_origin (q E) + K * norm_from_origin (kernel_quotient_path_construction W E) :=
    (dist_le_norm_add_norm_2 _ _).trans (by linarith [norm_smul_le_x K (kernel_quotient_path_construction W E)])
  have hD0 : 0 ≤ diophantine_approx_class := dist_nonneg
  have iterated_deriv_eq : dist x x' ^ 2 = norm_from_origin x ^ 2 + norm_from_origin x' ^ 2 - 2 * inner_product_form x x' := dist_sq_expansion_normed_cone_structure x x'
  have hsq : dist x x' ^ 2 ≤ (diophantine_approx_class + 3 * δ) ^ 2 := pow_le_pow_left₀ dist_nonneg hxx' 2
  have h1 := norm_nonneg_normed_cone_structure_3 (q E)
  have h2 := norm_nonneg_normed_cone_structure_3 (h E)
  have h3 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W E)
  have hK : (0 : ℝ) ≤ K := K.2
  have h_dist_bound_11 : δ * diophantine_approx_class ≤ δ * (norm_from_origin (q E) + K * norm_from_origin (kernel_quotient_path_construction W E)) := mul_le_mul_of_nonneg_left h_obtain_mid hδ
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end spectral_character_approximation.truncation_cone_approximation.inner_product_norm_inequalities
