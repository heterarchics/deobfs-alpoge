module
public import Proofs.zeta_frobenius_convergence
public import Proofs.independent_subobject_families
import Proofs.nnreal_smul_tendsto

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations approximation_step_and_fiber_data
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → weight_support_and_adic_conditions M) (s : OnePoint K)

omit [Infinite K] in
private theorem prime_pow_nonneg (f : ℕ) : (0 : ℝ) < ((p : ℝ≥0) ^ f : ℝ≥0) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 (q_power_nonzero_monotone_retraction_generator_3 p f))

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] in
private theorem prime_power_double_smul_decomposition (f : ℕ) (x : weight_support_and_adic_conditions M) :
    (p : ℝ≥0) ^ (f + f) • x = ((p ^ f : ℕ) : ℝ≥0) • ((p : ℝ≥0) ^ f • x) := by
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem valuation_monotone_under_morphism {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (s') :
    norm_from_origin (limit_of_frobenius_twists p N z s) ≤ norm_from_origin (limit_of_frobenius_twists p N (fun v => d.to_module_map (z v)) s') := by
  have key : ∀ f, norm_from_origin (limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z v)) s) ≤
      norm_from_origin (limit_of_frobenius_twists p N (fun v => d.to_module_map (approximation_step_frobenius_approximation_convergence p f (z v))) s') := by
    intro f
    obtain ⟨D, hD⟩ := fiber_data_exists_scaled p N f z
    obtain ⟨D', hD'⟩ := existence_of_D_for_scaled_family p N f (y := fun v => d.to_module_map (approximation_step_frobenius_approximation_convergence p f (z v))) fun v _ =>
      ⟨p ^ f * f, by rw [← d.equivariant_map_smul]; exact approximation_step_and_fiber_data.shift_preserves_scale_bound d (approximation_step_satisfies_condition p f (z v))⟩
    have h := eval_norm_inequality d D D' (hD'.g.trans hD.g.symm)
        (fun v => by rw [hD'.z, hD.z, d.equivariant_map_smul])
      _ _ (one_point_coord_nonzero (tensor_decomposition_full p f s)) (one_point_coord_nonzero (tensor_decomposition_full p f s'))
    rw [hD.fib, hD'.fib, norm_smul_nnreal, norm_smul_nnreal] at h
    exact le_of_mul_le_mul_left h (prime_pow_nonneg p f)
  have cn : Continuous (norm_from_origin : weight_support_and_adic_conditions M → ℝ) := continuous_id.dist continuous_const
  have h_char_coeff : Continuous (norm_from_origin : weight_support_and_adic_conditions M' → ℝ) := continuous_id.dist continuous_const
  have lo := (cn.tendsto _).comp (fiber_limit_scaled p N z s)
  have hi := (h_char_coeff.tendsto _).comp (limit_of p N (y := fun f v => d.to_module_map (approximation_step_frobenius_approximation_convergence p f (z v)))
    (fun v _ => (d.determinant_lipschitz_one.continuous.tendsto _).comp (lift_tendsto_identity p (z v))) s')
  exact le_of_tendsto_of_tendsto' lo hi key

theorem closeness_preserved_under_frobenius_sum {n n' : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (limit_of_frobenius_twists p N z s) := fun a =>
  step_preserved_under p N (𝒟 := {S | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S}) hn.sublattice_structure.2.1 hn.sublattice_structure.1
    hn.sublattice_structure.2.2.2.2 (fun D hD q hq b =>
        preserved_under_equiv_matrix_step_filtration_foundations n n' hn D (fun v => hD v) q hq b) hk s a

omit [Infinite K] in
private theorem step_of_monotone_comp {φ : ℝ → ℝ} (h : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ) (x : weight_support_and_adic_conditions M) {a c : ℝ}
    (hc : ∀ b, a ≤ φ b ↔ c ≤ b) :
    (step_function_structure_entropy_decomposition_determinant.comp φ h x).step a = x.step c := by
  rw [step_function_structure_entropy_decomposition_determinant.comp_step_formula]
  exact le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb))
      (le_iSup₂_of_le c ((hc c).2 le_rfl) le_rfl)

private theorem neg_neg_monotone {φ : ℝ → ℝ} (h : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a => -φ (-a) :=
  ⟨fun _ _ hab => neg_le_neg (h.mono (neg_le_neg hab)), h.exists_critical_growth_constant.imp fun _ hC a =>
      by simpa using hC (-a)⟩

private theorem floor_monotone_x : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a : ℝ => ((⌊a⌋ : ℤ) : ℝ) :=
  ⟨fun _ _ h => Int.cast_le.2 (Int.floor_mono h), 1, fun a => abs_le.2
    ⟨by linarith [Int.lt_floor_add_one a, neg_abs_le a], by linarith [Int.floor_le a, le_abs_self a]⟩⟩

private theorem nonneg_mul_monotone (t : ℝ≥0) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) t.2⟩

private theorem clamp_is_l1_map (A : ℝ≥0) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a => max (-(A : ℝ)) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

omit [Infinite K] in
private theorem step_one_eq_floor_comp (x : weight_support_and_adic_conditions M) : x.quantize_step 1 0 one_pos = step_function_structure_entropy_decomposition_determinant.comp _ floor_monotone_x x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_of_monotone_comp _ x fun b => Int.ceil_le.symm.trans Int.le_floor]
    simp)

omit [CharP K p] [PerfectRing K p] in
private theorem prime_pow_double_div_mul (f : ℕ) (x : ℝ≥0) :
    (p : ℝ≥0) ^ (f + f) * (x / (p : ℝ≥0) ^ f) = x * (p : ℝ≥0) ^ f := by
  have := q_power_nonzero_monotone_retraction_generator_3 p f
  rw [pow_add]
  field_simp

private theorem sum_with_scaled_n_decomp {n n' : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • approximation_step_frobenius_approximation_convergence p f n) s =
      limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • approximation_step_frobenius_approximation_convergence p f n := by
  have l₁ := nonneg_mul_monotone ((p : ℝ≥0) ^ f)
  have l₂ := clamp_is_l1_map ((p ^ f * f : ℕ) : ℝ≥0)
  have e : (p : ℝ≥0) ^ f • approximation_step_frobenius_approximation_convergence p f n = step_function_structure_entropy_decomposition_determinant.comp _ floor_monotone_x (step_function_structure_entropy_decomposition_determinant.comp _ l₂ (step_function_structure_entropy_decomposition_determinant.comp _ l₁ n)) := by
    rw [scaling_commutation, trunc_id_of_bounded, step_one_eq_floor_comp, step_function_structure_entropy_decomposition_determinant.comp_clamp_eq _ l₂, step_function_structure_entropy_decomposition_determinant.scalar_mult_as_composition _ l₁]
  have o₁ := hn.comp _ l₁ (neg_neg_monotone l₁)
  have o₂ := o₁.comp _ l₂ (neg_neg_monotone l₂)
  have top_relation := o₂.comp _ floor_monotone_x (neg_neg_monotone floor_monotone_x)
  rw [← e] at top_relation
  let c : pair_with_step_bound M := ⟨_, _, p ^ f * f, top_relation, approximation_step_satisfies_condition p f n⟩
  have sub : ∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S := fun S hS => by
    show step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level ((p : ℝ≥0) ^ f • approximation_step_frobenius_approximation_convergence p f n) _ S
    rw [e]
    exact o₂.invariant_under_reparametrization _ _ (neg_neg_monotone floor_monotone_x)
      (o₁.invariant_under_reparametrization _ _ (neg_neg_monotone l₂) (hn.invariant_under_reparametrization _ _ (neg_neg_monotone l₁) hS))
  have val_D_L : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (approximation_step_frobenius_approximation_convergence p f (z v)) := fun v boolean_component_weight a =>
    step_preserved_under_approximation p (𝒟 := {S | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S}) top_relation.sublattice_structure.2.1
        top_relation.sublattice_structure.1
      (fun b => sub _ (hk v boolean_component_weight b)) f a
  have eval_mv_poly_map : ∀ v, (p : ℝ≥0) ^ (f + f) • (approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • approximation_step_frobenius_approximation_convergence p f n) =
      (p : ℝ≥0) ^ (f + f) • approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂ (m v : ℝ≥0) • c.z := fun v => by
    show _ = _ ⊞₂ (m v : ℝ≥0) • ((p : ℝ≥0) ^ f • approximation_step_frobenius_approximation_convergence p f n)
    rw [smul_dist_add, smul_smul, smul_smul, prime_pow_double_div_mul]
  obtain ⟨D, hD⟩ := existence_of_D_for_scaled_family p N (f + f) (y := fun v => approximation_step_frobenius_approximation_convergence p f (z v)) fun v _ =>
    ⟨_, by rw [prime_power_double_smul_decomposition]; exact (approximation_step_satisfies_condition p f (z v)).smul _⟩
  obtain ⟨D', hD'⟩ := existence_of_D_for_scaled_family p N (f + f)
    (y := fun v => approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • approximation_step_frobenius_approximation_convergence p f n) fun v _ =>
    ⟨_, by rw [eval_mv_poly_map, prime_power_double_smul_decomposition]; exact ((approximation_step_satisfies_condition p f (z v)).smul
        _).box ((approximation_step_satisfies_condition p f n).smul _)⟩
  have box := eval_adds_linear_combination c D D' (hD'.g.trans hD.g.symm)
    (fun v => by rw [hD.z v]; exact c.top_relation.mirror_smul_x (val_D_L _ (enumeration_mem_approximation_step_and_fiber_data N v)) _)
    (fun v => m (slope_at_prime N v)) (fun v => by rw [hD'.z v, hD.z v]; exact eval_mv_poly_map _) _
        (one_point_coord_nonzero (tensor_decomposition_full p (f + f) s))
  rw [hD'.fib, hD.fib] at box
  refine nnreal_smul_cancel (q_power_nonzero_monotone_retraction_generator_3 p (f + f)) ?_
  rw [box, smul_dist_add]
  congr 1
  have hs : ∑ v, ((m (slope_at_prime N v) : ℕ) : ℝ≥0) = ∑ w ∈ N, (m w : ℝ≥0) := sum_over_onepoint_restriction N fun w =>
      (m w : ℝ≥0)
  show _ • ((p : ℝ≥0) ^ f • approximation_step_frobenius_approximation_convergence p f n) = _
  rw [smul_smul, smul_smul, Nat.cast_sum, hs, ← Finset.sum_div, prime_pow_double_div_mul]

theorem sum_add_smul_eq {n n' : weight_support_and_adic_conditions M} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    limit_of_frobenius_twists p N (fun v => z v ⊞₂ a v • n) s = limit_of_frobenius_twists p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have lhs := limit_of p N (y := fun f v => approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂
      (⌊(a v : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0) • approximation_step_frobenius_approximation_convergence p f n) (fun v _ => approximation_step_and_fiber_data.tendsto_add_seq
    (lift_tendsto_identity p (z v)) (approximation_step_and_fiber_data.tendsto_nnreal_smul (floor_div_p_pow_tendsto p (a v)) (lift_tendsto_identity p n))) s
  have rhs := approximation_step_and_fiber_data.tendsto_add_seq (fiber_limit_scaled p N z s) (approximation_step_and_fiber_data.tendsto_nnreal_smul
    (tendsto_finsetSum N fun v _ => floor_div_p_pow_tendsto p (a v)) (lift_tendsto_identity p n))
  exact tendsto_nhds_unique lhs (rhs.congr fun f =>
    (sum_with_scaled_n_decomp p N z s hn hk f fun v => ⌊(a v : ℝ) * p ^ f⌋₊).symm)

private theorem step_membership_preserved_by_fiber_construction {𝒱 : Set (matrix_over_unit M)} {y : OnePoint K → weight_support_and_adic_conditions M}
    (hy : ∀ v ∈ N, ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒱 Unit ((y v).step a)) {f : ℕ} {D : matrix_step_function_data_structure M N.card}
        (hD : fiber_data_structure p N f (fun v => approximation_step_frobenius_approximation_convergence p f (y v)) D) (v : Fin N.card) (a : ℝ) :
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒱 Unit ((D.z v).step a) := by
  rw [hD.z v, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (q_power_nonzero_monotone_retraction_generator_3 p f)]
  exact step_preserved_under_approximation p (𝒟 := {S | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒱 Unit S}) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top Unit) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit)
    (hy _ (enumeration_mem_approximation_step_and_fiber_data N v)) f _

theorem indep_sum_additivity {𝒰 𝒰' : Set (matrix_over_unit M)} (h : Indep 𝒰 𝒰')
    (hz : ∀ v ∈ N, ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' Unit ((z' v).step a)) :
    limit_of_frobenius_twists p N (fun v => z v ⊞₂ z' v) s = limit_of_frobenius_twists p N z s ⊞₂ limit_of_frobenius_twists p N z' s := by
  have key : ∀ f, limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂ approximation_step_frobenius_approximation_convergence p f (z' v)) s =
      limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z v)) s ⊞₂ limit_of_frobenius_twists p N (fun v => approximation_step_frobenius_approximation_convergence p f (z' v)) s := by
    intro f
    obtain ⟨E, hE⟩ := fiber_data_exists_scaled p N f z
    obtain ⟨E', h_k_exists_2⟩ := fiber_data_exists_scaled p N f z'
    obtain ⟨E'', h_inclusion_matrix⟩ := existence_of_D_for_scaled_family p N f
        (y := fun v => approximation_step_frobenius_approximation_convergence p f (z v) ⊞₂ approximation_step_frobenius_approximation_convergence p f (z' v)) fun v _ =>
      ⟨_, by rw [smul_dist_add]; exact (approximation_step_satisfies_condition p f (z v)).box (approximation_step_satisfies_condition p f (z' v))⟩
    have sum := matrix_step_filtration_foundations.add h E E' E'' (step_membership_preserved_by_fiber_construction p N hz hE) (step_membership_preserved_by_fiber_construction p N hz' h_k_exists_2)
      ⟨h_k_exists_2.g.trans hE.g.symm, h_inclusion_matrix.g.trans hE.g.symm⟩
          (fun v => by rw [h_inclusion_matrix.z, hE.z, h_k_exists_2.z, smul_dist_add])
      _ (one_point_coord_nonzero (tensor_decomposition_full p f s))
    rw [h_inclusion_matrix.fib, hE.fib, h_k_exists_2.fib, ← smul_dist_add] at sum
    exact nnreal_smul_cancel (q_power_nonzero_monotone_retraction_generator_3 p f) sum
  exact tendsto_nhds_unique (limit_of p N
      (fun v _ => approximation_step_and_fiber_data.tendsto_add_seq (lift_tendsto_identity p (z v))
      (lift_tendsto_identity p (z' v))) s)
    ((approximation_step_and_fiber_data.tendsto_add_seq (fiber_limit_scaled p N z s) (fiber_limit_scaled p N z' s)).congr
        fun f => (key f).symm)

end entropy_decomposition_determinant.probabilistic_independence_bounds
