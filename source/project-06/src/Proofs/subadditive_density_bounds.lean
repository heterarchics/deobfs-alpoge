module

public import Proofs.adelic_step_limit

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open adelic_structure
variable {A : adelic_structure} {σ : divergence_data} {d : entropy_structure A} (R : (filtration_matroid d σ).Real)
  {𝔏 : Type} [valued_complete_lattice 𝔏] (𝔘 : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendsto_discrepancy_inf_depth (hl : tendsto_cubic_bound σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.finite_step_range_condition (y J) ∧ A.finite_step_range_condition (z J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y J) (r' J) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.cross_entropy_sum (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam y) ((eval_sparse_power_series R 𝔘).scale_selection (ξ • mk_word 𝔘 lam z)))) := by
  obtain ⟨l, main_construction_nontrivial, hU, hb⟩ := hyperfilter_extension_nonempty (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have atom_2 : R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U l) = (ξ • mk_word 𝔘 lam z).step_mean := hU ▸ (eval_sparse_power_series R 𝔘).inverse_of_embedding_continuous_lub_embedding _
  have hz : A.cubic_dominated lam c z := bounded_sequence_has_property_A fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (corrected_sum_tendsto_target_lattice_data_construction_2 R 𝔘 hl main_construction_nontrivial (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [atom_2, hU]; exact (eval_sparse_power_series R 𝔘).via_negation _) (atom_2 ▸ log_scaled_convergence 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), entropy_structure.cross_entropy_sum]

theorem supermodularity_step_sum_inequality {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.sub_module_closure_inductive S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z)
    (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y r) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.entropy_with_trivial_index S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.entropy_with_trivial_index S₀ t (z.step i) -
        d.joint_deficiency y z - 24 * entropy_bound_m r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.entropy_with_trivial_index S₀ t ((y ⊞₂ z).step i) := by
  have merge := d.gray_code_list one_pos (Nat.one_le_cast.2 hr) successor_x cubic_polynomial_log_height_main_inequality (bounded_iff.2 hy) (bounded_iff.2 hz)
    (fun U => d.entropy_with_trivial_index S₀ t U + d.deg U) (by rw [d.height_bottom_zero_height_and_prime_bounds_2 h₀, d.degree_bot_eq_zero_height_and_prime_bounds_2, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.height_submodularity h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [entropy_structure.D, hw.integral_discretization _ d.degree_bot_eq_zero_height_and_prime_bounds_2 d.degree_top_eq_zero_height_and_prime_bounds_2]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [entropy_structure.joint_deficiency, D hy, D hz, D (hy.bounded_additivity_bounded_step_function_properties hz), entropy_bound_m, Nat.cast_add, ← two_mul]
  linarith

theorem subadditive_upper_bound_at_atom (hl : tendsto_cubic_bound σ lam) (hc : 1 ≤ c) (hy : A.cubic_dominated lam c y) (hz : A.cubic_dominated lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.joint_deficiency (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ upper_range_set R) (h0 : R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 n.pt.1 = 0) :
    (eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam y) n + (eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam z) n - κ ≤
      (eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam y ⊞₂ mk_word 𝔘 lam z) n := by
  obtain ⟨l, main_construction_nontrivial, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.cubic_dominated lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.entropy_with_trivial_index (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using corrected_sum_with_explicit_coefficient R 𝔘 hl main_construction_nontrivial
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (divergence_data.cubic_dominated_by_u_cubic_dominated_bounds.add l.rank (divergence_data.cubic_dominated_by_u_cubic_dominated_bounds.qexpansion_smul hl.le c)).bounded_ratio_tends_to_zero (C := 96 * c) ?_
    filter_upwards [hl.ne_zero_of_equiv] with J left_kernel_of_one_minus_eps
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero left_kernel_of_one_minus_eps))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), entropy_bound_m, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← limit_preserves_binary_op 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.ne_zero_of_equiv, main_construction_nontrivial.eventually_full_submodule, σ.n_eventually_positive] with J hκ left_kernel_of_one_minus_eps top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := supermodularity_step_sum_inequality (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero left_kernel_of_one_minus_eps)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * entropy_bound_m (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [entropy_bound_m, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem subadditive_upper_bound_at_basis (hl : tendsto_cubic_bound σ lam) (hy : A.cubic_dominated lam c y) (hz : A.cubic_dominated lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.joint_deficiency (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (eval_sparse_power_series R 𝔘).B) (h0 : (eval_sparse_power_series R 𝔘).atom_2 n = 0) :
    (eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam y) n + (eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam z) n - κ ≤
      (eval_sparse_power_series R 𝔘).b (mk_word 𝔘 lam y ⊞₂ mk_word 𝔘 lam z) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (zero_level_preserved_in_closure R hn h0)
  have cont : ∀ w, Tendsto (fun i => (eval_sparse_power_series R 𝔘).b w (a i)) atTop (𝓝 ((eval_sparse_power_series R 𝔘).b w n)) := fun w => by
    have of_target := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * poly_resultant w)
    rw [mul_zero] at of_target
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (eval_sparse_power_series R 𝔘).b_lipschitz_in_n_continuous_lub_embedding_2 w (ha i).2 h0) of_target)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => subadditive_upper_bound_at_atom R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.weight_dominate (Nat.le_add_right c 1)) (hz.weight_dominate (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end lattice_data
end entropy_decomposition_determinant
