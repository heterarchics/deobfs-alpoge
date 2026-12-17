module
public import Proofs.lipschitz_extension_valuation

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace gl_twist_ring_hom_communication
open valued_lattice
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M N : finite_strict_complete_distance.{0} K}

section Hom
variable (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A)
include hφ

theorem at_commutes_with_ring_hom (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.hom_app_unit φ hφ _

theorem approximation_preserved_under_field_map {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : witt_congruence_pair Λ x f 𝔟 ε) :
    witt_congruence_pair Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε := by
  refine ⟨(𝔟.hom_preserves_invariants φ hφ).2.1.2 h.1, fun s => ?_⟩
  rw [at_commutes_with_ring_hom φ hφ]
  exact (sub_map_inequality (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)

theorem eval_commutes_with_hom (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).normalized_birkhoff_sum Λ f s (finite_strict_complete_distance.lift_filter_from_submodule φ hφ z) = 𝔟.normalized_birkhoff_sum Λ f s z := by
  have e : Λ.Q f • finite_strict_complete_distance.lift_filter_from_submodule φ hφ z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (Λ.Q f • z) := (step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ _ _).symm
  simp only [integral_element_structure.normalized_birkhoff_sum, e]
  rw [integral_element_structure.beta_homomorphism_invariance (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero) 𝔟 φ hφ]
end Hom

section term_pvjedg
variable [DecidableEq K]

theorem one_point_map_commutes_with_gl_action (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s :=
  OnePoint.map_smul ψ γ s

def twisted_gl_map (Λ : chain_threshold_structure K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

omit [DecidableEq K] in
private theorem frobenius_map_formula (f : ℕ) (s : OnePoint K) :
    Λ.factorization_exponent_stability_result f s = OnePoint.map (((Λ.φ.symm : K →+* K) ^ f : K →+* K)) s := by
  rw [chain_threshold_structure.factorization_exponent_stability_result, RingHom.coe_pow]; rfl

theorem frobenius_commutes_with_gl_action (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.factorization_exponent_stability_result f (γ • s) = twisted_gl_map Λ f γ • Λ.factorization_exponent_stability_result f s := by
  rw [frobenius_map_formula, frobenius_map_formula]
  exact OnePoint.map_smul _ γ s

theorem twisted_basis_at_commutes_with_gl (γ : GL (Fin 2) K) (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) :
    (𝔟.gamma_order_equiv (twisted_gl_map Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := homogeneous_in_weights (twisted_gl_map Λ f γ) (Λ.factorization_exponent_stability_result f s)
  simp only [integral_element_structure.at]
  rw [integral_element_structure.gl_action_on, e, integral_element_structure.smul_eq_filtration_winding_number_lattice _ _ hc, frobenius_commutes_with_gl_action]

theorem approximation_under_gl_twist (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ}
    (h : witt_congruence_pair Λ x f 𝔟 ε) : witt_congruence_pair Λ (fun s => x (γ • s)) f (𝔟.gamma_order_equiv (twisted_gl_map Λ f γ)) ε :=
  ⟨(𝔟.basis_transform_preserves_invariants _).2.1.2 h.1, fun s => by rw [twisted_basis_at_commutes_with_gl]; exact h.2 _⟩

omit [DecidableEq K] in
theorem orthogonal_vector_is_scalar_multiple {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (scaled_y0 s).1 + r 1 * (scaled_y0 s).2 = 0) :
    ∃ a : K, r = a • one_point_matrix_matrix_step_filtration_foundations s 0 := by
  induction s using OnePoint.rec
  · refine ⟨r 1, funext fun i => ?_⟩
    simp [scaled_y0] at h
    fin_cases i <;> simp [one_point_matrix_matrix_step_filtration_foundations, h]
  · refine ⟨r 0, funext fun i => ?_⟩
    simp [scaled_y0] at h
    fin_cases i <;> simp [one_point_matrix_matrix_step_filtration_foundations]
    linear_combination h

theorem twisted_basis_eval_commutes_with_gl (γ : GL (Fin 2) K) (𝔟 : integral_element_structure M) (s : OnePoint K) (z : M.F) :
    (𝔟.gamma_order_equiv γ).derivation_image (one_point_matrix_matrix_step_filtration_foundations s) z = 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations (γ • s)) z := by
  obtain ⟨c, -, e⟩ := homogeneous_in_weights γ s
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  have z₀ := (one_point_orthogonality_iff_eq (γ • s) (γ • s)).2 rfl
  have hn : ∀ t : OnePoint K, (one_point_matrix_matrix_step_filtration_foundations t).det ≠ 0 := fun t => by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_3]
  obtain ⟨a, ha⟩ := orthogonal_vector_is_scalar_multiple (r := (one_point_matrix_matrix_step_filtration_foundations (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination one_point_matrix_matrix_step_filtration_foundations (γ • s) 0 0 * e.1 + one_point_matrix_matrix_step_filtration_foundations (γ • s) 0 1 * e.2 + c * z₀)
  have hd : (one_point_matrix_matrix_step_filtration_foundations (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul, one_point_matrix_det_one_matrix_step_filtration_foundations_3, one_mul]; exact γ.det_ne_zero
  rw [← integral_element_structure.beta_invariant_under_column_scaling (hn s) _ hd ha, integral_element_structure.gamma_equiv_transform (hn _)]

theorem frobenius_twisted_eval_commutes_with_gl (γ : GL (Fin 2) K) (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.gamma_order_equiv (twisted_gl_map Λ f γ)).normalized_birkhoff_sum Λ f s z = 𝔟.normalized_birkhoff_sum Λ f (γ • s) z := by
  simp only [integral_element_structure.normalized_birkhoff_sum]
  rw [twisted_basis_eval_commutes_with_gl, frobenius_commutes_with_gl_action]
end term_pvjedg

theorem pull_at_succ_eq_at_up (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  simp only [integral_element_structure.at]
  rw [integral_element_structure.pull_map_point _ _ _ (one_point_coord_nonzero _), ← chain_threshold_structure.up_one_decomposition, chain_threshold_structure.down_commutes_with_up]

theorem at_succ_eq_at_shift (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.factorization_exponent_stability_result 1 s) := by
  rcases s with _ | a <;> rfl

theorem equivalence_preserved_under_extension {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : witt_congruence_pair Λ x f 𝔟 ε) :
    witt_congruence_pair Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_scales_by_q Λ).2.1.2 h.1, fun s => by rw [pull_at_succ_eq_at_up]; exact h.2 _⟩

theorem approx_shift_preserves {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : witt_congruence_pair Λ x f 𝔟 ε) :
    witt_congruence_pair Λ (fun s => x (Λ.factorization_exponent_stability_result 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => by rw [at_succ_eq_at_shift]; exact h.2 _⟩

theorem pull_invariant (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).normalized_birkhoff_sum Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.normalized_birkhoff_sum Λ f (Λ.up 1 s) z := by
  simp only [integral_element_structure.normalized_birkhoff_sum]
  rw [smul_comm (Λ.Q f) (Λ.q : ℝ≥0) z, integral_element_structure.beta_pull_scaling, ← chain_threshold_structure.down_commutes_with_up, mul_div_assoc]

theorem q_div_Q_succ (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  simp only [chain_threshold_structure.Q, pow_succ, Nat.cast_mul, Nat.cast_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  field_simp

theorem norm_le_of_approx_bound {x : transfer_structure_embedding_tower_proportionality Λ M} {y : transfer_structure_embedding_tower_proportionality Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, witt_congruence_pair Λ x.1 f 𝔟 ε → ∃ g 𝔠, witt_congruence_pair Λ y.1 g 𝔠 ε ∧ a * (𝔠.digit_weighted_with_piecewise_gamma / Λ.Q g) ≤ b * (𝔟.digit_weighted_with_piecewise_gamma / Λ.Q f)) :
    a * y.digit_weighted_with_piecewise_gamma ≤ b * x.digit_weighted_with_piecewise_gamma := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  unfold transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun ε hε => le_iSup₂_of_le ε hε ?_
  simp only [ENNReal.mul_iInf_of_ne hb' (ENNReal.natCast_ne_top b)]
  refine le_iInf fun f => le_iInf fun 𝔟 => le_iInf fun hx => ?_
  obtain ⟨g, 𝔠, hy, hle⟩ := h ε f 𝔟 hx
  refine (mul_le_mul' le_rfl ((iInf₂_le g 𝔠).trans (iInf_le _ hy))).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

theorem minpoly_degree_le_dim {x : transfer_structure_embedding_tower_proportionality Λ M} {y : transfer_structure_embedding_tower_proportionality Λ N}
    (h : ∀ ε f 𝔟, witt_congruence_pair Λ x.1 f 𝔟 ε → ∃ 𝔠, witt_congruence_pair Λ y.1 f 𝔠 ε ∧ 𝔠.digit_weighted_with_piecewise_gamma ≤ 𝔟.digit_weighted_with_piecewise_gamma) : y.digit_weighted_with_piecewise_gamma ≤ x.digit_weighted_with_piecewise_gamma := by
  simpa using norm_le_of_approx_bound (a := 1) (b := 1) one_ne_zero one_ne_zero fun ε f 𝔟 hx =>
    let ⟨𝔠, hy, hle⟩ := h ε f 𝔟 hx
    ⟨f, 𝔠, hy, by simpa using div_le_div_of_nonneg_right hle (Λ.Q f).2⟩

variable [Infinite K]

theorem cost_le_of_generated_le {c c' : transfer_structure_embedding_tower_proportionality Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(D1_lt_d x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(D1_lt_d x y))
    (h : ∀ f 𝔟 h, c (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) ≤ c' (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h)) (x : transfer_structure_embedding_tower_proportionality Λ M) : c x ≤ c' x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB : 0 < A + A' + 1 := by positivity
  obtain ⟨f, 𝔞, -, ha, -, hx, -⟩ := transfer_structure_embedding_tower_proportionality.common_generator_approximation x x (pow_pos (div_pos hε hB) 2)
  have hr := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (div_pos hε hB).le)
  have h₂ := hc' (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔞 ha) x
  rw [dist_comm_modular_lattice_metric_3] at h₂
  have h₄ : (A + A') * (ε / (A + A' + 1)) ≤ ε := by
    rw [mul_div_assoc']; exact (div_le_iff₀ hB).2 (by nlinarith)
  nlinarith [hc x (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔞 ha), h f 𝔞 ha, mul_le_mul_of_nonneg_left hr hA,
    mul_le_mul_of_nonneg_left hr hA']

theorem monotone_val_preserves_weight {F : transfer_structure_embedding_tower_proportionality Λ M → transfer_structure_embedding_tower_proportionality Λ N} (hF : Monotone F) (boolean_component_weight : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, transfer_structure_embedding_tower_proportionality.derivation_image s' z' (F (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h)) = k * 𝔟.normalized_birkhoff_sum Λ f s z) (x : transfer_structure_embedding_tower_proportionality Λ M) :
    transfer_structure_embedding_tower_proportionality.derivation_image s' z' (F x) = k * transfer_structure_embedding_tower_proportionality.derivation_image s z x := by
  have l₁ : ∀ x y, transfer_structure_embedding_tower_proportionality.derivation_image s' z' (F x) - transfer_structure_embedding_tower_proportionality.derivation_image s' z' (F y) ≤ p_adic_norm_formula z' * √(D1_lt_d x y) := fun x y =>
    (transfer_structure_embedding_tower_proportionality.quotient_distance_bound s' z' _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_map_inequality hF boolean_component_weight x y)) (norm_nonneg_normed_cone_structure_3 _))
  have l₂ : ∀ x y : transfer_structure_embedding_tower_proportionality Λ M, k * transfer_structure_embedding_tower_proportionality.derivation_image s z x - k * transfer_structure_embedding_tower_proportionality.derivation_image s z y ≤ k * p_adic_norm_formula z * √(D1_lt_d x y) := fun x y => by
    rw [← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (transfer_structure_embedding_tower_proportionality.quotient_distance_bound s z x y) hk
  have e : ∀ f 𝔟 h, transfer_structure_embedding_tower_proportionality.derivation_image s' z' (F (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h)) = k * transfer_structure_embedding_tower_proportionality.derivation_image s z (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) := fun f 𝔟 h' => by
    rw [h, transfer_structure_embedding_tower_proportionality.evaluation_agrees_on_generators]
  have n₁ := norm_nonneg_normed_cone_structure_3 z'
  have n₂ := mul_nonneg hk (norm_nonneg_normed_cone_structure_3 z)
  exact le_antisymm (cost_le_of_generated_le n₁ n₂ l₁ l₂ (fun f 𝔟 h' => (e f 𝔟 h').le) x)
    (cost_le_of_generated_le n₂ n₁ l₂ l₁ (fun f 𝔟 h' => (e f 𝔟 h').ge) x)

section chain_transfer_class
variable (d : finite_strict_complete_distance.chain_transfer_class M N)

omit [Infinite K] in
theorem dist_diam_le_dist (A B : M.Sub Unit) : D1_lt_d (d.to_onnf_abbrev Unit A) (d.to_onnf_abbrev Unit B) ≤ D1_lt_d A B :=
  sub_map_inequality (d.to_onnf_abbrev Unit).monotone (d.length_preserved_by_graded Unit) A B

omit [Infinite K] in
private theorem lambda_injective (f : ℕ) : Function.Injective (Λ.factorization_exponent_stability_result f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

theorem approx_tendsto_zero {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (f : ℕ) :
    Tendsto (fun s => D1_lt_d ((𝔟.map_gen_x d).at Λ f s) (d.to_onnf_abbrev Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.restriction_properties d h).2.2.2.comp (lambda_injective f).tendsto_cofinite

theorem exists_approx_tendsto_zero (x : transfer_structure_embedding_tower_proportionality Λ M) :
    ∃ c : transfer_structure_embedding_tower_proportionality Λ N, Tendsto (fun s => D1_lt_d (c.1 s) (d.to_onnf_abbrev Unit (x.1 s))) cofinite (𝓝 0) := by
  refine transfer_structure_embedding_tower_proportionality.exists_lifting_for fun ε hε => ?_
  obtain ⟨f, 𝔟, hn⟩ := x.2 (ε / 2) (half_pos hε)
  refine ⟨transfer_structure_embedding_tower_proportionality.gen Λ f (𝔟.map_gen_x d) (𝔟.restriction_properties d hn.1).1, ?_⟩
  filter_upwards [(tendsto_order.1 (approx_tendsto_zero (Λ := Λ) d hn.1 f)).2 _ (half_pos hε)] with s hs
  have h₁ := dist_diam_le_dist d (𝔟.at Λ f s) (x.1 s)
  have h₂ := hn.2 s
  rw [dist_comm_modular_lattice_metric_3] at h₂
  calc D1_lt_d ((𝔟.map_gen_x d).at Λ f s) (d.to_onnf_abbrev Unit (x.1 s)) ≤ _ := edist_triangle_inequality _ (d.to_onnf_abbrev Unit (𝔟.at Λ f s)) _
    _ ≤ ε := by linarith
end chain_transfer_class

section good_hypothesis
variable {x y : transfer_structure_embedding_tower_proportionality Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le_of_tendsto_domination (hx : Tendsto (fun s => D1_lt_d (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => D1_lt_d (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  have t : Tendsto (fun s => D1_lt_d (x.1 s) (g s) + D1_lt_d (y.1 s) (g' s)) cofinite (𝓝 0) := by
    simpa using hx.add hy
  refine transfer_structure_embedding_tower_proportionality.le_of_rel_tendsto_zero (squeeze_zero (fun s => rel_nonneg_modular_lattice_metric_3 _ _) (fun s => ?_) t)
  show _ ≤ D1_lt_d (x.1 s) (g s) + D1_lt_d (y.1 s) (g' s)
  linarith [rel_triangle_ineq (x.1 s) (g s) (y.1 s), rel_triangle_ineq (g s) (g' s) (y.1 s), rel_zero_of_le (h s),
    dist_eq_rel_add (x.1 s) (g s), rel_nonneg_modular_lattice_metric_3 (g s) (x.1 s), dist_eq_rel_add (y.1 s) (g' s), rel_nonneg_modular_lattice_metric_3 (y.1 s) (g' s)]

theorem eq_of_tendsto_same_bound (hx : Tendsto (fun s => D1_lt_d (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => D1_lt_d (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  le_antisymm (le_of_tendsto_domination hx hy fun _ => le_rfl) (le_of_tendsto_domination hy hx fun _ => le_rfl)

theorem tendsto_val_eq_limit (hx : Tendsto (fun s => D1_lt_d (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r := by
  have : |val x - r| ≤ 0 := ge_of_tendsto' hx fun s => by
    rw [← transfer_structure_embedding_tower_proportionality.elem_val_eq s x, ← h s]; exact abs_val_diff_le_dist_modular_lattice_metric_3 _ _
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
end good_hypothesis

end gl_twist_ring_hom_communication
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
