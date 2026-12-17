module

public import Proofs.lipschitz_extension_lattice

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
variable (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A)
include hφ

theorem at_commutes_with_ring_hom (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.hom_map_point φ hφ _

theorem convergence_preserved_under_ring_hom {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : witt_congruence_pair Λ x f 𝔟 ε) :
    witt_congruence_pair Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.hom_preserves_invariants φ hφ).2.1.2 h.1, fun s => by
    rw [at_commutes_with_ring_hom φ hφ]
    exact (sub_map_distance_le (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩

theorem commutes_with_ring_hom_gl_twist_ring_hom_communication (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).normalized_birkhoff_sum Λ f s (finite_strict_complete_distance.cone_maps_to_cone φ hφ z) = 𝔟.normalized_birkhoff_sum Λ f s z := by
  rw [integral_element_structure.normalized_birkhoff_sum, ← finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation, integral_element_structure.eval_invariant_under_hom (by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_2]), integral_element_structure.normalized_birkhoff_sum]
end Hom

section term_gxugwy
variable [DecidableEq K]

theorem one_point_map_gl_action (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e : ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0 * ψ a + Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0 * a + γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h : γ 1 0 * a + γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl

def scale_lattice_mod_M (Λ : chain_threshold_structure K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem gl_action_gl_twist_ring_hom_communication_2 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.exists_root_extending_independent_tuple f (γ • s) = scale_lattice_mod_M Λ f γ • Λ.exists_root_extending_independent_tuple f s := by
  simpa only [chain_threshold_structure.exists_root_extending_independent_tuple, scale_lattice_mod_M, RingHom.coe_pow, RingHom.coe_coe] using one_point_map_gl_action ((Λ.φ.symm : K →+* K) ^ f) γ s

theorem at_twisted_gl_identity (γ : GL (Fin 2) K) (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) :
    (𝔟.F_gl_action_compat (scale_lattice_mod_M Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := substitution_scaling (scale_lattice_mod_M Λ f γ) (Λ.exists_root_extending_independent_tuple f s)
  rw [integral_element_structure.at, integral_element_structure.at, integral_element_structure.gl_action_on_point, e, integral_element_structure.scalar_multiplication_commutes_with_evaluation _ _ hc, gl_action_gl_twist_ring_hom_communication_2]

theorem convergence_under_gl_twist (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ}
    (h : witt_congruence_pair Λ x f 𝔟 ε) : witt_congruence_pair Λ (fun s => x (γ • s)) f (𝔟.F_gl_action_compat (scale_lattice_mod_M Λ f γ)) ε :=
  ⟨(𝔟.gl_preserves_invariants _).2.1.2 h.1, fun s => (at_twisted_gl_identity γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩

omit [DecidableEq K] in
theorem linear_dependence_one_point {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (scaled_y0 s).1 + r 1 * (scaled_y0 s).2 = 0) :
    ∃ a : K, r = a • one_point_to_matrix_matrix_step_filtration_foundations s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [scaled_y0, one_point_to_matrix_matrix_step_filtration_foundations] using h, by simp [one_point_to_matrix_matrix_step_filtration_foundations]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [one_point_to_matrix_matrix_step_filtration_foundations], ?_⟩)⟩
    simpa [scaled_y0, one_point_to_matrix_matrix_step_filtration_foundations] using eq_neg_of_add_eq_zero_right h

theorem gl_action_gl_twist_ring_hom_communication_3 (γ : GL (Fin 2) K) (𝔟 : integral_element_structure M) (s : OnePoint K) (z : M.F) :
    (𝔟.F_gl_action_compat γ).congruence_bound (one_point_to_matrix_matrix_step_filtration_foundations s) z = 𝔟.congruence_bound (one_point_to_matrix_matrix_step_filtration_foundations (γ • s)) z := by
  have det : ∀ v : OnePoint K, (one_point_to_matrix_matrix_step_filtration_foundations v).det ≠ 0 := fun v => by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_2]
  obtain ⟨c, -, e⟩ := substitution_scaling γ s
  obtain ⟨a, ha⟩ := linear_dependence_one_point (r := (one_point_to_matrix_matrix_step_filtration_foundations (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination one_point_to_matrix_matrix_step_filtration_foundations (γ • s) 0 0 * h₀ + one_point_to_matrix_matrix_step_filtration_foundations (γ • s) 0 1 * h₁ +
      c * (one_point_orthogonality_iff_eq (γ • s) (γ • s)).2 rfl
  rw [← integral_element_structure.scalar_twist_shifts (det (γ • s)) 𝔟 γ,
    integral_element_structure.ergodic_avg_column_scale_inv (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]

theorem gl_twist_identity (γ : GL (Fin 2) K) (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.F_gl_action_compat (scale_lattice_mod_M Λ f γ)).normalized_birkhoff_sum Λ f s z = 𝔟.normalized_birkhoff_sum Λ f (γ • s) z := by
  rw [integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum, gl_action_gl_twist_ring_hom_communication_3, gl_action_gl_twist_ring_hom_communication_2]
end term_gxugwy

theorem pull_at_identity (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [integral_element_structure.at, integral_element_structure.at, integral_element_structure.pull_map_point _ _ _ (pair_s_one_ne_zero _), ← chain_threshold_structure.up_decomposition, chain_threshold_structure.frobenius_commutes_with_up]

theorem at_succ_identity (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.exists_root_extending_independent_tuple 1 s) := by
  cases s <;> rfl

theorem approx_preserved_under_up_map {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : witt_congruence_pair Λ x f 𝔟 ε) :
    witt_congruence_pair Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_scales Λ).2.1.2 h.1, fun s => (pull_at_identity 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩

theorem w_condition_power_implies_base {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : witt_congruence_pair Λ x f 𝔟 ε) :
    witt_congruence_pair Λ (fun s => x (Λ.exists_root_extending_independent_tuple 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => (at_succ_identity 𝔟 f s).symm ▸ h.2 (Λ.exists_root_extending_independent_tuple 1 s)⟩

theorem pull_succ_eq (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).normalized_birkhoff_sum Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.normalized_birkhoff_sum Λ f (Λ.up 1 s) z := by
  rw [integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum, ← mul_smul, mul_comm (Λ.Q f), mul_smul, integral_element_structure.bessel_pull_scaling, chain_threshold_structure.frobenius_commutes_with_up, mul_div_assoc]

theorem q_ratio_identity (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [chain_threshold_structure.Q, pow_succ]
  push_cast
  field_simp

theorem val_inequality_from_approximation {x : iteration_data Λ M} {y : iteration_data Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, witt_congruence_pair Λ x.1 f 𝔟 ε → ∃ g 𝔠, witt_congruence_pair Λ y.1 g 𝔠 ε ∧ a * (𝔠.bound_sum_involving_T6 / Λ.Q g) ≤ b * (𝔟.bound_sum_involving_T6 / Λ.Q f)) :
    a * y.bound_sum_involving_T6 ≤ b * x.bound_sum_involving_T6 := by
  simp only [iteration_data.bound_sum_involving_T6, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun of_target => ?_
  obtain ⟨g, 𝔠, valuation_inequality_via_constant_substitution, le⟩ := h ε f 𝔟 of_target
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le valuation_inequality_via_constant_substitution ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

theorem val_le_from_approximation {x : iteration_data Λ M} {y : iteration_data Λ N}
    (h : ∀ ε f 𝔟, witt_congruence_pair Λ x.1 f 𝔟 ε → ∃ 𝔠, witt_congruence_pair Λ y.1 f 𝔠 ε ∧ 𝔠.bound_sum_involving_T6 ≤ 𝔟.bound_sum_involving_T6) : y.bound_sum_involving_T6 ≤ x.bound_sum_involving_T6 := by
  simpa using val_inequality_from_approximation one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩

variable [Infinite K]

theorem cost_function_order_from_generators {c c' : iteration_data Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(discr_abs_ge_one x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(discr_abs_ge_one x y))
    (h : ∀ f 𝔟 h, c (iteration_data.gen Λ f 𝔟 h) ≤ c' (iteration_data.gen Λ f 𝔟 h)) (x : iteration_data Λ M) : c x ≤ c' x := by
  have lim : Tendsto (fun ε : ℝ => c' x + (A + A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have of_target : √(discr_abs_ge_one x (iteration_data.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((iteration_data.dist_le_iff_pointwise ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left of_target hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (dist_comm_modular_lattice_metric_2 x _ ▸ of_target) hA')
  linarith [h f 𝔟 hb.1]

theorem monotone_map_preserves_evaluation {F : iteration_data Λ M → iteration_data Λ N} (hF : Monotone F) (ratio_le_sum_cross : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, iteration_data.congruence_bound s' z' (F (iteration_data.gen Λ f 𝔟 h)) = k * 𝔟.normalized_birkhoff_sum Λ f s z) (x : iteration_data Λ M) :
    iteration_data.congruence_bound s' z' (F x) = k * iteration_data.congruence_bound s z x := by
  have left : ∀ x y, iteration_data.congruence_bound s' z' (F x) - iteration_data.congruence_bound s' z' (F y) ≤ hermitian_norm z' * √(discr_abs_ge_one x y) := fun x y =>
    (iteration_data.valuation_bound_extended ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_map_distance_le hF ratio_le_sum_cross x y)) (sup_det_nonneg _))
  have right : ∀ x y : iteration_data Λ M, k * iteration_data.congruence_bound s z x - k * iteration_data.congruence_bound s z y ≤ k * hermitian_norm z * √(discr_abs_ge_one x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (iteration_data.valuation_bound_extended ..) hk
  have hz := mul_nonneg hk (sup_det_nonneg z)
  exact le_antisymm (cost_function_order_from_generators (sup_det_nonneg _) hz left right (fun f 𝔟 hb => by rw [h, iteration_data.lipschitz_extension_eval]) x)
    (cost_function_order_from_generators hz (sup_det_nonneg _) right left (fun f 𝔟 hb => by rw [h, iteration_data.lipschitz_extension_eval]) x)

section submodule_morphism
variable (d : finite_strict_complete_distance.submodule_morphism M N)

omit [Infinite K] in
theorem diameter_nonexpansive (A B : M.Sub Unit) : discr_abs_ge_one (d.subring_of_pairs Unit A) (d.subring_of_pairs Unit B) ≤ discr_abs_ge_one A B :=
  sub_map_distance_le (L' := N.Sub Unit) (d.subring_of_pairs Unit).monotone (d.length_preserved_by_graded Unit) A B

theorem approximation_error_tends_to_zero_gl_twist_ring_hom_communication {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (f : ℕ) :
    Tendsto (fun s => discr_abs_ge_one ((𝔟.map_gen_x d).at Λ f s) (d.subring_of_pairs Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.dilation_properties d h).2.2.2.comp (Function.LeftInverse.injective (Λ.up_down_id_one_point f)).tendsto_cofinite

theorem exists_approximating_sequence_gl_twist_ring_hom_communication (x : iteration_data Λ M) :
    ∃ c : iteration_data Λ N, Tendsto (fun s => discr_abs_ge_one (c.1 s) (d.subring_of_pairs Unit (x.1 s))) cofinite (𝓝 0) :=
  iteration_data.surj_units_and_elements fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨iteration_data.gen Λ f _ (𝔟.dilation_properties d hb.1).1, ?_⟩
    filter_upwards [(approximation_error_tends_to_zero_gl_twist_ring_hom_communication (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := triangle_inequality_relation ((𝔟.map_gen_x d).at Λ f s) (d.subring_of_pairs Unit (𝔟.at Λ f s)) (d.subring_of_pairs Unit (x.1 s))
    have h₂ := diameter_nonexpansive d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, dist_comm_modular_lattice_metric_2 (x.1 s) (𝔟.at Λ f s)])
end submodule_morphism

section good_hypothesis
variable {x y : iteration_data Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le_of_dominated_error (hx : Tendsto (fun s => discr_abs_ge_one (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => discr_abs_ge_one (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  refine iteration_data.rel_squeeze (squeeze_zero (fun _ => rel_nonneg_modular_lattice_metric_2 _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [rel_triangle_inequality_modular_lattice_metric_3 (x.1 s) (g s) (y.1 s), rel_mono_left_modular_lattice_metric_2 (h s) (y.1 s), symmetric_rel_decomposition (x.1 s) (g s),
    symmetric_rel_decomposition (y.1 s) (g' s), rel_nonneg_modular_lattice_metric_2 (g s) (x.1 s), rel_nonneg_modular_lattice_metric_2 (y.1 s) (g' s)]

theorem eq_of_same_error_bound (hx : Tendsto (fun s => discr_abs_ge_one (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => discr_abs_ge_one (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  (le_of_dominated_error hx hy fun _ => le_rfl).antisymm (le_of_dominated_error hy hx fun _ => le_rfl)

theorem val_from_constant_error_bound (hx : Tendsto (fun s => discr_abs_ge_one (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← iteration_data.x1_val_eq s x, ← h s]
    exact abs_val_diff_le_dist_modular_lattice_metric_2 _ _))
end good_hypothesis

end gl_twist_ring_hom_communication
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
