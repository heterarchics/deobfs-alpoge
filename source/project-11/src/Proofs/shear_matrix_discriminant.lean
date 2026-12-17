module

public import Proofs.diagram_eval_lipschitz
public import Proofs.empty_module_15

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds

theorem metric_energy_inequality {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : normed_smul_metric_space.norm_from_origin h ≤ k * r) (hz : normed_smul_metric_space.norm_from_origin z = r) (inner_product_form : k * r ^ 2 - e ≤ normed_smul_metric_space.inner_product_form h z) (of_target : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ normed_smul_metric_space.inner_product_form u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 z
  constructor
  · have realized_L_lipschitz := normed_smul_metric_space.bregman_one_sided_lipschitz z h u
    rw [normed_smul_metric_space.dist_symm_normed_cone_structure z h, normed_smul_metric_space.dist_symm_normed_cone_structure z u, hz, dist_comm] at realized_L_lipschitz
    linarith [mul_le_mul_of_nonneg_left of_target hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right of_target pos.le
    · have norm : (normed_smul_metric_space.norm_from_origin h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ normed_smul_metric_space.inner_product_form h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [normed_smul_metric_space.dist_sq_formula_geodesic_square_embedding, normed_smul_metric_space.norm_smul_normed_cone_structure, normed_smul_metric_space.bregman_smul_left, hz, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

abbrev pair_index_to_nat (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem shear_matrix_action {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = matrix_map_int_to_ring K (pair_index_to_nat N)) (s₁ s₂ : ℤ) : D.linear_2 v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, hg, matrix_map_int_to_ring, sub_eq_add_neg]

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n k : ℕ}

theorem zmod_reduction_compatible (hn : 0 < n) (x : ℤ) : reduce_mod_p_measure_minkowski_constructions (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [reduce_mod_p_measure_minkowski_constructions, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem zmod_to_algebraic_closure_injective : Function.Injective (embed_zmod_to_algebraic_closure (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem eval_eq_of_equiv {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : minkowski_functional_axioms ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) (h_k_exists : uniform_random_variable fun ω α => E' α ω) (a) :
    normed_smul_metric_space.norm_from_origin (ζ E a) = normed_smul_metric_space.norm_from_origin (ζ E' a) := by
  rw [← sq_eq_sq₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _), ← normed_smul_metric_space.inner_self_eq_norm_sq_normed_cone_structure_2, ← normed_smul_metric_space.inner_self_eq_norm_sq_normed_cone_structure_2, h.gram E a a hE,
    h.gram E' a a h_k_exists]

omit [NeZero p] in
theorem discriminant_formula_shear_update_and_product_bounds (D : matrix_step_filtration_foundations.matrix_step_function_data_structure W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = matrix_map_int_to_ring _ (pair_index_to_nat (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.twisted_all_steps_in_complement (s₁, s₂)) :
    D.support_pair (s₁, s₂) = mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) D.z (embed_zmod_to_algebraic_closure ((s₁ : ZMod p) / s₂)) := by
  have h₂' : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point : ((s₁, s₂) : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂ : AlgebraicClosure (ZMod p)) • matrix_step_filtration_foundations.embed_pair_at_index (embed_zmod_to_algebraic_closure ((s₁ : ZMod p) / (s₂ : ZMod p))) := by
    simp [matrix_step_filtration_foundations.embed_pair_at_index, embed_zmod_to_algebraic_closure, mul_div_cancel₀ _ h₂']
  have prodLift_x : ∀ v, ∃ c : AlgebraicClosure (ZMod p), D.g v 0 = c • matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (embed_zmod_to_algebraic_closure (N v : ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations, embed_zmod_to_algebraic_closure, matrix_map_int_to_ring]⟩
  have scalar := matrix_step_filtration_foundations.scaling_under_embedding_shift D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (matrix_step_filtration_foundations.embed_pair_at_index (embed_zmod_to_algebraic_closure ((s₁ : ZMod p) / s₂))) _ h₂'
  rw [eq_measure_minkowski_constructions_2 W.mass p (N := fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) (zmod_to_algebraic_closure_injective.comp hN) fun v => ⟨_, D.int v⟩,
    diagram_eval_eq_hom W.mass D _ prodLift_x (by simp [matrix_step_filtration_foundations.embed_pair_at_index, embed_zmod_to_algebraic_closure]), ← D.step_identity_on_valid_points off, point, scalar]
  simp
end Field

theorem dist_bound_via_algebraic_closure {A : adelic_structure} {k : ℕ} (E : adelic_structure.bounded_matrix_family A k) {N : Fin k → ℤ} (hg : ∀ v, E.degree_shifted_map v = pair_index_to_nat (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (transformed_cubic : ∀ E', E.reduction_compatibility_submodule_elimination_and_entropy P E' → E'.twisted_all_steps_in_complement (s₁, s₂) → dist (A.res_functorial_map P (E.support_pair (int_pair_to_rat_pair (s₁, s₂)))) (E'.support_pair (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.res_functorial_map P (E.support_pair (int_pair_to_rat_pair (s₁, s₂)))) (mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P))
      (fun v => A.res_functorial_map P (E.z v)) (embed_zmod_to_algebraic_closure ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have up : ∀ {x : ℤ}, (x : ZMod P) ≠ 0 → (x : algebraic_closure_zmod P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) P _).1 e))
  obtain ⟨E', red⟩ := E.exists_reduction_mod_prime_submodule_elimination_and_entropy_2 P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have prodLift_x : ∀ v, E'.g v = matrix_map_int_to_ring _ (pair_index_to_nat (N v)) := fun v => hg v ▸ red.1 v
  have off : E'.twisted_all_steps_in_complement (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (shear_matrix_action E' (prodLift_x v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← discriminant_formula_shear_update_and_product_bounds (W := A.res P) E' prodLift_x hN h₂ off]
  exact transformed_cubic E' red off

end entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
