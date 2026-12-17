module
public import Proofs.separation_quotient_norm
import Proofs.diagram_dual_map_bounds
import Proofs.algebraic_closure_embedding_3
import Proofs.zeta_asymptotic_equiv

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
open measure_minkowski_constructions normed_smul_metric_space

theorem val_eq_M_val (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : measure_minkowski_constructions.lift_sum_formula n κ a = measure_minkowski_constructions.lift_sum_formula n 1 a * κ := by
  simp [measure_minkowski_constructions.lift_sum_formula, Finset.sum_mul]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem norm_sq_zeta_E_eq_n_kappa {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : minkowski_functional_axioms ζ κ κ₁ l) {E : σ → saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    p_adic_norm_formula (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up σ n 1 x y * a y) * κ := by
  rw [← normed_smul_metric_space.norm_sq_eq_sq_norm, h.gram E a a hE, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [inner_product_of_Z_up]
  split_ifs <;> ring

theorem perturbation_error_bound_approximation_sandwich_bounds_3 {ζ ζ' : greedy_basis_inductive W n} {κ κ' e δ r : ℝ} {α γ : σ} (kernel_nonzero : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (Z_satisfies_relation : ∀ E : σ → saturation_set → ZMod (p ^ n), (proper_analytic_action_data fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → saturation_set → ZMod (p ^ n), (proper_analytic_action_data fun ω α => E α ω) → p_adic_norm_formula (ζ E a) ≤ r)
    (h : minkowski_lower_bound_condition ζ κ α γ a k e) :
    minkowski_lower_bound_condition ζ' κ' α γ a k (e + (measure_minkowski_constructions.lift_sum_formula n 1 (fun j => a (α, j)) - measure_minkowski_constructions.lift_sum_formula n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have key := h E N β χ s hE hN hβ hs
  beta_reduce at key ⊢
  have h_eval_eq_17 : ∀ v, proper_analytic_action_data fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using row_ops_weighted_comb.independence_add_right hE kernel_nonzero isUnit_one (N v)
  have h_trans_2 := row_ops_weighted_comb.independence_add_right hE kernel_nonzero hβ χ
  have hinj : Function.Injective fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v)) := fun v w hvw => hN (by
    simpa [embed_zmod_to_algebraic_closure, (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.eq_iff] using hvw)
  set z := fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set z' := fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set y := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set y' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have hδ : 0 ≤ δ := dist_nonneg.trans (Z_satisfies_relation E hE)
  have ball_bounds : ∀ {x x' : W.M.F}, dist x' x ≤ δ → normed_smul_metric_space.p_adic_norm_formula x ≤ r → normed_smul_metric_space.p_adic_norm_formula x' ≤ r + δ := fun {x x'} hd hx =>
    show dist x' 0 ≤ r + δ from ((dist_triangle x' x 0).trans (add_le_add hd hx)).trans_eq (add_comm _ _)
  obtain ⟨hd, -⟩ := lipschitz_and_norm_bound_measure_minkowski_constructions_3 W.mass p hinj z z' (embed_zmod_to_algebraic_closure s)
  obtain ⟨-, hn⟩ := lipschitz_and_norm_bound_measure_minkowski_constructions_3 W.mass p hinj z' z (embed_zmod_to_algebraic_closure s)
  have hd' : dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v))) z (embed_zmod_to_algebraic_closure s)) (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v))) z' (embed_zmod_to_algebraic_closure s)) ≤ k * δ :=
    hd.trans ((Finset.sum_le_sum fun v _ => (dist_comm (z v) (z' v)).le.trans (Z_satisfies_relation _ (h_eval_eq_17 v))).trans_eq (by simp))
  have hn' : normed_smul_metric_space.p_adic_norm_formula (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v))) z' (embed_zmod_to_algebraic_closure s)) ≤ k * (r + δ) :=
    hn.trans ((Finset.sum_le_sum fun v _ => ball_bounds (Z_satisfies_relation _ (h_eval_eq_17 v)) (size _ (h_eval_eq_17 v))).trans_eq (by simp [mul_add]))
  have q₁ := normed_smul_metric_space.inner_mixed_difference_bound (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v))) z (embed_zmod_to_algebraic_closure s)) (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v))) z' (embed_zmod_to_algebraic_closure s)) y 0
  have q₂ := normed_smul_metric_space.inner_mixed_difference_bound (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v))) z' (embed_zmod_to_algebraic_closure s)) 0 y y'
  simp only [normed_smul_metric_space.inner_zero_right_normed_cone_structure_3, normed_smul_metric_space.zero_cone_shift_subtraction_properties, sub_zero, add_zero] at q₁ q₂
  change _ ≤ _ * normed_smul_metric_space.p_adic_norm_formula y at q₁
  change _ ≤ normed_smul_metric_space.p_adic_norm_formula _ * _ at q₂
  have hy : normed_smul_metric_space.p_adic_norm_formula y ≤ r := size _ h_trans_2
  have h_eval_pair : dist y y' ≤ δ := (dist_comm y y').le.trans (Z_satisfies_relation _ h_trans_2)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hr : 0 ≤ r := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _).trans hy
  have m₁ := mul_le_mul hd' hy (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (mul_nonneg hk hδ)
  have m₂ := mul_le_mul hn' h_eval_pair dist_nonneg (mul_nonneg hk (by linarith))
  have u := size E hE
  have u' := ball_bounds (Z_satisfies_relation E hE) u
  have psi_alpha : |normed_smul_metric_space.p_adic_norm_formula (ζ' E a) - normed_smul_metric_space.p_adic_norm_formula (ζ E a)| ≤ δ := (abs_dist_sub_le _ _ 0).trans (Z_satisfies_relation E hE)
  rw [abs_le] at psi_alpha
  have sq : normed_smul_metric_space.p_adic_norm_formula (ζ' E a) ^ 2 - normed_smul_metric_space.p_adic_norm_formula (ζ E a) ^ 2 ≤ δ * (2 * r + δ) := by
    nlinarith [normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (ζ E a), normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (ζ' E a)]
  have mul_le_mul_of_nonneg_left_inst := mul_le_mul_of_nonneg_left sq hk
  rw [val_eq_M_val n κ, val_eq_M_val n κ] at key
  rw [val_eq_M_val n κ', val_eq_M_val n κ']
  linarith

private theorem error_bound_monotone {ζ : greedy_basis_inductive W n} {κ : ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0} {k : ℕ} {e e' : ℝ}
    (h : minkowski_lower_bound_condition ζ κ α γ a k e) (he : e ≤ e') : minkowski_lower_bound_condition ζ κ α γ a k e' :=
  fun E N β χ s h₁ h₂ h₃ h₄ => le_trans (by linarith) (h E N β χ s h₁ h₂ h₃ h₄)
end Prime

variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {ζ : ∀ p : ℕ × Nat.Primes, greedy_basis_inductive (p := p.2) (S.A.res p.2) R.n}

abbrev approximation_property_approximation_sandwich_bounds (ζ : ∀ p : ℕ × Nat.Primes, greedy_basis_inductive (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.density_zero_filter_primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), proper_analytic_action_data (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem uniform_norm_upper_bound {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.density_zero_filter_primes,
    ∀ E : σ → saturation_set → ZMod ((p.2 : ℕ) ^ R.n), (proper_analytic_action_data fun ω α => E α ω) → p_adic_norm_formula (S.ζ p E a) ≤ c * S.lam p.1 := by
  have hk : ∀ᶠ p in R.density_zero_filter_primes, 0 < S.iterate_f_bound p.1 ∧ S.iterate_f_bound p.1 ≤ (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    filter_upwards [(S.deriv_val_tendsto.comp R.fst_tendsto_ultrafilter_limit_independence_3).eventually (Ioo_mem_nhds S.kappa_pos_2 (lt_add_one S.κ)),
      zeta_function_truncation.lam_pos_parameter_bounds_inequalities (S := S)] with p hp hl
    have e : S.iterate_f_bound p.1 = S.iterate_f_bound p.1 / (S.lam p.1 : ℝ) ^ 2 * (S.lam p.1 : ℝ) ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
    rw [e]
    exact ⟨mul_pos hp.1 (by positivity), mul_le_mul_of_nonneg_right hp.2.le (by positivity)⟩
  obtain ⟨G, hG⟩ : ∃ G, ∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up σ R.n 1 x y * a y = G := ⟨_, rfl⟩
  refine ⟨√(max G 0 * (S.κ + 1)), ?_⟩
  filter_upwards [S.property_row_ops_weighted_comb, hk, zeta_function_truncation.lam_pos_parameter_bounds_inequalities (S := S)] with p hz hkp hl E hE
  have hsq : normed_smul_metric_space.p_adic_norm_formula (S.ζ p E a) ^ 2 ≤ max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    rw [norm_sq_zeta_E_eq_n_kappa hz hE a, hG, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left G 0) hkp.1.le).trans
      (mul_le_mul_of_nonneg_left hkp.2 (le_max_right G 0))
  calc normed_smul_metric_space.p_adic_norm_formula (S.ζ p E a) = √(normed_smul_metric_space.p_adic_norm_formula (S.ζ p E a) ^ 2) := (Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ √(max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hl.le]

variable {S}

theorem asymptotic_error_bound {iterate_f_bound : ℕ → ℝ} (lim : Tendsto (fun i => iterate_f_bound i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (Z_satisfies_relation : approximation_property_approximation_sandwich_bounds S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (kernel_nonzero : α ≠ γ) (ha : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.density_zero_filter_primes, minkowski_lower_bound_condition (ζ p) (iterate_f_bound p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := uniform_norm_upper_bound S a
  obtain ⟨property_B_monotone_in_R, hsa⟩ : ∃ property_B_monotone_in_R, ∑ q, (a q : ℝ) = property_B_monotone_in_R := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, (measure_minkowski_constructions.lift_sum_formula R.n 1 fun j => a (α, j)) - measure_minkowski_constructions.lift_sum_formula R.n 1 (fun j => a (γ, j)) = D :=
    ⟨_, rfl⟩
  have h_sum_nonneg : 0 ≤ property_B_monotone_in_R := hsa ▸ Finset.sum_nonneg fun q _ => (a q).2
  obtain ⟨M, hM⟩ : ∃ M, 2 * k * property_B_monotone_in_R * (2 * |c| + property_B_monotone_in_R) + 1 = M := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ by positivity
  obtain ⟨η, hη⟩ : ∃ η, min 1 (ε / (4 * M)) = η := ⟨_, rfl⟩
  have eta_pos : 0 < η := hη ▸ lt_min one_pos (by positivity)
  have h_eta_ne_one : η ≤ 1 := hη ▸ min_le_left _ _
  have h_eta_times_m : η * M ≤ ε / 4 := by
    have h := hη ▸ min_le_right 1 (ε / (4 * M))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hdiff := (((S.deriv_val_tendsto.sub lim).const_mul D).comp R.fst_tendsto_ultrafilter_limit_independence_3).eventually
    (gt_mem_nhds (show D * (S.κ - S.κ) < ε / 4 by rw [sub_self, mul_zero]; positivity))
  filter_upwards [S.combined_degree_parameter α γ a k (ε / 2) kernel_nonzero ha (by positivity), Z_satisfies_relation η eta_pos, hc, zeta_function_truncation.lam_pos_parameter_bounds_inequalities (S := S),
    hdiff] with p hcb box_extension_bound hcp hl hs
  have size : ∀ E : σ → saturation_set → ZMod ((p.2 : ℕ) ^ R.n), (proper_analytic_action_data fun ω α => E α ω) →
      normed_smul_metric_space.p_adic_norm_formula (S.ζ p E a) ≤ |c| * S.lam p.1 :=
    fun E hE => (hcp E hE).trans (mul_le_mul_of_nonneg_right (le_abs_self c) hl.le)
  refine error_bound_monotone (perturbation_error_bound_approximation_sandwich_bounds_3 kernel_nonzero (fun E hE => box_extension_bound E a hE) size hcb) ?_
  rw [hsa, hD]
  set l : ℝ := (S.lam p.1 : ℝ)
  have e₁ : D * (S.iterate_f_bound p.1 - iterate_f_bound p.1) = D * (S.iterate_f_bound p.1 / l ^ 2 - iterate_f_bound p.1 / l ^ 2) * l ^ 2 := by
    field_simp
  have m₁ : D * (S.iterate_f_bound p.1 - iterate_f_bound p.1) ≤ ε / 4 * l ^ 2 := e₁ ▸ mul_le_mul_of_nonneg_right hs.le (by positivity)
  have kappa_injective : (0 : ℝ) ≤ k := k.cast_nonneg
  have m₂ : 2 * k * property_B_monotone_in_R * (2 * |c| + η * property_B_monotone_in_R) ≤ M := by
    have : η * property_B_monotone_in_R ≤ property_B_monotone_in_R := mul_le_of_le_one_left h_sum_nonneg h_eta_ne_one
    have : 0 ≤ 2 * k * property_B_monotone_in_R := by positivity
    nlinarith
  have m₃ : 2 * k * (η * property_B_monotone_in_R * l * (2 * (|c| * l) + η * property_B_monotone_in_R * l)) ≤ ε / 4 * l ^ 2 :=
    calc _ = η * (2 * k * property_B_monotone_in_R * (2 * |c| + η * property_B_monotone_in_R)) * l ^ 2 := by ring
      _ ≤ η * M * l ^ 2 := by gcongr
      _ ≤ ε / 4 * l ^ 2 := by gcongr
  linarith

theorem approximation_is_o_lambda (Z_satisfies_relation : approximation_property_approximation_sandwich_bounds S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.density_zero_filter_primes, proper_analytic_action_data fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes]
      fun p => (S.lam p.1 : ℝ) := by
  refine IsLittleO.of_bound fun ⦃c⦄ hc => ?_
  filter_upwards [Z_satisfies_relation c hc, hE] with p hp h_trunc_error_bound
  have h := hp (E p) (Pi.single ((), j) 1) h_trunc_error_bound
  have one : ∑ q, ((Pi.single (M := fun _ => ℝ≥0) ((), j) 1 q : ℝ≥0) : ℝ) = 1 := by
    simp [Pi.single_apply, apply_ite (fun x : ℝ≥0 => (x : ℝ))]
  rw [one, mul_one] at h
  rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem transfer_approximation_to_zeta (Z_satisfies_relation : approximation_property_approximation_sandwich_bounds S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.density_zero_filter_primes, proper_analytic_action_data fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)).trans_isLittleO (red.add (approximation_is_o_lambda Z_satisfies_relation hE j))
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact dist_triangle_right _ _ _

end entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
