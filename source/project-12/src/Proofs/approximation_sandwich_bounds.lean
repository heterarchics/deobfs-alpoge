module
public import Proofs.separation_quotient_norm
import Proofs.diagram_eval_lipschitz
import Proofs.gauss_sum_weighted_mean
import Proofs.zeta_ratio_convergence

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
open measure_minkowski_constructions normed_smul_metric_space

theorem val_eq_M_val (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : measure_minkowski_constructions.top_val n κ a = measure_minkowski_constructions.top_val n 1 a * κ := by
  simp only [measure_minkowski_constructions.top_val, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem norm_squared_quadratic_form {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : minkowski_functional_axioms ζ κ κ₁ l) {E : σ → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    norm_from_origin (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * inner_product_of_up_maps_formula σ n 1 x y * a y) * κ := by
  rw [← dist_self_eq_norm_sq, h.gram E a a hE]
  simp only [Finset.sum_mul, zeta_function_truncation.scaling_zeta_function_truncation σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem perturbation_error_bound_approximation_sandwich_bounds_2 {ζ ζ' : greedy_basis_inductive W n} {κ κ' e δ r : ℝ} {α γ : σ} (kernel_nonzero_3 : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (of_target : ∀ E : σ → product_finite_type → ZMod (p ^ n), (uniform_random_variable fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → product_finite_type → ZMod (p ^ n), (uniform_random_variable fun ω α => E α ω) → norm_from_origin (ζ E a) ≤ r)
    (h : minkowski_lower_bound_condition ζ κ α γ a k e) :
    minkowski_lower_bound_condition ζ' κ' α γ a k (e + (measure_minkowski_constructions.top_val n 1 (fun j => a (α, j)) - measure_minkowski_constructions.top_val n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, uniform_random_variable fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using row_ops_weighted_comb.independence_add_left hE kernel_nonzero_3 isUnit_one (N v)
  have test := row_ops_weighted_comb.independence_add_left hE kernel_nonzero_3 hβ χ
  have inj : Function.Injective fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v)) := row_ops_weighted_comb.zmod_to_algebraic_closure_injective.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (of_target E hE)
  have hr : 0 ≤ r := (norm_nonneg_normed_cone_structure_2 _).trans (size E hE)
  have y_plus_log_u_size : ∀ E : σ → product_finite_type → ZMod (p ^ n), (uniform_random_variable fun ω α => E α ω) → norm_from_origin (ζ' E a) ≤ norm_from_origin (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [of_target E hE, show dist (ζ E a) 0 = norm_from_origin (ζ E a) from rfl])
  obtain ⟨realized_L_lipschitz, bound⟩ := dist_and_weight_bound W.mass p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (embed_zmod_to_algebraic_closure s)
  have h_error_bound := realized_L_lipschitz.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (of_target _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_error_bound bound'
  set h := mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (embed_zmod_to_algebraic_closure s)
  set h' := mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (reduce_mod_p_measure_minkowski_constructions (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (embed_zmod_to_algebraic_closure s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : inner_product_form h w - inner_product_form h w' ≤ k * r * δ := (bregman_one_sided_lipschitz h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ of_target _ test) dist_nonneg (by positivity))
  have second : inner_product_form w' h - inner_product_form w' h' ≤ (r + δ) * (k * δ) := (bregman_one_sided_lipschitz w' h h').trans
    (mul_le_mul ((y_plus_log_u_size _ test).trans (by linarith [size _ test])) h_error_bound dist_nonneg (by positivity))
  have square : norm_from_origin (ζ' E a) ^ 2 ≤ norm_from_origin (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (y_plus_log_u_size E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [dist_symm_normed_cone_structure w' h, dist_symm_normed_cone_structure w' h'] at second
  rw [val_eq_M_val n κ, val_eq_M_val n κ] at main
  rw [val_eq_M_val n κ', val_eq_M_val n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {ζ : ∀ p : ℕ × Nat.Primes, greedy_basis_inductive (p := p.2) (S.A.res p.2) R.n}

abbrev approximation_property_approximation_sandwich_bounds (ζ : ∀ p : ℕ × Nat.Primes, greedy_basis_inductive (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.density_zero_filter_primes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), uniform_random_variable (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem norm_bounded_by_lambda {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.density_zero_filter_primes,
    ∀ E : σ → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n), (uniform_random_variable fun ω α => E α ω) → norm_from_origin (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * inner_product_of_up_maps_formula σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.deriv_val_tendsto.comp R.fst_tendsto_ultrafilter_nat).const_mul g).eventually_le_const (lt_add_one _), S.weighted_sum_is_homomorphism,
    zeta_function_truncation.sieve_lambda_positive (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← norm_squared_quadratic_form hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem relation_holds_asymptotically {derivation_value_valuation_bound : ℕ → ℝ} (lim : Tendsto (fun i => derivation_value_valuation_bound i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (of_target : approximation_property_approximation_sandwich_bounds S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (kernel_nonzero_3 : α ≠ γ) (ha : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.density_zero_filter_primes, minkowski_lower_bound_condition (ζ p) (derivation_value_valuation_bound p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := norm_bounded_by_lambda S a
  set t := ∑ q, (a q : ℝ)
  set m := measure_minkowski_constructions.top_val R.n 1 (fun j => a (α, j)) - measure_minkowski_constructions.top_val R.n 1 fun j => a (γ, j)
  have valuation_sum_bound_max_valuation_case_analysis : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const valuation_sum_bound_max_valuation_case_analysis).and self_mem_nhdsWithin).exists
  have ev_join_meet_defect := ((S.deriv_val_tendsto.sub lim).const_mul m).comp R.fst_tendsto_ultrafilter_nat
  rw [sub_self, mul_zero] at ev_join_meet_defect
  filter_upwards [S.main_theorem_diophantine_counting_height_bounds_2 α γ a k _ kernel_nonzero_3 ha valuation_sum_bound_max_valuation_case_analysis, of_target x hx, size, ev_join_meet_defect.eventually_le_const valuation_sum_bound_max_valuation_case_analysis, zeta_function_truncation.sieve_lambda_positive (S := S)]
    with p project_from_sum of_target size ev_join_meet_defect pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (perturbation_error_bound_approximation_sandwich_bounds_2 kernel_nonzero_3 (fun E => of_target E a) size project_from_sum E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at ev_join_meet_defect
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem single_coordinate_error_is_small_o_lambda (of_target : approximation_property_approximation_sandwich_bounds S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.density_zero_filter_primes, uniform_random_variable fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [of_target ε hε, hE] with p of_target hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (of_target (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem error_transfer_via_approximation (of_target : approximation_property_approximation_sandwich_bounds S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.density_zero_filter_primes, uniform_random_variable fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (single_coordinate_error_is_small_o_lambda of_target hE j))

end entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
