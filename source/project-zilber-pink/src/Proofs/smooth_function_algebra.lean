import Mathlib
import Proofs.smoothness_elimination_density
import Proofs.matrix_det_nullspace

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density
open Matrix MvPolynomial
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local weight_distribution_existence is_p_adic_valuation_cond derivation_logarithmic_derivative_integrality dual_galois_extension_property schanuel_type_statement

section
variable (D : data_bundle_almost_complex_lattice_automorphic)

theorem constant_is_differentiable (c : ℂ) : D.smooth_decay_condition (fun _ => c) :=
  ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem differentiable_add {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (fun y => f y + g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z + ψ Z, hφ.add hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem differentiable_sub {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (fun y => f y - g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z - ψ Z, hφ.sub hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem differentiable_mul {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition (fun y => f y * g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z * ψ Z, hφ.mul hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

variable {D}

theorem zero_is_smooth (M k : ℕ) : D.symplectic_change_of_basis M k (fun _ => 0) :=
  ⟨⟨constant_is_differentiable D 0, 0, 0, fun y _ => by simp⟩, fun γ _ y _ => by simp⟩

theorem smooth_add_smoothness_elimination_density {M k : ℕ} {f g : vec_2 D.n ℝ → ℂ} (hf : D.symplectic_change_of_basis M k f) (hg : D.symplectic_change_of_basis M k g) :
    D.symplectic_change_of_basis M k (fun y => f y + g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨differentiable_add D hf1 hg1, |C| + |C'|, a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have p1 : (1 + ‖y‖) ^ a ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have p2 : (1 + ‖y‖) ^ a' ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have q0 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a := by positivity
    have poly_factor : (0 : ℝ) ≤ (1 + ‖y‖) ^ a' := by positivity
    calc ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ C * (1 + ‖y‖) ^ a + C' * (1 + ‖y‖) ^ a' := add_le_add (hC y hy) (hC' y hy)
      _ ≤ |C| * (1 + ‖y‖) ^ (a + a') + |C'| * (1 + ‖y‖) ^ (a + a') := add_le_add
          ((mul_le_mul_of_nonneg_right (le_abs_self C) q0).trans (mul_le_mul_of_nonneg_left p1 (abs_nonneg C)))
          ((mul_le_mul_of_nonneg_right (le_abs_self C') poly_factor).trans (mul_le_mul_of_nonneg_left p2 (abs_nonneg C')))
      _ = (|C| + |C'|) * (1 + ‖y‖) ^ (a + a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy]; ring

theorem smooth_scalar_mul_smoothness_elimination_density {M k : ℕ} {f : vec_2 D.n ℝ → ℂ} (c : ℂ) (hf : D.symplectic_change_of_basis M k f) :
    D.symplectic_change_of_basis M k (fun y => c * f y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  refine ⟨⟨differentiable_mul D (constant_is_differentiable D c) hf1, ‖c‖ * C, a, fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg c)
  · dsimp only
    rw [hf2 γ hγ y hy]; ring

theorem smooth_mul_order_add {M k k' : ℕ} {f g : vec_2 D.n ℝ → ℂ} (hf : D.symplectic_change_of_basis M k f) (hg : D.symplectic_change_of_basis M k' g) :
    D.symplectic_change_of_basis M (k + k') (fun y => f y * g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨differentiable_mul D hf1 hg1, C * C', a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, pow_add]
    calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ a) * (C' * (1 + ‖y‖) ^ a') :=
          mul_le_mul (hC y hy) (hC' y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))
      _ = C * C' * ((1 + ‖y‖) ^ a * (1 + ‖y‖) ^ a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy, pow_add]; ring

theorem smooth_sub_smoothness_elimination_density {M k : ℕ} {f g : vec_2 D.n ℝ → ℂ} (hf : D.symplectic_change_of_basis M k f) (hg : D.symplectic_change_of_basis M k g) :
    D.symplectic_change_of_basis M k (fun y => f y - g y) := by
  have e : (fun y => f y - g y) = fun y => f y + (-1) * g y := funext fun y => by ring
  rw [e]; exact smooth_add_smoothness_elimination_density hf (smooth_scalar_mul_smoothness_elimination_density (-1) hg)

theorem smooth_finset_sum_smoothness_elimination_density {M k : ℕ} {ι : Type} (s : Finset ι) (f : ι → vec_2 D.n ℝ → ℂ) (hf : ∀ i, D.symplectic_change_of_basis M k (f i)) :
    D.symplectic_change_of_basis M k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_is_smooth (D := D) M k
  | insert i s hi ih =>
    have e : (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y + ∑ j ∈ s, f j y :=
      funext fun y => Finset.sum_insert hi
    rw [e]; exact smooth_add_smoothness_elimination_density (hf i) ih

theorem smooth_dot_product {M k r : ℕ} {u : vec_2 D.n ℝ → Fin r → ℂ} (hu : ∀ l, D.symplectic_change_of_basis M k (u · l)) (x : Fin r → ℂ) :
    D.symplectic_change_of_basis M k (fun y => x ⬝ᵥ u y) := by
  show D.symplectic_change_of_basis M k (fun y => ∑ l, x l * u y l)
  exact smooth_finset_sum_smoothness_elimination_density Finset.univ (fun l y => x l * u y l) (fun l => smooth_scalar_mul_smoothness_elimination_density (x l) (hu l))
end

theorem proportional_ratio_identity {n : ℕ} (A V : Fin n → ℂ) (hp : ∀ i j, A i * V j = A j * V i) (j₀ : Fin n)
    (hj : A j₀ ≠ 0) :
    (∑ j, V j * starRingEnd ℂ (A j)) / (∑ j, A j * starRingEnd ℂ (A j)) = V j₀ / A j₀ := by
  have hV : ∀ j, V j = V j₀ / A j₀ * A j := fun j => by
    rw [div_mul_eq_mul_div, eq_div_iff hj]; linear_combination hp j₀ j
  have hs : (∑ j, A j * starRingEnd ℂ (A j)) ≠ 0 := by
    simp_rw [Complex.mul_conj]
    rw [← Complex.ofReal_sum]
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (Complex.normSq_pos.2 hj)
      (Finset.single_le_sum (f := fun j => Complex.normSq (A j)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ j₀))))
  rw [div_eq_iff hs]
  calc ∑ j, V j * starRingEnd ℂ (A j) = ∑ j, V j₀ / A j₀ * (A j * starRingEnd ℂ (A j)) :=
        Finset.sum_congr rfl fun j _ => by rw [hV j]; ring
    _ = V j₀ / A j₀ * ∑ j, A j * starRingEnd ℂ (A j) := by rw [Finset.mul_sum]

theorem proportional_implies_scalar_multiple (D : data_bundle_almost_complex_lattice_automorphic) {n : ℕ} (H V : vec_2 D.n ℝ → Fin n → ℂ) (hH : ∀ j, D.smooth_decay_condition (H · j))
    (hV : ∀ j, D.smooth_decay_condition (V · j)) (kernel_nonzero : ∀ y ∈ D.X, H y ≠ 0)
    (hp : ∀ y ∈ D.X, ∀ i j, H y i * V y j = H y j * V y i) :
    ∃ ψ : vec_2 D.n ℝ → ℂ, D.smooth_decay_condition ψ ∧ ∀ y ∈ D.X, ∀ j, V y j = ψ y * H y j := by
  choose φ hφ h_phi_compat using hH
  choose χ hχ h_rho_exists using hV
  replace h_phi_compat : ∀ j, ∀ y ∈ D.X, H y j = φ j (D.co D.y₀ y) := h_phi_compat
  replace h_rho_exists : ∀ j, ∀ y ∈ D.X, V y j = χ j (D.co D.y₀ y) := h_rho_exists
  let Φ : vec_2 D.n ℂ → ℂ := fun Z =>
    (∑ j, χ j Z * starRingEnd ℂ (φ j Z)) / (∑ j, φ j Z * starRingEnd ℂ (φ j Z))
  have key : ∀ y ∈ D.X, ∀ j₀, H y j₀ ≠ 0 → Φ (D.co D.y₀ y) = V y j₀ / H y j₀ := by
    intro y hy j₀ hj
    show (∑ j, χ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) /
      (∑ j, φ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) = V y j₀ / H y j₀
    simp only [← h_phi_compat _ y hy, ← h_rho_exists _ y hy]
    exact proportional_ratio_identity (H y) (V y) (hp y hy) j₀ hj
  have hex : ∀ y ∈ D.X, ∃ j, H y j ≠ 0 := fun y hy => by
    by_contra hc
    push Not at hc
    exact kernel_nonzero y hy (funext hc)
  refine ⟨fun y => Φ (D.co D.y₀ y), ⟨Φ, ?_, fun y _ => rfl⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j₀, hj⟩ := hex y hy
    have hj' : φ j₀ (D.co D.y₀ y) ≠ 0 := by rw [← h_phi_compat j₀ y hy]; exact hj
    have hcont : ContinuousWithinAt (φ j₀) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hφ j₀) _ ⟨y, hy, rfl⟩).continuousWithinAt
    have hd : DifferentiableWithinAt ℂ (fun Z => χ j₀ Z * (φ j₀ Z)⁻¹) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hχ j₀) _ ⟨y, hy, rfl⟩).mul (((hφ j₀) _ ⟨y, hy, rfl⟩).inv hj')
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcont.eventually_ne hj', self_mem_nhdsWithin] with Z one_point_weighted_sum_probabilistic_independence_bounds h_coeff_bounded_3
      obtain ⟨y', hy', rfl⟩ := h_coeff_bounded_3
      have h_coeff_congr : H y' j₀ ≠ 0 := by rw [h_phi_compat j₀ y' hy']; exact one_point_weighted_sum_probabilistic_independence_bounds
      rw [key y' hy' j₀ h_coeff_congr, div_eq_mul_inv, h_phi_compat j₀ y' hy', h_rho_exists j₀ y' hy']
    · rw [key y hy j₀ hj, div_eq_mul_inv, h_phi_compat j₀ y hy, h_rho_exists j₀ y hy]
  · intro y hy j
    obtain ⟨j₀, hj⟩ := hex y hy
    show V y j = Φ (D.co D.y₀ y) * H y j
    rw [key y hy j₀ hj, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination hp y hy j₀ j

theorem natural_number_bound_smoothness_elimination_density (n₀ N w_density_bound Δ M k n r' : ℕ) (B : ℝ) (hB : 0 ≤ B) (hN : N ≤ n₀) (hde : w_density_bound ≤ n₀)
    (h_negation_bound_5 : M ≤ Δ) (hr' : r' ≤ Δ * M ^ N ^ 2 * (k + 1) ^ w_density_bound) :
    ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤
      ((Δ : ℝ) + k + n + B + 2) ^ (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  set T : ℝ := (Δ : ℝ) + k + n + B + 2 with hT
  have c1 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have c2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have abs_le_one_cases : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have iterated_tower_bounds_3 : (2 : ℝ) ≤ T := by rw [hT]; linarith
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) ≤ T := by linarith
  have hΔ : (Δ : ℝ) ≤ T := by rw [hT]; linarith
  have hM : (M : ℝ) ≤ T := le_trans (by exact_mod_cast h_negation_bound_5) hΔ
  have hk : (k : ℝ) + 1 ≤ T := by rw [hT]; linarith
  have hn : (n : ℝ) ≤ T := by rw [hT]; linarith
  have h_busemann_retraction_2 : B ≤ T := by rw [hT]; linarith
  have h1 : (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ w_density_bound := by exact_mod_cast hr'
  have ceiling_step_bound : (r' : ℝ) ≤ T ^ (1 + n₀ ^ 2 + n₀) := by
    calc (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ w_density_bound := h1
      _ ≤ T * T ^ N ^ 2 * T ^ w_density_bound := by gcongr
      _ ≤ T * T ^ (n₀ ^ 2) * T ^ n₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx_3 (Nat.pow_le_pow_left hN 2)) valuation_subring_integral)
            (pow_le_pow_right₀ analytic_approx_3 hde) (by positivity) (by positivity)
      _ = T ^ (1 + n₀ ^ 2 + n₀) := by ring
  set e := 2 + n₀ ^ 2 + n₀ with he
  have hρ : ((n * r' : ℕ) : ℝ) ≤ T ^ e := by
    push_cast
    calc (n : ℝ) * r' ≤ T * T ^ (1 + n₀ ^ 2 + n₀) := mul_le_mul hn ceiling_step_bound (by positivity) valuation_subring_integral
      _ = T ^ e := by rw [he]; ring
  have h_one_le_t_pow_2 : T ≤ T ^ e := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ e := pow_le_pow_right₀ analytic_approx_3 (by rw [he]; omega)
  have h_delta_bound_3 : (0 : ℝ) ≤ ((n * r' : ℕ) : ℝ) := by positivity
  have cumulative_implication_4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_product_nonneg_3 : (0 : ℝ) ≤ T ^ e := by positivity
  calc ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤ T ^ e * (T ^ 2 * T ^ e) := by
        apply mul_le_mul hρ _ (by linarith) h_product_nonneg_3
        nlinarith
    _ = T ^ (2 * e + 2) := by ring

theorem main_result_implies_opaque_goal : goal_a := by
  intro h_m_def n₀
  refine ⟨2 * (2 + n₀ ^ 2 + n₀) + 2, ?_⟩
  intro D r M w z Δ h_clearable_product h_negation_bound_5 hE k r' n u h g k' S B hB0 hS hu hli hg h_log_height_bound_12 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : derivation_as_end D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (h_m_def D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ derivation_as_end D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have squared_polynomial_bound : ∀ j, D.symplectic_change_of_basis M k' (g · j) := fun j => (hg j).1
  choose twisted_section h_idempotent_11 using fun j => (hg j).2
  let H : vec_2 D.n ℝ → Fin n → ℂ := fun y j => twisted_section j ⬝ᵥ u y
  have h_log_norm_identity : ∀ j, D.symplectic_change_of_basis M k (H · j) := fun j => smooth_dot_product hu (twisted_section j)
  have conductor_discriminant_bound_height_and_lattice_definitions : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => h_idempotent_11 j y hy
  have h_eval_bound_4 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => conductor_discriminant_bound_height_and_lattice_definitions y hy ▸ (h_log_height_bound_12 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (h_log_height_bound_12 y hy).2
    exact ⟨t, fun i => by rw [ht, conductor_discriminant_bound_height_and_lattice_definitions y hy]; rfl⟩
  have transcendence_basis_implies_intermediate_field_generation : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, bounded_integral_element_conjecture_hypothesis_coercions B (t * u y l) := fun y => (hH y y.2).1.2
  have divisibility_property_for_object : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, bounded_integral_element_conjecture_hypothesis_coercions B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (matrix_determinant_and_nullspace.integrable_zero_2 : bounded_integral_element_conjecture_hypothesis_coercions B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose trace_zero_sl2_subalgebra h_comap_exists transcendence_basis_implies_intermediate_field_generation using transcendence_basis_implies_intermediate_field_generation
  choose tg h_divisibility_10 divisibility_property_for_object using divisibility_property_for_object
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (trace_zero_sl2_subalgebra p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (trace_zero_sl2_subalgebra p.1 * u p.1 q.2)
  have h_witness_20 : ∀ p q, bounded_integral_element_conjecture_hypothesis_coercions (B + B) (R p q) := by
    intro p q
    show bounded_integral_element_conjecture_hypothesis_coercions (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (trace_zero_sl2_subalgebra p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (trace_zero_sl2_subalgebra p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact matrix_determinant_and_nullspace.integrable_zero_2
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact matrix_determinant_and_nullspace.mul (divisibility_property_for_object _ _) (transcendence_basis_implies_intermediate_field_generation _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using matrix_determinant_and_nullspace.prop_to_sign (matrix_determinant_and_nullspace.mul (divisibility_property_for_object p.1 p.2.2) (transcendence_basis_implies_intermediate_field_generation p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact matrix_determinant_and_nullspace.integrable_zero_2
  let V : ((Fin n × Fin r') → ℂ) → vec_2 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have h_dot_product_eq : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * trace_zero_sl2_subalgebra p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => twisted_section q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [h_dot_product_eq]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * trace_zero_sl2_subalgebra p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have h_deformation := matrix_determinant_and_nullspace.null_space_span_bound_bounded_integral_element (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) h_witness_20 hrank x₀ hx₀
  obtain ⟨v, ⟨eval_eq_value, h_val_bound_5⟩, y₂, hy₂, j₂, h_v_ne_zero⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, bounded_integral_element_conjecture_hypothesis_coercions (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v boolean_component_weight => show v ∈ Z from hc v boolean_component_weight) h_deformation
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact h_eval_bound_4 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have h_set_eq : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := eval_eq_value (⟨y, hy⟩, i, j)
      rw [h_dot_product_eq] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (h_divisibility_10 ⟨y, hy⟩ hg0) (h_comap_exists ⟨y, hy⟩))
      · exact h4
  have h_vg_ne_zero : ∀ j, D.symplectic_change_of_basis M k (V v · j) := fun j => smooth_dot_product hu (fun l => v (j, l))
  have h_mul_div_assoc : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.symplectic_change_of_basis M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      smooth_sub_smoothness_elimination_density (smooth_mul_order_add (squared_polynomial_bound i) (h_vg_ne_zero j)) (smooth_mul_order_add (squared_polynomial_bound j) (h_vg_ne_zero i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => h_set_eq y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : vec_2 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have h_convolution_2 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have height_of_finite_family_nonneg : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := h_mul_div_assoc y hy i j
      rw [ht i, ht j] at h5
      have reduction_coordinate_height_dichotomy : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 reduction_coordinate_height_dichotomy).resolve_left height_of_finite_family_nonneg
    have filter_eval_clear_denominator : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [h_convolution_2 y hy hgy]; ring
    have h_log_height_bound_8 : D.smooth_decay_condition (fun y => 1 + m y) := differentiable_add D (constant_is_differentiable D 1)
      (differentiable_sub D (differentiable_mul D (h_log_norm_identity i).1.1 (h_vg_ne_zero j).1.1) (differentiable_mul D (h_log_norm_identity j).1.1 (h_vg_ne_zero i).1.1))
    rcases hE.hypothesis_assembly_result k' (g · l₁) (g · l₁) (fun y => 1 + m y) (squared_polynomial_bound l₁) (squared_polynomial_bound l₁) h_log_height_bound_8 filter_eval_clear_denominator with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have g_inverse_lipschitz : m y₁ = 0 := h_convolution_2 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + g_inverse_lipschitz
  obtain ⟨ψ, hψ, h_psi_alg_map⟩ := proportional_implies_scalar_multiple D H (V v) (fun j => (h_log_norm_identity j).1.1) (fun j => (h_vg_ne_zero j).1.1) h_eval_bound_4
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => h_v_ne_zero (by rw [h_psi_alg_map y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.hypothesis_assembly_result k (V v · j₂) (H · j₂) ψ (h_vg_ne_zero j₂) (h_log_norm_identity j₂) hψ (fun y hy => h_psi_alg_map y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply h_v_ne_zero
      rw [h_psi_alg_map y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact matrix_determinant_and_nullspace.mono (h_val_bound_5 (j, l)) (natural_number_bound_smoothness_elimination_density n₀ D.n (derivation_as_end D) Δ M k n r' B hB0 h_clearable_product (hde.trans h_clearable_product) h_negation_bound_5 hr')
    · intro y hy j
      rw [h_idempotent_11 j y hy, ← hc y hy]
      exact (h_psi_alg_map y hy j).symm

end almost_complex_lattice_automorphic.smoothness_elimination_density
