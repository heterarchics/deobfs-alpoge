import Proofs.monotone_in_bound
import Proofs.analytic_ball_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.is_zariski_dense_subset
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Metric
open group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {f : vec_2 D.n ℝ → ℂ}
theorem jet_implies (h : D.smooth_decay_condition f) : DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨φ, p, q⟩ := h
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  exact (p.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr
    fun v m => (q _ (c.bij.1 v m).1).trans (congrArg φ (e v m))
theorem tower_bound_main {R b₁ b₂ b₃ b₄ T b : ℕ} (pair_relation_def : 0 < R) (l₁ : 2 * R ≤ b₁) (l₂ : (b₁ * (1 + b₁)) ^ b₁ ≤ b₂) (l₂' : 8 * b₁ ≤ b₂)
    (l₃ : (b₁ * (2 * b₂)) ^ b₁ ≤ b₃) (l₄ : ((b₁ * (1 + b₃)) ^ b₁) ^ (R + 1) ≤ b₄) (p₄ : 0 < b₄) (e : T = (2 * b₄) ^ 2 ^ b₂ ^ 3)
    (l₅ : (b₁ * (4 * b₂ ^ 3 * T)) ^ b₁ ≤ b) (l₆ : 2 * T + b₁ * (R + 2) ≤ b) (to_onnf_abbrev : bounded_function_growth D b₁) (ch : matrix_inverse_data D b₁ c) (hn : diophantine_approximation_bound_diophantine_approximation_and_covering D R b₁) :
    perturbation_function_bound D R b := fun k hk f s hf x hx h => by
  obtain ⟨C, m, hC⟩ := hf.1.2
  have x1 := set_monotone_in_bound (by omega : R ≤ b₁) hx
  obtain ⟨σ, hσ⟩ := Real.exists_isLUB (s := (fun y => ‖f y‖) '' closed_ball_in_X D b₁) ⟨_, x, x1, rfl⟩ ⟨|C| * (1 + b₁) ^ m, by
    rintro _ ⟨y, a, rfl⟩
    exact (hC y a.1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by linarith [a.2]) m) (by positivity) (abs_nonneg C))⟩
  have g := to_onnf_abbrev k f σ hf fun y m => hσ.1 ⟨y, m, rfl⟩
  have h_prime_order := (norm_nonneg _).trans (hσ.1 ⟨x, x1, rfl⟩)
  obtain ⟨a, a1, a0, hn⟩ := hn
  have spec_condition_a : 0 < T := by rw [e]; positivity
  have p₂ : 0 < b₂ := by omega
  have height_zero_real : (1 : ℝ) ≤ R := Nat.one_le_cast.2 pair_relation_def
  have r1 : (2 * R : ℝ) ≤ b₁ := by exact_mod_cast l₁
  have r2 : (8 * b₁ : ℝ) ≤ b₂ := by exact_mod_cast l₂'
  have fin24_to_fin4_integer_table : (1 : ℝ) ≤ b₄ := Nat.one_le_cast.2 p₄
  have h_sum_cube_bound : (1 : ℝ) ≤ T := Nat.one_le_cast.2 spec_condition_a
  have h_beta_le_iterate : (16 : ℝ) ≤ b₂ := by linarith
  have h_beta_3 : (0 : ℝ) < b₂ := by linarith
  have pb : ∀ y ∈ closed_ball_in_X D b₁, filter_add_step b₁ y ≤ b₂ := fun y m => tower_bounded_by_base_diophantine_approximation_and_covering m.2 l₂
  have tuple_x : ∀ y ∈ closed_ball_in_X D b₁, ∀ v ∈ closedBall (c.cd y) (b₂ : ℝ)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ b₂ * ‖v - c.cd y‖ := fun y m v n =>
    ((ch.2.2 y m.1).2.1 v (closedBall_subset_closedBall (inv_anti₀ tower_positive_diophantine_approximation_and_covering (pb y m)) n)).imp_right
      (·.trans (mul_le_mul_of_nonneg_right (pb y m) (norm_nonneg _)))
  have fiber_norm_scaling : ∀ v ∈ closedBall (c.cd x) (b₂ ^ 2 : ℝ)⁻¹, ∃ v' ∈ closedBall v ((b₂ ^ 2 : ℝ)⁻¹ * (T : ℝ)⁻¹ / 4), ‖f (c.pt v')‖ ≤ s := fun v n => by
    obtain ⟨o, u⟩ := tuple_x x x1 v (closedBall_subset_closedBall (inv_anti₀ h_beta_3 (by nlinarith)) n)
    have u' : ‖c.pt v - x‖ ≤ 1 / b₂ := u.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 n) h_beta_3.le).trans_eq (by field_simp))
    obtain ⟨one_le_I_one, one_le_two_pow_nat⟩ := c.bij.1 v o
    obtain ⟨α, q, w⟩ := hn x hx (4 * b₂ ^ 3 * T) (by positivity) _ one_le_I_one
      (u'.trans (one_div_le_one_div_of_le (Nat.cast_pos.2 a0) (Nat.cast_le.2 (by omega))))
    have z : H.map_submodule_by_linear D α x ∈ D.X := q.1.2.2.2 x hx.1
    rw [norm_sub_rev] at w
    push_cast at w
    have i : 1 / (b₂ : ℝ) ≤ 1 / (2 * R) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have i' : 1 / (2 * R : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    refine ⟨c.cd (H.map_submodule_by_linear D α x), mem_closedBall_iff_norm.2 ?_, ?_⟩
    · have := (ch.2.2 _ one_le_I_one).2.2 _ z
      rw [one_le_two_pow_nat] at this
      exact this.trans ((mul_le_mul (pb _ ⟨one_le_I_one, by linarith [norm_sub_norm_le (c.pt v) x, hx.2]⟩) w (norm_nonneg _) h_beta_3.le).trans_eq (by field_simp))
    rw [(c.bij.2 _ z).2.1]
    refine h α (vector_predicate_monotone_in_bound q l₅) ((norm_sub_le_norm_sub_add_norm_sub _ (c.pt v) _).trans ((add_le_add ((w.trans
      (one_div_le_one_div_of_le h_beta_3 ?_)).trans i) (u'.trans i)).trans_eq (by field_simp; ring)))
    have : (b₂ : ℝ) ≤ b₂ ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
    nlinarith
  have s0 : 0 ≤ s := (fiber_norm_scaling _ (mem_closedBall_self (by positivity))).elim fun _ h => (norm_nonneg _).trans h.2
  have key : σ ≤ 2 * T * s := not_lt.1 fun n => by
    have reindex_family_via_equiv_structure_transfer_via_reindexing : ∀ y ∈ closed_ball_in_X D b₁, ball (c.cd y) (2 * (2 * b₂ : ℝ)⁻¹) ⊆ c.Ω := fun y m v n =>
      (tuple_x y m v (closedBall_subset_closedBall (le_of_eq (by field_simp)) (ball_subset_closedBall n))).1
    have eT : (2 * b₄ : ℝ)⁻¹ ^ 2 ^ b₂ ^ 3 = (T : ℝ)⁻¹ := by rw [inv_pow, e]; push_cast; rfl
    have : σ ≤ σ * b₄ * (2 * b₄ : ℝ)⁻¹ := hσ.2 (by
      rintro _ ⟨y, m, rfl⟩
      rw [← (c.bij.2 y m.1).2.1]
      refine index_type_constructor (G := fun v => f (c.pt v)) (w := c.cd y) (n := b₂ ^ 3) (r := (b₂ ^ 2 : ℝ)⁻¹) c.op.2.1 (jet_implies hf.1.1) (fun v o => (g _ (c.bij.1 v (o (mem_ball_self (by positivity)))).1).trans
        (mul_le_mul_of_nonneg_left ?_ h_prime_order)) (reindex_family_via_equiv_structure_transfer_via_reindexing x x1) (reindex_family_via_equiv_structure_transfer_via_reindexing y m) (by positivity) ((norm_sub_le_of_le (ch.2.2 y m.1).1 (ch.2.2 x hx.1).1).trans ?_)
        (by positivity) ?_ (by positivity) (inv_le_one_of_one_le₀ (by linarith)) fun v o => ?_
      · refine (pow_le_pow_right₀ opaque_function_lower_bound_diophantine_approximation_and_covering (Nat.succ_le_succ hk)).trans ((pow_le_pow_left₀ tower_positive_diophantine_approximation_and_covering.le (tower_bounded_by_base_diophantine_approximation_and_covering (a := b₃)
          ((ch.2.1 v _ (by linarith) o).trans ?_) le_rfl) _).trans ?_)
        exacts [by exact_mod_cast l₃, by exact_mod_cast l₄]
      · rw [show ((b₂ ^ 3 : ℕ) : ℝ) * (b₂ ^ 2 : ℝ)⁻¹ = b₂ by push_cast; field_simp]
        linarith
      · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [eT]
      refine (fiber_norm_scaling v o).imp fun v' w => ⟨w.1, w.2.trans ?_⟩
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      nlinarith)
    rw [show σ * b₄ * (2 * b₄ : ℝ)⁻¹ = σ / 2 by field_simp] at this
    nlinarith
  intro y m
  refine (g y m).trans ((mul_le_mul_of_nonneg_right key (pow_pos tower_positive_diophantine_approximation_and_covering _).le).trans ?_)
  rw [mul_comm _ s, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul ?_ (tower_pow_le_tower (Nat.mul_le_mul_left _ (by omega))) (pow_pos tower_positive_diophantine_approximation_and_covering _).le tower_positive_diophantine_approximation_and_covering.le) (tower_mul_le_tower l₆)) s0
  exact_mod_cast tower_lower_bound_base (y := y) (b := 2 * T) (by omega)
open gl_scaling_invariance in
theorem bounded_vanishing_extends {F : ℕ → ℕ} (g : fast_growing_structure F) (to_onnf_abbrev : step_two_norm_bound F) (ch : domain_topology_conditions F) (hn : matrix_step_filtration_foundations F) : vanishing_on_orbit_implies_zero (iterate_99 F) := fun D R b s l => by
  obtain ⟨c, hc⟩ := (ch D R _ s le_rfl).1
  have pair_relation_def : 65536 ≤ R := s.1
  have l₁ : 2 * R ≤ F R := (up (filter_mul_step s.1 (j := 0) (ring_hom_agreement_on_vanishing_elements s.1 (by omega)) le_rfl)).trans (g.le R)
  have B : growth_param_conditions (F R) := pair_relation_def.trans (by omega)
  have n : ∀ {j}, F R ≤ A j (F R) := base_three_property_automorphism_valuation_transfer le_rfl
  have k : ∀ {j a}, a ≤ 8 → a ≤ A j (F R) := fun h => ring_hom_agreement_on_vanishing_elements B (by omega)
  have u : A 3 (F R) ^ 3 ≤ A 4 (F R) := nat_poly_bound_growth_bound_predicates B le_rfl (k (by omega))
  have t : (2 * A 10 (F R)) ^ 2 ^ A 3 (F R) ^ 3 ≤ A 12 (F R) := nat_poly_bound_growth_bound_predicates B (filter_mul_step B (k (by omega)) le_rfl) (up (nat_poly_bound_growth_bound_predicates B (k (by omega)) u))
  exact tower_bound_main (b₃ := A 6 (F R)) (by omega) l₁ (nat_poly_bound_growth_bound_predicates B (filter_mul_step B n (ad B (k (by omega)) n)) n) (filter_mul_step B (k le_rfl) n) (nat_poly_bound_growth_bound_predicates B (filter_mul_step B n (filter_mul_step B (k (by omega)) le_rfl)) n)
    (nat_poly_bound_growth_bound_predicates B (nat_poly_bound_growth_bound_predicates B (filter_mul_step B n (ad B (k (by omega)) le_rfl)) n) (base_three_property_automorphism_valuation_transfer (by omega))) (k (a := 1) (by omega)) rfl
    ((nat_poly_bound_growth_bound_predicates B (filter_mul_step B n (filter_mul_step B (filter_mul_step B (k (by omega)) (up u)) t)) n).trans ((A_compose_function_bound g (by omega)).trans l))
    ((ad B (filter_mul_step B (k (by omega)) t) (filter_mul_step B n (base_three_property_automorphism_valuation_transfer (by omega)))).trans ((A_compose_function_bound g (by omega)).trans l)) (to_onnf_abbrev D R _ s le_rfl) hc (hn D R _ s le_rfl)
end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.is_zariski_dense_subset
