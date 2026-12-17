module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

variable {G : ℕ → ℕ}

def triple_iterate_succ (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[3] (g + 1)

def scaled_triple_iterate (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * G (triple_iterate_succ G g)

def combined_bound_expr (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := e (scaled_triple_iterate G g) d + G (scaled_triple_iterate G g)

private theorem lift_growth_lower_bound_height_bound_implication_chain (hG : good_function_structure_probabilistic_independence_bounds G) (c : ℕ) : c + 2 ≤ G c :=
  (Nat.le_self_pow (by omega) (c + 2)).trans (hG.2 c)

private theorem grow_fun_quadratic_lower_bound (hG : good_function_structure_probabilistic_independence_bounds G) (c : ℕ) : (c + 2) * (c + 2) ≤ G c := by
  calc (c + 2) * (c + 2) = (c + 2) ^ 2 := (sq _).symm
    _ ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G c := hG.2 c

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  hG.1.monotone_iterate_of_le_map (by have := lift_growth_lower_bound_height_bound_implication_chain hG b; omega) hij

private theorem G_apply_iterate_bound (hG : good_function_structure_probabilistic_independence_bounds G) {x b k : ℕ} (hx : x ≤ G^[k] b) :
    G x ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem sum_iterate_bound (hG : good_function_structure_probabilistic_independence_bounds G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x + y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := grow_fun_quadratic_lower_bound hG (G^[k] b)
  nlinarith

private theorem product_iterate_bound (hG : good_function_structure_probabilistic_independence_bounds G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x * y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := grow_fun_quadratic_lower_bound hG (G^[k] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem factorial_le_G (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : n.factorial ≤ G n :=
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem iterate_chain_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {g b : ℕ} (hg : g ≤ b) :
    g + 1 ≤ G^[1] b ∧ G (triple_iterate_succ G g) ≤ G^[5] b ∧ scaled_triple_iterate G g ≤ G^[6] b := by
  have h1 : g + 1 ≤ G^[1] b := by
    have := lift_growth_lower_bound_height_bound_implication_chain hG g
    have := hG.1 hg
    simp only [Function.iterate_one]
    omega
  have h4 : triple_iterate_succ G g ≤ G^[4] b := by
    unfold triple_iterate_succ
    rw [show 4 = 3 + 1 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 3 h1
  have h5 : G (triple_iterate_succ G g) ≤ G^[5] b := G_apply_iterate_bound hG h4
  refine ⟨h1, h5, ?_⟩
  exact product_iterate_bound hG (h1.trans (iterate_monotone_teichmuller_lift_construction_3 hG b (by omega))) h5

private theorem complex_expression_iterate_bound (hG : good_function_structure_probabilistic_independence_bounds G) {g d b : ℕ} (hg : g ≤ b) (hd : d ≤ b) :
    G (scaled_triple_iterate G g + d) + (d * G (triple_iterate_succ G g) + 2 * d * (G (triple_iterate_succ G g)).factorial) ≤
      G^[9] b := by
  obtain ⟨-, h5, reduction_coordinate_height_dichotomy⟩ := iterate_chain_bounds hG hg
  have h_d_le_iterate_2 : d ≤ G^[5] b := hd.trans (iterate_monotone_teichmuller_lift_construction_3 hG b (Nat.zero_le 5))
  have h_derivation_apply : d ≤ G^[6] b := hd.trans (iterate_monotone_teichmuller_lift_construction_3 hG b (Nat.zero_le 6))
  have hf : (G (triple_iterate_succ G g)).factorial ≤ G^[6] b :=
    (factorial_le_G hG _).trans (G_apply_iterate_bound hG h5)
  have h_derivation_kernel : 2 * d ≤ G^[6] b := by
    rw [two_mul]
    exact sum_iterate_bound hG h_d_le_iterate_2 h_d_le_iterate_2
  have hdn : d * G (triple_iterate_succ G g) ≤ G^[7] b :=
    (product_iterate_bound hG h_d_le_iterate_2 h5).trans (iterate_monotone_teichmuller_lift_construction_3 hG b (by omega))
  have bilinear_form_action_on_basis : 2 * d * (G (triple_iterate_succ G g)).factorial ≤ G^[7] b := product_iterate_bound hG h_derivation_kernel hf
  have hsum : d * G (triple_iterate_succ G g) + 2 * d * (G (triple_iterate_succ G g)).factorial ≤ G^[8] b :=
    sum_iterate_bound hG hdn bilinear_form_action_on_basis
  have hs : G (scaled_triple_iterate G g + d) ≤ G^[8] b :=
    G_apply_iterate_bound hG (sum_iterate_bound hG reduction_coordinate_height_dichotomy h_derivation_apply)
  exact sum_iterate_bound hG hs hsum

private theorem log_factorial_le_factorial_real (d N : ℕ) :
    (d : ℝ) * N + 2 * d * Real.log (N.factorial : ℝ) ≤ (d : ℝ) * N + 2 * d * (N.factorial : ℝ) := by
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have nonvanishing_log_representation := Real.log_le_sub_one_of_pos hpos
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith

theorem tower_inequalities (hG : good_function_structure_probabilistic_independence_bounds G) (e : ℕ → ℕ → ℕ) (g d : ℕ) :
    g + 1 ≤ triple_iterate_succ G g ∧ G (G (G g)) ≤ triple_iterate_succ G g ∧ 0 < G (triple_iterate_succ G g) ∧ G (triple_iterate_succ G g) ≤ scaled_triple_iterate G g ∧
      (g + 1) * G (triple_iterate_succ G g) ≤ scaled_triple_iterate G g + 1 ∧ e (scaled_triple_iterate G g) d ≤ combined_bound_expr G e g d ∧
      G (triple_iterate_succ G g) ≤ combined_bound_expr G e g d := by
  have hc : ∀ c, c + 2 ≤ G c := lift_growth_lower_bound_height_bound_implication_chain hG
  have hi : g + 1 ≤ triple_iterate_succ G g := by
    have := iterate_monotone_teichmuller_lift_construction_3 hG (g + 1) (Nat.zero_le 3)
    simpa [triple_iterate_succ] using this
  have h3 : G (G (G g)) ≤ triple_iterate_succ G g := by
    have : G^[3] g ≤ G^[3] (g + 1) := hG.1.iterate 3 (Nat.le_succ g)
    simpa [triple_iterate_succ] using this
  have hp : 0 < G (triple_iterate_succ G g) := by have := hc (triple_iterate_succ G g); omega
  have h12 : G (triple_iterate_succ G g) ≤ scaled_triple_iterate G g := by
    unfold scaled_triple_iterate
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos g)
  refine ⟨hi, h3, hp, h12, ?_, Nat.le_add_right _ _, ?_⟩
  · unfold scaled_triple_iterate; omega
  · unfold combined_bound_expr
    have : triple_iterate_succ G g ≤ scaled_triple_iterate G g := by have := hc (triple_iterate_succ G g); omega
    have := hG.1 this
    omega

theorem real_inequality_transfer_schwarz_lemma_height_bounds {H X S E₀ : ℝ} {g a b d : ℕ} (hH : 0 ≤ H) (ha : 0 < a) (hab : (g + 1) * a ≤ b + 1)
    (h_continuous_on_6 : H ≤ a * (X + d * a)) (hS : S ≤ 1 / (b + 1) * H + E₀) : S ≤ 1 / (g + 1) * X + (E₀ + d * a) := by
  have hb : (0 : ℝ) < (g + 1) * a := by positivity
  have hab' : ((g + 1 : ℕ) : ℝ) * a ≤ (b + 1 : ℕ) := by exact_mod_cast hab
  push_cast at hab'
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hda : (0 : ℝ) ≤ d * a := by positivity
  have h1 : 1 / (b + 1) * H ≤ 1 / ((g + 1) * a) * H := by
    apply mul_le_mul_of_nonneg_right _ hH
    exact one_div_le_one_div_of_le hb hab'
  have h2 : 1 / ((g + 1) * a) * H ≤ 1 / (g + 1) * X + d * a / (g + 1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb]
    have : (1 / (g + 1 : ℝ) * X + d * a / (g + 1)) * ((g + 1) * a) = a * (X + d * a) := by
      field_simp
    rw [this]; exact h_continuous_on_6
  have h3 : d * a / (g + 1 : ℝ) ≤ d * a := div_le_self hda (by linarith)
  linarith

theorem lift_bound_with_log_factorial {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (combined_bound_expr G (shifted_bound_function_algebraic_independence_bounding G) g d) ≤ shifted_bound_function_algebraic_independence_bounding G' g d ∧ ∀ L : ℝ, 0 ≤ L →
      L + G (scaled_triple_iterate G g + d) + (d * G (triple_iterate_succ G g) + 2 * d * Real.log (G (triple_iterate_succ G g)).factorial) ≤
        L + G' (g + d) := by
  have hG := h.1
  have hb : G^[9] (g + d) ≤ G' (g + d) := (iterate_monotone_teichmuller_lift_construction_3 hG _ (by omega)).trans (h.2 _)
  refine ⟨?_, fun L _ => ?_⟩
  · obtain ⟨-, -, reduction_coordinate_height_dichotomy⟩ := iterate_chain_bounds hG (Nat.le_add_right g d)
    have h_derivation_apply : d ≤ G^[6] (g + d) :=
      (Nat.le_add_left d g).trans (iterate_monotone_teichmuller_lift_construction_3 hG _ (Nat.zero_le 6))
    have z_sub_x_ne_zero : G (scaled_triple_iterate G g + d) ≤ G^[8] (g + d) :=
      G_apply_iterate_bound hG (sum_iterate_bound hG reduction_coordinate_height_dichotomy h_derivation_apply)
    have h_m_bound_2 : G (scaled_triple_iterate G g) ≤ G^[8] (g + d) :=
      (G_apply_iterate_bound hG reduction_coordinate_height_dichotomy).trans (iterate_monotone_teichmuller_lift_construction_3 hG _ (by omega))
    have eval_sum_result_2 := G_apply_iterate_bound hG (sum_iterate_bound hG z_sub_x_ne_zero h_m_bound_2)
    unfold combined_bound_expr shifted_bound_function_algebraic_independence_bounding
    exact eval_sum_result_2.trans ((iterate_monotone_teichmuller_lift_construction_3 hG _ (by omega)).trans (h.2 _))
  · have hn := (complex_expression_iterate_bound hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_factorial_le_factorial_real d (G (triple_iterate_succ G g))
    push_cast at hn'
    linarith

theorem lift_growth_estimates_d1 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (combined_bound_expr G (fun g _ => G g) g d) ≤ G' g ∧ ∀ L : ℝ, 0 ≤ L →
      G (scaled_triple_iterate G g + d) * (1 + L) + (d * G (triple_iterate_succ G g) + 2 * d * Real.log (G (triple_iterate_succ G g)).factorial) ≤
        G' (g + d) * (1 + L) := by
  have hG := h.1
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨-, -, reduction_coordinate_height_dichotomy⟩ := iterate_chain_bounds hG (le_refl g)
    have h7 : G (scaled_triple_iterate G g) ≤ G^[7] g := G_apply_iterate_bound hG reduction_coordinate_height_dichotomy
    have h_sub_ne_zero := G_apply_iterate_bound hG (sum_iterate_bound hG h7 h7)
    unfold combined_bound_expr
    exact h_sub_ne_zero.trans ((iterate_monotone_teichmuller_lift_construction_3 hG _ (by omega)).trans (h.2 _))
  · have hb : G^[9] (g + d) ≤ G' (g + d) := (iterate_monotone_teichmuller_lift_construction_3 hG _ (by omega)).trans (h.2 _)
    have hn := (complex_expression_iterate_bound hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_factorial_le_factorial_real d (G (triple_iterate_succ G g))
    have nonvanishing_log_representation : 0 ≤ Real.log ((G (triple_iterate_succ G g)).factorial : ℝ) := Real.log_natCast_nonneg _
    push_cast at hn'
    have h_e_eq_zero : (0 : ℝ) ≤
        d * G (triple_iterate_succ G g) + 2 * d * Real.log ((G (triple_iterate_succ G g)).factorial : ℝ) := by
      positivity
    nlinarith

end bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
