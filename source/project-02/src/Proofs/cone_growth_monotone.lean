import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding reduction_axioms adelic_structure

private theorem g_is_expanding {G : ℕ → ℕ} (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h.2 b)

private theorem cone_product_bound {G : ℕ → ℕ} (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    x * y ≤ G b :=
  calc x * y ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := h.2 b

private theorem cone_iterate_monotone {G : ℕ → ℕ} (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (Function.id_le_iterate_of_id_le (fun c => (g_is_expanding h c).le) k b)

private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) (hg : g ≤ g') :
    bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem eval_vanishes_monotone {e e' : ℕ} {σ K : Type} [CommRing K] {t : σ → K} (h : bounded_algebraic_dependence e t)
    (he : e ≤ e') : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, ht⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb he, ht⟩

private theorem evaluation_divisibility_monotone {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hg

private theorem size_monotone_inductive_step_arithmetic {Q : System} {g g' : ℕ} (h : Q.has_nat_size g) (hg : g ≤ g') : Q.has_nat_size g' :=
  ⟨h.1.trans hg, fun i => ⟨poly_degree_monotone_algebraic_independence_bounding (h.2 i).1 hg, fun S => ⟨poly_degree_monotone_algebraic_independence_bounding ((h.2 i).2 S).1 hg,
    poly_degree_monotone_algebraic_independence_bounding ((h.2 i).2 S).2 hg⟩⟩⟩

private theorem genericity_monotone_in_degree_field {n g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : has_rational_expansion g z) (hg : g ≤ g') :
    has_rational_expansion g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s, hs.trans hg, w, fun l => evaluation_divisibility_monotone (hw l) hg, hgen⟩

private theorem cone_rank_monotone {n r s s' : ℕ} {X : transcendence_cone_data n} {e : Fin r → X.K} (h : X.good_tuple_structure_truncated_gauge_approximation s e) (hs : s ≤ s') :
    X.good_tuple_structure_truncated_gauge_approximation s' e :=
  ⟨h.1.trans hs, fun i => evaluation_divisibility_monotone (h.2 i) hs⟩

private theorem mono_exponent_x {Q : System} {n s s' : ℕ} {X : transcendence_cone_data n} {x : Fin Q.N → X.K} (h : Q.valuation_compatibility_state_machine_expansion X s x)
    (hs : s ≤ s') : Q.valuation_compatibility_state_machine_expansion X s' x := by
  obtain ⟨hQ, homogeneous_submodule_as_span, ⟨existence_special_eigenvector, h_splits_2, hc, hp₀, hτ⟩, hz⟩ := h
  refine ⟨size_monotone_inductive_step_arithmetic hQ hs, genericity_monotone_in_degree_field homogeneous_submodule_as_span hs, ⟨existence_special_eigenvector, h_splits_2, hc.trans (by exact_mod_cast hs), hp₀, hτ⟩,
    fun z hz' => ⟨cone_rank_monotone (hz z hz').1 hs, fun p hp => ?_⟩⟩
  obtain ⟨a, ha, house_pow_le_pow_house⟩ := (hz z hz').2 p hp
  exact ⟨a, evaluation_divisibility_monotone ha hs, house_pow_le_pow_house⟩

private theorem cone_over_monotone {n s s' : ℕ} {X : transcendence_cone_data n} {E F : Type} [Field E] [Field F] [Algebra F E] {z : ring_hom_data X.K E}
    (h : X.Over z F s) (hs : s ≤ s') : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := h
  exact ⟨hn.trans hs, hτ, r, w, cone_rank_monotone hw hs, hgen, hadj⟩

theorem cone_property_main : cone_system_growth_property := by
  intro hP h_comap_aeval hSM G G' hG h_total_deg_zero h_one_le_max h_impl_prop g Q hQ hL hF F _ _ total_coeff_degree x S existence_special_eigenvector hS cone_satisfaction
  obtain ⟨hbase, -, hnz, -⟩ := hL.point F x existence_special_eigenvector
  obtain ⟨p₀, hp₀, hx₀⟩ := hnz _ hbase
  have hwt : 0 < Q.wt p₀ := hL.weights.2.2 p₀ hp₀
  have hN : Q.N ≤ g := by have := hQ.1; omega
  obtain ⟨s, n, T, hgs, hnN, obtain_decomp_2, h_extra_60, halg⟩ :=
    h_total_deg_zero g Q.N F (fun p => Q.pow x p / Q.pow x p₀) hN
  have hs1 : s ≤ G s := (g_is_expanding hG s).le
  have not_bounded_alg_dep : ¬ bounded_algebraic_dependence (G (G^[3] s)) fun l => Q.pow x (T l) / Q.pow x p₀ := fun h =>
    h_extra_60 (eval_vanishes_monotone h (by
      rw [← Function.iterate_succ_apply' G 3 s]
      exact cone_iterate_monotone hG (by norm_num) s))
  obtain ⟨X, E, _, _, _, z, x', l_prime_exists, h_deg_le_e, h_second_intro, symplectic_faithful, h_index_var, h_intro_var_55, h_bound_97⟩ :=
    h_one_le_max s (G^[3] s) n Q F x p₀ T (size_monotone_inductive_step_arithmetic hQ hgs) hL existence_special_eigenvector hwt hx₀ (hnN.trans (hN.trans hgs))
      (hs1.trans ((g_is_expanding hG _).le.trans (g_is_expanding hG _).le)) not_bounded_alg_dep halg
  have := l_prime_exists
  have pfaffian_as_determinant_of_submatrix : G s ≤ G (G s) := (g_is_expanding hG (G s)).le
  have h_finrank_bound_8 : finrank ℚ E ≤ G (G s) := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    exact cone_product_bound hG (total_coeff_degree.trans (hgs.trans hs1)) h_deg_le_e
  obtain ⟨a, b, ha, hb, hfin, hle⟩ := h_impl_prop (G (G s)) n Q X F E z x' S hL hF (mono_exponent_x h_index_var pfaffian_as_determinant_of_submatrix)
    (cone_over_monotone h_second_intro pfaffian_as_determinant_of_submatrix) h_finrank_bound_8 symplectic_faithful hS h_bound_97 fun v frame_derivative_formula hW => h_comap_aeval Q F E x (z.val ∘ x') S hL h_intro_var_55 cone_satisfaction v frame_derivative_formula hW
  obtain ⟨E₁, _, _, _, a₁, b₁, ha₁, hb₁, h_compatibility_2, hle₁⟩ := hSM Q F E x (z.val ∘ x') _ hL h_intro_var_55 ⟨a, b, ha, hb, hfin, hle⟩
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, a₁, b₁, ha₁, hb₁, h_compatibility_2, hle₁.trans ?_⟩
  have hprime : 0 ≤ sum_log_abs_norm_places S := (hP.1 F S S).1
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h_g_dominates : (g : ℝ) ≤ (G (G s) : ℝ) := by exact_mod_cast hgs.trans (hs1.trans pfaffian_as_determinant_of_submatrix)
  have hε : (1 : ℝ) / ((G (G s) : ℕ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hB : (G (G (G s)) : ℝ) ≤ (G' g : ℝ) := by
    have : G (G (G s)) ≤ G^[99] s := by
      show G^[3] s ≤ _
      exact cone_iterate_monotone hG (by norm_num) s
    exact_mod_cast this.trans obtain_decomp_2
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr

end bounded_height_framework.height_bound_conjectures_2.Cone
