module
public import Proofs.witt_eval_approximation

public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem monotone_in_degree_ball_containment_algebraic_dependence {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem decomposition_data_ball_containment_transcendence.card_bound_monotone {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : decomposition_data_ball_containment_transcendence ι}
    {g g' : ℕ} (h : 𝒟.conditions g) (hg : g ≤ g') : 𝒟.conditions g' where
  card_le := h.card_le.trans hg
  bounded l := ⟨(h.bounded l).1.trans hg, fun k => monotone_in_degree_ball_containment_algebraic_dependence ((h.bounded l).2 k) hg⟩
  pos := h.pos
  field_ext_data_2 := monotone_in_degree_ball_containment_algebraic_dependence h.field_ext_data_2 hg
  wronskian_dvd_e := h.wronskian_dvd_e
  lead_dvd_e := h.lead_dvd_e

private theorem growth_lower_bound_linear_ball_containment_transcendence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 11 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  rcases x with _ | x
  · norm_num
  · have h3 : 11 * (x + 1) + 2 ≤ (x + 1 + 2) ^ 3 := by
      ring_nf
      nlinarith [Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 2)]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem growth_function_at_least_identity {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem iterate_growth_monotone_ball_containment_transcendence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact growth_function_at_least_identity hG _

private theorem lift_lower_bound_ball_containment_transcendence_3 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 9 * G g + 2 ≤ G' g :=
  calc 9 * G g + 2 ≤ 11 * G g + 2 := by omega
    _ ≤ G^[2] g := growth_lower_bound_linear_ball_containment_transcendence hL.1          _
    _ ≤ G^[99] g := iterate_growth_monotone_ball_containment_transcendence hL.1         (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem lift_superadditive_bound {G G' : ℕ → ℕ} (hL : Lift G G') (g a : ℕ) :
    G ((g + 1) * (a + 1)) + (G ((g + 1) * (a + 1)) + (9 * G g + 2)) ≤ G' (g + a) := by
  have hg : G g ≤ G ((g + 1) * (a + 1)) := hL.1.1 (by nlinarith)
  have h1 : (g + 1) * (a + 1) ≤ G (g + a) :=
    calc (g + 1) * (a + 1) ≤ (g + a + 2) ^ 2 := by nlinarith
      _ ≤ (g + a + 2) ^ (g + a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (g + a) := hL.1.2 _
  calc _ ≤ 11 * G ((g + 1) * (a + 1)) + 2 := by omega
    _ ≤ G (G ((g + 1) * (a + 1))) := growth_lower_bound_linear_ball_containment_transcendence     hL.1 _
    _ ≤ G^[3] (g + a) := hL.1.1 (hL.1.1 h1)
    _ ≤ G^[99] (g + a) := iterate_growth_monotone_ball_containment_transcendence hL.1           (by norm_num) _
    _ ≤ G' (g + a) := hL.2 _

private theorem monotone_in_gamma_ball_containment_transcendence (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {κ : Type}
    {dep : κ → ℕ} {ω : κ → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => (mem_closed_sublevel_iff (p := p)).2 fun a ha => ((mem_closed_sublevel_iff (p := p)).1 hQ a ha).trans h

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type}

private theorem frobenius_polynomial_pow (hC : coeff_truncation_and_eval_property) (f : MvPolynomial ι ℤ) (n : ℕ) :
    def_witt_coeff_power p K (f ^ n) = def_witt_coeff_power p K f ^ n := by
  rw [(hC p K ι (f ^ n)).2.1, (hC p K ι f).2.1, map_pow, map_pow]

private theorem frobenius_eval_eq_coeff_pow_p (hC : coeff_truncation_and_eval_property) (x : tree_truncation_data p ι K) (f : MvPolynomial ι ℤ) :
    ev K _ x (def_witt_coeff_power p K f) = (aeval x f).coeff 0 ^ p := by
  rw [def_witt_coeff_power, map_pow, (hC p K ι f).2.2 K x 0 two_pos]

private theorem frobenius_X_in_ideal (hC : coeff_truncation_and_eval_property) (u : ι) :
    def_witt_coeff_power p K (X u) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 1 := by
  have h0 := ((hC p K ι (X u)).1 1 1 1 (totalDegree_X u).le zero_le_one fun _ => le_rfl).1
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa [def_witt_coeff_power, hp] using pow_mem_valuation_set_graded_ideal_witt_constructions_2 h0 p

theorem lift_preserves_graph_property : nullity_monotonicity := by
  intro hC hRS G G' hL h_contradiction hN ι _ _ 𝒟 g hg
  obtain ⟨hS, hrel, det_ratio_eq, -⟩ := h_contradiction ι 𝒟 g hg
  refine ⟨9 * G g + 2, lift_lower_bound_ball_containment_transcendence_3 hL g, fun a => ?_⟩
  obtain ⟨e, he, hNF⟩ := hN ι 𝒟 ((g + 1) * (a + 1)) (decomposition_data_ball_containment_transcendence.card_bound_monotone hg (by nlinarith))
  refine ⟨e, G ((g + 1) * (a + 1)) + (9 * G g + 2),
    (Nat.add_le_add_right he _).trans (lift_superadditive_bound hL g a),
    fun p _ K _ _ _ hp u τ t₀ γ P R x₀ hτ symplectic_period_result hP hR hV hx₀ kernel_nonzero => ?_⟩
  have good_point_eval : ∀ x : tree_truncation_data p ι K, good_point_with_nonzero_eval (Set.range 𝒟.rel) 𝒟.E x →
      good_point_with_nonzero_eval (Set.range 𝒟.rel) 𝒟.wronskian_bracket x := by
    rintro x ⟨hx, hxE⟩
    obtain ⟨q, hq⟩ := hg.wronskian_dvd_e
    refine ⟨hx, fun h0 => hxE ?_⟩
    rw [hq, map_mul, WittVector.mul_coeff_zero, h0, zero_mul]
  have hx₁ := good_point_eval x₀ hx₀
  have h_wronskian_ne_zero : (def_witt_eval_poly p K 𝒟.wronskian_bracket).coeff 0 ≠ 0 := fun h => hx₁.2 (by
    rw [← (hC p K ι 𝒟.wronskian_bracket).2.2 K x₀ 0 two_pos, h, map_zero])
  obtain ⟨𝒯, hT⟩ := hRS ι _ 𝒟.rel 𝒟.wronskian_bracket (G g) hS (fun l => (hrel l).1) det_ratio_eq.1 p K hp h_wronskian_ne_zero
  have h_sum_le_tower : ((a * g : ℕ) : ℝ) ≤ G ((g + 1) * (a + 1)) := by
    exact_mod_cast (by nlinarith : a * g ≤ (g + 1) * (a + 1)).trans (growth_function_at_least_identity hL.1 _)
  have total_coeff_degree : ∀ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 g,
      𝒯 (Q ^ a) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((G ((g + 1) * (a + 1)) + (9 * G g + 2) : ℕ) : ℝ) := by
    intro Q hQ
    refine monotone_in_gamma_ball_containment_transcendence p K ?_
      (hT.degree 1 1 _ zero_le_one (fun _ => by simp) _ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hQ a))
    push_cast at h_sum_le_tower ⊢
    linarith
  have hu := frobenius_X_in_ideal p K hC u
  have hA : P ^ a - def_witt_coeff_power p K (X u) ^ a * R ^ a ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 ((g + 1) * (a + 1) : ℕ) := by
    refine Submodule.sub_mem _ (monotone_in_gamma_ball_containment_transcendence p K ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hP a))
      (monotone_in_gamma_ball_containment_transcendence p K ?_ (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hu a) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hR a)))
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_forall_b_y := hT.null _ _ (hNF p K _ hA fun x hx => by
    rw [map_sub, map_mul, map_pow, map_pow, map_pow, frobenius_eval_eq_coeff_pow_p p K hC, aeval_X, hV x hx, mul_pow,
      sub_self])
  have key : 𝒯 (def_witt_coeff_power p K 𝒟.E ^ e * (P ^ a - def_witt_coeff_power p K (X u) ^ a * R ^ a)) =
      def_witt_coeff_power p K 𝒟.E ^ e * (𝒯 (P ^ a) - def_witt_coeff_power p K (X u) ^ a * 𝒯 (R ^ a)) := by
    rw [← frobenius_polynomial_pow p K hC 𝒟.E e, hT.commutes_with_t, map_sub, ← frobenius_polynomial_pow p K hC (X u) a, hT.commutes_with_t]
  refine ⟨𝒯 (P ^ a), 𝒯 (R ^ a), hT.degree τ t₀ _ ((hτ u).1.trans (hτ u).2) hτ _ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 symplectic_period_result a),
    total_coeff_degree P hP, total_coeff_degree R hR, key ▸ h_forall_b_y, ?_⟩
  rw [hT.value x₀ hx₁, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hx₁.2) (pow_ne_zero _ kernel_nonzero)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
