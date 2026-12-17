module
public import Proofs.modified_derivative_jacobian
public import Proofs.mv_polynomial_l1_norm
public import Proofs.valuation_height_estimates
public import Proofs.linear_form_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.adelic_transcendence_setup (weighted_norm_adelic_transcendence_setup)
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.valuation_height_estimates bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.linear_form_height_main

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

theorem growth_lower_bound_power {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem g_lower_bound_linear {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := growth_lower_bound_power hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega

theorem thousand_le_double_iterate {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := growth_lower_bound_power hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega

theorem iterate_growth_lower_bound_field_lifting_and_implicit_function {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := g_lower_bound_linear hG b; omega).trans (iterate_growth_lower_bound_field_lifting_and_implicit_function hG k (G b))

theorem iterate_bounded_by_other {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (iterate_growth_lower_bound_field_lifting_and_implicit_function h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b

theorem pointwise_domination {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (b : ℕ) : G b ≤ G' b :=
  iterate_bounded_by_other h (i := 1) (by norm_num) b

theorem power_of_le_two_power (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem add_four_le_sq_add_two (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith

theorem add_le_mul_of_ge_two {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem power_bound_by_grassmann {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := add_four_le_sq_add_two _
  have h1 := growth_lower_bound_power h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := iterate_bounded_by_other h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2

theorem opaque_bound_by_double_exponential (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    option_elimination_reduction.aux_bound_exp M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold option_elimination_reduction.aux_bound_exp
  refine (power_of_le_two_power _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring

theorem triple_iterate_bound_by_grassmann {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g : ℕ) :
    option_elimination_reduction.iterated_aux_bound (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with matrix_def_proof
  set Q := a + M + 4 with q_zero_eq
  have hM : 1000 ≤ M := thousand_le_double_iterate h.1 _
  have h_iterate_lower_bound : Q ^ 8 ≤ G' g := power_bound_by_grassmann h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) h_iterate_lower_bound)
  have bilinear_form_action_on_e_j := opaque_bound_by_double_exponential M Q (by omega)
  have h_aux_bound_ge_two : 2 ≤ option_elimination_reduction.aux_bound_exp M M := by
    unfold option_elimination_reduction.aux_bound_exp
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have h_pow_ineq_3 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have eval_rename_sum_inr_eq_aeval_map : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := h_pow_ineq_3
  have hbase : option_elimination_reduction.aux_bound_exp M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc option_elimination_reduction.aux_bound_exp M M + (M + 1) + 3 ≤ option_elimination_reduction.aux_bound_exp M M * (M + 4) := by
          have := add_le_mul_of_ge_two h_aux_bound_ge_two (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul bilinear_form_action_on_e_j Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold option_elimination_reduction.iterated_aux_bound
  conv_lhs => unfold option_elimination_reduction.aux_bound_exp
  calc (option_elimination_reduction.aux_bound_exp M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) eval_rename_sum_inr_eq_aeval_map

theorem poly_inequality_two_n_plus_one {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have h_thousand_le : G g ≤ G (G (G g)) := iterate_growth_lower_bound_field_lifting_and_implicit_function h.1 2 (G g)
  have h_iterate_monotone : G (G g) ≤ G (G (G g)) := iterate_growth_lower_bound_field_lifting_and_implicit_function h.1 1 (G (G g))
  have h_iterate_lower_bound := power_bound_by_grassmann h g
  set M := G (G (G g)) with matrix_def_proof
  set Q := a + M + 4 with q_zero_eq
  have hM : 1000 ≤ M := thousand_le_double_iterate h.1 _
  set C_times_plus_T_pow := option_elimination_reduction.aux_bound_exp M M with h_c_times_t_pow
  have bilinear_form_action_on_e_j : C_times_plus_T_pow ≤ 2 ^ (8 * Q ^ 4) := opaque_bound_by_double_exponential M Q (by omega)
  have exp_nilpotent_intertiner : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have integral_valued_implies_bounded_denominator : 1 ≤ Q := by omega
  have norm_inv_two_rat_le_one : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right integral_valued_implies_bounded_denominator (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right integral_valued_implies_bounded_denominator (by norm_num)
  have six_fifths_q_le_pow5 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have j_div_bound : 13 ≤ Q ^ 5 := by omega
  have h_pow_ineq_3 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : C_times_plus_T_pow ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc C_times_plus_T_pow ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left bilinear_form_action_on_e_j M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right integral_valued_implies_bounded_denominator exp_nilpotent_intertiner
      _ ≤ 2 ^ (Q * Q) := power_of_le_two_power Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : C_times_plus_T_pow ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have bounded_rational_projection_from_linear_map : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have reduction_coordinate_height_dichotomy : (C_times_plus_T_pow ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : C_times_plus_T_pow ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left bilinear_form_action_on_e_j 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with h_e_def_2
  have hP : (C_times_plus_T_pow ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * C_times_plus_T_pow ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul reduction_coordinate_height_dichotomy h3) hsq
      _ = 2 ^ E := by rw [h_e_def_2, pow_add, pow_add]
  have h1P : 1 + (C_times_plus_T_pow ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * C_times_plus_T_pow ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have canonical_in_open : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have ineq_bound : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [h_e_def_2]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul canonical_in_open h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) ineq_bound

theorem lift_double_iterate_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := growth_lower_bound_power h.1 (G g)
  have h2 : G (G g) ≤ G' g := iterate_bounded_by_other h (i := 2) (by norm_num) g
  have hG := thousand_le_double_iterate h.1 g
  have integrality_from_condition : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with hu_def
  have h_pow_le_pow_9 : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := h_pow_le_pow_9.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := h_pow_le_pow_9.trans (h1.trans h2)

theorem monotone_number_field_degree_bound {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : height_bound_exists_diophantine_approximation_framework_2 e R t) : height_bound_exists_diophantine_approximation_framework_2 e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩

theorem eval_vanishes_monotone {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift he hb, hz⟩

omit [Fintype σ] [DecidableEq σ] in
theorem system_condition_monotone_degree (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.size_bound_class ρ g) : 𝒮.size_bound_class ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), bounded_univariate_poly_of_mv g q → bounded_univariate_poly_of_mv g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift hg (hρ i)⟩

theorem integral_composition {τ τ' : Type} {g : ℕ} {w : τ → ℚ} (f : τ' → τ) {v : ℚ}
    (h : bounded_rational_expression g (w ∘ f) v) : bounded_rational_expression g w v := by
  obtain ⟨p, q, hp, hq, kernel_nonzero, heq⟩ := h
  refine ⟨rename f p, rename f q, polynomial_l1_norm_height.degree_bound_rename_injective hp f, polynomial_l1_norm_height.degree_bound_rename_injective hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem height_nonneg_height_reduction_main_theorem (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3

namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3 bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.valuation_height_estimates
  bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.linear_form_height_main

theorem universal_conclusion_with_power_holds_number_field_approximation_and_witt_vectors : number_field_height_bound := by
  intro hT hS h_intro_var_24 a G G' reduce_polynomial_identity_to_S h_smooth_param h_dim_bound_2 h_tau_2 h_moment_condition σ _ _ r 𝓛 g x V A ha hρ hsize h_extra_17
  choose ρ hρ using hρ
  have hG : ∀ b, b + 2 ≤ G b := g_lower_bound_linear reduce_polynomial_identity_to_S.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have h_log_height_sum : 1 ≤ 𝓛.conductor_sum := by
    unfold system_data.conductor_sum
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => height_nonneg_height_reduction_main_theorem (𝓛.c k)]
  have hgg : G g ≤ G' g := pointwise_domination reduce_polynomial_identity_to_S g
  have house_pow_le_pow_house : (G' g : ℝ) ≤ 2 ^ G' g := by exact_mod_cast (Nat.lt_two_pow_self).le
  rcases h_smooth_param σ r 𝓛 g x V A ρ ha' hρ hsize h_extra_17 with hrel | ⟨γ, _, 𝒮, c, ϑ, h_intro_68, hc, complex_sign_to_zmod2, hreg, hypothesis_name, hq,
    h_reg_3, hlast⟩
  · exact Or.inr (Or.inl (monotone_number_field_degree_bound hgg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgg.trans Nat.lt_two_pow_self.le)) (by linarith)) hrel))
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with h_t_def_2
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  set m := G (G (G g)) with hm
  have measurable_g : Monotone G := reduce_polynomial_identity_to_S.1.1
  have h1 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have h_size_param_class : 𝒮.size_bound_class ρ (G (G g)) := system_condition_monotone_degree 𝒮 ρ h1 h_intro_68
  obtain ⟨κ, _, V', h_v_prime, hV'⟩ := h_moment_condition γ σ 𝓛.s r (G g) 𝒮 ρ 𝓛.e ha' h_intro_68
  obtain ⟨ι, κ₂, _, _, Y, hι, h_kappa_prop, hY⟩ := h_tau_2 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl h_size_param_class
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have h_card_sum : card (γ ⊕ Bool) ≤ m := by
    have := h_intro_68.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' h_card_sum hι (fun i => polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift h2 (h_v_prime i))
    (fun i => polynomial_l1_norm_height.degree_bound_rename_injective (h_kappa_prop i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_level_bounds, co_intertwining⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_total_degree_bound_4, hw⟩ := h_dim_bound_2 γ σ Ω 𝓛.s r (G g) 𝒮 ρ 𝓛.e (c' ∘ Sum.inl) (t' ∘ 𝓛.e) (c' (.inr true))
        ha' h_intro_68 hvalid h_level_bounds (by rw [co_intertwining]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ h_total_degree_bound_4 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  obtain ⟨y₀, hy₀⟩ := (hV' ℚ (x ∘ Sum.inl) c ϑ).2 ⟨complex_sign_to_zmod2, hreg, by
    show 𝒮.single_entry_row c t ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [hypothesis_name]⟩
  set Ω := AlgebraicClosure ℚ
  rcases hT' Ω (algebraMap ℚ Ω ∘ (x ∘ Sum.inl)) (algebraMap ℚ Ω ∘ Sum.elim c fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with h_extra_26 | ⟨h_comp_x, h_y_in_omega⟩
  · left
    refine eval_vanishes_monotone (triple_iterate_bound_by_grassmann reduce_polynomial_identity_to_S g) ?_
    obtain ⟨H, hH, hb, hz⟩ := h_extra_26
    refine ⟨H, hH, hb, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have h_solution_exists : option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz Y (algebraMap ℚ (AlgebraicClosure ℚ) ∘ c) := by
    refine ⟨h_comp_x, fun i => ?_⟩
    have := h_y_in_omega i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, coeff_degree_prop, im_norm_product_bound, total_coeff_degree, aux_bound, h_y_witness⟩ := hS γ ι κ₂ ℚ m m Y c hι (fun i => h_kappa_prop i) h_solution_exists
  obtain rfl : coeff_degree_prop = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨z, q, t₀, h_total_degree_bound_4, hw, hzy, hq_mem⟩ := (hY E (algebraMap ℚ E ∘ c)).2 im_norm_product_bound h_y_witness
  classical
  set C_times_plus_T_pow := option_elimination_reduction.aux_bound_exp m m
  set N := C_times_plus_T_pow ^ m + m + (G (G g) + 1) ^ ((card σ + r) ^ 𝓛.s + 1)
  set h := (C_times_plus_T_pow : ℝ) ^ 3 * (1 + ∑ j, ht (c j))
  have hsum : ∑ j, ht (c j) ≤ G g * (G g * 𝓛.conductor_sum) := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, (G g * 𝓛.conductor_sum) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * 𝓛.conductor_sum) := by simp
      _ ≤ G g * (G g * 𝓛.conductor_sum) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_intro_68.1) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have bilinear_form_action_on_e_j : 1 ≤ C_times_plus_T_pow := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (C_times_plus_T_pow : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast bilinear_form_action_on_e_j)
    have : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => height_nonneg_height_reduction_main_theorem (c j)
    nlinarith
  obtain ⟨z', m₀, m₁, h0, h_coeff_eq_8, nonvanishing_log_representation, h_z_prime, span_quotient_mk_eq_bot, norm_product_bound⟩ := h_intro_var_24 γ σ E 𝓛.s r (G (G g)) N 𝒮 ρ c h
    (Finset.univ.image im_norm_product_bound) z q t₀ h_total_degree_bound_4 hw (total_coeff_degree.trans (by simp only [N]; omega)) ((Finset.card_image_le).trans (by
      simp only [Finset.card_univ, N]; omega)) (by simp only [N]; omega) hh
    (by simpa using fun l => aux_bound l) (fun b k => by simpa using hzy b k)
    (fun b I l k α => by simpa using hq_mem b I l k α)
  have hK : G g * (1 + (N + 2) ^ 6 * C_times_plus_T_pow ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    poly_inequality_two_n_plus_one reduce_polynomial_identity_to_S g (card σ) r 𝓛.s hs ha
  set K : ℕ := (N + 2) ^ 6 * C_times_plus_T_pow ^ 3 * (1 + G g ^ 2) with h_k_def
  have h_witt_eq : h = (C_times_plus_T_pow : ℝ) ^ 3 * (1 + ∑ j, ht (c j)) := rfl
  clear_value K h N C_times_plus_T_pow
  have one_le_g_g : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.le_add_left 1 1).trans ((Nat.le_add_left _ _).trans (hG g))
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hh' : ((N : ℝ) + 2) ^ 6 * h ≤ K * 𝓛.conductor_sum := by
    have hsum' : 1 + ∑ j, ht (c j) ≤ (1 + (G g : ℝ) ^ 2) * 𝓛.conductor_sum := by nlinarith
    calc ((N : ℝ) + 2) ^ 6 * h = ((N : ℝ) + 2) ^ 6 * C_times_plus_T_pow ^ 3 * (1 + ∑ j, ht (c j)) := by rw [h_witt_eq]; ring
      _ ≤ ((N : ℝ) + 2) ^ 6 * C_times_plus_T_pow ^ 3 * ((1 + (G g : ℝ) ^ 2) * 𝓛.conductor_sum) := by gcongr
      _ = K * 𝓛.conductor_sum := by rw [h_k_def]; push_cast; ring
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ ((N : ℝ) + 2) ^ 6 * h := mul_nonneg (by positivity) (by linarith)
  have hΛ : ((N : ℝ) + 2) ^ 6 * h ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.conductor_sum := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (K : ℝ) * 𝓛.conductor_sum ≤ G g * (1 + K) * 𝓛.conductor_sum :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h4 : (G g : ℝ) * (1 + K) * 𝓛.conductor_sum ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.conductor_sum :=
      mul_le_mul_of_nonneg_right hKr (by linarith)
    linarith
  rcases hlast E z' t₀ h_total_degree_bound_4 _ h_z_prime hw.2.1 span_quotient_mk_eq_bot with hrel | h_deformation
  · refine Or.inr (Or.inl (monotone_number_field_degree_bound hgg ?_ hrel))
    rw [abs_of_nonneg height_bound_with_discriminant_height_and_lattice_definitions]
    calc (G g : ℝ) * (𝓛.conductor_sum + ((N : ℝ) + 2) ^ 6 * h) ≤ G g * (𝓛.conductor_sum + K * 𝓛.conductor_sum) := by gcongr
      _ = G g * (1 + K) * 𝓛.conductor_sum := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by linarith)
  refine Or.inr (Or.inr ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => (z' p.1 p.2 : ℚ), card σ,
    fun b l => x l * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (lift_double_iterate_lower_bound reduce_polynomial_identity_to_S g (card γ) (card σ) r 𝓛.s h_intro_68.1 hs ha).2
  · rintro (k | ⟨b, k⟩)
    · refine (hc k).trans ?_
      push_cast
      gcongr
      exact (Nat.cast_le.mpr hgg).trans house_pow_le_pow_house
    · exact (h_z_prime b k).trans hΛ
  · intro b l
    refine approx_monotone_in_bound_v2 (lift_double_iterate_lower_bound reduce_polynomial_identity_to_S g (card γ) (card σ) r 𝓛.s h_intro_68.1 hs ha).1 ?_
    refine height_rational_estimate 𝒮 c t ϑ _ l _ (G g) (Sum.elim (fun k => .inl (.inl k)) fun j => .inr (.inl (𝓛.e j)))
      ?_ (fun k => .inl (.inr (b, k))) rfl (.inr l) h_intro_68.2.1 h_intro_68.2.2.1 (h_intro_68.2.2.2.1 l)
      (integral_composition (Sum.map Sum.inl id) ?_) hreg
    · funext k
      rcases k with k | j <;> rfl
    · convert hq using 2
      funext k
      rcases k with k | j <;> rfl
  · exact opaque_large_main_theorem 𝓛 x V A h_extra_17 ρ hρ 𝒮 c ϑ hypothesis_name h_reg_3 z' m₀ m₁ h0 h_coeff_eq_8 _ (nonvanishing_log_representation.trans hΛ) h_deformation
      (norm_product_bound t ϑ hreg)

end bounded_height_framework.V.four_distinct_indices
