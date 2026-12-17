module
public import Proofs.differential_transcendence_construction
public import Proofs.variable_power_ideal
public import Proofs.galois_descent_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace bezout_from_domination

section Bounds
variable {G G' : ℕ → ℕ}

private theorem grow_gt_id (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (grow_gt_id hG _).le

private theorem iterate_growth_bound_growing_function_iteration_bounds (hG : good_function_structure_probabilistic_independence_bounds G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := grow_gt_id hG (G^[n] b)
    omega

private theorem iterate_bound_under_domination (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 g (by have := iterate_growth_bound_growing_function_iteration_bounds left_kernel_of_one_minus_eps.1 g 99; omega)
  have h3 : iterated_99_composition G g ≤ G' g := by simpa using left_kernel_of_one_minus_eps.2 g
  exact h2.trans h3

private theorem pow_le_G (hG : good_function_structure_probabilistic_independence_bounds G) {x e : ℕ} (he : e ≤ x + 2) : x ^ e ≤ G x :=
  calc x ^ e ≤ (x + 2) ^ e := Nat.pow_le_pow_left (by omega) _
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G x := hG.2 x

theorem iterate_bound_two_conclusions (hG : good_function_structure_probabilistic_independence_bounds G) {g n k m N : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hm : m ≤ g)
    (hN : N ≤ (n * m + 1) ^ n) :
    N + m ≤ G^[4] g ∧ (k * (N + m + 1) ^ n + 1) ^ 3 ≤ G^[4] g := by
  have bounded_rational_projection_from_linear_map : G^[4] g = G (G (G (G g))) := rfl
  rw [bounded_rational_projection_from_linear_map]
  set t := G g with ht
  set T := G t with hT
  set V := G T with hV
  have hgt : g + 2 ≤ t := by
    have := hG.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have htT : t < T := grow_gt_id hG t
  have h_quad_relation : T < V := grow_gt_id hG T
  have hVW : V < G V := grow_gt_id hG V
  have ha : n * m + 1 ≤ t := by
    have h1 : n * m ≤ g * g := Nat.mul_le_mul hn hm
    have h2 : g * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have aeval_cone_gen_resultant : N ≤ t ^ t :=
    hN.trans ((Nat.pow_le_pow_left ha n).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hb : N + m + 1 ≤ T := by
    have h1 : t ^ t ≤ (t + 2) ^ t := Nat.pow_le_pow_left (by omega) _
    have h2 : (t + 2) ^ (t + 2) = (t + 2) ^ t * (t + 2) ^ 2 := pow_add _ _ _
    have h3 : 1 ≤ (t + 2) ^ t := Nat.one_le_pow _ _ (by omega)
    have h4 := hG.2 t
    have h5 : (t + 2) ^ t + t + 1 ≤ (t + 2) ^ t * (t + 2) ^ 2 := by
      have hQ : t + 4 ≤ (t + 2) ^ 2 := by nlinarith
      have reduction_coordinate_height_dichotomy := Nat.mul_le_mul_left ((t + 2) ^ t) hQ
      have h7 : t ≤ (t + 2) ^ t * t := Nat.le_mul_of_pos_left t h3
      have z_sub_x_ne_zero : (t + 2) ^ t * (t + 4) = (t + 2) ^ t * t + 4 * (t + 2) ^ t := by ring
      omega
    omega
  have hc : k * (N + m + 1) ^ n + 1 ≤ V := by
    have h1 : (N + m + 1) ^ n ≤ T ^ T :=
      (Nat.pow_le_pow_left hb n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : k * (N + m + 1) ^ n ≤ T * T ^ T := Nat.mul_le_mul (by omega) h1
    have h4 : T * T ^ T ≤ (T + 2) ^ (T + 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_left (by omega) _
    have h5 : (T + 2) ^ (T + 2) = (T + 2) ^ (T + 1) * (T + 2) := pow_succ _ _
    have reduction_coordinate_height_dichotomy : 1 ≤ (T + 2) ^ (T + 1) := Nat.one_le_pow _ _ (by omega)
    have h7 := hG.2 T
    have z_sub_x_ne_zero : (T + 2) ^ (T + 1) + 1 ≤ (T + 2) ^ (T + 1) * (T + 2) := by
      have h_sub_ne_zero : (T + 2) ^ (T + 1) * (T + 2) = (T + 2) ^ (T + 1) * T + 2 * (T + 2) ^ (T + 1) := by ring
      omega
    omega
  refine ⟨by omega, ?_⟩
  calc (k * (N + m + 1) ^ n + 1) ^ 3 ≤ V ^ 3 := Nat.pow_le_pow_left hc 3
    _ ≤ G V := pow_le_G hG (by omega)

end Bounds

theorem multivariate_polynomial_nonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ polynomial_log_height p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

end bezout_from_domination

open bezout_from_domination in
theorem main_result_106 : bezout_from_domination := by
  intro G G' left_kernel_of_one_minus_eps g m F ι κ _ _ _ _ f hcard hf h0 b
  classical
  have hG := left_kernel_of_one_minus_eps.1
  have hS : 0 ≤ ∑ j, polynomial_log_height (f j) + (finrank ℚ F : ℝ) :=
    add_nonneg (Finset.sum_nonneg fun j _ => multivariate_polynomial_nonneg _) (Nat.cast_nonneg _)
  have h4 : G^[4] g ≤ G' g := iterate_bound_under_domination left_kernel_of_one_minus_eps g (by norm_num)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hC : ∀ k, f k = C ((f k).coeff 0) := fun k =>
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hf k).totalDegree_le)
    obtain ⟨k₀, hk₀⟩ : ∃ k, (f k).coeff 0 ≠ 0 := by
      by_contra h
      push_neg at h
      have := congrFun (h0 (fun _ => 1) fun k => by rw [hC k, h k]; simp) b
      simp at this
    set c := (f k₀).coeff 0 with hc
    have finrank_pos_4 : f k₀ = C c := hC k₀
    have h1 : (1 : ℝ) ≤ G' g := by
      have h' : G^[1] g ≤ G^[4] g := iterate_monotone_teichmuller_lift_construction_3 hG g (by norm_num)
      have : g < G' g := (grow_gt_id hG g).trans_le (h'.trans h4)
      exact_mod_cast (by omega : 1 ≤ G' g)
    refine ⟨0, fun k => if k = k₀ then C c⁻¹ else 0, ?_, fun k => ?_⟩
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, pow_zero]
      rw [finrank_pos_4, ← C_mul, inv_mul_cancel₀ hk₀, C_1]
    · dsimp only
      split_ifs with hk
      · refine ⟨by simp, ?_⟩
        have hle : logHeight₁ c ≤ polynomial_log_height (f k₀) := by
          unfold polynomial_log_height
          rw [finrank_pos_4, C_apply, support_monomial, if_neg hk₀, Finset.sum_singleton, coeff_monomial, if_pos rfl]
        have hle' : polynomial_log_height (f k₀) ≤ ∑ j, polynomial_log_height (f j) :=
          Finset.single_le_sum (fun j _ => multivariate_polynomial_nonneg (f j)) (Finset.mem_univ k₀)
        have complex_sign_to_zmod2 : polynomial_log_height (C c⁻¹ : MvPolynomial ι F) = logHeight₁ c := by
          unfold polynomial_log_height
          rw [C_apply, support_monomial, if_neg (inv_ne_zero hk₀), Finset.sum_singleton, coeff_monomial, if_pos rfl,
            logHeight₁_inv]
        rw [complex_sign_to_zmod2]
        have hmul := le_mul_of_one_le_left hS h1
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        linarith
      · refine ⟨by simp, ?_⟩
        simp only [polynomial_log_height, support_zero, Finset.sum_empty]
        exact mul_nonneg (Nat.cast_nonneg _) hS
  · obtain ⟨N, -, hN, hmem⟩ := variable_power_in_ideal_span f hm hf h0 b
    have tau_maps_into_o : X b ^ (N + m) ∈ Ideal.span (Set.range f) := by
      rw [pow_add]
      exact Ideal.mul_mem_right _ _ hmem
    obtain ⟨a, ha, hab⟩ := homogeneous_decomposition_bound f hf (by omega : m ≤ N + m) b tau_maps_into_o
    obtain ⟨hb1, hb2⟩ := iterate_bound_two_conclusions (g := g) (n := Fintype.card ι) (k := Fintype.card κ) (m := m) (N := N) hG (by omega) (by omega) (by omega) hN
    refine ⟨N + m, a, ha, fun k => ⟨(hab k).1.totalDegree_le.trans (by omega), (hab k).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb2.trans h4) hS

end valuation_height_bounds_4.derivation_height_main
