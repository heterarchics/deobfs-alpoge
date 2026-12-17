import Proofs.parametrization_bound_framework
import Proofs.polynomial_degree_height_tower
set_option autoImplicit false

namespace parametrization_bound_main_framework.Z
open hilbert_function_degree_bounds hilbert_function_degree_bounds.C Function
attribute [local irreducible] iterated_power_tower_bounded_height_finiteness
variable {i c c' x y : ℕ} {f g : ℕ → ℕ}

theorem growth_bounds_and_global_properties (c : ℕ) (h : x ≤ y := by omega) (hc : c ≤ 999 := by omega) : T c x ≤ W y :=
  T_bound_by ((show c + x + 4 ≤ y + 65536 by omega).trans (iterate_ge_self_approximation_growth_bounds 9 _))
theorem W_ge_identity (x : ℕ) : x ≤ W x := (shifted_iterate_le_self 0 x).trans (growth_bounds_and_global_properties 0)
theorem W_monotone : Monotone W := fun _ _ h => iterate_monotone_approximation_growth_bounds (shifted_iterate_monotone le_rfl h) 1
theorem iterate_W_monotone {a b : ℕ} (h : a ≤ b) (h' : x ≤ y) : W^[a] x ≤ W^[b] y :=
  (W_monotone.iterate a h').trans (W_monotone.monotone_iterate_of_le_map (W_ge_identity y) h)
theorem tower_exp_iterate_le_ack4 (m : Monotone g) (h : ∀ x, f x ≤ g^[c] x) (n x : ℕ) : f^[n] x ≤ g^[c * n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply', Nat.mul_succ, add_comm, iterate_add_apply]; exact (h _).trans (m.iterate c ih)
attribute [local irreducible] W T

theorem pair_of_fin2 {a b c d m w U : ℝ} (t0 : 0 ≤ a * (b * c)) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (kronecker_delta_index : 0 ≤ w) (c1 : 4 * (a * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ U) : a * (b * (c * ((d * (2 * U) + w) / m + 1))) ≤ U := by
  rw [← mul_assoc b, ← mul_assoc a, div_add_one (by linarith), ← mul_div_assoc, div_le_iff₀ (by linarith)]
  generalize a * (b * c) = t at t0 c1
  have u1 : w + m ≤ U := by linarith [mul_nonneg kronecker_delta_index (sub_nonneg.2 m1)]
  have t1 : 4 * t ≤ m := by linarith [mul_nonneg t0 (sub_nonneg.2 d1)]
  have upper_sub : 0 ≤ U := by linarith
  linarith [mul_le_mul_of_nonneg_right c1 upper_sub, mul_le_mul t1 u1 (by linarith) (by linarith), mul_nonneg upper_sub (show 0 ≤ m by linarith)]
theorem irreducible_mod_p_from_valuation : main_contradiction_chain := fun hermitian_norm non_degeneracy_transfer_matrix_transcendence word_map_in_power base_iteration_existence_corollary main_composite_result_height_bounds cr en M κ δ D k ok => by
  obtain ⟨k₁, h₁⟩ : ∃ x, x = T 60 k := ⟨_, rfl⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ x, x = W^[3 * T 42 k₁] k₁ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a1 : k ≤ k₁ := h₁ ▸ shifted_iterate_le_self _ _
  have a2 : k₁ ≤ J := left_kernel_of_one_minus_eps ▸ iterate_W_monotone (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := hu ▸ iterate_W_monotone (a := 0) (b := 4) (by omega) le_rfl
  have a_le_t_minus_invR_times_J_with_Q := W_ge_identity u
  obtain ⟨M', D₁, o₁, x₁⟩ := hermitian_norm M κ δ D k _ ok (W u) (((tower_monotone_upper 62 (T_inequality_via_sum_indices 1 0 ((Le.le_of_le_R (T_lower_bound_via_x (x := W u) 0)).add (Le.le_of_le_R (shifted_iterate_le_self 0 _)))
    le_rfl)).trans (growth_bounds_and_global_properties 62 le_rfl)).trans (by
      rw [hu, left_kernel_of_one_minus_eps]
      refine (iterate_add_apply W 6 _ _).ge.trans ((iterate_W_monotone le_rfl (h₁.trans_le (growth_bounds_and_global_properties 60 le_rfl))).trans ((iterate_succ_apply W _ k).ge.trans
        (iterate_W_monotone (T_inequality_via_sum_indices 3 103 ((Le.add Le.le_of_le_default (Le.mul Le.le_of_le_default (Le.le_of_le_R (tower_monotone_upper 103 h₁.le)))).add (Le.le_of_le_x (a := 1) (by omega)))) le_rfl)))))
  rw [← h₁] at o₁
  have u1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (le_trans (le_trans (by norm_num) (shifted_iterate_satisfies_predicate 60 k)) (by omega))
  have key : ∀ (n : ℕ) (D : diagonal_structure M' κ δ), D.density_condition_good_points_density k₁ (W u) → D.matrix_weighted_bound_property → ¬ D.main_arithmetic_geometry_results 1 (2 ^ n * u) := fun n => by
    induction n with
    | zero =>
      intro D o _
      rw [pow_zero, one_mul]
      exact (word_map_in_power _ _ _ D _ _ o).2 u ((tower_monotone_upper 8 (T_inequality_via_sum_indices 1 0 ((Le.le_of_le_R (T_lower_bound_via_x (x := u) 0)).add (Le.le_of_le_R (shifted_iterate_le_self 0 _))) le_rfl)).trans (growth_bounds_and_global_properties 8 le_rfl))
    | succ n ih =>
      intro D o max_valuation lo
      have n1 : u ≤ 2 ^ n * (u : ℝ) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
      rw [pow_succ', mul_assoc] at lo
      generalize 2 ^ n * (u : ℝ) = U at ih lo n1
      have upper_sub : 0 ≤ U := by linarith
      obtain ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, ⟨term_mul⟩⟩ := base_iteration_existence_corollary _ _ _ D _ _ o (growth_bounds_and_global_properties 40) _ (fun x => W (W (T 95 x))) (by linarith) lo
        (fun _ _ h => W_monotone (W_monotone (shifted_iterate_monotone le_rfl h))) fun x => (shifted_iterate_monotone (by omega) le_rfl).trans ((W_ge_identity _).trans (W_ge_identity _))
      replace j_cusp_form_discriminant_decay := (j_cusp_form_discriminant_decay.trans (tower_exp_iterate_le_ack4 (c := 3) W_monotone (fun x => W_monotone (W_monotone (growth_bounds_and_global_properties 95 le_rfl))) _ _)).trans left_kernel_of_one_minus_eps.ge
      have box_power : W (W (W (T 95 j))) ≤ u := hu ▸ W_monotone (W_monotone (W_monotone (growth_bounds_and_global_properties 95 j_cusp_form_discriminant_decay)))
      have box_scalar_multiple := (W_ge_identity _).trans (W_ge_identity (W (T 95 j)))
      have card_le_two_pow_threshold := W_ge_identity (W (W (T 95 j)))
      have complex_expression_le_bound : T 50 j ≤ T 95 j := shifted_iterate_monotone (by omega) le_rfl
      have bound_le_two_pow_threshold := shifted_iterate_le_self 40 k₁
      have poly_struct_invariance := shifted_iterate_le_self 50 j
      have p_adic_quotient_comp : 65536 ≤ T 95 j := shifted_iterate_satisfies_predicate _ _
      obtain ⟨conditional_select⟩ := main_composite_result_height_bounds _ _ _ D _ _ o _ j _ _ _ bound_le_two_pow_threshold aeval_ring_hom_transcendence_composite_result complex_expression_le_bound le_rfl (by omega) (by linarith) lo term_mul
      have c1 : 4 * (T 4 k₁ * (T 40 (T 50 j) * T 20 (T 50 j)) * T 4 (T 40 k₁)) ≤ T 95 j := T_inequality_via_sum_indices 4 91 (Le.mul Le.le_of_le_default
        (((Le.le_of_le_R (shifted_iterate_monotone (by omega) (by omega))).mul ((Le.le_of_le_R (tower_monotone_upper 91 le_rfl)).mul (Le.le_of_le_R (tower_monotone_upper 91 le_rfl)))).mul
          (Le.le_of_le_R (shifted_iterate_monotone (by omega) aeval_ring_hom_transcendence_composite_result))))
      have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ u :=
        ((T_inequality_via_sum_indices 2 0 ((Le.le_of_le_R (T_lower_bound_via_x 0 box_scalar_multiple)).mul ((Le.le_of_le_R (shifted_iterate_le_self 0 _)).add Le.le_of_le_default)) le_rfl).trans (growth_bounds_and_global_properties _ le_rfl)).trans box_power
      have matrix_divisibility_implies_subspace_preservation := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((tower_monotone_upper 33 (T_inequality_via_sum_indices 2 0 (((Le.le_of_le_R (T_lower_bound_via_x (x := u) 0)).add (Le.le_of_le_R (T_lower_bound_via_x 0))).add
        (Le.le_of_le_R (T_lower_bound_via_x 0 box_power))) le_rfl)).trans (growth_bounds_and_global_properties 33 le_rfl)) (by positivity) conditional_select
      have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (shifted_iterate_satisfies_predicate a x))
      have p1 := p 4 k₁
      have p2 := p 40 (T 50 j)
      have main_composite_result_height_bounds := p 20 (T 50 j)
      have primrec2_pair_fst := p 4 (T 40 k₁)
      have primrec2_const_second := p 95 j
      replace en := fun ε => en _ _ _ D _ _ o (T 50 j) ε (by omega)
      replace non_degeneracy_transfer_matrix_transcendence := fun g U => non_degeneracy_transfer_matrix_transcendence _ _ _ D _ _ o g U max_valuation (by omega)
      replace c1 := (Nat.cast_le (α := ℝ)).2 c1
      replace c2 := ((Nat.cast_le (α := ℝ)).2 c2).trans n1
      have hecke_Hv_satisfies_condition := (W (W (T 95 j))).cast_nonneg (α := ℝ)
      push_cast at c1 c2
      generalize ((T 4 k₁ : ℕ) : ℝ) = a, ((T 40 (T 50 j) : ℕ) : ℝ) = b, ((T 20 (T 50 j) : ℕ) : ℝ) = c, ((T 4 (T 40 k₁) : ℕ) : ℝ) = d,
        ((W (W (T 95 j)) : ℕ) : ℝ) = w, ((T 95 j : ℕ) : ℝ) = m at c1 c2 matrix_divisibility_implies_subspace_preservation p1 p2 main_composite_result_height_bounds primrec2_pair_fst primrec2_const_second hecke_Hv_satisfies_condition en non_degeneracy_transfer_matrix_transcendence
      have e1 : 1 ≤ c * ((d * (2 * U) + w) / m + 1) := one_le_mul_of_one_le_of_one_le main_composite_result_height_bounds (le_add_of_nonneg_left (by positivity))
      obtain ⟨g, g1, g2⟩ := en _ e1 max_valuation matrix_divisibility_implies_subspace_preservation
      obtain ⟨D', o', h_d'_prop, lo'⟩ := non_degeneracy_transfer_matrix_transcendence g _ g1 (one_le_mul_of_one_le_of_one_le p2 e1) g2
      exact ih D' o' h_d'_prop fun z hz => (lo' z hz).trans (pair_of_fin2 (by positivity) primrec2_pair_fst primrec2_const_second hecke_Hv_satisfies_condition c1 c2)
  obtain ⟨U, hU⟩ := (word_map_in_power _ _ _ D₁ _ _ o₁).1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U one_lt_two
  exact key n D₁ o₁ x₁ fun z hz => (hU z hz).trans (hn.le.trans (le_mul_of_one_le_right (by positivity) u1))

end parametrization_bound_main_framework.Z
