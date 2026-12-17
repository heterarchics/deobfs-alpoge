import Proofs.etale_point_height_bound
import Proofs.minkowski_discriminant_bound

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
  bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

theorem bound_exceeds_input (d n L : ℕ) : L < tower_level_computation d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem iterate_lower_bound_field_jacobian_criterion_main_3 (d n : ℕ) : ∀ s L, L ≤ (fun L => tower_level_computation d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := bound_exceeds_input d n L; omega : L ≤ tower_level_computation d n L + d + 3).trans
        (iterate_lower_bound_field_jacobian_criterion_main_3 d n s _)

theorem tower_power_bound_field_jacobian_criterion_main (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

theorem height_le_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem lattice_bound_monotone {σ : Type} {r g g' : ℕ} {𝓛 : system_data σ r} (hg : g ≤ g') (h : 𝓛.size_parameter_class g) :
    𝓛.size_parameter_class g' :=
  ⟨h.1.trans hg, fun i => height_le_mono hg (h.2.1 i), fun i => height_le_mono hg (h.2.2 i)⟩

def trivial_lattice (d : ℕ) : system_data (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0

theorem trivial_lattice_satisfies_degree (d g : ℕ) : (trivial_lattice d).size_parameter_class g :=
  ⟨by
    have : IsEmpty (trivial_lattice d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [trivial_lattice], by simp [trivial_lattice]⟩, fun i => i.elim0⟩

theorem trivial_lattice_solvable {k : Type} [Field k] (d : ℕ) (c : (trivial_lattice d).γ → k) (a : Fin d → k) :
    nonvanishing_jacobian_on_embedding (trivial_lattice d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ boolean_component_weight _ => funext fun l => boolean_component_weight l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩

theorem product_over_gamma_equals_one {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (trivial_lattice d).γ → k) :
    conductor_sum c = 1 := by
  have : IsEmpty (trivial_lattice d).γ := (inferInstance : IsEmpty Empty)
  simp [conductor_sum]

theorem height_nonneg_field_jacobian_criterion_main_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem two_t_le_pow_bound (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem height_transfer_inequality_field_jacobian_criterion_main {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (left_kernel_of_one_minus_eps : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have valuation_subring_integral : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have norm_quotient_bound : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ norm_quotient_bound]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) valuation_subring_integral
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith

theorem chain_hypotheses_module_instance : iterated_growth_contradiction := by
  intro hL hN morphism_evaluation_at_points hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have update_eval_commute : ∀ B : ℕ, 1 ≤ height_bound_function_number_field_height_approximation B k := fun B => ((hL k).2 B).1
  have monotone_in_R_iterate_growth_monotonicity_3 : ∀ B B' : ℕ, B ≤ B' → height_bound_function_number_field_height_approximation B k ≤ height_bound_function_number_field_height_approximation B' k :=
      fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := height_nonneg_field_jacobian_criterion_main_2 x₀
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F := add_nonneg (nonneg_of_real_valuation x₀) (house_degree_nonneg F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F) := mul_nonneg (by positivity) covering_property_fast_growing_bounds_algebraic
  have S0 : 0 ≤ (final_bound_Q d n : ℝ) * height_bound_function_number_field_height_approximation (final_bound_L d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [update_eval_commute (final_bound_L d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F) +
      final_bound_Q d n * height_bound_function_number_field_height_approximation (final_bound_L d n) k < ht x₀ := by
    simp only [height_bound_function_number_field_height_approximation, normalized_log_discriminant_algebraic_number_theory_minkowski]; linarith
  have hX : ht x₀ / (n + 2) ≤ defect_at_b x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [defect_at_b, div_le_iff₀ (by positivity)]
    linarith
  have derivation_coefficient_uniqueness : ∀ (s L : ℕ) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.size_parameter_class (2 ^ 2 ^ L) → nonvanishing_jacobian_on_embedding 𝓛 c (charpoly_coeff_vector k d x₀) →
      2 ^ 2 ^ (fun L => tower_level_computation d n L + d + 3)^[s] L ≤ final_bound_L d n →
      (tower_growth_sequence d n s L : ℝ) * (conductor_sum c + height_bound_function_number_field_height_approximation (final_bound_L d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ log_height_upper_bound_height_bounds_and_monotonicity hst _ left_kernel_of_one_minus_eps
      have z := morphism_evaluation_at_points d k d (2 ^ 2 ^ L) 𝓛 c (charpoly_coeff_vector k d x₀) le_rfl log_height_upper_bound_height_bounds_and_monotonicity hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ conductor_sum c := by
        unfold conductor_sum; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            height_nonneg_field_jacobian_criterion_main_2 (c i); linarith
      have : (step_three d 3 (2 ^ 2 ^ L) : ℝ) * conductor_sum c ≤
          (tower_growth_sequence d n 0 L : ℝ) * (conductor_sum c + height_bound_function_number_field_height_approximation (final_bound_L d n) k) := by
        rw [tower_growth_sequence]; exact mul_le_mul_of_nonneg_left (by linarith [update_eval_commute (final_bound_L d n)])
            (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL log_height_upper_bound_height_bounds_and_monotonicity hst hE left_kernel_of_one_minus_eps
      have hl := bound_exceeds_input d n L
      have is_match_at : (fun L => tower_level_computation d n L + d + 3)^[s + 1] L =
          (fun L => tower_level_computation d n L + d + 3)^[s] (tower_level_computation d n L + d + 3) :=
              Function.iterate_succ_apply _ s L
      have h_tower_bound_3 : 2 ^ 2 ^ tower_level_computation d n L ≤ final_bound_L d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := iterate_lower_bound_field_jacobian_criterion_main_3 d n s (tower_level_computation d n L + d + 3)
        rw [is_match_at]; omega
      have hc0 : 0 ≤ conductor_sum c := by
        unfold conductor_sum; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            height_nonneg_field_jacobian_criterion_main_2 (c i); linarith
      have polynomial_coefficients_and_size : 0 ≤ conductor_sum c + height_bound_function_number_field_height_approximation (final_bound_L d n) k := by linarith [update_eval_commute (final_bound_L d n)]
      rw [tower_growth_sequence] at left_kernel_of_one_minus_eps
      have analytic_function_properties : (((2 * (2 ^ 2 ^ tower_level_computation d n L + 1) ^ d * tower_growth_sequence d n s (tower_level_computation d n L + d + 3) + 2) ^
          2 ^ 2 ^ tower_level_computation d n L : ℕ) : ℝ) * (conductor_sum c + height_bound_function_number_field_height_approximation (2 ^ 2 ^ tower_level_computation d n L) k) ≤
              ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [monotone_in_R_iterate_growth_monotonicity_3 _ _ h_tower_bound_3]) (Nat.cast_nonneg _)) left_kernel_of_one_minus_eps
      have rel := hS k F d n L (2 * (2 ^ 2 ^ tower_level_computation d n L + 1) ^ d * tower_growth_sequence d n s
          (tower_level_computation d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 log_height_upper_bound_height_bounds_and_monotonicity hst (by omega) hL hX analytic_function_properties
      have tower_level_pow_bound : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ tower_level_computation d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨witness_and_props, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ tower_level_computation d n L) 𝓛 c (charpoly_coeff_vector k d x₀) _
        (lattice_bound_monotone tower_level_pow_bound log_height_upper_bound_height_bounds_and_monotonicity) hst rel
      have iterated_tower_bounds := two_t_le_pow_bound (tower_growth_sequence d n s (tower_level_computation d n L + d + 3))
          (2 ^ 2 ^ tower_level_computation d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((tower_growth_sequence d n s (tower_level_computation d n L + d + 3) : ℝ) *
          (conductor_sum c + height_bound_function_number_field_height_approximation (final_bound_L d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ polynomial_coefficients_and_size) left_kernel_of_one_minus_eps
        exact_mod_cast iterated_tower_bounds
      refine ih (tower_level_computation d n L + d + 3) witness_and_props c' (by omega) (by omega)
        (lattice_bound_monotone (tower_power_bound_field_jacobian_criterion_main _ _) sz') st' (is_match_at ▸ hE) (height_transfer_inequality_field_jacobian_criterion_main H0 hh' hJ2)
  refine derivation_coefficient_uniqueness d (d + n + 2) (trivial_lattice d) (fun i => Empty.elim i) rfl le_rfl (trivial_lattice_satisfies_degree _ _)
      (trivial_lattice_solvable _ _ _)
    le_rfl ?_
  rw [product_over_gamma_equals_one]
  have hF : (final_bound_Q d n : ℝ) = 2 * tower_growth_sequence d n d (d + n + 2) := by
    rw [final_bound_Q]; push_cast; ring
  have pair_zero_eq_encode_decode_state : (0 : ℝ) ≤ tower_growth_sequence d n d (d + n + 2) := Nat.cast_nonneg _
  have := update_eval_commute (final_bound_L d n)
  calc (tower_growth_sequence d n d (d + n + 2) : ℝ) * (1 + height_bound_function_number_field_height_approximation (final_bound_L d n) k)
      ≤ tower_growth_sequence d n d (d + n + 2) * (2 * height_bound_function_number_field_height_approximation (final_bound_L d n) k) :=
          mul_le_mul_of_nonneg_left (by linarith) pair_zero_eq_encode_decode_state
    _ = final_bound_Q d n * height_bound_function_number_field_height_approximation (final_bound_L d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end bounded_height_framework.field_jacobian_criterion_main

end

namespace bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One bounded_height_framework.V.four_distinct_indices
open diophantine_approximation_height_bounds (dense_subring_structure_construction)

theorem iterate_upper_bound_by_factorial {d n L : ℕ} (hL : d + 2 ≤ L) :
    tower_level_computation d n L + d + 3 ≤ (d + 3).factorial ^ 76 * (n + 2) * L := by
  have G_property_6 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  rw [tower_level_computation, threshold_parameter, degree_factorial_bound]
  generalize (d + 3).factorial = f at G_property_6 fd
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) G_property_6]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left G_property_6 18)
  have h3 : 1 ≤ (f ^ 19) ^ 3 * (n + 2) * L :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have h4 : f ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := by
    have : f ≤ f ^ 18 := Nat.le_self_pow (by norm_num) f
    nlinarith [Nat.mul_le_mul_left (f ^ 18) h3]
  have hk : 10 ^ 12 * ((f ^ 6) ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) ≤
      10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) := by gcongr; omega
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + f := by omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by nlinarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by gcongr
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) * f := by nlinarith
    _ = _ := by ring

theorem auxiliary_function_exceeds_L (d n L : ℕ) : L < tower_level_computation d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem iterate_lower_bound_field_jacobian_criterion_main_2 (d n s : ℕ) : ∀ L, L ≤ (fun L => tower_level_computation d n L + d + 3)^[s] L := by
  induction s with
  | zero => exact fun L => le_rfl
  | succ s ih =>
    intro L
    rw [Function.iterate_succ_apply]
    exact le_trans (by have := auxiliary_function_exceeds_L d n L; omega) (ih _)

theorem iterate_upper_bound_field_jacobian_criterion_main (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    (fun L => tower_level_computation d n L + d + 3)^[s] L ≤ ((d + 3).factorial ^ 76 * (n + 2)) ^ s * L := by
  induction s with
  | zero => intro L _; simp
  | succ s ih =>
    intro L hL
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih _ (by omega)).trans (Nat.mul_le_mul_left _ (iterate_upper_bound_by_factorial hL))

theorem tower_bound_triple_exponential (f_is_additive : good_function_property_number_field_approximation_and_witt_vectors) {d L : ℕ} (hL : d + 2 ≤ L) :
    step_three d 3 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ 2 ^ (L + 13) := by
  have h0 : step_three d 3 (2 ^ 2 ^ L) ≤ (d + 2 ^ 2 ^ L + 2) ^ (d + 11) ^ (2 * 9 ^ 3) :=
      (f_is_additive d).2.1 (9 ^ 3) _
  have complexification_tensor_lift : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hb : 2 ^ L ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hd : d + 11 ≤ 2 ^ (d + 4) := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hbase : d + 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    rw [pow_succ]
    omega
  have exp_nilpotent_intertiner : (2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) ≤ 2 ^ 2 ^ (L + 13) := by
    have h13 : 2 ^ (L + 13) = 2 ^ L * 8192 := by rw [pow_add]; norm_num
    calc _ ≤ 2 ^ (L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) := by
          gcongr
          rw [pow_succ]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
      _ = 2 ^ (L + 1 + (d + 4) * (2 * 9 ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [h13]; norm_num; omega)
  refine h0.trans ?_
  calc _ ≤ (2 ^ (2 ^ L + 1)) ^ (d + 11) ^ (2 * 9 ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (2 ^ L + 1)) ^ (2 ^ (d + 4)) ^ (2 * 9 ^ 3) :=
        Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _)
    _ = 2 ^ ((2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos exp_nilpotent_intertiner

theorem power_inequality_cubic_quintic (f_is_additive : good_function_property_number_field_approximation_and_witt_vectors) (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    tower_growth_sequence d n s L ≤ 2 ^ 2 ^ 2 ^ ((fun L => tower_level_computation d n L + d + 3)^[s] L + s + 13) := by
  induction s with
  | zero =>
    intro L hL
    rw [tower_growth_sequence, Function.iterate_zero_apply, add_zero]
    exact tower_bound_triple_exponential f_is_additive hL
  | succ s ih =>
    intro L hL
    have h₁ := ih (tower_level_computation d n L + d + 3) (by omega)
    have h₂ := iterate_lower_bound_field_jacobian_criterion_main_2 d n s (tower_level_computation d n L + d + 3)
    rw [tower_growth_sequence, Function.iterate_succ_apply, show ∀ X, X + (s + 1) + 13 =
        X + s + 13 + 1 from fun X => by ring]
    generalize (fun L => tower_level_computation d n L + d + 3)^[s] (tower_level_computation d n L + d + 3) = X at h₁ h₂ ⊢
    generalize tower_growth_sequence d n s (tower_level_computation d n L + d + 3) = F at h₁
    generalize tower_level_computation d n L = S at h₂ ⊢
    have hE : S + d + 16 ≤ X + s + 13 := by omega
    generalize X + s + 13 = E at h₁ hE ⊢
    have hS : 2 ^ S < 2 ^ E := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hS1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hP : (2 ^ S + 1) * d + 2 ≤ 2 ^ E := by
      have h : 2 ^ (S + 1 + d) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_add, pow_succ] at h
      nlinarith [Nat.mul_le_mul_left (2 ^ S) hd]
    have h_lt_two_pow_2 : E < 2 ^ E := Nat.lt_two_pow_self
    rw [pow_succ 2 E]
    generalize 2 ^ E = G at h₁ hS hP h_lt_two_pow_2 ⊢
    have hb : (2 ^ 2 ^ S + 1) ^ d ≤ 2 ^ ((2 ^ S + 1) * d) := by
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ 2 ^ 2 ^ S := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have all_evals_vanish : (2 ^ S + 1) * d + 2 ≤ 2 ^ G := hP.trans Nat.lt_two_pow_self.le
    have opaque_X_property_from_group_data : 2 * (2 ^ 2 ^ S + 1) ^ d * F + 2 ≤ 2 ^ 2 ^ (G + 1) := by
      have hpos : 1 ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 2 * 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G + 2 := by gcongr
        _ ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G * 2 ^ 2 := by nlinarith
        _ = 2 ^ ((2 ^ S + 1) * d + 2 + 2 ^ G) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    calc _ ≤ (2 ^ 2 ^ (G + 1)) ^ 2 ^ 2 ^ S := Nat.pow_le_pow_left opaque_X_property_from_group_data _
      _ = 2 ^ 2 ^ (G + 1 + 2 ^ S) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem main_result_field_jacobian_criterion_main : bound_growth_estimate := fun f_is_additive d n => by
  have hF := power_inequality_cubic_quintic f_is_additive d n d (d + n + 2) (by omega)
  have hI := iterate_upper_bound_field_jacobian_criterion_main d n d (d + n + 2) (by omega)
  have hB : ((d + 3).factorial ^ 76 * (n + 2)) ^ d * (d + n + 2) + d + 13 <
      (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    have G_property_6 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
    have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
    generalize (d + 3).factorial = g at G_property_6 fd
    have g_at_base : 0 < g := by omega
    have polynomial_coefficients_and_size : 0 < (g ^ 76 * (n + 2)) ^ d := pow_pos (Nat.mul_pos (pow_pos g_at_base _) (by omega)) _
    have gg : 6 * g ≤ g * g := Nat.mul_le_mul_right g G_property_6
    have value_group_of_poly : n ≤ g * g * n := Nat.le_mul_of_pos_left n (Nat.mul_pos g_at_base g_at_base)
    calc _ ≤ (g ^ 76 * (n + 2)) ^ d * (d + n + 2 + d + 13) := by nlinarith
      _ < (g ^ 76 * (n + 2)) ^ d * (g * g * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) polynomial_coefficients_and_size
      _ = g ^ (76 * d + 2) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right g_at_base (by omega))
  generalize (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) = B at hB
  refine ⟨?_, ?_⟩
  · show 2 * tower_growth_sequence d n d (d + n + 2) ≤ 2 ^ 2 ^ 2 ^ B
    generalize (fun L => tower_level_computation d n L + d + 3)^[d] (d + n + 2) = X at hF hI
    have h : 2 ^ 2 ^ (X + d + 13) < 2 ^ 2 ^ B :=
      Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc _ ≤ 2 * 2 ^ 2 ^ 2 ^ (X + d + 13) := by gcongr
      _ = 2 ^ (2 ^ 2 ^ (X + d + 13) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos h
  · show 2 ^ 2 ^ ((fun L => tower_level_computation d n L + d + 3)^[d] (d + n + 2)) ≤ 2 ^ 2 ^ B
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

end bounded_height_framework.field_jacobian_criterion_main
