module
public import Proofs.regulator_embedding_matrix
public import Proofs.derivation_jacobian_2
public import Proofs.fast_growing_iterate_bounds
public import Proofs.height_integrality_etale
public import Proofs.poly_representation_theta
public import Proofs.valuation_ring_hom_properties_3
import Proofs.homogeneous_aeval_scaling_3
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding main_bad_set_prop_height_bound_main_4

private theorem iterated_growth_inequality_extension_existence_and_growth_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g r n m : ℕ} (hr : r + 1 ≤ m)
    (hg : g ≤ m) (hn : n ≤ r) : ((r + 2) * 2 ^ (g + 1)) ^ n ≤ G^[2] m ∧ g * n ≤ G^[2] m := by
  have h1 : (r + 2) * 2 ^ (g + 1) ≤ G^[1] m := by
    calc (r + 2) * 2 ^ (g + 1) ≤ (m + 2) * (m + 2) ^ (m + 1) :=
          Nat.mul_le_mul (by omega)
            ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (m + 2) ^ (m + 2) := by ring
      _ ≤ G^[1] m := hG.2 m
  have h2 : n ≤ G^[1] m := (by omega : n ≤ m).trans (hG.le_iterate_self 1 m)
  exact ⟨hG.two_pow_q_le_C h1 h2, hG.entropy_subadditive (hg.trans (hG.le_iterate_self 1 m)) h2⟩

section approximation_data_structure_extension_existence_and_growth_bounds
variable {r : ℕ} {B : Finset (Fin (r + 1))} {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k]
  {θ : k} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

open Classical in
private theorem approximation_data_structure_extension_existence_and_growth_bounds.field_independence_construction (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : has_nat_size.entropy_admissibility G)
    (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀) (hrm : r + 1 ≤ group_action_orbit_separation.m) :
    Field.uniform_measure_bound (G^[11] group_action_orbit_separation.m) (fun t : group_action_orbit_separation.T => group_action_orbit_separation.w t)
      ((Finset.univ.image fun p : Fin group_action_orbit_separation.Z.n × variable_index_type_extension_existence_and_growth_bounds r B => group_action_orbit_separation.Z.D p.1 (group_action_orbit_separation.w p.2)) ∪
        Finset.univ.image fun b' : B => (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b'))⁻¹) := by
  classical
  let E : alg_indep_data_algebraic_independence_bounding := { K := group_action_orbit_separation.Z.K, τ := group_action_orbit_separation.T, y := fun t => group_action_orbit_separation.w t, indep := group_action_orbit_separation.indep }
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, bounded_dependence_with_constant (G group_action_orbit_separation.m) E.y (group_action_orbit_separation.w i) := group_action_orbit_separation.size
  have hn := group_action_orbit_separation.n_le_g
  have h_j_bound_5 : ∀ c : ℤ, c.natAbs ≤ 1 → bounded_dependence_with_constant (G^[2] group_action_orbit_separation.m) E.y (c : group_action_orbit_separation.Z.K) :=
    fun c hc => h_closed_bound.height_closed_under_ring_ops.map_intCast_2 (log_height_upper_bound_height_bounds_and_monotonicity variable_index_type_extension_existence_and_growth_bounds.root_element) c (hc.trans Nat.one_le_two_pow)
  have hcard : Fintype.card E.τ ≤ G^[2] group_action_orbit_separation.m :=
    (group_action_orbit_separation.card_fintype_le_r.trans (by omega)).trans (hG.le_iterate_self 2 group_action_orbit_separation.m)
  have hD : ∀ j i, bounded_dependence_with_constant (G^[3] group_action_orbit_separation.m) E.y (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w i)) := by
    intro j i
    refine h_closed_bound.expand_by_count E (G^[2] group_action_orbit_separation.m) (group_action_orbit_separation.Z.D j) (group_action_orbit_separation.w i) ⟨hcard, hcard, fun t => ?_⟩
      ((log_height_upper_bound_height_bounds_and_monotonicity i).mono
        (show G^[1] group_action_orbit_separation.m ≤ G^[2] group_action_orbit_separation.m from hG.lift_iterate_monotone (by norm_num) le_rfl))
    have h := group_action_orbit_separation.dual j (group_action_orbit_separation.free.symm t)
    rw [Equiv.apply_symm_apply] at h
    change bounded_dependence_with_constant _ _ (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w t.1))
    rw [h]
    split_ifs
    · exact_mod_cast h_j_bound_5 1 (by simp)
    · exact_mod_cast h_j_bound_5 0 (by simp)
  have hinv : ∀ b' : B, bounded_dependence_with_constant (G^[2] group_action_orbit_separation.m) E.y (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b'))⁻¹ := fun b' =>
    h_closed_bound.height_closed_under_ring_ops.one_inv_x (log_height_upper_bound_height_bounds_and_monotonicity (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b'))
  refine ⟨?_, fun x hx => ?_⟩
  · have hB : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
    calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ group_action_orbit_separation.Z.n * Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) + B.card := by
          gcongr
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
      _ ≤ group_action_orbit_separation.m * (1 + (group_action_orbit_separation.m + (group_action_orbit_separation.m * group_action_orbit_separation.m + (group_action_orbit_separation.m * group_action_orbit_separation.m + group_action_orbit_separation.m)))) + group_action_orbit_separation.m := by
          rw [card_variable_index_type]
          gcongr <;> omega
      _ ≤ (group_action_orbit_separation.m + 1) ^ 4 := by nlinarith [Nat.zero_le group_action_orbit_separation.m]
      _ ≤ G^[3] group_action_orbit_separation.m := hG.two_pow_q_le_C (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 2 group_action_orbit_separation.m; omega)
          ((by norm_num : 4 ≤ 1000).trans (hG.thousand_le_double_iterate group_action_orbit_separation.m))
      _ ≤ G^[11] group_action_orbit_separation.m := hG.lift_iterate_monotone (by norm_num) le_rfl
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨⟨j, i⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hD j i).mono (hG.lift_iterate_monotone (by norm_num) le_rfl)
  · obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hx
    exact (hinv b').mono (hG.lift_iterate_monotone (by norm_num) le_rfl)

open Classical in
private theorem approximation_data_structure_extension_existence_and_growth_bounds.valuation_bound_with_index_selection (hG : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : gluing_data ρ)
    (mat_vec_eq_delta : ∀ a b l, ∃ Q, bounded_height_number_field_structure g Q ∧ eval_poly_ring_hom θ Q = ω.c a b l) (hq : bounded_height_number_field_structure g qs)
    (hs : (eval_poly_ring_hom θ qs).IsHomogeneous e) (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (eval_poly_ring_hom θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀) (hgm : g ≤ group_action_orbit_separation.m)
    (hrm : r + 1 ≤ group_action_orbit_separation.m) (hn : group_action_orbit_separation.Z.n ≤ r) (φ : bounded_height_framework.V.pointed_stalk_hom group_action_orbit_separation.Z.K F) (h_cross_block : z o ≠ 0)
    (hD : ∀ j i, group_action_orbit_separation.Z.D j (group_action_orbit_separation.w i) ∈ φ.A) (hinv : ∀ b' : B, (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b'))⁻¹ ∈ φ.A)
    (hw : ∀ i, group_action_orbit_separation.w i ∈ φ.A ∧ φ.val (group_action_orbit_separation.w i) = eval_scaled_polynomial_at_ratios θ qs e z o i)
    (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) (hvb : ∀ b', v (z b') ≤ v (z b)) :
    ∃ I : Fin group_action_orbit_separation.Z.n → variable_index_type_extension_existence_and_growth_bounds r B, regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ I ≠ 0 ∧
      sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ v b ≤
        (if IsNonarchimedean v then 1 else (G^[2] group_action_orbit_separation.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] group_action_orbit_separation.m) * v (regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ I) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
          (I t = variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b' ∨ I t = variable_index_type_extension_existence_and_growth_bounds.shift l b')) ∨
        ∃ b' : B, b'.1 = b ∧ I t = variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (group_action_orbit_separation.w (I t))) = 1 ∨
        ∃ b' : B, I t = variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b' ∧ v (φ.val (group_action_orbit_separation.w (I t))) ≤ 1) := by
  have hzb : z b ≠ 0 := fun h =>
    h_cross_block (v.eq_zero.mp (le_antisymm (by simpa [h] using hvb o) (v.nonneg _)))
  set b' : B := ⟨b, (hB b).2 hzb⟩ with hb'
  have tail_in_ball : group_action_orbit_separation.Z.ξ b ≠ 0 := group_action_orbit_separation.xi_nonzero b'
  have phi_val_eq_ratio : ∀ l, φ.val (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b')) = z l / z b := fun l => by
    rw [(hw _).2]
    change (z l / z o) / (z b / z o) = z l / z b
    field_simp
  have h_val_pos : ∀ l, v (z l / z b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hvb l) (v.nonneg _)
  have h_phi_val_ne_zero : φ.val (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b')) ≠ 0 := by
    have hσ := hs.aeval_homogeneous_scaling_aeval_scaling (z o)⁻¹ z
    rw [show (fun i => (z o)⁻¹ * z i) = fun l => z l / z o from funext fun i => by ring] at hσ
    rw [(hw _).2]
    change aeval (fun l => z l / z o) (eval_poly_ring_hom θ qs) / (z b / z o) ^ e ≠ 0
    rw [hσ]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_cross_block)) log_height_upper_bound_height_bounds_and_monotonicity)
      (pow_ne_zero _ (div_ne_zero hzb h_cross_block))
  let U : Option (Fin (r + 1)) → variable_index_type_extension_existence_and_growth_bounds r B := fun κ => κ.elim (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b') fun l =>
    if v (z l / z b) = 1 then variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b' else variable_index_type_extension_existence_and_growth_bounds.shift l b'
  have hU : ∀ l, (φ.val (group_action_orbit_separation.w (U (some l))) ≠ 0 ∧ v (φ.val (group_action_orbit_separation.w (U (some l)))) ≤ 2 ∧
      (IsNonarchimedean v → v (φ.val (group_action_orbit_separation.w (U (some l)))) = 1)) ∧
      ∀ j, group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (U (some l))) = group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b')) := by
    intro l
    by_cases h : v (z l / z b) = 1
    · simp only [U, Option.elim, h, ↓reduceIte, phi_val_eq_ratio]
      exact ⟨⟨fun h0 => by simp [h0] at h, by linarith, fun _ => trivial⟩, fun _ => trivial⟩
    · simp only [U, Option.elim, h, ↓reduceIte, group_action_orbit_separation.shift_additive_identity, map_add,
        Derivation.map_one_eq_zero, zero_add]
      have h_approx_cond_2 : φ.val (1 + group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b')) = 1 + z l / z b := by
        have := (valuation_commutes_with_aeval_algebraic_independence_derivations_2 φ (fun _ : Unit => group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b')) (fun _ => (hw _).1)
          (1 + X ())).2
        simpa [phi_val_eq_ratio] using this
      rw [h_approx_cond_2]
      refine ⟨⟨fun h0 => h ?_, ?_, fun frame_derivative_formula => le_antisymm ?_ ?_⟩, fun _ => trivial⟩
      · rw [show z l / z b = -1 by linear_combination h0, map_neg_eq_map, map_one]
      · exact (v.add_le 1 _).trans (by rw [map_one]; linarith [h_val_pos l])
      · exact (frame_derivative_formula 1 _).trans (max_le (map_one v).le (h_val_pos l))
      · have h1 := frame_derivative_formula (1 + z l / z b) (-(z l / z b))
        rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h1
        exact (le_max_iff.mp h1).resolve_right (not_le.mpr (lt_of_le_of_ne (h_val_pos l) h))
  let V : Option (Fin (r + 1)) → Fin group_action_orbit_separation.Z.n → F := fun κ j =>
    φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (U κ))) / φ.val (group_action_orbit_separation.w (U κ))
  have det_ne_zero_5 : ∀ L : Fin group_action_orbit_separation.Z.n → Option (Fin (r + 1)),
      regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (U ∘ L) = (Matrix.of fun i j => V (L i) j).det := fun L => by
    rw [regulator_determinant, ← Matrix.det_transpose]
    rfl
  have h_bound_27 : ∀ l j, φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b'))) =
      φ.val (group_action_orbit_separation.w (U (some l))) * V (some l) j := fun l j => by
    simp only [V]
    rw [(hU l).2 j]
    field_simp [(hU l).1.1]
  have h_last_30 : ∀ l, group_action_orbit_separation.Z.ξ l ∈ φ.A := fun l => group_action_orbit_separation.w_eq_zeta l ▸ (hw _).1
  have hex : ∃ L : Fin group_action_orbit_separation.Z.n → Option (Fin (r + 1)), regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (U ∘ L) ≠ 0 := by
    have hlt : ∀ t : Fin group_action_orbit_separation.Z.n, ∃ l, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l = ((group_action_orbit_separation.free t : group_action_orbit_separation.T) : variable_index_type_extension_existence_and_growth_bounds r B) :=
      fun t => by
        obtain ⟨l, -, hl⟩ := Finset.mem_image.mp (group_action_orbit_separation.t_subset_vars (group_action_orbit_separation.free t).2)
        exact ⟨l, hl⟩
    choose lt hlt using hlt
    have hK : ∀ l j, group_action_orbit_separation.Z.D j (group_action_orbit_separation.Z.ξ l) = group_action_orbit_separation.Z.ξ b * group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b')) -
        group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b') * group_action_orbit_separation.Z.ξ b ^ 2 * group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension o b')) := by
      intro l j
      have h1 := congrArg (group_action_orbit_separation.Z.D j) (group_action_orbit_separation.shift_multiplication_identity l b')
      have h2 := congrArg (group_action_orbit_separation.Z.D j) (group_action_orbit_separation.shift_multiplication_identity o b')
      have h3 := group_action_orbit_separation.shift_multiplication_identity o b'
      rw [group_action_orbit_separation.special_coordinate_equals_one] at h2 h3
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1 h2
      rw [Derivation.map_one_eq_zero] at h2
      linear_combination (-1 : group_action_orbit_separation.Z.K) * h1 + (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b') * group_action_orbit_separation.Z.ξ b) * h2 -
        (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b') * group_action_orbit_separation.Z.D j (group_action_orbit_separation.Z.ξ b)) * h3
    let γ : Fin group_action_orbit_separation.Z.n → Option (Fin (r + 1)) → F := fun t κ => κ.elim 0 fun l =>
      φ.val (group_action_orbit_separation.w (U (some l))) * ((if l = lt t then φ.val (group_action_orbit_separation.Z.ξ b) else 0) -
        if l = o then φ.val (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension (lt t) b')) * φ.val (group_action_orbit_separation.Z.ξ b) ^ 2 else 0)
    have height_bound_bilinear : (Matrix.of fun t j => ∑ κ, γ t κ * V κ j) = 1 := by
      ext t j
      rw [Matrix.one_apply, Matrix.of_apply, Fintype.sum_option]
      have complex_sign_to_zmod2 := valuation_commutes_with_aeval_algebraic_independence_derivations_2 φ ![group_action_orbit_separation.Z.ξ b, group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension (lt t) b')),
        group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension (lt t) b'), group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension o b'))]
        (fun i => by fin_cases i <;> simp [h_last_30, hD, (hw _).1]) (X 0 * X 1 - X 2 * X 0 ^ 2 * X 3)
      simp only [map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at complex_sign_to_zmod2
      have h_generic : group_action_orbit_separation.Z.D j (group_action_orbit_separation.Z.ξ (lt t)) = if j = t then 1 else 0 := by
        rw [← group_action_orbit_separation.w_eq_zeta, hlt t]
        exact group_action_orbit_separation.dual j t
      rw [← hK, h_generic] at complex_sign_to_zmod2
      have hsum : ∑ l, γ t (some l) * V (some l) j = φ.val (group_action_orbit_separation.Z.ξ b) *
          φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension (lt t) b'))) -
          φ.val (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension (lt t) b')) * φ.val (group_action_orbit_separation.Z.ξ b) ^ 2 *
            φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension o b'))) := by
        have hl : ∀ l, γ t (some l) * V (some l) j =
            ((if l = lt t then φ.val (group_action_orbit_separation.Z.ξ b) else 0) -
              if l = o then φ.val (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension (lt t) b')) * φ.val (group_action_orbit_separation.Z.ξ b) ^ 2
              else 0) * φ.val (group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b'))) := fun l => by
          simp only [γ, Option.elim]
          rw [h_bound_27]
          ring
        simp only [hl, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum, ← complex_sign_to_zmod2.2]
      simp only [γ, Option.elim, zero_mul, zero_add]
      by_cases h : t = j
      · simp [h, φ.ring_hom_preserves_one_discriminant_height_main]
      · simp [h, Ne.symm h, φ.valuation_zero_at_zero_valuation_residue_field_approximation]
    have det_bound_divisibility := congrArg Matrix.det height_bound_bilinear
    rw [cauchy_binet_det, Matrix.det_one] at det_bound_divisibility
    obtain ⟨L, -, hL⟩ := Finset.exists_ne_zero_of_sum_ne_zero (det_bound_divisibility ▸ one_ne_zero)
    exact ⟨L, (det_ne_zero_5 L).symm ▸ right_ne_zero_of_mul hL⟩
  obtain ⟨L₀, l_nonneg⟩ := Finite.exists_max fun L : Fin group_action_orbit_separation.Z.n → Option (Fin (r + 1)) =>
    v (regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (U ∘ L))
  have hmax : ∀ L : Fin group_action_orbit_separation.Z.n → Option (Fin (r + 1)),
      v (Matrix.of fun i j => V (L i) j).det ≤ v (regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (U ∘ L₀)) :=
    fun L => det_ne_zero_5 L ▸ l_nonneg L
  have kernel_nonzero : regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (U ∘ L₀) ≠ 0 := fun h0 => by
    obtain ⟨L, hL⟩ := hex
    have := l_nonneg L
    rw [h0, map_zero] at this
    exact hL (v.eq_zero.mp (le_antisymm this (v.nonneg _)))
  choose diophantine_condition commutes_with_ad_2 one_minus_eps_commutes_with_ad using mat_vec_eq_delta
  set N := max 1 (v (algebraMap k F θ)) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  let f_index_ext : Option (Fin (r + 1)) → variable_index_type_extension_existence_and_growth_bounds r B := fun o' =>
    o'.elim variable_index_type_extension_existence_and_growth_bounds.root_element fun l => variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b'
  let coef : Fin ω.g → Fin (r + 1) → group_action_orbit_separation.Z.K := fun a l =>
    aeval (fun o' => group_action_orbit_separation.w (f_index_ext o')) (diophantine_condition a b l)
  have h_q_eval_y_in_k : ∀ l, group_action_orbit_separation.Z.ξ l / group_action_orbit_separation.Z.ξ b = group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b') := fun l =>
    (eq_div_of_mul_eq tail_in_ball (group_action_orbit_separation.shift_multiplication_identity l b')).symm
  have h_deg : ∀ a l, aeval (fun l' => group_action_orbit_separation.Z.ξ l' / group_action_orbit_separation.Z.ξ b) (ω.c a b l) = coef a l :=
    fun a l => by
      rw [← one_minus_eps_commutes_with_ad, aeval_option_map]
      congr 2
      funext o'
      cases o' with
      | none => exact group_action_orbit_separation.sq_norm_eq.symm
      | some l' => exact h_q_eval_y_in_k l'
  have h_s_c_ne_zero : ∀ a l, coef a l ∈ φ.A ∧ v (φ.val (coef a l)) ≤ 2 ^ g * N ^ g ∧
      (IsNonarchimedean v → v (φ.val (coef a l)) ≤ N ^ g) := fun a l => by
    obtain ⟨hm, frame_derivative_formula⟩ := valuation_commutes_with_aeval_algebraic_independence_derivations_2 φ (fun o' => group_action_orbit_separation.w (f_index_ext o')) (fun o' => (hw _).1) (diophantine_condition a b l)
    refine ⟨hm, ?_⟩
    rw [frame_derivative_formula]
    refine aeval_bound_by_degree v (commutes_with_ad_2 a b l) _ hN1 fun o' => ?_
    cases o' with
    | none => exact (congrArg v ((hw _).2)).le.trans (le_max_right _ _)
    | some l' => exact (congrArg v (phi_val_eq_ratio l')).le.trans ((h_val_pos l').trans hN1)
  let β : Fin ω.g → Option (Fin (r + 1)) → F := fun a κ => κ.elim 0 fun l =>
    φ.val (coef a l) * φ.val (group_action_orbit_separation.w (U (some l)))
  let A : ℝ := (if IsNonarchimedean v then 1 else 2 ^ (g + 1)) * N ^ g
  have hA1 : 1 ≤ A := by
    simp only [A]
    split_ifs
    · simpa using one_le_pow₀ hN1
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hN1)
  have hβ : ∀ a κ, v (β a κ) ≤ A := fun a κ => by
    cases κ with
    | none => simpa [β] using zero_le_one.trans hA1
    | some l =>
      simp only [β, Option.elim, map_mul, A]
      have hc := h_s_c_ne_zero a l
      have hu := (hU l).1
      split_ifs with frame_derivative_formula
      · rw [hu.2.2 frame_derivative_formula, mul_one, one_mul]
        exact hc.2.2 frame_derivative_formula
      · calc v (φ.val (coef a l)) * v (φ.val (group_action_orbit_separation.w (U (some l)))) ≤ (2 ^ g * N ^ g) * 2 :=
            mul_le_mul hc.2.1 hu.2.1 (v.nonneg _) (by positivity)
          _ = 2 ^ (g + 1) * N ^ g := by ring
  have hW : ∀ a j, number_field_embedding_matrix group_action_orbit_separation.Z ω a j ∈ φ.A ∧
      φ.val (number_field_embedding_matrix group_action_orbit_separation.Z ω a j) = ∑ κ, β a κ * V κ j := by
    intro a j
    have group_convolution_form : number_field_embedding_matrix group_action_orbit_separation.Z ω a j =
        ∑ l, coef a l * group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b')) := by
      simp only [number_field_embedding_matrix]
      rw [group_action_orbit_separation.Z.derivation_coefficient_expansion hρ ω group_action_orbit_separation.eqns a b tail_in_ball (group_action_orbit_separation.Z.D j)]
      exact Finset.sum_congr rfl fun l _ => by rw [h_deg, h_q_eval_y_in_k]
    rw [group_convolution_form]
    obtain ⟨h1, h2⟩ := val_sum_on_A φ Finset.univ _ fun l => φ.A.mul_mem (h_s_c_ne_zero a l).1 (hD j _)
    refine ⟨h1, h2.trans ?_⟩
    rw [Fintype.sum_option]
    simp only [β, Option.elim, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [φ.valuation_val_mul (h_s_c_ne_zero a l).1 (hD j _), h_bound_27]
    ring
  have hs' : aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs) / group_action_orbit_separation.Z.ξ b ^ e = group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b') := by
    rw [← group_action_orbit_separation.power_evaluation_identity b']
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ tail_in_ball)
  have orbit_w_ne_zero : group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b') ≠ 0 := fun h => h_phi_val_ne_zero (by rw [h, φ.valuation_zero_at_zero_valuation_residue_field_approximation])
  have hS : ∀ j, group_action_orbit_separation.Z.scaled_w_function (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b j ∈ φ.A ∧
      φ.val (group_action_orbit_separation.Z.scaled_w_function (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b j) = V none j := by
    intro j
    simp only [number_field_data_structure_derivations_and_power_series_independence.scaled_w_function, number_field_data_structure_derivations_and_power_series_independence.braid_vector, hs', Pi.smul_apply, smul_eq_mul]
    refine ⟨φ.A.mul_mem (hinv b') (hD j _), (φ.valuation_val_mul (hinv b') (hD j _)).trans ?_⟩
    have hi := φ.valuation_val_mul (hinv b') (hw (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b')).1
    rw [inv_mul_cancel₀ orbit_w_ne_zero, φ.ring_hom_preserves_one_discriminant_height_main] at hi
    simp only [V, U, Option.elim]
    rw [eq_inv_of_mul_eq_one_left hi.symm, div_eq_inv_mul]
  have hbound : ∀ α : Fin group_action_orbit_separation.Z.n → Option (Fin (r + 1)) → F, (∀ i κ, v (α i κ) ≤ A) →
      v (Matrix.of fun i j => ∑ κ, α i κ * V κ j).det ≤
        (if IsNonarchimedean v then 1 else (G^[2] group_action_orbit_separation.m : ℝ)) *
          N ^ (G^[2] group_action_orbit_separation.m) * v (regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (U ∘ L₀)) := by
    intro α hα
    have h := absval_det_factorization_bound v α V (zero_le_one.trans hA1) hα (v.nonneg _) hmax
    obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := iterated_growth_inequality_extension_existence_and_growth_bounds hG (g := g) hrm hgm hn
    have house_pow_le_pow_house : (N ^ g) ^ group_action_orbit_separation.Z.n ≤ N ^ (G^[2] group_action_orbit_separation.m) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hN1 norm_inv_two_complex_le_one
    have omega1_relation := v.nonneg (regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ (U ∘ L₀))
    simp only [A] at h
    split_ifs at h ⊢ with frame_derivative_formula
    · refine (h.2 frame_derivative_formula).trans ?_
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right house_pow_le_pow_house omega1_relation
    · refine h.1.trans ?_
      rw [Fintype.card_option, Fintype.card_fin, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ house_pow_le_pow_house (by positivity) (by positivity)) omega1_relation
      exact_mod_cast hc1
  refine ⟨U ∘ L₀, kernel_nonzero, ?_, ?_, ?_⟩
  · refine Real.iSup_le (fun f => ?_) (by positivity)
    obtain ⟨f, hf⟩ := f
    simp only [number_field_data_structure_derivations_and_power_series_independence.candidate_roots_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨I, rfl⟩ | ⟨⟨J, i₀⟩, rfl⟩
    · change v (φ.val (Matrix.of fun i => number_field_embedding_matrix group_action_orbit_separation.Z ω (I i)).det) ≤ _
      rw [(val_map_det φ (Matrix.of fun i => number_field_embedding_matrix group_action_orbit_separation.Z ω (I i)) fun i j => (hW _ _).1).2]
      have hM : (Matrix.of fun i j => φ.val ((Matrix.of fun i => number_field_embedding_matrix group_action_orbit_separation.Z ω (I i)) i j)) =
          Matrix.of fun i j => ∑ κ, β (I i) κ * V κ j := by
        ext i j
        exact (hW _ _).2
      rw [hM]
      exact hbound _ fun i κ => hβ _ _
    · let α : Fin group_action_orbit_separation.Z.n → Option (Fin (r + 1)) → F := fun i κ =>
        if i = i₀ then κ.elim 1 fun _ => 0 else β (J i) κ
      have hmem : ∀ i j, Matrix.updateRow (Matrix.of fun i => number_field_embedding_matrix group_action_orbit_separation.Z ω (J i)) i₀
          (group_action_orbit_separation.Z.scaled_w_function (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b) i j ∈ φ.A := by
        intro i j
        rw [Matrix.updateRow_apply]
        split_ifs
        exacts [(hS j).1, (hW _ _).1]
      change v (φ.val (Matrix.updateRow (Matrix.of fun i => number_field_embedding_matrix group_action_orbit_separation.Z ω (J i)) i₀
        (group_action_orbit_separation.Z.scaled_w_function (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b)).det) ≤ _
      rw [(val_map_det φ _ hmem).2]
      have hM : (Matrix.of fun i j => φ.val (Matrix.updateRow
          (Matrix.of fun i => number_field_embedding_matrix group_action_orbit_separation.Z ω (J i)) i₀
          (group_action_orbit_separation.Z.scaled_w_function (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b) i j)) =
          Matrix.of fun i j => ∑ κ, α i κ * V κ j := by
        ext i j
        simp only [Matrix.of_apply, Matrix.updateRow_apply, α]
        split_ifs
        · rw [(hS j).2, Fintype.sum_option]
          simp
        · exact (hW _ _).2
      rw [hM]
      refine hbound α fun i κ => ?_
      simp only [α]
      split_ifs
      · cases κ with
        | none => simpa using hA1
        | some l => simpa using zero_le_one.trans hA1
      · exact hβ _ _
  · intro t
    cases h : L₀ t with
    | none => exact Or.inr ⟨b', rfl, by simp [U, h]⟩
    | some l =>
      refine Or.inl ⟨l, b', rfl, ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  · intro frame_derivative_formula hθ t
    cases h : L₀ t with
    | none =>
      refine Or.inr ⟨b', by simp [U, h], ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      have hσ := hs.aeval_homogeneous_scaling_aeval_scaling (z b / z o) fun l => z l / z b
      rw [show (fun i => z b / z o * (z i / z b)) = fun l => z l / z o from
        funext fun i => by field_simp] at hσ
      rw [(hw _).2]
      change v (aeval (fun l => z l / z o) (eval_poly_ring_hom θ qs) / (z b / z o) ^ e) ≤ 1
      rw [hσ, mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero hzb h_cross_block)), aeval_option_map]
      refine ((aeval_bound_by_degree v hq _ le_rfl fun o' => ?_).2 frame_derivative_formula).trans (by simp)
      cases o' with
      | none => exact hθ
      | some l => exact h_val_pos l
    | some l =>
      left
      simp only [Function.comp_apply, h]
      exact (hU l).1.2.2 frame_derivative_formula

end approximation_data_structure_extension_existence_and_growth_bounds

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem main_valuation_bound_theorem_extension_existence_and_growth_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : has_nat_size.entropy_admissibility G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k}
    {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : gluing_data ρ) (h_condition_5 : bounded_complexity_condition_derivation_height_main g θ ρ ω)
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : bounded_height_number_field_structure g qs) {e : ℕ}
    (hs : (eval_poly_ring_hom θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (eval_poly_ring_hom θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀)
    (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀) :
    ∃ 𝒢 : Finset group_action_orbit_separation.Z.K, Field.uniform_measure_bound (G^[11] group_action_orbit_separation.m) (fun t : group_action_orbit_separation.T => group_action_orbit_separation.w t) 𝒢 ∧
      (∀ j i, group_action_orbit_separation.Z.D j (group_action_orbit_separation.w i) ∈ 𝒢) ∧
      ∀ φ : bounded_height_framework.V.pointed_stalk_hom group_action_orbit_separation.Z.K F, group_action_orbit_separation.Z.valuation_compatibility_condition_derivation_basis_and_jacobian 𝒢 z φ →
      (∀ i, group_action_orbit_separation.w i ∈ φ.A ∧ φ.val (group_action_orbit_separation.w i) = eval_scaled_polynomial_at_ratios θ qs e z o i) →
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          ∃ I : Fin group_action_orbit_separation.Z.n → variable_index_type_extension_existence_and_growth_bounds r B, regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ I ≠ 0 ∧
            sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ v b ≤
              (if IsNonarchimedean v then 1 else (G^[2] group_action_orbit_separation.m : ℝ)) *
                max 1 (v (algebraMap k F θ)) ^ (G^[2] group_action_orbit_separation.m) * v (regulator_determinant group_action_orbit_separation.Z group_action_orbit_separation.w φ I) ∧
            (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
                (I t = variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b' ∨ I t = variable_index_type_extension_existence_and_growth_bounds.shift l b')) ∨
              ∃ b' : B, b'.1 = b ∧ I t = variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b') ∧
            (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (group_action_orbit_separation.w (I t))) = 1 ∨
              ∃ b' : B, I t = variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b' ∧ v (φ.val (group_action_orbit_separation.w (I t))) ≤ 1) := by
  classical
  have hgm : g ≤ group_action_orbit_separation.m := ((hG.lower_tail_sup g).le.trans hm₀).trans group_action_orbit_separation.main_hypothesis_basic_bounds
  have hrm : r + 1 ≤ group_action_orbit_separation.m := h_condition_5.r_plus_one_le_g.trans hgm
  have hD : ∀ j i, group_action_orbit_separation.Z.D j (group_action_orbit_separation.w i) ∈ (Finset.univ.image fun p : Fin group_action_orbit_separation.Z.n × variable_index_type_extension_existence_and_growth_bounds r B =>
      group_action_orbit_separation.Z.D p.1 (group_action_orbit_separation.w p.2)) ∪ Finset.univ.image fun b' : B => (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b'))⁻¹ :=
    fun j i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))
  refine ⟨_, group_action_orbit_separation.field_independence_construction hG h_closed_bound hrm, hD, fun φ h_extra_46 hw v b hvb => ?_⟩
  exact group_action_orbit_separation.valuation_bound_with_index_selection hG hρ ω h_condition_5.every_omega_c_is_represented hq hs log_height_upper_bound_height_bounds_and_monotonicity hB hgm hrm group_action_orbit_separation.n_le_g φ (group_action_orbit_separation.order_unfold ▸ h_extra_46.1)
    (fun j i => h_extra_46.2.1 _ (hD j i))
    (fun b' => h_extra_46.2.1 _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b'))))
    hw v b hvb

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
