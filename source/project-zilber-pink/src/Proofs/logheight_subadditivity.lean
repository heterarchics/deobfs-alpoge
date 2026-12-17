import Proofs.submatrix_restriction
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def integer_bounded_by_99 (x : ℂ) : ℝ := minimal_height_height_bounds_and_theta_series_approximation ![1, x]
section
variable (h0 : quotient_ker_one_minus_sigma_mod_range) (k : vector_field_and_frame_conditions) [NumberField k] {x y : ℂ}
include h0
theorem logheight_eq_finrank_ratio (x : k) : integer_bounded_by_99 x = Height.logHeight₁ x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![1, x], 1, one_ne_zero, Function.ne_iff.2 ⟨0, by simp⟩,
    fun i => by fin_cases i <;> simp, by
      rw [Height.logHeight_swap, Height.logHeight₁_eq_logHeight,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1
theorem nonneg_structure_compatibility_and_submodule_decomposition (hx : x ∈ k) : 0 ≤ integer_bounded_by_99 x :=
  (logheight_eq_finrank_ratio h0 k ⟨x, hx⟩).symm ▸ div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem height_mul_le_sum (hx : x ∈ k) (hy : y ∈ k) : integer_bounded_by_99 (x * y) ≤ integer_bounded_by_99 x + integer_bounded_by_99 y := by
  rw [logheight_eq_finrank_ratio h0 k ⟨x, hx⟩, logheight_eq_finrank_ratio h0 k ⟨y, hy⟩, ← add_div]
  rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : k) : ℂ) from rfl, logheight_eq_finrank_ratio h0 k]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)
theorem pow_structure_compatibility_and_submodule_decomposition (hx : x ∈ k) (n : ℤ) : integer_bounded_by_99 (x ^ n) = n.natAbs * integer_bounded_by_99 x := by
  rw [logheight_eq_finrank_ratio h0 k ⟨x, hx⟩, ← mul_div_assoc, ← Height.logHeight₁_zpow, ← logheight_eq_finrank_ratio h0 k]
  exact congrArg integer_bounded_by_99 (map_zpow₀ (algebraMap k ℂ) ⟨x, hx⟩ n).symm
theorem root_bound (hx : x ∈ k) {n : ℤ} (n0 : n ≠ 0) : integer_bounded_by_99 x ≤ integer_bounded_by_99 (x ^ n) := by
  rw [pow_structure_compatibility_and_submodule_decomposition h0 k hx]
  exact le_mul_of_one_le_left (nonneg_structure_compatibility_and_submodule_decomposition h0 k hx) (Nat.one_le_cast.2 (Int.natAbs_pos.2 n0))
variable {k} {κ : Type} [Fintype κ]
theorem ht_eq_sum (y : κ → k) : ht y = ∑ i, integer_bounded_by_99 (y i) := by simp only [ht, logheight_eq_finrank_ratio h0 k, Finset.sum_div]
theorem le_ht_structure_compatibility_and_submodule_decomposition (y : κ → k) (i : κ) : integer_bounded_by_99 (y i) ≤ ht y :=
  ht_eq_sum h0 y ▸ Finset.single_le_sum (f := fun i => integer_bounded_by_99 (y i)) (fun j _ => nonneg_structure_compatibility_and_submodule_decomposition h0 k (y j).2) (Finset.mem_univ i)
end

theorem cons_zero_extend {a : ℤ} (a0 : a ≠ 0) (b : ℂ) : ∃ S : Finset ℂ, S.card ≤ a.natAbs ∧ ∀ x, x ^ a = b → x ∈ S := by
  have key : ∀ (n : ℕ) (b : ℂ), 0 < n → ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ x, x ^ n = b → x ∈ S := fun n b h =>
    ⟨(Polynomial.nthRoots n b).toFinset, (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n b),
      fun x e => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots h).2 e)⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simpa using key n b (by omega)
  · simpa [inv_eq_iff_eq_inv] using key n b⁻¹ (by omega)
theorem exists_field_extension_for_power (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] {a : ℤ} (a0 : a ≠ 0) {x : ℂ} (h : x ^ a ∈ k) : ∃ K : vector_field_and_frame_conditions,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * a.natAbs ∧ x ∈ K := by
  classical
  obtain ⟨S, c, m⟩ := cons_zero_extend a0 (x ^ a)
  obtain ⟨K, a, b, d, e⟩ := factorial_le_f k Unit (fun _ => x) (S.image fun y _ => y) fun σ hσ =>
    Finset.mem_image_of_mem (fun y (_ : Unit) => y) (m _ (by rw [← map_zpow₀, hσ _ h]))
  exact ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans c)), e ()⟩
theorem exp_addition_formula (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem exp_mul_int (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by rw [ex, ex, ← exp_int_mul]; congr 1; ring
theorem complex_exp_ne_zero_torus_fourier_theta_series (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem complex_exponential_at_zero_equals_one : ex 0 = 1 := by simp [ex]
theorem exp_surjective_x {x : ℂ} (h : x ≠ 0) : ∃ w, ex w = x :=
  ⟨log x / (2 * Real.pi * I), by rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log h]⟩

def symmetric_matrix_from_quadratic_form {R : Type} [CommRing R] (f : algebraic_structure_data_centralizer_adjoin_approximation r → R) : neighborhood_structure r R := of fun i j =>
  if i = j then 2 * f ⟨(i, i), le_rfl⟩ else f ⟨(min i j, max i j), min_le_max⟩ - f ⟨(i, i), le_rfl⟩ - f ⟨(j, j), le_rfl⟩
theorem symmetric_matrix_from_quadratic_form_is_symm {R : Type} [CommRing R] (f : algebraic_structure_data_centralizer_adjoin_approximation r → R) : (symmetric_matrix_from_quadratic_form f).IsSymm := IsSymm.ext fun i j => by
  by_cases e : i = j
  · rw [e]
  · simp only [symmetric_matrix_from_quadratic_form, of_apply, if_neg e, if_neg (Ne.symm e), min_comm j, max_comm j]; ring
theorem quadratic_form_matrix_dot_product {R : Type} [CommRing R] (f : algebraic_structure_data_centralizer_adjoin_approximation r → R) (m : algebraic_structure_data_centralizer_adjoin_approximation r) :
    (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : R) else 0) ⬝ᵥ symmetric_matrix_from_quadratic_form f *ᵥ (fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0) =
      2 * f m := by
  obtain ⟨⟨i, j⟩, h⟩ := m
  rcases eq_or_ne i j with rfl | nat_log_eval
  · have e : (fun k => if k = i ∨ k = i then (1 : R) else 0) = Pi.single i 1 := by ext k; simp [Pi.single_apply]
    simp only [e, single_dotProduct, mulVec_single_one, col_apply, one_mul]
    simp [symmetric_matrix_from_quadratic_form]
  have e : (fun k => if k = i ∨ k = j then (1 : R) else 0) = Pi.single i 1 + Pi.single j 1 := by
    ext k
    by_cases a : k = i
    · subst a; simp [nat_log_eval]
    · by_cases b : k = j
      · subst b; simp [a]
      · simp [a, b]
  simp only [e, mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, col_apply, Pi.add_apply]
  simp [symmetric_matrix_from_quadratic_form, nat_log_eval, nat_log_eval.symm, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h]
  ring
def evaluate_symmetric_form (S : triplet_structure r) (o : optional_ordered_pair r) : ℂ := (fun j => (fin_enum_to_poly_ring o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (fin_enum_to_poly_ring o j : ℂ)
theorem evaluate_symmetric_form_smul (c : ℂ) (S : triplet_structure r) (o : optional_ordered_pair r) : evaluate_symmetric_form (c • S) o = c * evaluate_symmetric_form S o := by simp [evaluate_symmetric_form, smul_mulVec]
theorem evaluate_symmetric_form_none_zero (S : triplet_structure r) : evaluate_symmetric_form S none = 0 := by simp [evaluate_symmetric_form, fin_enum_to_poly_ring, dotProduct]
theorem evaluate_quadratic_form_matrix_at_some (f : algebraic_structure_data_centralizer_adjoin_approximation r → ℂ) (m : algebraic_structure_data_centralizer_adjoin_approximation r) : evaluate_symmetric_form (symmetric_matrix_from_quadratic_form f) (some m) = 2 * f m := by
  rw [← quadratic_form_matrix_dot_product]; simp only [evaluate_symmetric_form, fin_enum_to_poly_ring, Option.elim, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one, Rat.cast_zero]

section
variable (E : Ext)
include E
theorem co_add_symmetric_offset (M : ℕ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {S : triplet_structure r} (hS : S.IsSymm) (k : coefficient_sum_type g r M) :
    co M (T + corner_pair g S) k = co M T k * ex (evaluate_symmetric_form S k.1 / 2) := by
  obtain ⟨m, e1, e2, g_inverse_lipschitz, -⟩ := shift E hT hS
  rw [(((E.b.2.1 g r).1 _ m).2.2.2 M k).1, (((E.b.2.1 g r).1 _ hT).2.2.2 M k).1, e1, e2, g_inverse_lipschitz, mul_assoc, ← exp_addition_formula,
    ← add_div, add_mulVec, dotProduct_add]
  rfl
theorem property_monotone_finset {𝔲 𝔳 : Sub r} (h : 𝔲 ≤ 𝔳) : pair_well_formed g 𝔲 ≤ pair_well_formed g 𝔳 := fun _ x =>
  ((isunit_equiv_mod_p E).1 x).elim fun S s => (isunit_equiv_mod_p E).2 ⟨S, h s.1, s.2⟩
theorem preserves_properties {𝔳 : Sub r} (h : automorphic_data_structure_automorphic_equivariance_bounds 𝔳) : nilpotent_triple_condition id (pair_well_formed g 𝔳) ∧ ∀ N, bounded_rational_submodule 𝔳 N → bounded_rational_submodule (pair_well_formed g 𝔳).toSubmodule N := by
  have t : principal_element_conditions (⊥ : Lie 0) (⊥ : Submodule ℚ (theta_series_lie_algebra.is_product_function 0 r ℚ)) 𝔳 := ⟨fun _ _ => Subsingleton.elim _ _, h,
    fun _ _ _ _ => Subsingleton.elim _ _, fun v _ w _ => by rw [Subsingleton.elim v w, make_tuple, sub_self]; exact zero_mem _⟩
  have i : Function.Injective (Fin.elim0 : Fin 0 → Fin g) := fun a => a.elim0
  have e : pair_well_formed g 𝔳 = pushforward_lie_algebra (ih r Fin.elim0) (mk false ⊥ ⊥ 𝔳) := LieSubalgebra.ext _ _ fun A => by
    simp [isunit_equiv_mod_p E, mem_lifted_lie_iff_image (ih_preserves_injective i), mk_false_characterization E t, up_induction_compat, scale_zero_id]
  rw [e]
  exact ⟨from_disjoint_injective E t i fun _ b => b.elim0, fun N s => nilpotency_preserved_under_embedding (ih_preserves_injective i) (element_in_submodule E ⟨t, bot_le, bot_le, s⟩)⟩
theorem level_bound_propagation {𝔲 𝔳 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {T T₁ : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (le : pair_well_formed g 𝔳 ≤ combined_lie_algebra 𝔲 T)
    (h : T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔳) T) : combined_lie_algebra (𝔲 ⊔ 𝔳) T₁ ≤ combined_lie_algebra 𝔲 T := by
  refine sup_le (((E.weight_div_mul_left.2.2.2.2.1 g r).2.2 T₁ h.1).2.1 _ ?_) fun x y => ?_
  · simpa using add_mem (orthogonal_antitone le h.2) (((E.weight_div_mul_left.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1.2.2
  · obtain ⟨_, s0, rfl⟩ := (isunit_equiv_mod_p E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    simpa [combined_lie_algebra, tuple_add _ _ _ _ _ _ _ _ E.weight_div_mul_left.1] using add_mem ((le_sup_right : pair_well_formed g 𝔲 ≤ combined_lie_algebra 𝔲 T) ((isunit_equiv_mod_p E).2 ⟨S, s, rfl⟩) :
      _ ∈ combined_lie_algebra 𝔲 T) (le ((isunit_equiv_mod_p E).2 ⟨S', s', rfl⟩))
theorem valuation_unit_existence_valuation_integral_closure_convergence {𝔳 : Sub r} (h : automorphic_data_structure_automorphic_equivariance_bounds 𝔳) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {A : matrix_over (g + r) ℂ}
    (x : to_onnf_abbrev T - A ∈ theta_series_lie_algebra.cons_bit (pair_well_formed g 𝔳)) : ∃ X ∈ extended_siegel_domain g r, to_onnf_abbrev X = A := by
  obtain ⟨S, s, e⟩ := (mem_iff_structure_compatibility_and_submodule_decomposition_3 E).1 (neg_mem x)
  obtain ⟨X, a, b⟩ := exists_shift_adjusting E hT (symm_from_span_membership h s)
  exact ⟨X, a, by rw [b, ← e]; abel⟩
theorem bound_under_join_structure_compatibility_and_submodule_decomposition_3 (card_bound_2 : pair_product_compatibility_axioms) {𝔲 𝔳 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (boolean_component_weight : automorphic_data_structure_automorphic_equivariance_bounds 𝔳) {N : ℕ} (s : bounded_rational_submodule 𝔳 N) {T T' T₁ T₁' : triplet_structure (g + r)}
    (hT : T ∈ extended_siegel_domain g r) (hT' : T' ∈ extended_siegel_domain g r) (le : pair_well_formed g 𝔳 ≤ combined_lie_algebra 𝔲 T') (h : T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔳) T)
    (h' : T₁' ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔳) T') {Y : ℝ} (nb : lie_algebra_approximation_property (𝔲 ⊔ 𝔳) Y T₁ T₁') : lie_algebra_approximation_property 𝔲 (N + Y) T T' := by
  obtain ⟨𝔞, N₀, hN, ad, sz, fib⟩ := nb
  obtain ⟨nil, sp⟩ := preserves_properties E (g := g) boolean_component_weight
  have gb : ∀ {X X' : triplet_structure (g + r)}, X ∈ extended_siegel_domain g r → X' ∈ extended_siegel_domain g r →
      combine_integrals X X' ∈ extended_siegel_domain _ _ ∧ to_onnf_abbrev (combine_integrals X X') = map_finset_sum_matrix (to_onnf_abbrev X) (to_onnf_abbrev X') := fun x y =>
    ⟨((card_bound_2 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((card_bound_2 _ r _ r).1 _ _).2.2 (((card_bound_2 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, int_to_rat_coe⟩ := existence_of_lifted_lie_algebra Function.injective_id nil nil ad.2.1 (counting_function_monotone_in_k sz (Nat.le_add_left N₀ N))
    (sp _ (bound_matrix_monotone s (Nat.le_add_right N N₀))) (sp _ (bound_matrix_monotone s (Nat.le_add_right N N₀)))
  simp only [ih_id_is_id, up_id] at int_to_rat_coe
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb hT hT').1, par, (gb hT hT').2 ▸ (int_to_rat_coe _ _).2
    ⟨_, _, (gb h.1 h'.1).2 ▸ ad.2.2, by simpa using neg_mem h.2, by simpa using neg_mem h'.2⟩⟩, z,
    fun U ⟨mU, hU⟩ W mem_sup_iff_sub_mul mem_A_j_div_mem_A_j => ⟨mem_sup_iff_sub_mul, ?_⟩⟩
  obtain ⟨A', A, hA, n', n⟩ := (int_to_rat_coe _ _).1 ((gb mU mem_sup_iff_sub_mul).2 ▸ mem_A_j_div_mem_A_j.2.2)
  obtain ⟨X', x', rfl⟩ := valuation_unit_existence_valuation_integral_closure_convergence E boolean_component_weight mU n'
  obtain ⟨X, x, rfl⟩ := valuation_unit_existence_valuation_integral_closure_convergence E boolean_component_weight mem_sup_iff_sub_mul n
  have := (fib X' ⟨x', by
    convert sub_mem (orthogonal_antitone (property_monotone_finset E le_sup_left) hU) (orthogonal_antitone (property_monotone_finset E le_sup_right) (add_mem n' h.2)) using 1
    abel⟩ X x ⟨(gb x' x).1, ad.2.1, (gb x' x).2 ▸ hA⟩).2
  convert add_mem (orthogonal_antitone (level_bound_propagation E hu hT' le h') this) (orthogonal_antitone le (add_mem n h'.2)) using 1
  abel
theorem bound_additivity_under_extension {𝔲 𝔳 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (le : 𝔳 ≤ 𝔲) {N B : ℕ} (s : bounded_rational_submodule 𝔳 N) {T T₁ : triplet_structure (g + r)}
    (hT : T ∈ extended_siegel_domain g r) (h : T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔳) T) (i : exists_nontrivial_section_with_bound 𝔲 B T₁) : exists_nontrivial_section_with_bound 𝔲 (N + B) T := by
  obtain ⟨𝔫, top_divides_y0, sub, subgroup_finiteness_property_base, sz⟩ := i
  have boolean_component_weight : automorphic_data_structure_automorphic_equivariance_bounds 𝔳 := fun S x => hu S (le x)
  obtain ⟨nil, sp⟩ := preserves_properties E (g := g) boolean_component_weight
  obtain ⟨𝔮, par, z, int_to_rat_coe⟩ := F_S_inverse Function.injective_id nil top_divides_y0.2.1 (counting_function_monotone_in_k sz (Nat.le_add_left B N))
    (sp _ (bound_matrix_monotone s (Nat.le_add_right N B)))
  simp only [ih_id_is_id, up_id] at int_to_rat_coe
  have choice_q_H_pi_bound : pair_well_formed g 𝔳 ≤ combined_lie_algebra 𝔲 T := (property_monotone_finset E le).trans le_sup_right
  have ad : ∀ {𝔩 : Lie (g + r)} {X}, theta_series_lie_algebra.compatible_tau_lie 𝔩 X → ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔩, to_onnf_abbrev X * a - a * to_onnf_abbrev X ∈ theta_series_lie_algebra.cons_bit 𝔩 := fun x a y =>
    linear_map_preserves_complexification_membership (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) _ x.2.2 y
  refine ⟨𝔮, ⟨hT, par, fun A x => ?_⟩, fun X x => ⟨x.1, ?_⟩, fun x => subgroup_finiteness_property_base fun X y => ⟨y.1, ?_⟩, z⟩
  · obtain ⟨a, y, n⟩ := (int_to_rat_coe _).1 (complexification_of_lie_element x)
    refine (int_to_rat_coe _).2 ⟨_, ad top_divides_y0 a y, ?_⟩
    have b := commutator_preserves_extension (nilpotent_Y_from_commutator Function.injective_id nil top_divides_y0.2.1) a ((mem_complexification_lifted_iff_image (ih_preserves_injective Function.injective_id)).2
      ⟨a, y, by rw [ih_id_is_id, up_id]⟩) _ h.2
    convert add_mem (ad (((E.weight_div_mul_left.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔳 boolean_component_weight).2.1 _ n) b using 1
    noncomm_ring
  · obtain ⟨a, y, n⟩ := (int_to_rat_coe _).1 x.2
    obtain ⟨X₁, x₁, e⟩ := valuation_unit_existence_valuation_integral_closure_convergence E boolean_component_weight x.1 (A := to_onnf_abbrev T₁ + a) (by convert sub_mem n h.2 using 1; abel)
    have := (sub ⟨x₁, by simpa [e] using y⟩).2
    rw [e, add_sub_cancel_left, ← sup_eq_left.2 le] at this
    simpa using add_mem (orthogonal_antitone (level_bound_propagation E hu hT choice_q_H_pi_bound h) this) (orthogonal_antitone choice_q_H_pi_bound n)
  · have := (x ⟨y.1, (int_to_rat_coe _).2 ⟨_, y.2, by simpa using h.2⟩⟩).2
    simpa using sub_mem this (orthogonal_antitone (property_monotone_finset E le) h.2)
theorem orbit_membership_transfer {𝔲 : Sub r} {Γ : Subgroup (multiplicative_submultiplicative (g + r))} (hΓ : ∀ γ ∈ Γ, fixes_low_vectors γ) {T T' T₁ T₁' : triplet_structure (g + r)}
    (hT' : T' ∈ extended_siegel_domain g r) (h : T₁ ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T) (h' : T₁' ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T')
    (o : T₁' ∈ jet_universe_contains_special_set Γ (theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T₁)) : T' ∈ jet_universe_contains_special_set Γ (theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T) := by
  obtain ⟨γ, hγ, X, x, rfl⟩ := o
  obtain ⟨-, a, -, b⟩ := E.weight_div_mul_left.2.2.2.2.2.1 g r _ ((E.weight_div_mul_left.2.1 g r).2.2.1 γ (hΓ γ hγ)).1
  have : T' ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) (multiplicative_action_instance γ.1 X) := ⟨hT', by simpa using neg_mem h'.2⟩
  rw [(E.fr.hL2 _).1, ← ((b _ _ (a 𝔲)).2.2 X x.1).2.2.1] at this
  obtain ⟨X', x', rfl⟩ := this
  exact ⟨γ, hγ, X', ⟨x'.1, by simpa using add_mem (add_mem x'.2 x.2) h.2⟩, ((E.fr.hL2 _).1 _ _).symm⟩
end
end theta_series_lie_algebra.derivation_eval_structure
