module
public import Proofs.weber_addition_relation

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Finset
open scoped MatrixGroups Classical

namespace modular_forms_core.I
open A
noncomputable section
variable {O : ValuationSubring ℂ} {p l : ℕ} [Fact p.Prime]

theorem mem_ring_of_int {x : ℂ} (h : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem int_of_valuation_le_one {x : ℂ} (h : O.valuation x ≤ 1) : x ∈ O := (O.valuation_le_one_iff _).1 h
theorem valuation_of_nonzero_nat_elliptic_curve_valuation_approximation {n : ℕ} (n0 : n ≠ 0) (h : (n : ℂ)⁻¹ ∈ O) : O.valuation n = 1 :=
  le_antisymm (mem_ring_of_int (natCast_mem O n)) (by
    have := mem_ring_of_int h
    rwa [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n0)] at this)
theorem valuation_two_three_p (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation 2 = 1 ∧ O.valuation 3 = 1 ∧ O.valuation p = 1 :=
  ⟨valuation_of_nonzero_nat_elliptic_curve_valuation_approximation (n := 2) (by simp) (inverse_decomposition h).1, valuation_of_nonzero_nat_elliptic_curve_valuation_approximation (n := 3) (by simp) (inverse_decomposition h).2.1,
    valuation_of_nonzero_nat_elliptic_curve_valuation_approximation (Fact.out : p.Prime).ne_zero (inverse_decomposition h).2.2⟩
theorem c6_in_ring_given_c4 {P : dual_pair_separation} (c : P.c₄ ∈ O) : P.c₆ ∈ O := root_of_power_in_ring_of_integers (n := 2) (by simp) (by
  rw [← j_invariant_shifted_equals_c6_sq, j_invariant_cubed_equals_c4]; exact sub_mem (pow_mem c 3) (natCast_mem O 1728))
theorem division_polynomial_in_ring (h : (6 * p : ℂ)⁻¹ ∈ O) {τ : ℍ} (c : modular_j_invariant_ratio τ ∈ O) {a : Fin 2 → ZMod p} (ha : a ≠ 0) : weber_function p a τ ∈ O := by
  obtain ⟨P, rfl⟩ := every_tau_is_a_period_point τ
  have c := root_of_power_in_ring_of_integers (n := 3) (by simp) (j_invariant_cubed_equals_c4 P ▸ c)
  rw [weber_function_product_formula]
  exact mul_mem (mul_mem (mul_mem (mul_mem (natCast_mem O 12) (natCast_mem O p)) c) (c6_in_ring_given_c4 c)) (x_function_in_ring h c ha)
theorem valuation_twelve_p (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation (12 * p) = 1 := by
  rw [show (12 * p : ℂ) = 2 * 2 * 3 * p by ring]; simp only [map_mul, valuation_two_three_p h, mul_one]

theorem valuation_j_invariant_difference (hl : l.Prime) (h : (6 * p : ℂ)⁻¹ ∈ O) {P : dual_pair_separation} (four_element_fin_vector : O.valuation P.c₄ = 1)
    (main_result_89 : O.valuation P.c₆ = 1) {τ : ℍ} (hj : modular_j_invariant_ratio τ ∈ O) {N : mat2_zmod_p p} (hN : N.det ≠ 0) {ε : O.ValueGroup} (e1 : ε < 1)
    (el : O.valuation l ≤ ε) (H : ∀ a, a ≠ 0 → O.valuation (weber_function p (N *ᵥ a) τ - weber_function p a P.τ ^ l) ≤ ε) :
    O.valuation (modular_j_invariant_ratio τ - modular_j_invariant_ratio P.τ ^ l) ≤ ε := by
  let I : Ideal O := { carrier := {x | O.valuation x ≤ ε}
                       zero_mem' := by simp
                       add_mem' := fun a b => Valuation.map_add_le O.valuation a b
                       smul_mem' := fun c x b => (map_mul _ _ _).trans_le (mul_le_of_le_one_of_le (mem_ring_of_int c.2) b) }
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one I).2 fun z =>
    e1.not_ge ((map_one O.valuation).ge.trans z))
  have := Fact.mk hl
  have : CharP (O ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).2 (Ideal.Quotient.eq_zero_iff_mem.2 el)
  have left_comp_is_lie_hom : modular_j_invariant_ratio P.τ ∈ O := j_invariant_cubed_equals_c4 P ▸ pow_mem (int_of_valuation_le_one four_element_fin_vector.le) 3
  have nz : ∀ {a}, a ≠ 0 → N *ᵥ a ≠ 0 := fun h z => h (eq_zero_of_mulVec_eq_zero hN z)
  let f := (frobenius (O ⧸ I) l).comp (Ideal.Quotient.mk I)
  have k : ∀ {a} (ha : a ≠ 0), Ideal.Quotient.mk I ⟨_, division_polynomial_in_ring h hj (nz ha)⟩ = f ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom ha⟩ := fun ha =>
    Ideal.Quotient.eq.2 (H _ ha)
  have r : ∀ {a b} (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a + b ≠ 0) (h4 : a - b ≠ 0), addition_relation p (f ⟨_, left_comp_is_lie_hom⟩) (f ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom h1⟩)
      (f ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom h2⟩) (f ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom h3⟩) (f ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom h4⟩) ∧ addition_relation p (Ideal.Quotient.mk I ⟨_, hj⟩)
      (f ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom h1⟩) (f ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom h2⟩) (f ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom h3⟩) (f ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom h4⟩) := by
    intro a b h1 h2 h3 h4
    refine ⟨addition_relation.map f (Subtype.ext (weber_addition_relation_holds _ h1 h2 h3 h4)), ?_⟩
    rw [← k h1, ← k h2, ← k h3, ← k h4]
    have := weber_addition_relation_holds τ (nz h1) (nz h2) (mulVec_add N a b ▸ nz h3) (mulVec_sub N a b ▸ nz h4)
    rw [← mulVec_add, ← mulVec_sub] at this
    exact addition_relation.map _ (Subtype.ext this)
  have n : ∀ {a : Fin 2 → ZMod p} (i), a i ≠ 0 → a ≠ 0 := fun i h z => h (congrFun z i)
  have r1 := r (a := ![1, 0]) (b := ![0, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 0 (by simp)) (n 0 (by simp))
  have r2 := r (a := ![1, 0]) (b := ![1, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 1 (by simp)) (n 1 (by simp))
  refine Ideal.Quotient.eq.1 (j_invariant_uniqueness r1.1 r1.2 r2.1 r2.2 ?_).symm
  have s := x_difference_not_unit h (int_of_valuation_le_one four_element_fin_vector.le) (a := ![0, 1]) (b := ![1, 1]) (n 1 (by simp)) (n 1 (by simp))
    (fun z => by simpa using congrFun z 0) fun z => by simpa using congrFun z 0
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at s
  have s := le_antisymm (mem_ring_of_int (sub_mem (x_function_in_ring h (int_of_valuation_le_one four_element_fin_vector.le) (n 1 (by simp))) (x_function_in_ring h (int_of_valuation_le_one four_element_fin_vector.le) (n 1 (by simp))))) s
  have u : IsUnit ((6 * p) ^ 3 * (⟨_, division_polynomial_in_ring h left_comp_is_lie_hom (n (a := ![0, 1]) 1 (by simp))⟩ -
      ⟨_, division_polynomial_in_ring h left_comp_is_lie_hom (n (a := ![1, 1]) 1 (by simp))⟩) * (⟨_, left_comp_is_lie_hom⟩ * (⟨_, left_comp_is_lie_hom⟩ - 1728)) : O) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    change O.valuation ((6 * p) ^ 3 * (weber_function p _ _ - weber_function p _ _) * (modular_j_invariant_ratio _ * (modular_j_invariant_ratio _ - 1728))) = 1
    rw [j_invariant_shifted_equals_c6_sq, j_invariant_cubed_equals_c4, weber_function_product_formula, weber_function_product_formula, ← mul_sub, show (6 : ℂ) = 2 * 3 by norm_num, show (12 : ℂ) = 2 * 2 * 3 by norm_num]
    simp only [map_mul, map_pow, valuation_two_three_p h, four_element_fin_vector, main_result_89, s, mul_one, one_pow]
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_natCast] using u.map f

theorem exists_nth_root_approx {n : ℕ} (n0 : 0 < n) {c t : ℂ} (h : O.valuation (t - c ^ n) < 1) :
    ∃ a, a ^ n = t ∧ O.valuation (a - c) < 1 := by
  by_contra! k
  have e := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C t)).eval_eq_prod_roots c
  rw [Polynomial.leadingCoeff_X_pow_sub_C n0, one_mul] at e
  rw [Valuation.map_sub_swap, show c ^ n - t = _ by simpa using e, map_multiset_prod, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  exact (k a ((Polynomial.mem_nthRoots n0).1 ha)).trans_eq (Valuation.map_sub_swap _ _ _)

theorem param_matrix {τ : ℍ} {a b : ℂ} (a0 : a ≠ 0) (index_three : b ≠ 0) (ha : a ^ 3 = modular_j_invariant_ratio τ) (hb : b ^ 2 = modular_j_invariant_ratio τ - 1728) :
    ∃ Q : dual_pair_separation, Q.τ = τ ∧ Q.c₄ = a ∧ Q.c₆ = b := by
  obtain ⟨P, rfl⟩ := every_tau_is_a_period_point τ
  rw [j_invariant_shifted_equals_c6_sq] at hb
  rw [j_invariant_cubed_equals_c4] at ha
  have u := denominator_nonzero_modular_units_actions P
  have bounded_rational_projection_from_linear_map : eisenstein_g2_scaled P.τ = P.c₄ * P.u ^ 2 := by simp only [dual_pair_separation.c₄]; field_simp
  have nonzero_weight_existence_main_implication_chains_2 : eisenstein_g3_scaled P.τ = P.c₆ * P.u ^ 3 := by simp only [dual_pair_separation.c₆]; field_simp
  have square_cubic_bound : P.c₄ ≠ 0 := fun z => a0 (by simpa [z] using ha)
  have product_bound_cubic_analytic_iteration_bounds : P.c₆ ≠ 0 := fun z => index_three (by simpa [z] using hb)
  refine ⟨⟨P.τ, P.u * (P.c₆ * a / (b * P.c₄)), ?_⟩, rfl, ?_, ?_⟩
  · rw [← P.abbrev_polynomial_in_X]; field_simp; grind
  · rw [dual_pair_separation.c₄, bounded_rational_projection_from_linear_map]; field_simp; grind
  · rw [dual_pair_separation.c₆, nonzero_weight_existence_main_implication_chains_2]; field_simp; grind

theorem valuation_preserved_under_close {a c : ℂ} (hc : O.valuation c = 1) (h : O.valuation (a - c) < 1) : O.valuation a = 1 := by
  rw [← hc, ← sub_add_cancel a c]; exact Valuation.map_add_eq_of_lt_right _ (hc ▸ h)
theorem valuation_product_close {a b c d : ℂ} (ha : O.valuation a ≤ 1) (hd : O.valuation d ≤ 1) (h : O.valuation (a - c) < 1)
    (k : O.valuation (b - d) < 1) : O.valuation (a * b - c * d) < 1 := by
  rw [show a * b - c * d = a * (b - d) + d * (a - c) by ring]
  exact Valuation.map_add_lt _ (by rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt k)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' hd).trans_lt h)

theorem approximate_j_invariant_approximation (h : (6 * p : ℂ)⁻¹ ∈ O) {P : dual_pair_separation} (four_element_fin_vector : O.valuation P.c₄ = 1) (main_result_89 : O.valuation P.c₆ = 1) {τ : ℍ}
    (hj : O.valuation (modular_j_invariant_ratio τ - modular_j_invariant_ratio P.τ) < 1) : ∃ Q : dual_pair_separation, Q.τ = τ ∧
      O.valuation (Q.c₄ - P.c₄) = O.valuation (modular_j_invariant_ratio τ - modular_j_invariant_ratio P.τ) ∧
      O.valuation (Q.c₆ - P.c₆) = O.valuation (modular_j_invariant_ratio τ - modular_j_invariant_ratio P.τ) := by
  obtain ⟨a, ha, le_add_dup⟩ := exists_nth_root_approx (n := 3) (by simp) (j_invariant_cubed_equals_c4 P ▸ hj)
  obtain ⟨b, hb, nb⟩ := exists_nth_root_approx (O := O) (n := 2) (c := P.c₆) (t := modular_j_invariant_ratio τ - 1728) (by simp) (by
    rwa [← j_invariant_shifted_equals_c6_sq, sub_sub_sub_cancel_right])
  have twisted_action_on_triple := valuation_preserved_under_close four_element_fin_vector le_add_dup
  have ub := valuation_preserved_under_close main_result_89 nb
  obtain ⟨Q, e, rfl, rfl⟩ := param_matrix (fun z => by simp [z] at twisted_action_on_triple) (fun z => by simp [z] at ub) ha hb
  refine ⟨Q, e, ?_, ?_⟩
  · rw [← ha, j_invariant_cubed_equals_c4, show Q.c₄ ^ 3 - P.c₄ ^ 3 = (Q.c₄ - P.c₄) * (Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2) by ring, map_mul,
      valuation_preserved_under_close (a := _ + _) (c := 3 * P.c₄ ^ 2) (by simp only [map_mul, map_pow, valuation_two_three_p h, four_element_fin_vector, one_pow, mul_one]), mul_one]
    rw [show Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2 - 3 * P.c₄ ^ 2 = (Q.c₄ + P.c₄ + P.c₄) * (Q.c₄ - P.c₄) by ring, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.map_add_le _ (Valuation.map_add_le _ twisted_action_on_triple.le four_element_fin_vector.le) four_element_fin_vector.le)).trans_lt le_add_dup
  · rw [← sub_sub_sub_cancel_right _ _ (1728 : ℂ) |>.trans (rfl : modular_j_invariant_ratio τ - modular_j_invariant_ratio P.τ = _), ← hb, j_invariant_shifted_equals_c6_sq, sq_sub_sq, map_mul,
      valuation_preserved_under_close (a := _ + _) (c := 2 * P.c₆) (by simp only [map_mul, valuation_two_three_p h, main_result_89, mul_one]), one_mul]
    rwa [two_mul, add_sub_add_right_eq_sub]

theorem implies_loc (Φ : local_height) (hl : l.Prime) (reduction_coordinate_height_dichotomy : ¬l ∣ 6 * p) (twisted_sum_map : O.valuation l < 1) (h : (6 * p : ℂ)⁻¹ ∈ O)
    {P P' : dual_pair_separation} (four_element_fin_vector : O.valuation P.c₄ = 1) (main_result_89 : O.valuation P.c₆ = 1) (delta_prime : O.valuation P'.c₄ = 1)
    (uniform_avg_eq : O.valuation P'.c₆ = 1) {M : mat2_zmod_p p} (hM : M.det = l)
    (hx : ∀ a, a ≠ 0 → O.valuation (weber_function p (M *ᵥ a) P'.τ - weber_function p a P.τ ^ l) < 1)
    (hj : O.valuation (modular_j_invariant_ratio P'.τ - modular_j_invariant_ratio P.τ ^ l) ≤ O.valuation l) :
    ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, O.valuation (modular_j_invariant_ratio (farey_transform l B P.τ) - modular_j_invariant_ratio P'.τ) ≤ O.valuation l ∧
      ∀ B ∈ S, O.valuation (modular_j_invariant_ratio (farey_transform l B P.τ) - modular_j_invariant_ratio P'.τ) < 1 ∧ ∃ (Q : dual_pair_separation) (X : int_matrix_2x2), perm_preserves_agreement_sets X P.τ Q.τ ∧
        X.det = l ∧ subgroup_map p X = M ∧ modular_j_invariant_ratio Q.τ = modular_j_invariant_ratio (farey_transform l B P.τ) ∧
        O.valuation (Q.c₄ - P'.c₄) = O.valuation (modular_j_invariant_ratio Q.τ - modular_j_invariant_ratio P'.τ) ∧
        O.valuation (Q.c₆ - P'.c₆) = O.valuation (modular_j_invariant_ratio Q.τ - modular_j_invariant_ratio P'.τ) ∧
        ∀ a, a ≠ 0 → O.valuation (Q.x p a - P'.x p a) < 1 ∧ ∃ b, b ≠ 0 ∧ weber_function p a Q.τ = weber_function p b (farey_transform l B P.τ) := by
  have left_comp_is_lie_hom : modular_j_invariant_ratio P.τ ∈ O := j_invariant_cubed_equals_c4 P ▸ pow_mem (int_of_valuation_le_one four_element_fin_vector.le) 3
  have relative_measure_of_cell_submodule : (l : ZMod p) ≠ 0 := fun z => reduction_coordinate_height_dichotomy (((Nat.prime_dvd_prime_iff_eq Fact.out hl).1
    ((ZMod.natCast_eq_zero_iff _ _).1 z)) ▸ dvd_mul_left _ _)
  have d_a_param : ∀ B, (subgroup_map p (congruence_matrix_family l B)).det = l := fun B => by rw [H.reduction_mod_N_preserves_det, (matrix_relation_and_det hl.pos B P.τ).2]; simp
  have nz : ∀ {N : mat2_zmod_p p} {a}, N.det = l → a ≠ 0 → N *ᵥ a ≠ 0 := fun e h z =>
    h (eq_zero_of_mulVec_eq_zero (e ▸ relative_measure_of_cell_submodule) z)
  have f_alg_map := j_invariant_ideal_membership Φ hl left_comp_is_lie_hom
  obtain ⟨u, hu, g⟩ := lifted_polynomial (O := O) (fun B a => weber_function p a P.τ ^ l - weber_function p (subgroup_map p (congruence_matrix_family l B) *ᵥ a) (farey_transform l B P.τ))
    (univ.filter (· ≠ 0))
  have k := mem_ring_of_int (division_by_l_in_order hl reduction_coordinate_height_dichotomy (int_of_valuation_le_one four_element_fin_vector.le) (fun o => o.elim (∑ a ∈ univ.filter (· ≠ 0), u a * weber_function p a P.τ ^ l) u) (by
    rintro (_ | a)
    exacts [sum_mem fun a ha => mul_mem (hu a) (pow_mem (division_polynomial_in_ring h left_comp_is_lie_hom (mem_filter.1 ha).2) _), hu a]))
  rw [map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using hl.ne_zero)] at k
  obtain ⟨δ, hδ⟩ : ∃ δ : Option (Fin l) → O.ValueGroup, ∀ B, δ B = O.valuation (∑ a ∈ univ.filter (· ≠ 0),
    u a * (weber_function p a P.τ ^ l - weber_function p (subgroup_map p (congruence_matrix_family l B) *ᵥ a) (farey_transform l B P.τ))) := ⟨_, fun _ => rfl⟩
  have k' : ∏ B, δ B ≤ O.valuation l := by
    refine le_of_eq_of_le ?_ k
    simp only [hδ, ← map_prod, modular_polynomial_product, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_prod, Option.elim, mul_sub, sum_sub_distrib, weber_function, sub_self, zero_mul, sub_zero]
  simp only [← hδ] at g
  have g' : ∀ B a, a ≠ 0 → O.valuation (weber_function p (subgroup_map p (congruence_matrix_family l B) *ᵥ a) (farey_transform l B P.τ) - weber_function p a P.τ ^ l) ≤ δ B :=
    fun B a ha => (Valuation.map_sub_swap _ _ _).trans_le (g B a (mem_filter.2 ⟨mem_univ _, ha⟩))
  have t : ∀ B, δ B < 1 → O.valuation (modular_j_invariant_ratio (farey_transform l B P.τ) - modular_j_invariant_ratio P'.τ) ≤ max (δ B) (O.valuation l) := fun B b => by
    rw [← sub_sub_sub_cancel_right _ _ (modular_j_invariant_ratio P.τ ^ l)]
    exact Valuation.map_sub_le _ (valuation_j_invariant_difference hl h four_element_fin_vector main_result_89 (f_alg_map B) (d_a_param B ▸ relative_measure_of_cell_submodule) (max_lt b twisted_sum_map) (le_max_right _ _)
      fun a ha => (g' B a ha).trans (le_max_left _ _)) (hj.trans (le_max_right _ _))
  obtain ⟨S, s1, s2⟩ : ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, max (δ B) (O.valuation l) ≤ O.valuation l ∧
      ∀ B ∈ S, δ B < 1 := by
    by_cases c : ∃ B, δ B ≤ O.valuation l
    · obtain ⟨B, b⟩ := c
      exact ⟨{B}, by simpa using b, by simpa using b.trans_lt twisted_sum_map⟩
    · push Not at c
      refine ⟨univ.filter (δ · < 1), le_trans ?_ k', fun B b => (mem_filter.1 b).2⟩
      simp only [fun B => max_eq_left (c B).le]
      exact prod_le_prod_of_subset_of_one_le (subset_univ _) fun B _ b => by simpa using b
  refine ⟨S, (prod_le_prod fun B b => t B (s2 B b)).trans s1, fun B b => ?_⟩
  have t1 := (t B (s2 B b)).trans_lt (max_lt (s2 B b) twisted_sum_map)
  have valuation_prime_not_dvd : IsUnit (subgroup_map p (congruence_matrix_family l B)).det := (d_a_param B ▸ relative_measure_of_cell_submodule).isUnit
  obtain ⟨γ, hγ⟩ := iterate_bound_arithmetic.surject_sl2Z_to_sl2ZMod (Fact.out : p.Prime).pos (M := M * (subgroup_map p (congruence_matrix_family l B))⁻¹) (by
    rw [det_mul, hM, ← d_a_param B, ← det_mul, mul_nonsing_inv _ valuation_prime_not_dvd, det_one])
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : subgroup_map p γ.1 * subgroup_map p (congruence_matrix_family l B) = M := by rw [subgroup_map, hγ, nonsing_inv_mul_cancel_right _ _ valuation_prime_not_dvd]
  have moment_generating_function := ((j_invariant_six_properties_conjunction.1.2 (farey_transform l B P.τ) _).2 ⟨γ, rfl⟩).symm
  obtain ⟨Q, e, four_arg_typed_product, pointwise_has_witness⟩ := approximate_j_invariant_approximation h delta_prime uniform_avg_eq (moment_generating_function ▸ t1)
  refine ⟨t1, Q, γ.1 * congruence_matrix_family l B, e ▸ H.relation_trans_composition (H.sl2z_action_maps_tau γ _) (matrix_relation_and_det hl.pos B _).1,
    by rw [det_mul, γ.2, (matrix_relation_and_det hl.pos B P.τ).2, one_mul], (H.cast_zmod_mul _ _ _).trans derivation_mul_valuation_bound_valuation_quadratic_form_bounds, e ▸ moment_generating_function, e ▸ four_arg_typed_product, e ▸ pointwise_has_witness,
    fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 (hM ▸ relative_measure_of_cell_submodule).isUnit) a
  have a0 : a ≠ 0 := fun z => ha (by rw [z, mulVec_zero])
  have ex : weber_function p (M *ᵥ a) Q.τ = weber_function p (subgroup_map p (congruence_matrix_family l B) *ᵥ a) (farey_transform l B P.τ) := by
    rw [weber_function, weber_function, e, ← derivation_mul_valuation_bound_valuation_quadratic_form_bounds, ← mulVec_mulVec, seven_theta_modular_properties_conjunction.2.1]
  refine ⟨?_, _, nz (d_a_param B) a0, ex⟩
  rw [moment_generating_function] at four_arg_typed_product pointwise_has_witness
  have n := Valuation.map_sub_lt _ ((g' B a a0).trans_lt (s2 B b)) (hx a a0)
  have u4 := valuation_preserved_under_close delta_prime (four_arg_typed_product ▸ t1)
  have h_inv_pow6_lower := valuation_preserved_under_close uniform_avg_eq (pointwise_has_witness ▸ t1)
  have n' := Valuation.map_sub_lt _ n (show O.valuation (12 * p * P'.x p (M *ᵥ a) * (Q.c₄ * Q.c₆ - P'.c₄ * P'.c₆)) < 1 by
    rw [map_mul, map_mul, valuation_twelve_p h, one_mul]
    exact (mul_le_of_le_one_left' (mem_ring_of_int (x_function_in_ring h (int_of_valuation_le_one delta_prime.le) ha))).trans_lt (valuation_product_close u4.le uniform_avg_eq.le (four_arg_typed_product ▸ t1) (pointwise_has_witness ▸ t1)))
  rw [← ex, weber_function_product_formula Q, weber_function_product_formula P'] at n'
  refine lt_of_eq_of_lt ?_ n'
  rw [← one_mul (O.valuation (_ - _)), ← show O.valuation (12 * p * Q.c₄ * Q.c₆) = 1 by
    rw [map_mul, map_mul, valuation_twelve_p h, u4, h_inv_pow6_lower, one_mul, one_mul], ← map_mul]
  congr 1; ring

end
end modular_forms_core.I
