import Proofs.witt_vector_cross_product

open scoped BigOperators
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial

namespace weight_degree_coverage

section section_name_4
variable {σ : Type}

def sum_nat_abs_coeffs_height_bounds_transfer (f : MvPolynomial σ ℤ) : ℤ := ∑ a ∈ f.support, |f.coeff a|

theorem coeff_sum_nonneg (f : MvPolynomial σ ℤ) : 0 ≤ sum_nat_abs_coeffs_height_bounds_transfer f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_norm_support_subset (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    sum_nat_abs_coeffs_height_bounds_transfer f = ∑ a ∈ s, |f.coeff a| :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, abs_zero]

theorem bounded_poly_coeff_bound (f : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : |f.coeff a| ≤ sum_nat_abs_coeffs_height_bounds_transfer f := by
  by_cases h : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a => |f.coeff a|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact coeff_sum_nonneg f

theorem coeff_sum_zero_poly : sum_nat_abs_coeffs_height_bounds_transfer (0 : MvPolynomial σ ℤ) = 0 := by
  simp [sum_nat_abs_coeffs_height_bounds_transfer]

theorem mvpoly_coeff_sum_triangle (f g : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (f + g) ≤ sum_nat_abs_coeffs_height_bounds_transfer f + sum_nat_abs_coeffs_height_bounds_transfer g := by
  classical
  rw [l1_norm_support_subset (f + g) support_add, l1_norm_support_subset f Finset.subset_union_left,
    l1_norm_support_subset g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _

theorem l1_norm_neg (f : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (-f) = sum_nat_abs_coeffs_height_bounds_transfer f := by
  simp [sum_nat_abs_coeffs_height_bounds_transfer, support_neg]

theorem coeff_natabs_sub_triangle (f g : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (f - g) ≤ sum_nat_abs_coeffs_height_bounds_transfer f + sum_nat_abs_coeffs_height_bounds_transfer g := by
  rw [sub_eq_add_neg, ← l1_norm_neg g]
  exact mvpoly_coeff_sum_triangle f (-g)

theorem mv_polynomial_height_monomial_le (s : σ →₀ ℕ) (c : ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (monomial s c) ≤ |c| := by
  classical
  rw [l1_norm_support_subset _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem mv_polynomial_height_one_le : sum_nat_abs_coeffs_height_bounds_transfer (1 : MvPolynomial σ ℤ) ≤ 1 := by
  have h := mv_polynomial_height_monomial_le (0 : σ →₀ ℕ) (1 : ℤ)
  rwa [← C_apply, map_one, abs_one] at h

theorem l1_norm_sum_triangle_inequality {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (∑ i ∈ s, g i) ≤ ∑ i ∈ s, sum_nat_abs_coeffs_height_bounds_transfer (g i) :=
  Finset.le_sum_of_subadditive sum_nat_abs_coeffs_height_bounds_transfer coeff_sum_zero_poly.le mvpoly_coeff_sum_triangle s g

theorem mv_polynomial_height_mul_le (f g : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (f * g) ≤ sum_nat_abs_coeffs_height_bounds_transfer f * sum_nat_abs_coeffs_height_bounds_transfer g := by
  have h : f * g = ∑ x ∈ f.support, ∑ y ∈ g.support, monomial (x + y) (f.coeff x * g.coeff y) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => monomial_mul
  rw [h, sum_nat_abs_coeffs_height_bounds_transfer, sum_nat_abs_coeffs_height_bounds_transfer, Finset.sum_mul]
  refine (l1_norm_sum_triangle_inequality _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [show sum_nat_abs_coeffs_height_bounds_transfer g = ∑ y ∈ g.support, |g.coeff y| from rfl, Finset.mul_sum]
  refine (l1_norm_sum_triangle_inequality _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  exact (mv_polynomial_height_monomial_le _ _).trans (abs_mul _ _).le

theorem mv_polynomial_height_mul_le_of_le {f g : MvPolynomial σ ℤ} {a b : ℤ} (hf : sum_nat_abs_coeffs_height_bounds_transfer f ≤ a) (hg : sum_nat_abs_coeffs_height_bounds_transfer g ≤ b) :
    sum_nat_abs_coeffs_height_bounds_transfer (f * g) ≤ a * b :=
  (mv_polynomial_height_mul_le f g).trans (mul_le_mul hf hg (coeff_sum_nonneg g) ((coeff_sum_nonneg f).trans hf))

theorem mv_polynomial_height_pow_le (f : MvPolynomial σ ℤ) (n : ℕ) : sum_nat_abs_coeffs_height_bounds_transfer (f ^ n) ≤ sum_nat_abs_coeffs_height_bounds_transfer f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact mv_polynomial_height_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mv_polynomial_height_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (coeff_sum_nonneg f))

theorem mv_polynomial_height_pow_le_of_le {f : MvPolynomial σ ℤ} {a : ℤ} (hf : sum_nat_abs_coeffs_height_bounds_transfer f ≤ a) (n : ℕ) :
    sum_nat_abs_coeffs_height_bounds_transfer (f ^ n) ≤ a ^ n :=
  (mv_polynomial_height_pow_le f n).trans (pow_le_pow_left₀ (coeff_sum_nonneg f) hf n)

theorem weight_submultiplicative_finset_prod {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (∏ i ∈ s, g i) ≤ ∏ i ∈ s, sum_nat_abs_coeffs_height_bounds_transfer (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact mv_polynomial_height_one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mv_polynomial_height_mul_le_of_le le_rfl ih

theorem total_degree_mul_le_add_flat_polynomial_height {f g : MvPolynomial σ ℤ} {a b : ℕ} (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    (f * g).totalDegree ≤ a + b :=
  (totalDegree_mul f g).trans (add_le_add hf hg)

theorem total_degree_pow_le_mul {f : MvPolynomial σ ℤ} {a : ℕ} (hf : f.totalDegree ≤ a) (n : ℕ) :
    (f ^ n).totalDegree ≤ n * a :=
  (totalDegree_pow f n).trans (Nat.mul_le_mul_left n hf)

theorem lift_bound_three_pow {n k : ℕ} (h : 2 * n ≤ k) : (3 : ℤ) ^ n ≤ 2 ^ k := by
  have h1 : (3 : ℤ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2 : (4 : ℤ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h3 : (2 : ℤ) ^ (2 * n) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  linarith

theorem three_pow_n_plus_one_le_two_pow_k {n k : ℕ} (h : 2 * n + 2 ≤ k) : (3 : ℤ) ^ n + 1 ≤ 2 ^ k := by
  have h1 := lift_bound_three_pow (n := n + 1) (k := k) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have h3 : (1 : ℤ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  linarith

end section_name_4

section valuation_exponent_bounds
variable {r : ℕ}

theorem variable_X_properties (l : move_type r) : (X l : MvPolynomial (move_type r) ℤ).totalDegree ≤ 1 ∧
    sum_nat_abs_coeffs_height_bounds_transfer (X l : MvPolynomial (move_type r) ℤ) ≤ 1 ∧
    (X l : MvPolynomial (move_type r) ℤ).IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) (masked_perturbed_ratio_flat_main_constructions r l) := by
  refine ⟨(totalDegree_X l).le, ?_, isWeightedHomogeneous_X (R := ℤ) (masked_perturbed_ratio_flat_main_constructions r) l⟩
  have h := mv_polynomial_height_monomial_le (Finsupp.single l 1) (1 : ℤ)
  rw [abs_one] at h
  exact h

private theorem vec_three_elements_satisfy_predicate {α : Type} (Q : α → Prop) {a b c : α} (ha : Q a) (hb : Q b) (hc : Q c) (j : Fin 3) :
    Q (![a, b, c] j) := by
  fin_cases j
  exacts [ha, hb, hc]

theorem component_properties_flat_polynomial_height_2 (f : combinatorial_data_structure r) : f.fst_3.totalDegree ≤ 1 ∧ sum_nat_abs_coeffs_height_bounds_transfer f.fst_3 ≤ 2 ∧
    f.fst_3.IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) 1 := by
  obtain ⟨a1, a2, a3⟩ := variable_X_properties (r := r) (.inl 0)
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := variable_X_properties (r := r) (.inl 1)
  have h_iterate_bound_32 : (X (.inl 0) : MvPolynomial (move_type r) ℤ).IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) 1 := a3
  have h_weighted_homogeneous : (X (.inl 1) : MvPolynomial (move_type r) ℤ).IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) 1 := card_le_two_pow_threshold
  exact vec_three_elements_satisfy_predicate (fun g => g.totalDegree ≤ 1 ∧ sum_nat_abs_coeffs_height_bounds_transfer g ≤ 2 ∧ g.IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) 1)
    ⟨a1, by linarith, h_iterate_bound_32⟩ ⟨exponential_size_bound, by linarith, h_weighted_homogeneous⟩
    ⟨(totalDegree_add _ _).trans (max_le a1 exponential_size_bound), (mvpoly_coeff_sum_triangle _ _).trans (by linarith), h_iterate_bound_32.add h_weighted_homogeneous⟩ f.build_frame

theorem snd_component_properties (f : combinatorial_data_structure r) : f.snd.totalDegree ≤ 1 ∧ sum_nat_abs_coeffs_height_bounds_transfer f.snd ≤ 1 ∧
    f.snd.IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) 1 := by
  obtain ⟨a1, a2, a3⟩ := variable_X_properties (r := r) (.inl 0)
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := variable_X_properties (r := r) (.inl 1)
  have h_iterate_bound_32 : (X (.inl 0) : MvPolynomial (move_type r) ℤ).IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) 1 := a3
  have h_weighted_homogeneous : (X (.inl 1) : MvPolynomial (move_type r) ℤ).IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) 1 := card_le_two_pow_threshold
  exact vec_three_elements_satisfy_predicate (fun g => g.totalDegree ≤ 1 ∧ sum_nat_abs_coeffs_height_bounds_transfer g ≤ 1 ∧ g.IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) 1)
    ⟨exponential_size_bound, product_le_exponential, h_weighted_homogeneous⟩ ⟨a1, a2, h_iterate_bound_32⟩ ⟨a1, a2, h_iterate_bound_32⟩ f.build_frame

theorem indexed_component_properties (f : combinatorial_data_structure r) (i : Fin 5) : (f.var_inr i).totalDegree ≤ 1 ∧ sum_nat_abs_coeffs_height_bounds_transfer (f.var_inr i) ≤ 1 ∧
    (f.var_inr i).IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) (f.masked_perturbed_ratio_flat_main_constructions i) :=
  variable_X_properties (.inr (f, i))

theorem weight_index_three_equals_seven (f : combinatorial_data_structure r) : f.masked_perturbed_ratio_flat_main_constructions 3 = 7 := by
  cases f <;> rfl

theorem weight_index_four_equals_seven (f : combinatorial_data_structure r) : f.masked_perturbed_ratio_flat_main_constructions 4 = 7 := by
  cases f <;> rfl

theorem cone_unit_inverse_log_bound (f : combinatorial_data_structure r) : f.stdBasis_x.totalDegree ≤ 1 ∧ sum_nat_abs_coeffs_height_bounds_transfer f.stdBasis_x ≤ 1 ∧
    f.stdBasis_x.IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) (if f.shift then 7 else 0) := by
  unfold combinatorial_data_structure.stdBasis_x
  split_ifs
  · have h := indexed_component_properties f 3
    rw [weight_index_three_equals_seven] at h
    exact h
  · exact ⟨by simp, mv_polynomial_height_one_le, isWeightedHomogeneous_one ℤ _⟩

theorem top_component_properties (f : combinatorial_data_structure r) : f.top.totalDegree ≤ 2 ∧ sum_nat_abs_coeffs_height_bounds_transfer f.top ≤ 3 ∧
    f.top.IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) (if f.shift then 8 else 1) := by
  obtain ⟨a1, a2, a3⟩ := component_properties_flat_polynomial_height_2 f
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := snd_component_properties f
  unfold combinatorial_data_structure.top
  split_ifs
  · obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := indexed_component_properties f 3
    obtain ⟨d1, d2, d3⟩ := indexed_component_properties f 4
    rw [weight_index_three_equals_seven] at matrix_divisibility_implies_subspace_preservation
    rw [weight_index_four_equals_seven] at d3
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_, (matrix_divisibility_implies_subspace_preservation.mul a3).sub (d3.mul card_le_two_pow_threshold)⟩
    · exact total_degree_mul_le_add_flat_polynomial_height c1 a1
    · exact total_degree_mul_le_add_flat_polynomial_height d1 exponential_size_bound
    · have h1 := mv_polynomial_height_mul_le_of_le c2 a2
      have h2 := mv_polynomial_height_mul_le_of_le d2 product_le_exponential
      exact (coeff_natabs_sub_triangle _ _).trans (by linarith)
  · exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3⟩

theorem component_properties_flat_polynomial_height_4 (f : combinatorial_data_structure r) (s : Fin 6) : (f.submodule_2 s).totalDegree ≤ 2 ∧ sum_nat_abs_coeffs_height_bounds_transfer (f.submodule_2 s) ≤ 3 ∧
    (f.submodule_2 s).IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) (f.weight_tuple s) := by
  have torsion_implies_linear_action : ∀ {g : MvPolynomial (move_type r) ℤ} {m a : ℕ} {b : ℤ}, a ≤ 2 → b ≤ 3 →
      g.totalDegree ≤ a ∧ sum_nat_abs_coeffs_height_bounds_transfer g ≤ b ∧ g.IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) m →
      g.totalDegree ≤ 2 ∧ sum_nat_abs_coeffs_height_bounds_transfer g ≤ 3 ∧ g.IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) m :=
    fun ha hb h => ⟨h.1.trans ha, h.2.1.trans hb, h.2.2⟩
  fin_cases s
  exacts [torsion_implies_linear_action (by norm_num) (by norm_num) (component_properties_flat_polynomial_height_2 f), torsion_implies_linear_action (by norm_num) (by norm_num) (snd_component_properties f),
    torsion_implies_linear_action (by norm_num) (by norm_num) (top_component_properties f), torsion_implies_linear_action (by norm_num) (by norm_num) (indexed_component_properties f 0),
    torsion_implies_linear_action (by norm_num) (by norm_num) (indexed_component_properties f 1), torsion_implies_linear_action (by norm_num) (by norm_num) (indexed_component_properties f 2)]

theorem e_bounded_by_r_plus_one_cubed (f : combinatorial_data_structure r) : 1 ≤ f.e ∧ f.e ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, e', _⟩ | _
  · have := e'.isLt
    show 1 ≤ (e' : ℕ) + 1 ∧ (e' : ℕ) + 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show 1 ≤ 1 ∧ 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem flat_k_bounded_by_cubic (f : combinatorial_data_structure r) : f.k ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, _, k'⟩ | _
  · have := k'.isLt
    show (k' : ℕ) ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show r ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem flat_v_bounds (f : combinatorial_data_structure r) (i : Fin 5) : 0 < f.masked_perturbed_ratio_flat_main_constructions i ∧ f.masked_perturbed_ratio_flat_main_constructions i ≤ 41 * (r + 1) ^ 3 := by
  have he := e_bounded_by_r_plus_one_cubed f
  have hk := flat_k_bounded_by_cubic f
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with x | x <;> fin_cases i <;> simp [combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions] at he hk ⊢ <;> omega

theorem flat_w_upper_bound (f : combinatorial_data_structure r) (s : Fin 6) : f.weight_tuple s ≤ 41 * (r + 1) ^ 3 := by
  have h0 := flat_v_bounds f 0
  have h1 := flat_v_bounds f 1
  have h2 := flat_v_bounds f 2
  have hM : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  fin_cases s <;> simp [combinatorial_data_structure.weight_tuple] <;> (try split_ifs) <;> omega

theorem flat_linear_relation (f : combinatorial_data_structure r) :
    f.k * f.masked_perturbed_ratio_flat_main_constructions 0 + f.e * (f.masked_perturbed_ratio_flat_main_constructions 1 + ((if f.shift then 7 else 0) + 1)) =
      f.e * (f.masked_perturbed_ratio_flat_main_constructions 2 + if f.shift then 8 else 1) := by
  rcases f with ⟨_, sh, _, _⟩ | _
  · cases sh <;> simp [combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions, combinatorial_data_structure.e, combinatorial_data_structure.k, combinatorial_data_structure.shift] <;> ring
  · simp [combinatorial_data_structure.masked_perturbed_ratio_flat_main_constructions, combinatorial_data_structure.e, combinatorial_data_structure.k, combinatorial_data_structure.shift]

theorem flat_lead_weighted_homogeneous (f : combinatorial_data_structure r) : f.lead.IsWeightedHomogeneous (masked_perturbed_ratio_flat_main_constructions r) f.height_bound_flat_polynomial_setup := by
  obtain ⟨_, _, witt_vector_generator_root_height_bounds_3_2⟩ := cone_unit_inverse_log_bound f
  obtain ⟨_, _, degree_triple⟩ := indexed_component_properties f 2
  obtain ⟨_, _, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := top_component_properties f
  have h := ((witt_vector_generator_root_height_bounds_3_2.pow 2).mul (degree_triple.pow f.e)).mul (bound_on_bind_one_pow_lie_lattice_entry_bounds.pow (f.e - 1))
  have hfw : f.weight_tuple 2 = if f.shift then 8 else 1 := rfl
  have hw : 2 • (if f.shift then 7 else 0) + f.e • f.masked_perturbed_ratio_flat_main_constructions 2 + (f.e - 1) • (if f.shift then 8 else 1) =
      f.height_bound_flat_polynomial_setup := by
    unfold combinatorial_data_structure.height_bound_flat_polynomial_setup
    rw [hfw]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  rw [hw] at h
  exact h

end valuation_exponent_bounds

end weight_degree_coverage

end bounded_height_framework.Flat.paired_orthogonality
