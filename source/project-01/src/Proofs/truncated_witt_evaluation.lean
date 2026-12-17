import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace ratio_formula_some_case
variable {s r : ℕ} {φ γ F : Type}

theorem eval_bilinear_eq_b [CommRing F] (c : γ → F) (z : subadditive_bound_class s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    ring_hom_from_pq c (evaluate_at_element z) (pair_generator j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold pair_generator
  split_ifs <;> simp [ring_hom_from_pq, evaluate_at_element]

theorem eval_bool_component [CommRing F] (c : γ → F) (z : subadditive_bound_class s r φ F) (a : Bool) :
    ring_hom_from_pq c (evaluate_at_element z) (bool_generator a) = z.u a := by
  simp [bool_generator, ring_hom_from_pq, evaluate_at_element]

theorem eval_size_component [CommRing F] (c : γ → F) (z : subadditive_bound_class s r φ F) (ratio_le_sum_cross : z.v false = 1) (a : Bool) :
    ring_hom_from_pq c (evaluate_at_element z) (size a) = z.v a := by
  cases a <;> simp [size, ring_hom_from_pq, evaluate_at_element, ratio_le_sum_cross]

theorem eval_y_eq_y [CommRing F] (c : γ → F) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : subadditive_bound_class s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    ring_hom_from_pq c (evaluate_at_element z) (kind_one_indicator P j f i) = z.y j f (none, i) := by
  unfold kind_one_indicator
  split_ifs with hk
  · simp [ring_hom_from_pq, evaluate_at_element]
  · simp [h hk]

variable [DecidableEq φ]

theorem prod_exponent_eq_pow [Fintype φ] {R : Type} [CommMonoid R] (E : simplified_variable_index_type s r φ → R)
    (a : simplified_variable_index_type s r φ) : ∏ i, E i ^ mk_val_x a 1 i = E a := by
  simp [mk_val_x, pow_ite]

theorem product_decomposition_with_partition [Fintype φ] {R : Type} [CommMonoid R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ)
    (E : simplified_variable_index_type s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ valuation_sum_one P j f i = E (bool_to_index (P.shape f).real) * ∏ k, E (tag_inr_inr_inr_inr_inl j f k) := by
  simp only [valuation_sum_one, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [prod_exponent_eq_pow, Finset.prod_comm]
  simp only [prod_exponent_eq_pow]

theorem exponent_bounded [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ) (i : simplified_variable_index_type s r φ) :
    valuation_sum_one P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : simplified_variable_index_type s r φ, mk_val_x a 1 b ≤ 1 := fun a b => by
    unfold mk_val_x; split_ifs <;> omega
  calc valuation_sum_one P j f i
      = mk_val_x (bool_to_index (P.shape f).real) 1 i + ∑ k, mk_val_x (tag_inr_inr_inr_inr_inl j f k) 1 i := by
        simp [valuation_sum_one, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end ratio_formula_some_case

open ratio_formula_some_case in
theorem main_theorem_6 : ratio_formula_some_case := by
  intro hF h_extra_hypothesis_5 left_kernel_of_one_minus_eps hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z h_good_regime hU det_ratio_eq ev δ j f l i
  have hδ : δ ≠ 0 := hD h_extra_hypothesis_5 left_kernel_of_one_minus_eps s r D W T θ e t g φ P 𝓛 hS F c z hU det_ratio_eq
  obtain ⟨ratio_le_sum_cross, h_witt⟩ := h_good_regime
  obtain ⟨-, -, hj⟩ := h_witt f
  obtain ⟨delta_bound_hypothesis, distance_triangle_ineq, hfr, -⟩ := hj j
  obtain ⟨-, map_cast_mul, h_obtained_7⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let compatible_ring_hom_pair : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let consistency_condition_masking_complexity_framework : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (h_extra_hypothesis_5 s r φ 𝓛.γ F P c (evaluate_at_element z) z fun l k => by
    simp [var_generator, ring_hom_from_pq, evaluate_at_element]).1 j
  have hM : (matrix_entry_sigma_v P 𝓛 j f).map ev = consistency_condition_masking_complexity_framework * compatible_ring_hom_pair := by
    ext l k
    simp only [Matrix.map_apply, matrix_entry_sigma_v, map_mul, map_pow, eval_bool_component, eval_size_component c z ratio_le_sum_cross,
      hframe, Matrix.mul_apply, Matrix.of_apply, consistency_condition_masking_complexity_framework, compatible_ring_hom_pair, ev]
    exact hfr l k
  have hB : (square_matrix_from 𝓛 j f).map ev = compatible_ring_hom_pair := by
    ext i k
    simp only [Matrix.map_apply, square_matrix_from, Matrix.of_apply, ev, eval_bilinear_eq_b, compatible_ring_hom_pair]
    split_ifs with hik
    · rfl
    · exact (distance_triangle_ineq (i, k) (lt_of_not_ge hik)).symm
  have det_bound_divisibility : compatible_ring_hom_pair.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => distance_triangle_ineq (i, k) hki
  have hadj := RingHom.map_adjugate ev (square_matrix_from 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (matrix_entry_sigma_v P 𝓛 j f * (square_matrix_from 𝓛 j f).adjugate).map ev = compatible_ring_hom_pair.det • consistency_condition_masking_complexity_framework := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (cofactor_like_expression P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [cofactor_like_expression, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      eval_y_eq_y c P z j f i (delta_bound_hypothesis · i), eval_bilinear_eq_b, le_refl, ite_true]
    simp only [Matrix.smul_apply, consistency_condition_masking_complexity_framework, Matrix.of_apply, det_bound_divisibility, smul_eq_mul]
    ring
  have hN : ∀ k, valuation_sum_one P j f k ≤ fin_to_finsupp_degree_vector g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := exponent_bounded P j f k
    unfold fin_to_finsupp_degree_vector
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (indexed_polynomial_family P 𝓛 k) ^ fin_to_finsupp_degree_vector g = 1 := by
    have h_delta_eq_product : δ = ∏ k, ev (indexed_polynomial_family P 𝓛 k) ^ fin_to_finsupp_degree_vector g := by
      simp only [δ, ev, mk_n_pair, map_prod, map_pow]
    rw [← h_delta_eq_product]
    exact inv_mul_cancel₀ hδ
  have fraction_surj := hF F _ (fun k => ev (indexed_polynomial_family P 𝓛 k)) (fin_to_finsupp_degree_vector g) (valuation_sum_one P j f) δ⁻¹
    (ev (cofactor_like_expression P 𝓛 j f l i)) hN hinv
  rw [product_decomposition_with_partition, hnum] at fraction_surj
  have hdiag : ∀ k, ev (indexed_polynomial_family P 𝓛 (tag_inr_inr_inr_inr_inl j f k)) = z.b j f (k, k) := fun k => by
    simp [indexed_polynomial_family, tag_inr_inr_inr_inr_inl, ev, eval_bilinear_eq_b]
  have hunif : ev (indexed_polynomial_family P 𝓛 (bool_to_index (P.shape f).real)) = u := by
    simp [indexed_polynomial_family, bool_to_index, ev, eval_bool_component, u, κ]
  simp only [hdiag, hunif] at fraction_surj
  have kernel_nonzero : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (map_cast_mul _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (h_obtained_7 j).2 f k)
  show ev (choose_rep P 𝓛 g (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l i)) / δ = _
  have aeval_homogeneous_scaling_independence_valuation : ev (choose_rep P 𝓛 g (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l i)) =
      ev (cofactor_like_expression P 𝓛 j f l i) * ∏ k, ev (indexed_polynomial_family P 𝓛 k) ^ (fin_to_finsupp_degree_vector g - valuation_sum_one P j f k) := by
    simp [choose_rep, ev]
  rw [div_eq_inv_mul, aeval_homogeneous_scaling_independence_valuation, hnum]
  apply mul_right_cancel₀ kernel_nonzero
  linear_combination fraction_surj

end bounded_height_framework_2.witt_vector_valuation_filtration
