import Proofs.bounded_resolution
import Proofs.integer_matrix_reduction
import Proofs.int_matrix_congruence_lift

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.flattening_exists
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U Submodule
open almost_complex_lattice_automorphic.W (section_data)
open scoped almost_complex_lattice_automorphic.N.special_point_condition

def vector_bounded_by_power (b : ℝ) (i : ℕ) {n : ℕ} (v : vec_2 n ℝ) : Prop := ∀ k, |v k| ≤ b ^ i
section
variable {n i j : ℕ} {b : ℝ} {D : data_bundle_almost_complex_lattice_automorphic}
theorem dot_product_eval (l : (n : ℝ) ≤ b) {u v : vec_2 n ℝ} (p : vector_bounded_by_power b i u) (q : vector_bounded_by_power b j v) : |u ⬝ᵥ v| ≤ b ^ (i + j + 1) :=
  have index_three := n.cast_nonneg.trans l
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (b ^ (i + j)) fun k _ => by
    rw [abs_mul, pow_add]; exact mul_le_mul (p k) (q k) (abs_nonneg _) (pow_nonneg index_three _)).trans (by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']; exact mul_le_mul_of_nonneg_right l (pow_nonneg index_three _)))
theorem countable_alg_closed (l : (D.n : ℝ) ≤ b) (t : 2 ≤ b) (c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ b ^ 1) {x v : vec_2 D.n ℝ} (p : vector_bounded_by_power b 4 x) (q : vector_bounded_by_power b 1 v) :
    𝐐[D, x] v v ≤ b ^ 24 := by
  have a : ∀ i, vector_bounded_by_power b 6 (ad D.L ℝ x i) := fun i j => by
    have := dot_product_eval l p (v := fun k => (D.L.c k i j : ℝ)) (j := 1) fun k => c k i j
    simpa [ad, Matrix.sum_apply, dotProduct] using this
  have k : ∀ i, vector_bounded_by_power b 4 (transpose_relation D.L ℝ i) := fun i j => by
    have := dot_product_eval l (u := fun _ => 1) (i := 0) (v := fun k => (fun m => (D.L.c i k m : ℝ)) ⬝ᵥ fun m => (D.L.c j m k : ℝ)) (j := 3)
      (fun _ => by simp) fun k => dot_product_eval (i := 1) (j := 1) l (c i k) fun m => c j m k
    simpa [transpose_relation, trace, mul_apply, dotProduct] using this
  have h : vector_bounded_by_power b 15 (ad D.L ℝ x *ᵥ ad D.L ℝ x *ᵥ v) := fun i => dot_product_eval (j := 8) l (a i) fun j => dot_product_eval l (a j) q
  have w : vector_bounded_by_power b 17 (left_mult_conjugation D.L x *ᵥ v) := fun i => by
    rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, two_smul]
    exact (abs_add_le _ _).trans (sum_le_pow_succ (i := 16) t ((q i).trans (computable_pred_nat_le_computable_function_closure_5 t (by norm_num))) ((abs_add_le _ _).trans (sum_le_pow_succ t (h i) (h i))))
  exact (neg_le_abs (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ left_mult_conjugation D.L x *ᵥ v)).trans (dot_product_eval (j := 22) l q fun i => dot_product_eval l (k i) w)
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {b i j : ℕ} {x : vec_2 D.n ℝ}
theorem to_lex_ordering {P : gl_int D.n} (r : D.approximable_by_witness P (1 / b) x) (h : section_data D (b ^ i) x) (index_three : (0 : ℝ) < b) (m : vec_2 D.n ℤ)
    (q : 𝐐[D, x] (int_to_real_matrix_map (P.1 *ᵥ m)) (int_to_real_matrix_map (P.1 *ᵥ m)) ≤ b ^ j) : vector_bounded_by_power b (i + j + 2) (int_to_real_matrix_map m) := fun k => by
  obtain ⟨-, χ, -, c0, c1, c2⟩ := r
  have e : ∀ m : vec_2 D.n ℤ, int_to_real_matrix_map m ⬝ᵥ ((gl_int_to_matrix_R ℝ P)ᵀ * D.real_quadratic_operator x * gl_int_to_matrix_R ℝ P) *ᵥ int_to_real_matrix_map m = int_to_real_matrix_map (P.1 *ᵥ m) ⬝ᵥ D.real_quadratic_operator x *ᵥ int_to_real_matrix_map (P.1 *ᵥ m) := fun m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_mul_cast_commutes]
  have h1 := h.2 (P.1 *ᵥ Pi.single k 1) fun z => by
    have := congrArg (P⁻¹.1 *ᵥ ·) z
    simp only [mulVec_mulVec, P.inv_mul, one_mulVec, mulVec_zero] at this
    simpa using congrFun this k
  have h2 := (e (Pi.single k 1)).symm
  rw [show int_to_real_matrix_map (Pi.single k 1 : vec_2 D.n ℤ) = Pi.single k 1 from funext fun l => by simp [Pi.single_apply], mulVec_single_one (_ * _),
    single_dotProduct, one_mul] at h2
  replace h1 : (1 : ℝ) ≤ (b ^ i : ℕ) * _ := h1.trans_eq (congrArg _ h2)
  have h3 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => χ l * int_to_real_matrix_map m l ^ 2)
    (fun l _ => mul_nonneg (c0 l).le (sq_nonneg _)) (Finset.mem_univ k)) (one_div_pos.2 index_three).le).trans
      ((c2 (int_to_real_matrix_map m)).trans ((e m).trans_le ((almost_complex_lattice_automorphic.N.special_point_condition.twisted_bilinear_form_eval x _ _).ge.trans q)))
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (one_div_pos.2 index_three).le).trans (c1 k k)
  rw [one_div, inv_mul_le_iff₀ index_three] at h3 h4
  have h5 : |int_to_real_matrix_map m k| ≤ int_to_real_matrix_map m k ^ 2 := by rw [coe_vec_apply_eq, ← sq_abs]; exact_mod_cast Int.le_self_sq |m k|
  have reduction_coordinate_height_dichotomy := h1.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
  rw [Nat.cast_pow] at reduction_coordinate_height_dichotomy
  calc _ ≤ 1 * int_to_real_matrix_map m k ^ 2 := h5.trans_eq (one_mul _).symm
    _ ≤ b ^ i * (b * χ k) * int_to_real_matrix_map m k ^ 2 := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (sq_nonneg _)
    _ = b ^ i * b * (χ k * int_to_real_matrix_map m k ^ 2) := by ring
    _ ≤ b ^ i * b * (b * b ^ j) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring
theorem lattice_vector_bound (r : uniform_bounded_approximation D b) (l : D.n ≤ b) (t : (2 : ℝ) ≤ b) {ι : Type} (v : ι → vec_2 D.n ℤ) (m : x ∈ D.X)
    (q : ∀ s, 𝐐[D, x] (int_to_real_matrix_map (v s)) (int_to_real_matrix_map (v s)) ≤ b ^ (j + 1)) (sp : x ∈ span ℝ (Set.range fun s => int_to_real_matrix_map (v s))) :
    ∃ δ ∈ D.tag_of 3, ∀ s, vector_bounded_by_power b (1 + ((j + 1) * b + (j + 1) + 2) + 1) (int_to_real_matrix_map (δ.1 *ᵥ v s)) := by
  obtain ⟨δ, d, P, p, r⟩ := r x m
  have q' : ∀ s, 𝐐[D, multiplicative_action_instance δ x] (int_to_real_matrix_map (δ.1 *ᵥ v s)) (int_to_real_matrix_map (δ.1 *ᵥ v s)) ≤ b ^ (j + 1) := fun s => by
    rw [matrix_mul_cast_commutes]; exact (quadratic_form_invariance_under_group (membership_implies_lattice_condition d).1 x _ _).trans_le (q s)
  have h : section_data D (b ^ ((j + 1) * b)) (multiplicative_action_instance δ x) := descent_approximation_framework.bounded_valuation_data.perturbed_point (T := b ^ (j + 1)) l (t.trans (le_self_pow₀ (by linarith) j.succ_ne_zero)) r.1
    ((span_le (p := comap (gl_int_to_matrix_R ℝ δ).mulVecLin (span ℝ _))).2 (Set.range_subset_iff.2 fun s => subset_span
      (show gl_int_to_matrix_R ℝ δ *ᵥ int_to_real_matrix_map (v s) ∈ descent_approximation_framework.bounded_valuation_data.bounded_by_s_class D _ _ from matrix_mul_cast_commutes δ.1 (v s) ▸ ⟨int_cast_mem_lattice _, q' s⟩)) sp) (by rw [Nat.cast_pow, pow_mul])
  refine ⟨δ, d, fun s k => ?_⟩
  have e : δ.1 *ᵥ v s = P.1 *ᵥ P⁻¹.1 *ᵥ δ.1 *ᵥ v s := by rw [mulVec_mulVec _ P.1, P.mul_inv, one_mulVec]
  rw [e, matrix_mul_cast_commutes]
  exact dot_product_eval (Nat.cast_le.2 l) (u := gl_int_to_matrix_R ℝ P k) (fun i => show |((P.1 k i : ℤ) : ℝ)| ≤ b ^ 1 by
    rw [pow_one]; exact_mod_cast (p k i).1) (to_lex_ordering r h (by linarith) _ (e ▸ q' s))
theorem proj_second_component {n M R : ℕ} (𝓜 : Set (vec_2 n ℤ)) (h : ∀ m ∈ 𝓜, ∀ i, |m i| ≤ M) (l : n ≤ R) : ∃ a : Fin n → vec_2 n ℤ,
    (∀ j i, |a j i| ≤ ((2 * (R * M) + 1) ^ 2 ^ R : ℕ)) ∧ (∀ j, ∀ m ∈ 𝓜, ∑ i, m i * cast_vec_int_to_rat (a j) i = 0) ∧
      ∀ x : vec_2 n ℚ, (∀ m ∈ 𝓜, ∑ i, m i * x i = 0) → ∃ c : vec_2 n ℚ, x = ∑ j, c j • cast_vec_int_to_rat (a j) := by
  obtain ⟨s, a, p, q, r⟩ := K.bounded_integral_element_bounds.equiv_extension_pointwise_iff 𝓜 (C := 2 * (R * M) + 1) h (by
    have := Nat.mul_le_mul_right M l; rw [Fintype.card_fin]; omega) (by omega) R Finset.univ
    (fun j i => if j = i then 1 else 0) 1 (by simpa using l) fun j i => by split_ifs <;> simp
  rw [mul_one] at p
  refine ⟨fun j => if j ∈ s then a j else 0, fun j i => ?_, fun j m u => ?_, fun x u => ?_⟩
  · dsimp only
    split_ifs
    exacts [p j i, abs_zero.trans_le (Nat.cast_nonneg _)]
  · dsimp only
    split_ifs with k
    · simp only [cast_vec_int_to_rat]
      exact_mod_cast q j k m u
    · simp [cast_vec_int_to_rat]
  have : K.bounded_integral_element_bounds.tuple_x Finset.univ (fun j i => if j = i then 1 else 0) x = x := funext fun i => by simp [K.bounded_integral_element_bounds.tuple_x]
  obtain ⟨c, e⟩ := r x (by rw [this]; exact u)
  refine ⟨c, (e.trans this).symm.trans (funext fun i => ?_)⟩
  simp [K.bounded_integral_element_bounds.tuple_x, cast_vec_int_to_rat, Finset.sum_apply, ite_apply]

end fast_growing_bounds_algebraic.irreducible_triple_structure.flattening_exists
