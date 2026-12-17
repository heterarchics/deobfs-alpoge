module

public import Proofs.polynomial_shift_coefficient_matrix
public import Proofs.submodule_height_error_bound
public import Proofs.polynomial_shift_submodule

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.indicator_matrix_lattice_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def box_add_at_index (m i : ℕ) (v : Fin k) : Matrix (Fin i) (Fin (2 * F.pair_relation_def) × Fin k) ℤ :=
  Matrix.of fun j p => if p.2 = v ∧ (p.1 : ℕ) = j + m then 1 else 0

theorem binomial_indicator_matrix_identity {m i : ℕ} (hmi : m + i = 2 * F.pair_relation_def) (v : Fin k) :
    poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℤ[X]) ^ m) i (2 * F.pair_relation_def) * box_add_at_index F m i v =
      ite_choice ℤ (fun r : Fin (2 * F.pair_relation_def) => (r, v)) * diagonal_high_cutoff F m := by
  ext r p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, poly_coeff_matrix_matrix_step_filtration_foundations, box_add_at_index, ite_choice, diagonal_high_cutoff, Matrix.of_apply, Matrix.diagonal_apply, ← pow_add,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : (r : ℕ) < m + i := by have := r.2; omega
  by_cases h : m ≤ (r : ℕ)
  · rw [Finset.sum_eq_single ⟨(r : ℕ) - m, by omega⟩]
    · simp only [Fin.val_mk, Prod.mk.injEq, Fin.ext_iff]
      split_ifs <;> first | rfl | omega | (exfalso; tauto) | skip
      all_goals omega
    · intro j _ hj
      rw [if_neg]
      intro h'
      exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      rw [if_neg (by omega)]

theorem truncated_polynomial_coefficient_matrix_identity (b : ℕ) {m i : ℕ} (hmi : m + i = 2 * F.pair_relation_def) (v : Fin k) :
    poly_coeff_matrix_matrix_step_filtration_foundations (((F.node_polynomial_product_step_function_and_node_energy v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b *
        (trunc ℤ b i * box_add_at_index F m i v) =
      Matrix.of fun j p => polynomial_coefficient_matrix_indicator_matrix_lattice_bounds F b m (j, v) p := by
  have height_one_spectrum_of_maximal : trunc ℤ b i * box_add_at_index F m i v =
      Matrix.of fun (a : Fin b) (p : Fin (2 * F.pair_relation_def) × Fin k) => if p.2 = v ∧ (p.1 : ℕ) = a + m then 1 else 0 := by
    ext a p
    obtain ⟨j', v'⟩ := p
    simp only [Matrix.mul_apply, trunc, box_add_at_index, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hj' : (j' : ℕ) < m + i := by have := j'.2; omega
    by_cases ha : (a : ℕ) < i
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro h'
        exact hj (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [if_neg]
        omega
      · intro j _
        rw [if_neg (by omega)]
  rw [height_one_spectrum_of_maximal]
  ext j p
  obtain ⟨j', v'⟩ := p
  simp only [Matrix.mul_apply, poly_coeff_matrix_matrix_step_filtration_foundations, polynomial_coefficient_matrix_indicator_matrix_lattice_bounds, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases hc : v' = v ∧ m ≤ (j' : ℕ)
  · obtain ⟨rfl, hm⟩ := hc
    rw [if_pos ⟨by simp, hm⟩]
    by_cases hb : (j' : ℕ) - m < b
    · rw [Finset.sum_eq_single ⟨(j' : ℕ) - m, hb⟩]
      · simp only [Fin.val_mk]
        rw [if_pos ⟨by simp, by omega⟩, show i = 2 * F.pair_relation_def - m by omega]
      · intro a _ ha
        rw [if_neg]
        intro h'
        exact ha (Fin.ext (by simp only [Fin.val_mk]; omega))
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_mul_X_pow', if_neg]
        have := j.2
        omega
      · intro a _
        rw [if_neg]
        intro h'
        have := a.2
        omega
  · rw [Finset.sum_eq_zero, if_neg]
    · intro h'
      exact hc ⟨h'.1.symm, h'.2⟩
    · intro a _
      rw [if_neg]
      intro h'
      exact hc ⟨h'.1, by omega⟩

theorem trunc_int_to_rat_commutes (b i : ℕ) : matrix_map_int_to_ring ℚ (trunc ℤ b i) = trunc ℚ b i := by
  ext a j
  simp only [matrix_map_int_to_ring, trunc, Matrix.map_apply]
  split_ifs <;> simp

theorem map_preserves_diagonal {ι κ : Type} [DecidableEq ι] (f : κ → ι) : matrix_map_int_to_ring ℚ (ite_choice ℤ f) = ite_choice ℚ f := by
  ext a j
  simp only [matrix_map_int_to_ring, ite_choice, Matrix.map_apply]
  split_ifs <;> simp

theorem binomial_int_to_rat (m i e : ℕ) :
    matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℤ[X]) ^ m) i e) = poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ m) i e := by
  rw [show (Polynomial.X : ℚ[X]) ^ m = ((Polynomial.X : ℤ[X]) ^ m).map (Int.castRingHom ℚ) by simp,
    ← matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map]
  rfl

theorem lattice_bound_via_matrix_map (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def)
    {B : ℕ → integral_element_structure A.M} (hB : Antitone B) (hfin : ∀ i, (B i).bdd_above_condition) {t : ℕ} (ht : t < 2 * F.pair_relation_def / b) :
    (A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (diagonal_low_cutoff F (t * b)) ⊥).map (polynomial_coefficient_matrix_indicator_matrix_lattice_bounds F b (t * b)) ≤
      F.define_submodule_from_polynomial_map ℓ (B (2 * F.pair_relation_def - t * b)) b (2 * F.pair_relation_def - t * b) := by
  have hm : t * b + b ≤ 2 * F.pair_relation_def := by
    have h1 : t + 1 ≤ 2 * F.pair_relation_def / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.pair_relation_def / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.pair_relation_def := Nat.div_mul_le_self _ _
  have hmi : t * b + (2 * F.pair_relation_def - t * b) = 2 * F.pair_relation_def := by omega
  have h_ev_eq : 2 * F.pair_relation_def - (2 * F.pair_relation_def - t * b) = t * b := by omega
  have h_pos_zero_two : 2 * F.pair_relation_def - t * b ∈ multiples_up_to_bound F.pair_relation_def b := by
    unfold multiples_up_to_bound
    rw [Finset.mem_image]
    refine ⟨2 * F.pair_relation_def / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.sub_mul, Nat.div_mul_cancel h_ceil_bound_13]
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have h_weighted_sum_eq : diagonal_high_cutoff F (t * b) = 1 - diagonal_low_cutoff F (t * b) := by
    unfold diagonal_high_cutoff diagonal_low_cutoff
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨c, hc, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  have hc1 : c ∈ (A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B)).1 := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 inf_le_left hc
  have hc0 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 inf_le_right hc)
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at hc0
  have h_pow_bound_20 : base_tag_true (A.pl ℓ).T.W (diagonal_high_cutoff F (t * b)) c = c := by
    rw [h_weighted_sum_eq, matrix_vec_mul_sub, matrix_vec_mul_one, hc0, sub_zero]
  unfold labeled_edge_structure.define_submodule_from_polynomial_map
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
  intro v
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  set i := 2 * F.pair_relation_def - t * b with hi
  set d := base_tag_true (A.pl ℓ).T.W (box_add_at_index F (t * b) i v) c with d_finrank
  have generic_point_eq : (F.product_submodule_step_function_and_node_energy b B).map (matrix_map_int_to_ring ℚ (ite_choice ℤ fun r : Fin (2 * F.pair_relation_def) => (r, v))) ≤ F.submodule_for_index b B v := by
    rw [map_preserves_diagonal, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_pi_index_mem_iff.1 hx
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hz) v
  have hd : d ∈ (A.stab_preserved_under ℓ ((F.submodule_for_index b B v).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - i)) i (2 * F.pair_relation_def)))).1 := by
    have e1 := A.image_intersection ℓ (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℤ[X]) ^ (t * b)) i (2 * F.pair_relation_def)) ⊤ (F.submodule_for_index b B v)
    rw [top_inf_eq, binomial_int_to_rat] at e1
    rw [h_ev_eq, e1, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier]
    refine ⟨?_, ?_⟩
    · have h1 : d ∈ ((A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B)).map (box_add_at_index F (t * b) i v)).1 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨c, hc1, rfl⟩
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 ((A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone le_top)) h1
    · apply matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2
      rw [d_finrank, ← tensor_action_mul, binomial_indicator_matrix_identity F hmi v, tensor_action_mul, h_pow_bound_20]
      have h2 : base_tag_true (A.pl ℓ).T.W (ite_choice ℤ fun r : Fin (2 * F.pair_relation_def) => (r, v)) c ∈
          ((A.stab_preserved_under ℓ (F.product_submodule_step_function_and_node_energy b B)).map (ite_choice ℤ fun r : Fin (2 * F.pair_relation_def) => (r, v))).1 :=
        matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨c, hc1, rfl⟩
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 ((A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone generic_point_eq)) h2
  refine ⟨base_tag_true (A.pl ℓ).T.W (trunc ℤ b i) d, ?_, ?_⟩
  · have h3 : base_tag_true (A.pl ℓ).T.W (trunc ℤ b i) d ∈ ((A.stab_preserved_under ℓ ((F.submodule_for_index b B v).preimage_2
        (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - i)) i (2 * F.pair_relation_def)))).map (trunc ℤ b i)).1 :=
      matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨d, hd, rfl⟩
    have h4 := A.homomorphism_commutes_with_map ℓ (trunc ℤ b i)
      ((F.submodule_for_index b B v).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - i)) i (2 * F.pair_relation_def)))
    rw [trunc_int_to_rat_commutes, labeled_edge_structure.filtration_shift_trunc_identity F hb h_ceil_bound_13 hB hfin v h_pos_zero_two] at h4
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 h4 h3
  · rw [d_finrank, ← tensor_action_mul, ← tensor_action_mul, Matrix.mul_assoc, truncated_polynomial_coefficient_matrix_identity F b hmi v]
    funext j
    simp only [mulVec_apply_x, Matrix.of_apply]

end spectral_character_approximation.arithmetic_geometry_heights.indicator_matrix_lattice_bounds
