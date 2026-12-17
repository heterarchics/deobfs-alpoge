import Proofs.theta_series_quadratic_forms_3

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

theorem block_matrix_determinant_condition_matrix_quadratic_forms.one_2 : block_matrix_determinant_condition_matrix_quadratic_forms 1 (1 : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem block_matrix_determinant_condition_matrix_quadratic_forms.mul {c d : ℂ} {A B : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ} (hA : block_matrix_determinant_condition_matrix_quadratic_forms c A)
    (hB : block_matrix_determinant_condition_matrix_quadratic_forms d B) : block_matrix_determinant_condition_matrix_quadratic_forms (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, morphism_evaluation_at_points⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, morphism_evaluation_at_points, hZ']

private theorem vector_matrix_decomposition (h : symmetric_positive_definite_imaginary Ω) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g))
    (B : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ) (t : extended_index_type_matrix_quadratic_forms_3 g) : (theta_series_term_matrix_quadratic_forms e Ω z b ᵥ* B) t =
      ∑' l, (basis_expansion_function e (prepend_relation b l) ᵥ* B) t * (ex (2 * (prepend_relation b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [theta_series_term_matrix_quadratic_forms, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ => (theta_term_summable_matrix_quadratic_forms h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, basis_expansion_function e (prepend_relation b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem theta_transformation_existence_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary Ω) (z : Fin g → ℂ) (a : V (Fin g)) : ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    block_matrix_determinant_condition_matrix_quadratic_forms 1 B ∧ ∀ b, theta_series_term_matrix_quadratic_forms false Ω 0 b = theta_series_term_matrix_quadratic_forms false Ω 0 b ᵥ* B ∧
      theta_series_term_matrix_quadratic_forms true Ω (z + affine_transform Ω a) b = (d * ex (sym b a)) • theta_series_term_matrix_quadratic_forms true Ω z (a + b) ᵥ* B := by
  let α := embed_real_to_complex_complex_exponential_fundamentals a.1
  let B : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, basis_expansion_function false x ᵥ* B = basis_expansion_function false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, basis_expansion_function, one_apply]
  have h₂ : ∀ x, basis_expansion_function true (α + x) ᵥ* B = basis_expansion_function true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, basis_expansion_function]
    · simp [B, vecMul, dotProduct, basis_expansion_function, one_apply]
    · simp [B, vecMul, dotProduct, basis_expansion_function, one_apply, mul_sub]
      ring
  refine ⟨ex (-(α ⬝ᵥ affine_transform Ω a) - 2 * (α ⬝ᵥ z)), B, complex_exp_ne_zero_complex_exponential_fundamentals _, ⟨_, _, _, _, rfl, by simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [vector_matrix_decomposition h, h₁, theta_series_term_matrix_quadratic_forms]
  · rw [Pi.smul_apply, vector_matrix_decomposition h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : prepend_relation (a + b) l = α + prepend_relation b l := funext fun i => by simp [prepend_relation, embed_real_to_complex_complex_exponential_fundamentals, α]; ring
    have e₂ : ex (2 * (prepend_relation b l ⬝ᵥ (z + affine_transform Ω a))) = ex (-(α ⬝ᵥ affine_transform Ω a) - 2 * (α ⬝ᵥ z)) *
        ex (2 * ((α + prepend_relation b l) ⬝ᵥ z)) * (ex (α ⬝ᵥ affine_transform Ω a) * ex (2 * (prepend_relation b l ⬝ᵥ affine_transform Ω a))) := by
      simp only [← complex_exp_add_complex_exponential_fundamentals, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(basis_expansion_function true (prepend_relation b l) t * ex (-(α ⬝ᵥ affine_transform Ω a) - 2 * (α ⬝ᵥ z)) *
      ex (2 * ((α + prepend_relation b l) ⬝ᵥ z)))) * symmetric_term_factorization h.1 b a l

theorem symmetry_data_matrix_quadratic_forms_2.interchange_condition.theta_transform_under_lattice_map {W : Matrix (Fin g) (Fin g) ℂ} {T : symmetry_data_matrix_quadratic_forms_2 (Fin g)} {κ : ℂ}
    (h : T.interchange_condition Ω W κ) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) : ∃ B, block_matrix_determinant_condition_matrix_quadratic_forms κ B ∧ ∀ e c, theta_series_term_matrix_quadratic_forms e Ω 0 c =
      (κ * ex (sym (scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (T.map c))) • theta_series_term_matrix_quadratic_forms e W 0 (T.map c + scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, morphism_evaluation_at_points, hq⟩ := exists_matrix_factorization_matrix_quadratic_forms A
  choose δ hδ using h.bilinear_theta_transformation sym_implies hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [morphism_evaluation_at_points, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, symmetric_positive_definite_imaginary U → ∀ b, ∑' l, term U b l = gaussian_lattice_product U b := fun hU b => by
    simp [← theta_at_none_equals_base hU.1, basis_map_eq_lifted]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, theta_series_term_matrix_quadratic_forms, basis_expansion_function, complex_exp_at_zero_equals_one, null sym_implies, null hW, h.2.2 c, alg_ev_map, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, theta_series_term_matrix_quadratic_forms, basis_expansion_function]
    · simpa [vecMul, dotProduct, theta_series_term_matrix_quadratic_forms, basis_expansion_function, complex_exp_at_zero_equals_one, basis_map_eq_lifted] using h.linear_map_theta_transformation sym_implies hW hper c j
  · have s₁ := (summable_product_times_theta hW.2 (T.map c + scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) []).of_norm.mul_left (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : upper_triangle_indices g) _ =>
      (summable_product_times_theta hW.2 (T.map c + scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) [q.1.1, q.1.2]).of_norm.mul_left (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [vector_matrix_decomposition hW]
    simp only [theta_series_term_matrix_quadratic_forms, basis_expansion_function, dotProduct_zero, mul_zero, complex_exp_at_zero_equals_one, one_mul, e₁, ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, basis_expansion_function]

end matrix_quadratic_forms
