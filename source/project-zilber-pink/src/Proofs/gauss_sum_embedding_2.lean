import Proofs.gaussian_integral_theta_shift
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.compatible_complex_real_algebra_structure
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.number_theoretic_transfer matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
variable {g r N : ℕ}

abbrev fin_sum_inclusion (g r : ℕ) : fin_g_coproduct g → fin_g_coproduct (g + r) := Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem fin_sum_inclusion_injective_theta_galois_valuation_bounds : Function.Injective (fin_sum_inclusion g r) := Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩
theorem fin_sum_inclusion_avoids_new_indices (i : fin_g_coproduct g) (j : Fin r) : fin_sum_inclusion g r i ≠ .inl (Fin.natAdd g j) ∧ fin_sum_inclusion g r i ≠ .inr (Fin.natAdd g j) := by
  rcases i with i | i <;> simp [Fin.ext_iff] <;> omega
theorem fin_sum_trichotomy (x : fin_g_coproduct (g + r)) : (∃ i, x = fin_sum_inclusion g r i) ∨ (∃ j, x = .inl (Fin.natAdd g j)) ∨ ∃ j, x = .inr (Fin.natAdd g j) := by
  rcases x with x | x <;> induction x using Fin.addCases
  exacts [.inl ⟨.inl _, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inl ⟨.inr _, rfl⟩, .inr (.inr ⟨_, rfl⟩)]
theorem eval_at_projection_equals (c : ℂ) {a : lie_algebra_basis_structure (g + r)} (e : filter_mul_step a = 0) : filter_mul_step (c • cast_vec_int_to_rat a) = 0 :=
  funext fun j => mul_eq_zero_of_right c (Int.cast_eq_zero.2 (congrFun e j))
theorem gauss_sum_submatrix_relation (T : triplet_structure (g + r)) {a : lie_algebra_basis_structure (g + r)} (e : filter_mul_step a = 0) (N : ℚ) : gaussian_sum T ((N : ℂ)⁻¹ • cast_vec_int_to_rat a) =
    coefficient_true_branch (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) fun i => ((restrict_first_coords a i : ℤ) : ℚ) / N := by
  rw [avg_eq_smul_inv, gaussian_sum_vanishing_tail _ (eval_at_projection_equals _ e)]; rfl
theorem gauss_sum_single_index_shift (T : triplet_structure (g + r)) (c : ℂ) (a : lie_algebra_basis_structure (g + r)) (j : Fin r) : gaussian_sum T (c • cast_vec_int_to_rat (a + Pi.single (.inl (Fin.natAdd g j)) 1)) =
    ex (c * c * closure_transfer_across_spans (Pi.single (.inl (Fin.natAdd g j)) 1) a / 2) * gaussian_sum T (c • cast_vec_int_to_rat a) := by
  rw [map_add, smul_add, gaussian_sum_shift_by_lattice T _ (n := 0) ?_ (eval_at_projection_equals _ (a := Pi.single _ 1) (funext fun i => by simp)), sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right,
    bilinear_form_agreement_galois_descent_theta_functions, show reindexed_product_function (0 : lie_algebra_basis_structure g) = 0 by simp [reindexed_product_function], Int.cast_zero, zero_div, zero_add, mul_assoc]
  funext i
  simp [int_vec_to_complex_entry, (fin_sum_inclusion_avoids_new_indices i j).1]
theorem gauss_sum_congruence_invariance (T : triplet_structure (g + r)) (h0 : 0 < N) {a b : lie_algebra_basis_structure (g + r)} (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : filter_mul_step a = filter_mul_step b) :
    gaussian_sum T ((N : ℂ)⁻¹ • cast_vec_int_to_rat a) = gaussian_sum T ((N : ℂ)⁻¹ • cast_vec_int_to_rat b) := by
  choose n hn using d
  have hc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have m0 : filter_mul_step n = 0 := funext fun j => (mul_eq_zero.1 ((hn (.inr (Fin.natAdd g j))).symm.trans
    (sub_eq_zero.2 (congrFun e j)))).resolve_left (Int.natCast_ne_zero.2 (by positivity))
  obtain rfl : a = b + (N : ℤ) • (2 * N : ℤ) • n := funext fun i => by
    have := hn i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this
    linear_combination this
  rw [map_add, int_vec_to_complex_smul, smul_add, Int.cast_natCast, inv_smul_smul₀ hc, int_vec_to_complex_smul,
    gaussian_sum_shift_by_lattice T _ (n := (2 * N : ℤ) • restrict_first_coords n) ?_ (eval_at_projection_equals _ m0), sesquilinear_form_smul_right, sesquilinear_form_smul_left_torus_fourier_theta_series, bilinear_form_agreement_galois_descent_theta_functions,
    ex_periodic_mod_two (b := 0) (2 * N ^ 2 * reindexed_product_function (restrict_first_coords n) + closure_transfer_across_spans n b), complex_exponential_at_zero_equals_one, one_mul]
  · simp only [reindexed_product_function, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 * N : ℤ) _ (2 * N), ← Finset.mul_sum]
    push_cast; field_simp; ring
  · exact (int_vec_to_complex_smul _ _).symm
section
variable {A : matrix_over (g + r) ℤ}
theorem quadratic_form_preserved_by_diagonal_action (h : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (y : lie_algebra_basis_structure (g + r)) :
    filter_mul_step (A *ᵥ y) = filter_mul_step y := funext fun j => (congrArg (· ⬝ᵥ y) (h j)).trans (single_one_dotProduct _ _)
theorem matrix_vector_product_submatrix_compatibility {y : lie_algebra_basis_structure (g + r)} (h1 : restrict_last_coords y = 0) (h2 : filter_mul_step y = 0) : restrict_first_coords (A *ᵥ y) = A.submatrix (fin_sum_inclusion g r) (fin_sum_inclusion g r) *ᵥ restrict_first_coords y :=
  funext fun i => (Fintype.sum_of_injective _ fin_sum_inclusion_injective_theta_galois_valuation_bounds _ _ (fun x h => mul_eq_zero_of_right _ (by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ := fin_sum_trichotomy x
    exacts [(h ⟨i, rfl⟩).elim, congrFun h1 j, congrFun h2 j])) fun _ => rfl).symm
theorem fixed_vector_on_inl_implies_inr_action {G : ℕ} (γ : multiplicative_submultiplicative G) {j : Fin G} (h : γ.1 *ᵥ Pi.single (.inl j) 1 = Pi.single (.inl j) 1) :
    γ.1 (.inr j) = Pi.single (.inr j) 1 := by
  have a : Pi.single (.inl j) 1 ᵥ* J (Fin G) ℤ = -Pi.single (.inr j) 1 := by
    rw [single_one_vecMul]; ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  have := congrArg (Pi.single (.inl j) 1 ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [← vecMul_vecMul] at this
  rwa [vecMul_transpose, h, a, neg_vecMul, single_one_vecMul, neg_inj] at this
def is_congruent_to_identity_off_diag (N : ℕ) (A : matrix_over (g + r) ℤ) : Prop := ∀ i x, (∀ j, x ≠ .inl (Fin.natAdd g j)) → (N : ℤ) ∣ (A - 1) i x
theorem vec_single_of_vanishing {s : ℤ} (h1 : approx_mod_integer N (A.submatrix (fin_sum_inclusion g r) (fin_sum_inclusion g r)) 1)
    (h2 : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h3 : ∀ j, A *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h4 : approx_mod_integer N (Aᵀ * J (Fin (g + r)) ℤ * A) (s • J (Fin (g + r)) ℤ)) : is_congruent_to_identity_off_diag N A := by
  intro i x hx
  simp only [mulVec_single_one] at h3
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := fin_sum_trichotomy x
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ := fin_sum_trichotomy i
    · exact (submatrix_one _ fin_sum_inclusion_injective_theta_galois_valuation_bounds).symm.subst (motive := approx_mod_integer N _) h1 i x
    · have a : J (Fin (g + r)) ℤ (.inr (Fin.natAdd g i)) = Pi.single (.inl (Fin.natAdd g i)) 1 := by
        ext (j | j) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
      have := h4 (.inr (Fin.natAdd g i)) (fin_sum_inclusion g r x)
      rw [Matrix.sub_apply, mul_apply_eq_vecMul, mul_apply_eq_vecMul, show Aᵀ _ = _ from h3 i, single_one_vecMul, row, a,
        single_one_vecMul, Matrix.smul_apply, a, Pi.single_eq_of_ne (hx i), smul_zero] at this
      rwa [Matrix.sub_apply, one_apply_ne (hx i).symm]
    · rw [Matrix.sub_apply, h2, Pi.single_eq_of_ne (fin_sum_inclusion_avoids_new_indices x i).2, one_apply_ne (fin_sum_inclusion_avoids_new_indices x i).2.symm]
      exact dvd_zero _
  · exact (hx x rfl).elim
  · exact ⟨0, (sub_eq_zero.2 ((congrFun (h3 x) i).trans (Pi.single_apply _ _ _))).trans (mul_zero _).symm⟩
theorem is_congruent_to_identity_off_diag.fin_enum_to_poly_ring (h : is_congruent_to_identity_off_diag N A) {y : lie_algebra_basis_structure (g + r)} (e : restrict_last_coords y = 0) (i : fin_g_coproduct (g + r)) : (N : ℤ) ∣ (A *ᵥ y) i - y i := by
  rw [← sub_add_cancel A 1, add_mulVec, one_mulVec, Pi.add_apply, add_sub_cancel_right, mulVec, dotProduct]
  refine Finset.dvd_sum fun x _ => ?_
  by_cases! c : ∀ j, x ≠ .inl (Fin.natAdd g j)
  · exact (h i x c).mul_right _
  · obtain ⟨j, rfl⟩ := c
    exact Dvd.dvd.mul_left ⟨0, (congrFun e j).trans (mul_zero _).symm⟩ _
theorem is_congruent_to_identity_off_diag.mul (h : is_congruent_to_identity_off_diag N A) (B : matrix_over (g + r) ℤ) (i : fin_g_coproduct (g + r)) {x : fin_g_coproduct (g + r)} (hx : ∀ j, x ≠ .inl (Fin.natAdd g j)) :
    (N : ℤ) ∣ (B * A) i x - B i x := by
  rw [← Matrix.sub_apply, ← mul_sub_one]
  exact Finset.dvd_sum (s := Finset.univ) fun y _ => (h y x hx).mul_left _
end
theorem action_neg_invariant (A : matrix_over g ℤ) (T : triplet_structure g) : multiplicative_action_instance (-A) T = multiplicative_action_instance A T := by
  have e : ∀ f : Fin g → fin_g_coproduct g, (map_ofReal_formula (-A)).submatrix f .inl * T + (map_ofReal_formula (-A)).submatrix f .inr =
      ((map_ofReal_formula A).submatrix f .inl * T + (map_ofReal_formula A).submatrix f .inr) * -1 := fun f => by
    rw [mul_neg_one, map_neg, neg_add, ← Matrix.neg_mul]; rfl
  refine (congrArg₂ (fun a b : triplet_structure g => a * b⁻¹) (e .inl) (e .inr)).trans ?_
  beta_reduce
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (A := -1) (B := -1) (by simp), mul_neg_one, neg_one_mul, neg_mul_neg]; rfl
theorem neg_congruence_flip {A : matrix_over g ℤ} (h : approx_mod_integer N A (-1)) : approx_mod_integer N (-A) 1 := fun i j =>
  (dvd_neg.2 (h i j)).trans (Eq.dvd (by simp only [Matrix.sub_apply, Matrix.neg_apply]; ring))
theorem ex_equality_implies_divisibility (h : 0 < N) {k : ℤ} (e : ex (k / N) = ex (1 / N)) : (N : ℤ) ∣ k - 1 := by
  obtain ⟨s, hs⟩ := ex_eq_ad_exp e
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  exact ⟨s, Int.cast_injective (α := ℂ) (by push_cast; field_simp at hs; linear_combination hs)⟩
theorem scalar_mul_congruence {k : ℤ} (h : (N : ℤ) ∣ k - 1) (A : matrix_over g ℤ) : approx_mod_integer N (k • A) A := fun i j =>
  (h.mul_right (A i j)).trans (sub_one_mul k (A i j)).dvd
theorem block_diag_congruence_theta_galois_valuation_bounds {k : ℤ} (h : (N : ℤ) ∣ k - 1) : approx_mod_integer N (fromBlocks (k • 1) 0 0 1 : matrix_over g ℤ) 1 := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  exacts [(h.mul_right _).trans (sub_one_mul k ((1 : Matrix _ _ ℤ) i j)).dvd, dvd_zero _, dvd_zero _, by simp [Matrix.one_apply]]

end theta_series_lie_algebra.compatible_complex_real_algebra_structure
