module
public import Proofs.weighted_homogeneous_height
public import Proofs.cone_height_bounds_2
public import Proofs.cone_extension_bound
public import Proofs.gaussian_theta_height_2
public import Proofs.number_field_height_extension
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.weighted_homogeneous_main_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Matrix

theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (z : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

theorem adjoin_degree_bound_gaussian_theta_transformations {K E ι : Type*} [Field K] [Field E] [Algebra K E] (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

theorem matrix_vector_existence {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (E₀ : Fin g → derivation_rank_kernel_structure g M)
    (h : determinant_of_column_matrix M τ E₀ ≠ 0) (t : ℂ) (ht : t ≠ 0) : ∃ Λ : Matrix (Fin g) (Fin g) ℂ, ∀ e,
      (fun j => rational_point_lattice_term {j} M τ 0 e) =
        (fun j => t * determinant_of_column_matrix M τ (Function.update E₀ j e)) ᵥ* Λ := by
  classical
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => rational_point_lattice_term {j} M τ 0 (E₀ i) with hA
  have det_bound_divisibility : A.det ≠ 0 := h
  refine ⟨(t * A.det)⁻¹ • A, fun e => ?_⟩
  set u : Fin g → ℂ := fun j => rational_point_lattice_term {j} M τ 0 e with hu
  have height_bound_bilinear : ∀ j, determinant_of_column_matrix M τ (Function.update E₀ j e) = (A.updateRow j u).det := by
    intro j
    unfold determinant_of_column_matrix
    congr 1
    ext a b
    by_cases hab : a = j
    · subst hab; simp [A, u]
    · simp [A, u, Function.update_of_ne hab, Matrix.updateRow_ne hab]
  have hc : (fun j => t * determinant_of_column_matrix M τ (Function.update E₀ j e)) = t • Aᵀ.cramer u := by
    funext j
    rw [height_bound_bilinear, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
      Matrix.det_transpose]
  rw [hc, Matrix.vecMul_smul, Matrix.smul_vecMul, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer,
    Matrix.det_transpose, smul_smul, smul_smul]
  have : (t * A.det)⁻¹ * (t * A.det) = 1 := inv_mul_cancel₀ (mul_ne_zero ht det_bound_divisibility)
  rw [mul_assoc, this, one_smul]

theorem property_downward_closed_weighted_homogeneous_main_theorem {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} {H : E → Fin g → F} {D : ℕ}
    {A A' : ℝ} (h : bracket_ratio_sum_representation H D A') (hA : A ≤ A') : bracket_ratio_sum_representation H D A :=
  fun Ψ hΨ hD => hA.trans (h Ψ hΨ hD)

theorem bounded_by_monotone {𝒞 : Cone} {N N' : ℕ} (h : 𝒞.bounded_size_condition N) (hN : N ≤ N') : 𝒞.bounded_size_condition N' := by
  obtain ⟨coeff_invert_map, q, h_deformation, hcard, h_subspace_bound, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_separation_5⟩ := h
  have hN' : ((N : ℤ)) ≤ N' := by exact_mod_cast hN
  exact ⟨coeff_invert_map, q, h_deformation, hcard.trans hN, fun G hG => ⟨(h_subspace_bound G hG).1.trans hN, fun a => ((h_subspace_bound G hG).2 a).trans hN'⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hN, fun k => ⟨((hq y).2.2.2 k).1.trans hN,
      fun a => (((hq y).2.2.2 k).2 a).trans hN'⟩⟩, hθ.trans hN, hη.trans hN, hΦ.trans hN, hA.trans hN,
    fun y => (hwt y).trans hN, hk.trans hN, fun f => ⟨(hW f).1.trans hN, fun a => ((hW f).2 a).trans hN'⟩,
    fun α => ⟨(hΔ α).1.trans hN, fun a => ((hΔ α).2 a).trans hN'⟩,
    fun α i => ⟨(h_separation_5 α i).1.trans hN, fun a => ((h_separation_5 α i).2 a).trans hN'⟩⟩

theorem poly_exp_bound_208_2000 {G G' : ℕ → ℕ} (hG : Lift G G') (s n d : ℕ) (hd : 1 ≤ d) :
    G (s + n) ≤ G' (s + n + d) ∧ (s + 1) ^ s * d ≤ G' (s + n + d) ∧
      bound_double_quadratic (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) * d ≤ G' (s + n + d) := by
  set b := s + n + d
  have h := hG.1
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => h.up hx hij
  have hb : ∀ i, b ≤ G^[i] b := fun i => h.le_iterate_self i b
  have h1 : ∀ i, 1 ≤ G^[i] b := fun i => (by omega : 1 ≤ b).trans (hb i)
  have h2 : ∀ i, 2 ≤ G^[i + 1] b := fun i => (by omega : 2 ≤ b + (i + 1)).trans (h.iterate_G_sum_bound (i + 1) b)
  have hs : ∀ i, s ≤ G^[i] b := fun i => (by omega : s ≤ b).trans (hb i)
  have hs1 : ∀ i, s + 1 ≤ G^[i] b := fun i => (by omega : s + 1 ≤ b).trans (hb i)
  have hd' : ∀ i, d ≤ G^[i] b := fun i => (by omega : d ≤ b).trans (hb i)
  have pfaffian_as_determinant_of_submatrix : s + 2 ≤ G^[1] b := (by omega : s + 2 ≤ b + 1).trans (h.iterate_G_sum_bound 1 b)
  refine ⟨?_, ?_, ?_⟩
  · exact hG.le (i := 1) (by simpa using h.1 (by omega : s + n ≤ b)) (by norm_num)
  · exact hG.le (i := 2) (h.dual_scalar_mul_le (h.two_pow_q_le_C (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num)
  · set X := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d
    have hsq : (s + 2) ^ 2 ≤ G^[2] b := h.two_pow_q_le_C pfaffian_as_determinant_of_submatrix (h2 0)
    have hX : X ≤ G^[5] b := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.two_pow_le_next_iterate (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hs 2) hsq))
      (U (h.dual_scalar_mul_le (h.two_pow_q_le_C (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num))
    have hX1 : X + 1 ≤ G^[6] b := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hX (h1 5)
    have h_pow_bound_11 : (X + 1) ^ X ≤ G^[7] b := h.two_pow_q_le_C hX1 (U hX (by norm_num))
    have hX2 : X ^ 2 ≤ G^[6] b := h.two_pow_q_le_C hX (U (h2 3) (by norm_num))
    have hgen : bound_quadratic_exponent X ≤ G^[9] b :=
      h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h1 8) (h.dual_scalar_mul_le (U hX2 (by norm_num)) h_pow_bound_11 |>.trans (h.lift_iterate_monotone (by norm_num) le_rfl))
    have h_x_cubed_le : X ^ 3 ≤ G^[6] b := h.two_pow_q_le_C hX (U (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h1 2) (h2 1)) (by norm_num))
    have hprim : bound_cubic_exponent X ≤ G^[11] b :=
      h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h1 10) (h.dual_scalar_mul_le (U h_x_cubed_le (by norm_num)) (U hgen (by norm_num)))
    have iterate_bound_10 : X ^ 2 + 1 ≤ G^[7] b := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hX2 (h1 6)
    have h_idempotent_eq : X * (X ^ 2 + 1) ≤ G^[8] b := h.dual_scalar_mul_le (U hX (by norm_num)) iterate_bound_10
    have opaque_X_property_from_group_data : 1 + bound_cubic_exponent X + X * (X ^ 2 + 1) ≤ G^[13] b :=
      h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h1 11) hprim) (U h_idempotent_eq (by norm_num))
    have entropy_subadditive_bound : 2 * X ^ 2 ≤ G^[7] b := h.dual_scalar_mul_le (U (h2 0) (by norm_num)) hX2
    have hcd : bound_double_quadratic X ≤ G^[14] b := h.dual_scalar_mul_le (U entropy_subadditive_bound (by norm_num)) opaque_X_property_from_group_data
    exact hG.le (i := 15) (h.dual_scalar_mul_le hcd (hd' 14)) (by norm_num)

theorem bounded_by_square {g s : ℕ} (h : g ≤ s) : dimension_formula_g g ≤ (s + 2) ^ 2 := by
  unfold dimension_formula_g
  have h1 : g * (g + 1) / 2 ≤ g * (g + 1) := Nat.div_le_self _ _
  have h2 : g * (g + 1) ≤ s * (s + 1) := Nat.mul_le_mul h (by omega)
  nlinarith

theorem aeval_composition_tangent_approximation_valuation_bounds {σ τ A : Type*} [CommRing A] (x : τ → A) (F : σ → MvPolynomial τ ℤ)
    (P : MvPolynomial σ ℤ) : aeval x (aeval F P) = aeval (fun o => aeval x (F o)) P :=
  MvPolynomial.aeval_bind₁ x F P

theorem root_of_unity_power_weighted_homogeneous_main_theorem {M : ℕ} (hM : 0 < M) : root_of_unity_exponential M ^ (8 * M ^ 2) = 1 := by
  unfold root_of_unity_exponential
  rw [← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (8 * M ^ 2)) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.weighted_homogeneous_main_theorem
