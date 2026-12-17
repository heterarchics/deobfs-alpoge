import Proofs.polynomial_bounded_measurable
import Proofs.matrix_rat_linear_map
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R] {n : Type} {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g}
theorem transpose_vandermonde_submatrix (f : Fin g₀ → Fin g) (A : Matrix (fin_g_coproduct g) n R) : (core_morphism_map R f)ᵀ * A = A.submatrix (Sum.map f f) id := by
  ext a b; simp [core_morphism_map, mul_apply, one_apply]
theorem vandermonde_mul_submatrix (f : Fin g₀ → Fin g) (A : Matrix n (fin_g_coproduct g) R) : A * core_morphism_map R f = A.submatrix id (Sum.map f f) := by
  ext a b; simp [core_morphism_map, mul_apply, one_apply]
theorem vandermonde_transpose_mul_self_eq_one (hf : Function.Injective f) : (core_morphism_map R f)ᵀ * core_morphism_map R f = 1 := by
  rw [transpose_vandermonde_submatrix]; exact submatrix_one _ (hf.sumMap hf)
theorem vandermonde_mul_comp (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) : core_morphism_map R f * core_morphism_map R h = core_morphism_map R (f ∘ h) := by
  rw [vandermonde_mul_submatrix]; ext a (b | b) <;> rfl
theorem vandermonde_id_eq_one : core_morphism_map R (id : Fin g → Fin g) = 1 := by ext a (b | b) <;> rfl
theorem vandermonde_transpose_mul_disjoint_eq_zero (d : ∀ a b, f a ≠ h b) : (core_morphism_map R f)ᵀ * core_morphism_map R h = 0 := by
  rw [transpose_vandermonde_submatrix]; ext (a | a) (b | b) <;> simp [core_morphism_map, one_apply, d]
theorem vandermonde_commutes_with_J (f : Fin g₀ → Fin g) : J (Fin g) R * core_morphism_map R f = core_morphism_map R f * J (Fin g₀) R := by
  have : core_morphism_map R f = fromBlocks ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) 0 0 ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) := by
    ext (a | a) (b | b) <;> simp [core_morphism_map, one_apply]
  simp [this, J, fromBlocks_multiply]
theorem vandermonde_transpose_commutes_with_J (f : Fin g₀ → Fin g) : (core_morphism_map R f)ᵀ * J (Fin g) R = J (Fin g₀) R * (core_morphism_map R f)ᵀ := by
  have := congrArg transpose (vandermonde_commutes_with_J (R := R) f)
  simpa [J_transpose] using this
theorem vandermonde_commutes_with_diagonal (d : fin_g_coproduct g → R) (f : Fin g₀ → Fin g) : diagonal d * core_morphism_map R f = core_morphism_map R f * diagonal (d ∘ Sum.map f f) := by
  ext a b
  by_cases e : a = Sum.map f f b <;> simp [core_morphism_map, one_apply, e]
theorem vandermonde_map_ring_hom_structure_compatibility_and_submodule_decomposition {S : Type} [CommRing S] (φ : R →+* S) (f : Fin g₀ → Fin g) : (core_morphism_map R f).map φ = core_morphism_map S f := by
  ext a b; simp [core_morphism_map, one_apply, apply_ite φ]
theorem vandermonde_mul_integer_matrix_bound (hf : Function.Injective f) {N : ℕ} {B : Matrix (fin_g_coproduct g₀) n ℤ} (hB : ∀ i j, |B i j| ≤ N) (x j) :
    |(core_morphism_map ℤ f * B) x j| ≤ N := by
  by_cases e : ∃ a, x = Sum.map f f a
  · obtain ⟨a, rfl⟩ := e
    have : (core_morphism_map ℤ f * B).submatrix (Sum.map f f) id = B := by rw [← transpose_vandermonde_submatrix, ← Matrix.mul_assoc, vandermonde_transpose_mul_self_eq_one hf, Matrix.one_mul]
    exact (congrArg abs (congrFun (congrFun this a) j)).le.trans (hB a j)
  · push Not at e
    simp [core_morphism_map, mul_apply, one_apply, e]
theorem up_integer_matrix_bound (hf : Function.Injective f) {N : ℕ} {B : matrix_over g₀ ℤ} (hB : ∀ i j, |B i j| ≤ N) (x y) : |up f B x y| ≤ N := by
  have := vandermonde_mul_integer_matrix_bound hf (B := (core_morphism_map ℤ f * B)ᵀ) (fun i j => vandermonde_mul_integer_matrix_bound hf hB j i) y x
  have e : core_morphism_map ℤ f * (core_morphism_map ℤ f * B)ᵀ = (up f B)ᵀ := by simp [up, Matrix.mul_assoc]
  rwa [e] at this
def up_linear_map (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : matrix_over g₀ R →ₗ[R] matrix_over g R where
  toFun := up f
  map_add' A B := by simp only [up, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [up, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
theorem update_add_decomposition (A B : matrix_over g₀ R) : up f (A + B) = up f A + up f B := (up_linear_map R f).map_add A B
theorem up_sub (A B : matrix_over g₀ R) : up f (A - B) = up f A - up f B := (up_linear_map R f).map_sub A B
theorem up_smul (c : R) (A : matrix_over g₀ R) : up f (c • A) = c • up f A := (up_linear_map R f).map_smul c A
theorem scale_zero_id : up f (0 : matrix_over g₀ R) = 0 := (up_linear_map R f).map_zero
theorem up_mul_of_injective (hf : Function.Injective f) (A B : matrix_over g₀ R) : up f A * up f B = up f (A * B) := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (core_morphism_map R f)ᵀ, vandermonde_transpose_mul_self_eq_one hf, Matrix.one_mul]
theorem up_mul_disjoint_eq_zero (d : ∀ a b, f a ≠ h b) (A : matrix_over g₀ R) (B : matrix_over g₁ R) : up f A * up h B = 0 := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (core_morphism_map R f)ᵀ, vandermonde_transpose_mul_disjoint_eq_zero d, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
theorem choice_T_tau_plus_16 (A : matrix_over g₀ R) : (up f A)ᵀ = up f Aᵀ := by simp [up, Matrix.mul_assoc]
theorem up_lift_composition_lemma (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) (A : matrix_over g₁ R) : up f (up h A) = up (f ∘ h) A := by
  simp only [up, ← vandermonde_mul_comp, transpose_mul, Matrix.mul_assoc]
theorem up_id (A : matrix_over g R) : up id A = A := by simp [up, vandermonde_id_eq_one]
theorem scalar_mul_commutes_with_lift {X : matrix_over g R} {Y : matrix_over g₀ R} (e : X * core_morphism_map R f = core_morphism_map R f * Y) (A : matrix_over g₀ R) : X * up f A = up f (Y * A) := by
  simp only [up, ← Matrix.mul_assoc, e]
theorem up_mul_commute_right {X : matrix_over g R} {Y : matrix_over g₀ R} (e : (core_morphism_map R f)ᵀ * X = Y * (core_morphism_map R f)ᵀ) (A : matrix_over g₀ R) :
    up f A * X = up f (A * Y) := by simp only [up, Matrix.mul_assoc, e]
theorem up_map_a_eq_up {S : Type} [CommRing S] (φ : R →+* S) (A : matrix_over g₀ R) : (up f A).map φ = up f (A.map φ) := by
  rw [up, Matrix.map_mul, Matrix.map_mul, transpose_map, vandermonde_map_ring_hom_structure_compatibility_and_submodule_decomposition]; rfl
theorem rank_condition_from_galois_data (hf : Function.Injective f) (A : matrix_over g₀ R) : (core_morphism_map R f)ᵀ * up f A * core_morphism_map R f = A := by
  simp only [up, Matrix.mul_assoc, vandermonde_transpose_mul_self_eq_one hf, Matrix.mul_one]
  rw [← Matrix.mul_assoc, vandermonde_transpose_mul_self_eq_one hf, Matrix.one_mul]
theorem matrix_int_to_rat_injective (hf : Function.Injective f) {A B : matrix_over g₀ R} (e : up f A = up f B) : A = B := by
  rw [← rank_condition_from_galois_data hf A, e, rank_condition_from_galois_data hf]
theorem preserves_property_up {A : matrix_over g₀ R} (h : anti_commutes_with_J A) : anti_commutes_with_J (up f A) := by
  rw [anti_commutes_with_J, choice_T_tau_plus_16, up_mul_commute_right (vandermonde_transpose_commutes_with_J f), scalar_mul_commutes_with_lift (vandermonde_commutes_with_J f), ← update_add_decomposition, h, scale_zero_id]
theorem eval_at_cd (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (X : Matrix (fin_g_coproduct g₀ ⊕ fin_g_coproduct g₁) (fin_g_coproduct g₀ ⊕ fin_g_coproduct g₁) R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) X =
      fromCols (core_morphism_map R (e ∘ .inl)) (core_morphism_map R (e ∘ .inr)) * X * (fromCols (core_morphism_map R (e ∘ .inl)) (core_morphism_map R (e ∘ .inr)))ᵀ := by
  have : fromCols (core_morphism_map R (e ∘ .inl)) (core_morphism_map R (e ∘ .inr)) =
      (1 : matrix_over g R).submatrix id ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) := by
    ext a ((b | b) | (b | b)) <;> rfl
  rw [this]
  generalize (Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e) = E
  ext x y
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  simp [-Fintype.sum_sum_type, mul_apply, one_apply]
theorem reindex_fromBlocks_eq_up_add (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (A : matrix_over g₀ R) (B : matrix_over g₁ R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e))
      (fromBlocks A 0 0 B) = up (e ∘ .inl) A + up (e ∘ .inr) B := by
  simp [eval_at_cd, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, up, -reindex_apply]
theorem up_one_add_up_one_eq_one (a b : ℕ) : up (Fin.castAdd b) (1 : matrix_over a R) + up (Fin.natAdd a) (1 : matrix_over b R) = 1 :=
  (reindex_fromBlocks_eq_up_add finSumFinEquiv 1 1).symm.trans (by rw [fromBlocks_one]; exact submatrix_one_equiv _)
theorem eq_up_add (A B : matrix_over (g + r) R) : map_finset_sum_matrix A B = up (height_bounds_and_theta_series_approximation.fintype_index false) A + up (height_bounds_and_theta_series_approximation.fintype_index true) B := reindex_fromBlocks_eq_up_add _ A B
theorem ih_castAdd_commute (f : Fin g₀ → Fin g) : ih r f ∘ Fin.castAdd r = Fin.castAdd r ∘ f := funext fun i => by simp [ih]
theorem ih_compat_nat_add (f : Fin g₀ → Fin g) : ih r f ∘ Fin.natAdd g₀ = Fin.natAdd g := funext fun i => by simp [ih]
theorem ih_id_is_id : ih r (id : Fin g → Fin g) = id := funext fun i => by induction i using Fin.addCases <;> simp [ih]
theorem ih_preserves_injective (hf : Function.Injective f) : Function.Injective (ih r f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [ih, Fin.ext_iff] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact e
theorem bool_map_injective (b : Bool) : Function.Injective (height_bounds_and_theta_series_approximation.fintype_index (g := g) (r := r) b) := fun x y e => by
  cases b <;> simpa [height_bounds_and_theta_series_approximation.fintype_index] using e
theorem bool_maps_disjoint_range (x y : Fin (g + r)) : height_bounds_and_theta_series_approximation.fintype_index false x ≠ height_bounds_and_theta_series_approximation.fintype_index true y := by simp [height_bounds_and_theta_series_approximation.fintype_index]

def isomorphism_data_affine_map_intertwining {r₁ : ℕ} (h : Fin (g₁ + r₁) → Fin (g + r)) : Prop :=
  Function.Injective h ∧ ∀ (R : Type) [CommRing R] x, indicator_vec g r R (h x) = indicator_vec g₁ r₁ R x
theorem ih_is_good_embedding (hf : Function.Injective f) : isomorphism_data_affine_map_intertwining (ih r f) :=
  ⟨ih_preserves_injective hf, fun R _ x => by induction x using Fin.addCases <;> simp [ih, indicator_vec]⟩
theorem bool_map_is_good_embedding (b : Bool) : isomorphism_data_affine_map_intertwining (g := g + g) (r := r + r) (height_bounds_and_theta_series_approximation.fintype_index (g := g) (r := r) b) :=
  ⟨bool_map_injective b, fun R _ x => by cases b <;> induction x using Fin.addCases <;> simp [height_bounds_and_theta_series_approximation.fintype_index, box_add_rearrangement, indicator_vec]⟩
section
variable {r₁ : ℕ} {h : Fin (g₁ + r₁) → Fin (g + r)} (H : isomorphism_data_affine_map_intertwining h) (A : matrix_over (g₁ + r₁) R)
include H
theorem commutes_structure_compatibility_and_submodule_decomposition : imag_det_def g r R * core_morphism_map R h = core_morphism_map R h * imag_det_def g₁ r₁ R := by
  rw [imag_det_def, vandermonde_commutes_with_diagonal, imag_det_def]; congr 2; ext (a | a) <;> simp [H.2]
theorem pp_commutes : pp g r R * core_morphism_map R h = core_morphism_map R h * pp g₁ r₁ R := by
  rw [pp, vandermonde_commutes_with_diagonal, pp]; congr 2; ext (a | a) <;> simp [H.2]
theorem up_intertwine : imag_det_def g r R * up h A = up h (imag_det_def g₁ r₁ R * A) := scalar_mul_commutes_with_lift (commutes_structure_compatibility_and_submodule_decomposition H) A
theorem pp_up_intertwine : pp g r R * up h A = up h (pp g₁ r₁ R * A) := scalar_mul_commutes_with_lift (pp_commutes H) A
theorem up_rational_id : up h A * imag_det_def g r R = up h (A * imag_det_def g₁ r₁ R) := up_mul_commute_right (by
  simpa [height_bounds_and_theta_series_approximation.G.left_diag_symmetric] using congrArg transpose (commutes_structure_compatibility_and_submodule_decomposition (R := R) H)) A
theorem up_pp_intertwine_right : up h A * pp g r R = up h (A * pp g₁ r₁ R) := up_mul_commute_right (by
  simpa [height_bounds_and_theta_series_approximation.G.right_diag_symmetric] using congrArg transpose (pp_commutes (R := R) H)) A
end
theorem plus_pp_eq_up_natAdd : imag_det_def g r R + pp g r R = up (Fin.natAdd g) 1 := by
  rw [imag_det_def, pp, diagonal_add, ← Matrix.mul_one (diagonal _), ← up_one_add_up_one_eq_one g r, mul_add, scalar_mul_commutes_with_lift (vandermonde_commutes_with_diagonal _ _),
    scalar_mul_commutes_with_lift (vandermonde_commutes_with_diagonal _ _), mul_one, mul_one]
  convert zero_add _
  · rw [← scale_zero_id (f := Fin.castAdd r), ← diagonal_zero]; congr 2; ext (a | a) <;> simp [indicator_vec]
  · rw [← diagonal_one]; congr 1; ext (a | a) <;> simp [indicator_vec]
theorem of_special_T (f : Fin g₀ → Fin g) : up (ih r f) (1 : matrix_over (g₀ + r) R) = up (Fin.castAdd r ∘ f) 1 + (imag_det_def g r R + pp g r R) := by
  rw [← up_one_add_up_one_eq_one g₀ r, update_add_decomposition, up_lift_composition_lemma, up_lift_composition_lemma, ih_castAdd_commute, ih_compat_nat_add, plus_pp_eq_up_natAdd]
theorem up_induction_base (hf : Function.Injective f) : up (ih r f) (imag_det_def g₀ r R) = imag_det_def g r R := by
  have a : up (ih r f) (imag_det_def g₀ r R + pp g₀ r R) = imag_det_def g r R + pp g r R := by rw [plus_pp_eq_up_natAdd, plus_pp_eq_up_natAdd, up_lift_composition_lemma, ih_compat_nat_add]
  have := congrArg (· * imag_det_def g r R) a
  simpa only [up_rational_id (ih_is_good_embedding hf), add_mul, height_bounds_and_theta_series_approximation.G.left_diag_idempotent_mul, height_bounds_and_theta_series_approximation.G.right_diag_times_left_diag_zero, add_zero] using this
theorem up_induction_preserves_isDiag (hf : Function.Injective f) {c : R} {A : matrix_over (g₀ + r) R} (h : good_data c A) : good_data c (up (ih r f) A) :=
  ⟨preserves_property_up h.1, by rw [up_rational_id (ih_is_good_embedding hf), h.2, up_smul, up_induction_base hf]⟩
end

section
variable {R : Type} [Field R] (c c' : R) (a a' : matrix_over g R) (v v' : theta_series_lie_algebra.is_product_function g r R) (S S' : neighborhood_structure r R)
theorem up_induction_compat (f : Fin g₀ → Fin g) (c : R) (a : matrix_over g₀ R) (v : theta_series_lie_algebra.is_product_function g₀ r R) (S : neighborhood_structure r R) :
    up (ih r f) (submodule_of_sub c a v S) = submodule_of_sub c (up f a) (core_morphism_map R f * v) S := by
  have w : ∀ (G : ℕ) (X : Matrix (fin_g_coproduct G ⊕ fin_g_coproduct r) (fin_g_coproduct G ⊕ fin_g_coproduct r) R), reindex (g_inverse_lipschitz G r) (g_inverse_lipschitz G r) X =
      fromCols (core_morphism_map R (Fin.castAdd r)) (core_morphism_map R (Fin.natAdd G)) * X *
        (fromCols (core_morphism_map R (Fin.castAdd r)) (core_morphism_map R (Fin.natAdd G)))ᵀ := fun G X => eval_at_cd finSumFinEquiv X
  have e : core_morphism_map R (ih r f) * fromCols (core_morphism_map R (Fin.castAdd r)) (core_morphism_map R (Fin.natAdd g₀)) =
      fromCols (core_morphism_map R (Fin.castAdd r)) (core_morphism_map R (Fin.natAdd g)) * fromBlocks (core_morphism_map R f) 0 0 (1 : matrix_over r R) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, vandermonde_mul_comp, vandermonde_mul_comp, vandermonde_mul_comp, ih_castAdd_commute, ih_compat_nat_add]
    simp
  rw [submodule_of_sub, submodule_of_sub, fromBlocks_2, fromBlocks_2, w, w, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (core_morphism_map R _)ᵀ,
    ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [fromBlocks_transpose, fromBlocks_multiply, mul_fromCols, fromRows_mul, Matrix.mul_assoc, vandermonde_transpose_commutes_with_J, up]
theorem fromBlocks_decomp (v' : Matrix (Fin r) (fin_g_coproduct g) R) (c d : neighborhood_structure r R) (x y) :
    fromBlocks_2 a v v' S c d (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [fromBlocks_2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem map_ring_hom_special_eigenspace_transform_2 {K : Type} [Field K] (l : R →+ K) : (submodule_of_sub c a v S).map l = submodule_of_sub (l c) (a.map l) (v.map l) (S.map l) := by
  ext x y
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective x
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective y
  simp only [submodule_of_sub, map_apply, fromBlocks_decomp]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite l, J, mul_apply]
theorem negative_shifted_sum_equals_diagonal_omega : submodule_of_sub (1 : R) 0 (0 : theta_series_lie_algebra.is_product_function g r R) 0 = pp g r R - imag_det_def g r R := by
  ext x y
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective x
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective y
  simp only [submodule_of_sub, fromBlocks_decomp, pp, imag_det_def, Matrix.sub_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, g_inverse_lipschitz, indicator_vec, neg_ite]
def bilinear_form_from_column (R : Type) [Field R] : theta_series_lie_algebra.is_product_function g r R →ₗ[R] theta_series_lie_algebra.is_product_function g r R →ₗ[R] neighborhood_structure r R := LinearMap.mk₂ R make_tuple
  (fun a b c => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem bilinear_map_equality : make_tuple v v' = bilinear_form_from_column R v v' := rfl
theorem antisymmetric_symmetric_maps_and_von_mangoldt_structure : bilinear_form_from_column R v v' = -bilinear_form_from_column R v' v := (neg_sub _ _).symm
theorem bracket_self_zero_bounded_integer_lifts_and_rational_submodules : bilinear_form_from_column R v v = 0 := sub_self _
variable (m1 : seminorm_axioms)
include m1
theorem tuple_eq_iff : submodule_of_sub c a v S = submodule_of_sub c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem tuple_add : submodule_of_sub c a v S + submodule_of_sub c' a' v' S' = submodule_of_sub (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem tuple_sub : submodule_of_sub c a v S - submodule_of_sub c' a' v' S' = submodule_of_sub (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem mk_zero_x : submodule_of_sub (0 : R) 0 (0 : theta_series_lie_algebra.is_product_function g r R) 0 = 0 := by
  simpa only [sub_self] using (tuple_sub (0 : R) 0 0 0 (0 : theta_series_lie_algebra.is_product_function g r R) 0 0 0 m1).symm
theorem tuple_smul : c' • submodule_of_sub c a v S = submodule_of_sub (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, mk_zero_x m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem neg_c_isDiag (h : anti_commutes_with_J a) (h' : S.IsSymm) : good_data (-c) (submodule_of_sub c a v S) :=
  (((m1 g r).2.1 R _ c).2 ⟨a, v, S, h, h', rfl⟩).imp_right height_bounds_and_theta_series_approximation.G.eigenvector_iff_diag_eigenvalue.1
end
end theta_series_lie_algebra.derivation_eval_structure
