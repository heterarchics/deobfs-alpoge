import Proofs.automorphic_transfer_framework

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.linear_map_determinant_properties
open Matrix Complex almost_complex_lattice_automorphic augmented_filter_structure
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J tau_matrix extract_row_from_torus)
open theta_series_lie_algebra (submodule_of_sub make_tuple is_product_function neighborhood_structure seminorm_axioms symplectic_embedding_axioms orbit_decomposition_axioms complex_conjugation_axioms g_inverse_lipschitz real_cast_bound_at_level)

section
variable {A B V P Q : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ B] [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
theorem triangular_matrix_det_equals_product (f : A × B →ₗ[ℂ] A × B) (a : A →ₗ[ℂ] A) (h : ∀ x y, (f (x, y)).1 = a x) :
    LinearMap.det f = LinearMap.det a * LinearMap.det (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inr ℂ A B) := by
  let u := Module.finBasis ℂ A
  let w := Module.finBasis ℂ B
  rw [← LinearMap.det_toMatrix (u.prod w), ← LinearMap.det_toMatrix u, ← LinearMap.det_toMatrix w,
    ← det_fromBlocks_zero₁₂ _ (LinearMap.toMatrix u w (LinearMap.snd ℂ A B ∘ₗ f ∘ₗ LinearMap.inl ℂ A B))]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply, h]
theorem det_ratio_via_linear_equivalence (hat : V →ₗ[ℂ] P) (N : V →ₗ[ℂ] A) (C : A →ₗ[ℂ] V) (o : Function.Surjective hat) (k : ∀ x, N x = 0 ↔ hat x = 0)
    (d : LinearMap.det (N ∘ₗ C) ≠ 0) : Nonempty (P ≃ₗ[ℂ] A) ∧ ∀ κ : P ≃ₗ[ℂ] A, ∃ c, ∀ Γ : V →ₗ[ℂ] V,
      LinearMap.det (N ∘ₗ Γ ∘ₗ C) = c * LinearMap.det (hat ∘ₗ Γ ∘ₗ C ∘ₗ κ.toLinearMap) := by
  have b : Function.Bijective (N ∘ₗ C) := (LinearMap.equivOfDetNeZero _ d).bijective
  have s : ∀ x, ∃ y, N (C y) = N x ∧ hat (C y) = hat x := fun x => (b.2 (N x)).imp fun y e =>
    ⟨e, sub_eq_zero.1 (by rw [← map_sub, ← k, map_sub]; exact sub_eq_zero.2 e)⟩
  let θ := LinearEquiv.ofBijective (hat ∘ₗ C) ⟨(injective_iff_map_eq_zero _).2 fun y e =>
    (injective_iff_map_eq_zero _).1 b.1 y ((k _).2 e), fun p => by
      obtain ⟨x, rfl⟩ := o p; exact (s x).imp fun _ h => h.2⟩
  refine ⟨⟨θ.symm⟩, fun κ => ⟨LinearMap.det (κ.symm.toLinearMap ∘ₗ N ∘ₗ C ∘ₗ θ.symm.toLinearMap), fun Γ => ?_⟩⟩
  rw [← LinearMap.det_conj _ κ.symm, ← LinearMap.det_comp]
  refine congrArg _ (LinearMap.ext fun p => ?_)
  obtain ⟨y, e1, e2⟩ := s (Γ (C (κ p)))
  change κ.symm (N (Γ (C (κ p)))) = κ.symm (N (C (θ.symm (hat (Γ (C (κ p)))))))
  rw [← e2, show hat (C y) = θ y from rfl, θ.symm_apply_apply, e1]
theorem bounded_factorial_instance (f : V →ₗ[ℂ] P) (g : V →ₗ[ℂ] Q) (h : ∀ x, g x = 0 → f x = 0) : ∃ k : Q →ₗ[ℂ] P, ∀ x, f x = k (g x) := by
  obtain ⟨s, e⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨p, e'⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨f ∘ₗ s ∘ₗ p, fun x => sub_eq_zero.1 ?_⟩
  have : p (g x) = g.rangeRestrict x := LinearMap.congr_fun e' (g.rangeRestrict x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, this, ← map_sub]
  exact h _ (by rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e (g.rangeRestrict x))).symm)
end
section
variable {a b c κ : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
theorem height_inv_le {K : Type} [Field K] {M : Matrix a b K} (h : M.rank = Fintype.card a) : ∃ R : Matrix b a K, M * R = 1 := by
  obtain ⟨s, e⟩ := (toLin' M).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fintype_fun_eq_card K).symm))
  exact ⟨LinearMap.toMatrix' s, by rw [← LinearMap.toMatrix'_toLin' M, ← LinearMap.toMatrix'_comp, e, LinearMap.toMatrix'_id]⟩
def prod_X_sub_C (q : ℕ) (M : Matrix a b ℂ) : (Fin q → b → ℂ) →ₗ[ℂ] Fin q → a → ℂ :=
  LinearMap.pi fun t => (toLin' M).comp (LinearMap.proj t)
theorem block_diagonal_map_eval (q : ℕ) (M : Matrix a b ℂ) (x : Fin q → b → ℂ) (t : Fin q) : prod_X_sub_C q M x t = M *ᵥ x t := rfl
theorem det_block_diagonal_map (q : ℕ) (M : Matrix a a ℂ) : LinearMap.det (prod_X_sub_C q M) = M.det ^ q := by
  rw [prod_X_sub_C, LinearMap.det_pi]; simp
theorem block_diagonal_map_mul [Fintype c] [DecidableEq c] (q : ℕ) (M : Matrix a b ℂ) (N : Matrix b c ℂ) : prod_X_sub_C q (M * N) = prod_X_sub_C q M ∘ₗ prod_X_sub_C q N :=
  LinearMap.ext fun _ => funext fun _ => (mulVec_mulVec _ _ _).symm
end
section
variable {a b c κ : Type}
def matrix_entrywise_polynomial_growth_bound (F : (κ → ℂ) → Matrix a b ℂ) : Prop := ∃ L : Matrix a b (MvPolynomial κ ℂ), ∀ x, L.map (MvPolynomial.eval x) = F x
variable {F F' : (κ → ℂ) → Matrix a b ℂ}
theorem matrix_entrywise_polynomial_growth_bound.matrix_eq_entrywise (h : ∀ i j, ∃ p, ∀ x, MvPolynomial.eval x p = F x i j) : matrix_entrywise_polynomial_growth_bound F := by
  choose p h using h; exact ⟨of p, fun x => Matrix.ext fun i j => h i j x⟩
theorem matrix_entrywise_polynomial_growth_bound.matrix_polynomial_parametrized_entrywise (h : matrix_entrywise_polynomial_growth_bound F) (i : a) (j : b) : ∃ p, ∀ x, MvPolynomial.eval x p = F x i j :=
  h.elim fun L e => ⟨L i j, fun x => congrFun (congrFun (e x) i) j⟩
theorem matrix_entrywise_polynomial_growth_bound.k (A : Matrix a b ℂ) : matrix_entrywise_polynomial_growth_bound fun _ : κ → ℂ => A := .matrix_eq_entrywise fun i j => ⟨.C (A i j), fun _ => MvPolynomial.eval_C _⟩
theorem matrix_entrywise_polynomial_growth_bound.add (h : matrix_entrywise_polynomial_growth_bound F) (h' : matrix_entrywise_polynomial_growth_bound F') : matrix_entrywise_polynomial_growth_bound fun x => F x + F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L + L', fun x => by rw [Matrix.map_add _ (map_add _), e, e']⟩
theorem matrix_entrywise_polynomial_growth_bound.mul [Fintype b] {F' : (κ → ℂ) → Matrix b c ℂ} (h : matrix_entrywise_polynomial_growth_bound F) (h' : matrix_entrywise_polynomial_growth_bound F') : matrix_entrywise_polynomial_growth_bound fun x => F x * F' x :=
  h.elim fun L e => h'.elim fun L' e' => ⟨L * L', fun x => by rw [Matrix.map_mul, e, e']⟩
theorem matrix_entrywise_polynomial_growth_bound.congr (h : matrix_entrywise_polynomial_growth_bound F) (e : ∀ x, F x = F' x) : matrix_entrywise_polynomial_growth_bound F' := funext e ▸ h
theorem matrix_entrywise_polynomial_growth_bound.transpose_2 (h : matrix_entrywise_polynomial_growth_bound F) : matrix_entrywise_polynomial_growth_bound fun x => (F x)ᵀ := .matrix_eq_entrywise fun i j => h.matrix_polynomial_parametrized_entrywise j i
theorem matrix_entrywise_polynomial_growth_bound.linear_combination_of_evaluations [Fintype κ] [DecidableEq κ] (Φ : (κ → ℂ) →ₗ[ℂ] Matrix a b ℂ) : matrix_entrywise_polynomial_growth_bound Φ := .matrix_eq_entrywise fun i j =>
  ⟨∑ k, .X k * .C (Φ (Pi.single k 1) i j), fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply]⟩
theorem to_mvpolynomial {P : Type} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P] [Fintype κ] [DecidableEq κ]
    (Φ : (κ → ℂ) →ₗ[ℂ] P →ₗ[ℂ] P) : ∃ s, ∀ x, MvPolynomial.eval x s = LinearMap.det (Φ x) := by
  let u := Module.finBasis ℂ P
  obtain ⟨L, e⟩ := matrix_entrywise_polynomial_growth_bound.linear_combination_of_evaluations ((LinearMap.toMatrix u u).toLinearMap ∘ₗ Φ)
  exact ⟨L.det, fun x => by rw [RingHom.map_det, ← LinearMap.det_toMatrix u]; exact congrArg _ (e x)⟩
end
section
variable {G g r : ℕ} {T T' : triplet_structure G} {X Z : matrix_over G ℂ}
theorem symm_adjugate_relation (h : T.IsSymm) : tau_matrix T = (extract_row_from_torus T)ᵀ * J (Fin G) ℂ := by
  rw [tau_matrix, extract_row_from_torus, transpose_fromRows, J, fromCols_mul_fromBlocks, h.eq]; simp
theorem symm_commutation_identity (h : T.IsSymm) (s : anti_commutes_with_J X) : tau_matrix T * X = -((X * extract_row_from_torus T)ᵀ * J (Fin G) ℂ) := by
  rw [symm_adjugate_relation h, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right s, transpose_mul, Matrix.mul_neg, Matrix.mul_assoc]
theorem eigenvector_triviality (h : X * extract_row_from_torus T = I • extract_row_from_torus T) {z : fin_g_coproduct G → ℂ} (a : X *ᵥ z = -I • z) (b : tau_matrix T *ᵥ z = 0) : z = 0 := by
  have e : z = extract_row_from_torus T *ᵥ (z ∘ Sum.inr) := by
    rw [tau_matrix, fromCols_mulVec, one_mulVec, neg_mulVec, add_neg_eq_zero] at b
    rw [extract_row_from_torus, fromRows_mulVec, ← b, one_mulVec, Sum.elim_comp_inl_inr]
  have : X *ᵥ z = I • z := by rw [e, mulVec_mulVec, h, smul_mulVec]
  refine (smul_eq_zero.1 (show (2 * I) • z = 0 from ?_)).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  rw [two_mul, add_smul, ← this, add_eq_zero_iff_eq_neg]; nth_rw 1 [a]; rw [this, neg_smul]
theorem integral_symplectic_decomposition_linear_map_determinant_properties {γ : matrix_over G ℤ} (h : (matrix_quadratic_form_bounds.den γ T).det ≠ 0) :
    γ.map (Int.cast : ℤ → ℂ) * extract_row_from_torus T = extract_row_from_torus (matrix_quadratic_form_bounds.multiplicative_action_instance γ T) * matrix_quadratic_form_bounds.den γ T := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map _), extract_row_from_torus, fromBlocks_mul_fromRows]
  rw [extract_row_from_torus, fromRows_mul, matrix_quadratic_form_bounds.multiplicative_action_instance, Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit]
  simp [matrix_quadratic_form_bounds.den]
theorem integral_symplectic_maps_to_symplectic_group (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative G) : γ.1.map (Int.cast : ℤ → ℂ) ∈ symplecticGroup (Fin G) ℂ := by
  have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  rw [map_mul, map_mul] at this
  rw [SymplecticGroup.mem_iff', ← Matrix.map_J _ (Int.castRingHom ℂ)]; exact this
theorem integral_gamma_relation (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative G) (h : (matrix_quadratic_form_bounds.den γ.1 T).det ≠ 0) (s : T.IsSymm) (s' : (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T).IsSymm) :
    (tau_matrix (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T) * γ.1.map (Int.cast : ℤ → ℂ) * fromRows (1 : triplet_structure G) (0 : triplet_structure G)).det * (matrix_quadratic_form_bounds.den γ.1 T).det = 1 := by
  rw [mul_comm, ← det_transpose (matrix_quadratic_form_bounds.den _ _), ← det_mul, symm_adjugate_relation s', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, ← integral_symplectic_decomposition_linear_map_determinant_properties h, transpose_mul, Matrix.mul_assoc (extract_row_from_torus T)ᵀ, Matrix.mul_assoc (extract_row_from_torus T)ᵀ,
    SymplecticGroup.mem_iff'.1 (integral_symplectic_maps_to_symplectic_group γ), ← symm_adjugate_relation s, tau_matrix, fromCols_mul_fromRows]
  simp
theorem antisymmetric_map {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] (f : R →+* R') {A : matrix_over G R} (h : anti_commutes_with_J A) :
    anti_commutes_with_J (A.map f) := by
  have := congrArg f.mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero] at this
  rw [anti_commutes_with_J, ← Matrix.map_J _ f]; exact this
theorem zero_is_symplectic : anti_commutes_with_J (0 : matrix_over G ℂ) := by simp [anti_commutes_with_J]
variable (c : ℂ) (a : matrix_over g ℂ) (v : is_product_function g r ℂ) (S : neighborhood_structure r ℂ) (T : triplet_structure (g + r))
theorem inl_inr_extraction (i : fin_g_coproduct g) (j : Fin r) : submodule_of_sub c a v S (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j))) = v i j := by simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
theorem zero_is_zero_linear_map_determinant_properties : submodule_of_sub 0 0 (0 : is_product_function g r ℂ) 0 = 0 := by simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
theorem smul_compat_integral_fixed_point_symplectic (M : seminorm_axioms) (t : ℂ) : t • submodule_of_sub c a v S = submodule_of_sub (t * c) (t • a) (t • v) (t • S) := by
  simpa only [zero_is_zero_linear_map_determinant_properties, zero_add] using ((M g r).1 ℂ 0 c t 0 a 0 v 0 S).1
theorem add_compat_linear_map_determinant_properties (M : seminorm_axioms) (c' : ℂ) (a' : matrix_over g ℂ) (v' : is_product_function g r ℂ) (S' : neighborhood_structure r ℂ) :
    submodule_of_sub c a v S + submodule_of_sub c' a' v' S' = submodule_of_sub (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((M g r).1 ℂ c c' 1 a a' v v' S S').1
theorem fin_castAdd_ne_natAdd (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h; simp at this; omega
theorem block_matrix_upper_left_entry (i : Fin g) (j : Fin r) :
    (tau_matrix T * submodule_of_sub 0 0 v S * extract_row_from_torus T) (Fin.castAdd r i) (Fin.natAdd g j) = (tau_matrix (theta_series_lie_algebra.delta_i T) * v) i j := by
  simp [mul_apply, ← (g_inverse_lipschitz g r).sum_comp, submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
  simp [g_inverse_lipschitz, tau_matrix, extract_row_from_torus, one_apply, theta_series_lie_algebra.delta_i, fin_castAdd_ne_natAdd]
theorem block_matrix_lower_right_entry (i j : Fin r) : (tau_matrix T * submodule_of_sub 0 0 (0 : is_product_function g r ℂ) S * extract_row_from_torus T) (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by
  simp [mul_apply, ← (g_inverse_lipschitz g r).sum_comp, submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
  simp [g_inverse_lipschitz, tau_matrix, extract_row_from_torus, one_apply]
end
end automorphic_transfer_framework.linear_map_determinant_properties
