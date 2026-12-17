import Proofs.adjoint_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.root_system_parameters
open Matrix Complex automorphic_forms_lie_algebra.B
open matrix_quadratic_form_bounds (matrix_over symm_implies is_eigenvalue_condition)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim preserves_structure galois_scheme_definitions)

section
variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ)

lemma action_composition_group_action_height_bounds_2 (γ δ : GL (Fin n) ℤ) : almost_complex_lattice_automorphic.multiplicative_action_instance (γ * δ) = almost_complex_lattice_automorphic.multiplicative_action_instance γ ∘ almost_complex_lattice_automorphic.multiplicative_action_instance δ :=
  funext fun x => (congrArg (· *ᵥ x) (gl_int_to_matrix_R_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
lemma gl_rep_one : almost_complex_lattice_automorphic.multiplicative_action_instance (1 : GL (Fin n) ℤ) = id := funext fun x => (congrArg (· *ᵥ x) gl_int_to_matrix_R_one).trans (one_mulVec x)

def int_valuation : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | preserves_structure L J₀ γ}
  one_mem' := ⟨fun x => by simp, by rw [gl_rep_one, Set.image_id]⟩
  mul_mem' := fun {γ δ} a b => ⟨fun x => by
    rw [Units.val_mul, mul_assoc, b.1, ← mul_assoc, a.1, mulVec_mulVec, mul_assoc],
    by rw [action_composition_group_action_height_bounds_2, Set.image_comp, b.2, a.2]⟩
  inv_mem' := fun {γ} a => ⟨fun x => by
    have := a.1 (γ⁻¹.1 *ᵥ x)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, this, Units.mul_inv_cancel_right], by
    conv_lhs => rw [← a.2, ← Set.image_comp, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one, Set.image_id]⟩

theorem stabilizer_is_valid : galois_scheme_definitions L J₀ (int_valuation L J₀) :=
  ⟨fun _ h => h, {1}, Set.finite_singleton _, fun γ h => ⟨1, rfl, by rwa [inv_one, one_mul]⟩⟩
end

def so3_basis : structure_alt_jac 3 where
  c := ![!![0, -2, 0; 0, 0, 1; 0, 0, 0], !![2, 0, 0; 0, 0, 0; 0, 0, -2], !![0, 0, 0; -1, 0, 0; 0, 2, 0]]
  alt := by decide
  jac := by decide

def J₀ : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]

lemma ad_linear_expansion {R : Type} [CommRing R] (x : Fin 3 → R) :
    ad so3_basis R x = !![2 * x 1, -2 * x 0, 0; -x 2, 0, x 0; 0, 2 * x 2, -2 * x 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ad, so3_basis, Fin.sum_univ_three, mul_comm]

lemma eq_explicit_matrix : transpose_relation so3_basis ℝ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by
  have : transpose_relation so3_basis ℤ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by decide
  rw [show transpose_relation so3_basis ℝ = (transpose_relation so3_basis ℤ).map (Int.cast : ℤ → ℝ) from rfl, this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma ad_maps_into_ideal : ad so3_basis ℝ J₀ = !![0, 1, 0; -1 / 2, 0, -1 / 2; 0, 1, 0] := by
  rw [ad_linear_expansion]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₀] <;> norm_num

theorem lift_zero_mem : J₀ ∈ special_mu_set so3_basis := by
  refine ⟨?_, ?_⟩
  · rw [ad_maps_into_ideal, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [show -(transpose_relation so3_basis ℝ * (1 + (2 : ℝ) • ad so3_basis ℝ J₀ ^ 2)) = diagonal ![4, 8, 4] by
      rw [ad_maps_into_ideal, eq_explicit_matrix, pow_two, one_fin_three]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num]
    exact posDef_diagonal_iff.2 fun i => by fin_cases i <;> simp

theorem at_J0_eq_one : good_dim so3_basis J₀ = 1 := by
  have a := rank_le_width (ad so3_basis ℝ J₀)
  have e : (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * ad so3_basis ℝ J₀ *
      (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    rw [ad_maps_into_ideal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  have b := (rank_mul_le_left _ (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)).trans
    (rank_mul_le_right (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) (ad so3_basis ℝ J₀))
  rw [e, rank_one, Fintype.card_fin] at b
  rw [good_dim]
  omega

def basis_matrices : Fin 3 → matrix_over 1 ℤ := ![fromBlocks 0 1 0 0, fromBlocks 1 0 0 (-1), fromBlocks 0 0 1 0]

def diophantine_union : group_action_separation_structure so3_basis J₀ 1 0 where
  ρ i := (Int.castRingHom ℚ).mapMatrix (basis_matrices i)
  z := Fin.elim0
  t := Fin.elim0
  τ₀ := diagonal fun _ => I
  ind := Fintype.linearIndependent_iff.2 fun x h i => by
    have a := congrFun (congrFun h (.inl 0)) (.inr 0)
    have b := congrFun (congrFun h (.inl 0)) (.inl 0)
    have c := congrFun (congrFun h (.inr 0)) (.inl 0)
    simp [Fin.sum_univ_three, basis_matrices] at a b c
    fin_cases i
    exacts [a, b, c]
  lie i j := by
    have : ∀ i j, basis_matrices i * basis_matrices j - basis_matrices j * basis_matrices i = ∑ k, so3_basis.c i k j • basis_matrices k := by decide
    rw [← map_mul, ← map_mul, ← map_sub, this, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm
  h_symplectic_condition i := by
    ext (p | p) (q | q) <;> fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [basis_matrices, J, mul_apply]
  ring_hom_common_zero k := k.elim0
  exists_commute k := k.elim0
  mem := ⟨isSymm_diagonal _, by
    rw [diagonal_map zero_im]
    exact posDef_diagonal_iff.2 fun _ => by simp⟩
  cast_to_complex := by
    ext (p | p) q <;> fin_cases p <;> fin_cases q <;>
      simp [basis_matrices, J₀, mul_apply, Fin.sum_univ_three, Matrix.sum_apply] <;> norm_num

def U {R : Type} [CommRing R] (t : R) : Matrix (Fin 3) (Fin 3) R := !![1, -2 * t, -t ^ 2; 0, 1, t; 0, 0, 1]

section
variable {R : Type} [CommRing R]
lemma U_mul_homomorphism (s t : R) : U s * U t = U (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
lemma unipotent_at_zero_is_identity : U (0 : R) = 1 := by rw [one_fin_three]; simp [U]
lemma U_conjugates_ad (t : R) (x : Fin 3 → R) : U t * ad so3_basis R x = ad so3_basis R (U t *ᵥ x) * U t := by
  rw [ad_linear_expansion, ad_linear_expansion]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
end

lemma U_preserves_cone (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ special_mu_set so3_basis) : U t *ᵥ x ∈ special_mu_set so3_basis := by
  have a : U t * U (-t) = 1 := by rw [U_mul_homomorphism, add_neg_cancel, unipotent_at_zero_is_identity]
  have u : IsUnit (U t) := isUnit_iff_exists.2 ⟨_, a, by rw [U_mul_homomorphism, neg_add_cancel, unipotent_at_zero_is_identity]⟩
  have s : ∀ k : ℕ, U t * ad so3_basis ℝ x ^ k = ad so3_basis ℝ (U t *ᵥ x) ^ k * U t := fun k =>
    SemiconjBy.pow_right (U_conjugates_ad t x) k
  have k : star (U t) * transpose_relation so3_basis ℝ * U t = transpose_relation so3_basis ℝ := by
    rw [eq_explicit_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨u.mul_right_cancel (by rw [← s, h.1, mul_neg, neg_mul, U_conjugates_ad]),
    (Matrix.IsUnit.posDef_star_left_conjugate_iff u).1 ?_⟩
  rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (U t), add_mul, Matrix.smul_mul, ← s, one_mul, mul_add,
    Matrix.mul_smul, ← mul_assoc, k]
  have := h.2
  rwa [mul_add, mul_one, Matrix.mul_smul] at this

lemma U_preserves_orbit (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ affine_set so3_basis J₀) : U t *ᵥ x ∈ affine_set so3_basis J₀ := by
  have c : Continuous fun t : ℝ => U t *ᵥ x := Continuous.matrix_mulVec (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop) continuous_const
  rw [affine_set, connectedComponentIn_eq h]
  exact (isPreconnected_range c).subset_connectedComponentIn ⟨0, by beta_reduce; rw [unipotent_at_zero_is_identity, one_mulVec]⟩
    (by rintro _ ⟨s, rfl⟩; exact U_preserves_cone s (connectedComponentIn_subset _ _ h)) ⟨t, rfl⟩

def V (k : ℤ) : GL (Fin 3) ℤ :=
  ⟨U k, U (-k), by rw [U_mul_homomorphism, add_neg_cancel, unipotent_at_zero_is_identity], by rw [U_mul_homomorphism, neg_add_cancel, unipotent_at_zero_is_identity]⟩

lemma V_k_satisfies (k : ℤ) : preserves_structure so3_basis J₀ (V k) := by
  have e : ∀ x, almost_complex_lattice_automorphic.multiplicative_action_instance (V k) x = U (k : ℝ) *ᵥ x := fun x => congrArg (· *ᵥ x) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, U])
  refine ⟨U_conjugates_ad k, Set.Subset.antisymm ?_ fun x h => ⟨_, U_preserves_orbit (-k) h, ?_⟩⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [e]
    exact U_preserves_orbit _ h
  · rw [e, mulVec_mulVec, U_mul_homomorphism, add_neg_cancel, unipotent_at_zero_is_identity, one_mulVec]

theorem ex : ∃ (L : structure_alt_jac 3) (J₀ : Fin 3 → ℝ) (Γ : Subgroup (GL (Fin 3) ℤ)), J₀ ∈ special_mu_set L ∧
    (∃ g m, Nonempty (group_action_separation_structure L J₀ g m)) ∧ galois_scheme_definitions L J₀ Γ ∧ good_dim L J₀ = 1 ∧ (Γ : Set (GL (Fin 3) ℤ)).Infinite :=
  ⟨so3_basis, J₀, int_valuation _ _, lift_zero_mem, ⟨1, 0, ⟨diophantine_union⟩⟩, stabilizer_is_valid _ _, at_J0_eq_one, Set.infinite_of_injective_forall_mem (f := V)
    (fun _ _ h => congrArg (fun γ : GL (Fin 3) ℤ => γ.1 1 2) h) V_k_satisfies⟩

end automorphic_forms_lie_algebra.root_system_parameters
