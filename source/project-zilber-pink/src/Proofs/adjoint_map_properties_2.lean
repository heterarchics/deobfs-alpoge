import Proofs.graded_algebra_submonoids
import Proofs.adjoint_trace_form
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]

theorem ad_single_basis_image (i : Fin n) : ad H.L R (Pi.single i 1) = (H.L.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem ad_linear_expansion (y : vec_2 n R) : ad H.L R y = ∑ i, y i • ad H.L R (Pi.single i 1) := by simp only [ad_single_basis_image]; rfl
theorem of_commute_condition {g : sq_matrix n R} (h : ∀ i, g * ad H.L R (Pi.single i 1) = ad H.L R (g *ᵥ Pi.single i 1) * g) : parabolic_automorphism_structure H.L g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, ad_finset_sum, Finset.sum_mul]
  rw [ad_linear_expansion, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, smul_mul_assoc, h]
variable (H R) in
structure hypothesis_structure_nonzero_weights : Prop where
  two : IsUnit (2 : R)
  three : IsUnit (3 : R)
  transpose_relation : IsUnit (transpose_relation H.L R).det
  uniform_ball : ∀ i, H.wt i ≠ 0 → ad H.L R (Pi.single i 1) ^ 3 = 0
theorem hypothesis_structure_nonzero_weights.inj (γ : hypothesis_structure_nonzero_weights H R) {y : vec_2 n R} (h : ad H.L R y = 0) : y = 0 :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.transpose_relation) (funext fun i => by
    rw [mulVec_zero, ← single_one_dotProduct i (_ *ᵥ _), ad_trace_bilinear_form, h, mul_zero, trace_zero]; rfl)
theorem hypothesis_structure_nonzero_weights.ad_surjective (γ : hypothesis_structure_nonzero_weights H R) {δ : sq_matrix n R} (d : ∀ i, ad H.L R (δ *ᵥ Pi.single i 1) = δ * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * δ) :
    ∃ y, δ = ad H.L R y := by
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.transpose_relation) fun j => (ad H.L R (Pi.single j 1) * δ).trace
  have h1 : ∀ w, (ad H.L R w * (δ - ad H.L R y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← ad_trace_bilinear_form, hy, ad_linear_expansion, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  refine ⟨y, sub_eq_zero.1 (Matrix.ext fun a i => ?_)⟩
  have : (δ - ad H.L R y) *ᵥ Pi.single i 1 = 0 :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.transpose_relation) (funext fun j => by
      have := h1 (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, ← trace_sub, ← mul_sub] at this
      rw [mulVec_zero, ← single_one_dotProduct j (_ *ᵥ _), ad_trace_bilinear_form, sub_mulVec, ad_subtractive_simultaneous_diagonalization_lie, d, ad_antisymmetry_lie_algebra_adjoint_properties, Pi.zero_apply, ← this]
      congr 2; noncomm_ring)
  simpa using congrFun this a

theorem hypothesis_structure_nonzero_weights.x_function_additive_in_second_arg (γ : hypothesis_structure_nonzero_weights H R) {i} (hi : H.wt i ≠ 0) (a b : R) : x H i a * x H i b = x H i (a + b) := by
  have h := Ring.mul_inverse_cancel _ γ.two
  have c := γ.uniform_ball i hi
  have main_result_step_three : ad H.L R (Pi.single i 1) ^ 4 = 0 := by rw [pow_succ, c, zero_mul]
  simp only [x, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← pow_two, ← pow_succ, ← pow_succ', ← pow_mul]
  norm_num only
  rw [c, main_result_step_three]
  match_scalars <;> first | ring1 | linear_combination (-a * b) * h
theorem x_at_zero_is_one (i) : x H i (0 : R) = 1 := by simp [x]
theorem hypothesis_structure_nonzero_weights.x_in_root_space (γ : hypothesis_structure_nonzero_weights H R) {i} (hi : H.wt i ≠ 0) (a : R) : parabolic_automorphism_structure H.L (x H i a) := fun y => by
  have h := Ring.mul_inverse_cancel _ γ.two
  have c := γ.uniform_ball i hi
  have c1 := congrArg (fun M => ad H.L R (M *ᵥ y)) c
  simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, ad_antisymmetry_lie_algebra_adjoint_properties, zero_mulVec, ad_zero_simultaneous_diagonalization_lie] at c c1
  simp only [x, add_mulVec, smul_mulVec, one_mulVec, pow_two (ad H.L R (Pi.single i 1)), ← mulVec_mulVec, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_antisymmetry_lie_algebra_adjoint_properties]
  generalize ad H.L R (Pi.single i 1) = D at *
  generalize ad H.L R y = Y at *
  have c0 : ∀ M, D * (D * (D * M)) = 0 := fun M => by rw [← mul_assoc, ← mul_assoc, c, zero_mul]
  rw [mul_assoc] at c
  have c2 : D * (D * (Y * D)) = D * (Y * (D * D)) := γ.three.smul_left_cancel.1 (by
    simp only [mul_sub, sub_mul, mul_assoc, c, c0, mul_zero] at c1
    linear_combination (norm := module) -c1)
  have abs_le_one_cases : D * (D * (Y * (D * D))) = 0 := by rw [← c2, c0]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, c, c0, c2, abs_le_one_cases,
    mul_zero]
  match_scalars <;> first | ring1 | linear_combination (a ^ 2) * h | linear_combination (-a ^ 2) * h

variable (H R) in
def approx_condition_A (S : Set (Fin l → ℤ)) : Submodule R (sq_matrix n R) where
  carrier := {M | ∀ i j, H.wt i - H.wt j ∉ S → M i j = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
variable {S S' S'' : Set (Fin l → ℤ)} {M M' g : sq_matrix n R}
theorem weight_support_monotone (h : M ∈ approx_condition_A H R S) (k : ∀ v ∈ S, v ∈ S') : M ∈ approx_condition_A H R S' := fun i j a => h i j fun b => a (k _ b)
theorem weight_support_mul (h : M ∈ approx_condition_A H R S) (h' : M' ∈ approx_condition_A H R S') (k : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : M * M' ∈ approx_condition_A H R S'' :=
  fun i j a => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun m _ => by
    by_cases b : H.wt i - H.wt m ∈ S
    · rw [h' m j fun c => a (sub_add_sub_cancel (H.wt i) _ _ ▸ k _ b _ c), mul_zero]
    · rw [h i m b, zero_mul]
theorem ad_single_in_weight_support {i} (h : H.wt i ∈ S) : ad H.L R (Pi.single i 1) ∈ approx_condition_A H R S := fun a b c => by
  rw [ad_single_basis_image, map_apply, show H.L.c i a b = 0 from by_contra fun e => c (by rwa [H.to_onnf_abbrev _ _ _ e, add_sub_cancel_right]),
    Int.cast_zero]
theorem ad_vanishing_in_weight_support {y : vec_2 n R} (h : ∀ i, H.wt i ∉ S → y i = 0) : ad H.L R y ∈ approx_condition_A H R S := ad_linear_expansion y ▸ sum_mem fun i _ => by
  by_cases b : H.wt i ∈ S
  · exact Submodule.smul_mem _ _ (ad_single_in_weight_support b)
  · rw [h i b, zero_smul]; exact zero_mem _
theorem projection_zero_index (h : M ∈ approx_condition_A H R S) (h' : M ∈ approx_condition_A H R S') (k : ∀ v ∈ S, v ∉ S') : M = 0 := Matrix.ext fun i j =>
  (em _).elim (fun a => h' i j (k _ a)) (h i j)
theorem hypothesis_structure_nonzero_weights.support_function_set (γ : hypothesis_structure_nonzero_weights H R) {y : vec_2 n R} (h : ad H.L R y ∈ approx_condition_A H R S) {i} (hi : H.wt i ∉ S) : y i = 0 := by
  classical
  have := γ.inj (y := y - fun i => if H.wt i ∈ S then y i else 0) (projection_zero_index (S := S) (S' := Sᶜ)
    (ad_subtractive_simultaneous_diagonalization_lie y _ ▸ sub_mem h (ad_vanishing_in_weight_support fun i a => if_neg a)) (ad_vanishing_in_weight_support fun i a => by simp [not_not.1 a]) fun _ => not_not.2)
  simpa [hi] using congrFun this i

def tower_10_pow_100 (S : Set (Fin l → ℤ)) (ν : Fin l → ℤ) (k : ℕ) : Set (Fin l → ℤ) := {v | v ∈ S ∧ (k : ℤ) < v ⬝ᵥ ν}
variable {ν : Fin l → ℤ} {k : ℕ}
theorem filtered_weight_support_decomposition (γ : hypothesis_structure_nonzero_weights H R) (h : parabolic_automorphism_structure H.L (1 + M)) (hM : M ∈ approx_condition_A H R (tower_10_pow_100 S ν k)) :
    ∃ y, ad H.L R y ∈ approx_condition_A H R (tower_10_pow_100 S ν k) ∧ M - ad H.L R y ∈ approx_condition_A H R (tower_10_pow_100 S ν (k + 1)) := by
  obtain ⟨D, Q, rfl, d0, d1, q⟩ : ∃ D Q, M = D + Q ∧ D ∈ approx_condition_A H R (tower_10_pow_100 S ν k) ∧ D ∈ approx_condition_A H R {v | v ⬝ᵥ ν = k + 1} ∧
      Q ∈ approx_condition_A H R (tower_10_pow_100 S ν (k + 1)) :=
    ⟨of fun i j => if (H.wt i - H.wt j) ⬝ᵥ ν = k + 1 then M i j else 0,
      of fun i j => if (H.wt i - H.wt j) ⬝ᵥ ν = k + 1 then 0 else M i j, by ext i j; simp only [Matrix.add_apply, of_apply]; split_ifs <;> simp,
      fun i j a => by simp [hM i j a], fun i j a => if_neg a, fun i j a => by
        rw [of_apply]; split_ifs with b
        exacts [rfl, hM i j fun c => a ⟨c.1, by have := c.2; push_cast; omega⟩]⟩
  obtain ⟨y, rfl⟩ := γ.ad_surjective (δ := D) fun i => sub_eq_zero.1 (by
    have e := ad_single_in_weight_support (H := H) (R := R) (S := {H.wt i}) rfl
    have col : ∀ {P : sq_matrix n R} {T : Set (Fin l → ℤ)}, P ∈ approx_condition_A H R T → ad H.L R (P *ᵥ Pi.single i 1) ∈ approx_condition_A H R {v | v - H.wt i ∈ T} :=
      fun p => ad_vanishing_in_weight_support fun j a => by simpa using p j i a
    refine projection_zero_index (S := {v | (v - H.wt i) ⬝ᵥ ν = k + 1}) (S' := {v | (k + 1 : ℤ) < (v - H.wt i) ⬝ᵥ ν})
      (sub_mem (col d1) (sub_mem (weight_support_mul d1 e ?_) (weight_support_mul e d1 ?_))) ?_ fun v a b => (a.symm.trans_gt b).false
    · rintro v a _ rfl; simpa using a
    · rintro _ rfl v a; simpa using a
    have := h (Pi.single i 1)
    rw [show ad H.L R (D *ᵥ Pi.single i 1) - (D * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * D) = Q * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * Q -
        ad H.L R (Q *ᵥ Pi.single i 1) - ad H.L R ((D + Q) *ᵥ Pi.single i 1) * (D + Q) by
      simp only [add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants, mul_add, add_mul, mul_one, one_mul] at this ⊢
      linear_combination (norm := abel1) -this]
    refine sub_mem (sub_mem (sub_mem (weight_support_mul q e ?_) (weight_support_mul e q ?_)) (weight_support_monotone (col q) fun v a => a.2)) (weight_support_mul (col hM) hM ?_)
    · rintro v a _ rfl; simpa using a.2
    · rintro _ rfl v a; simpa using a.2
    · intro v a w b
      have := a.2; have := b.2
      simp only [Set.mem_setOf_eq, sub_dotProduct, add_dotProduct] at *
      omega)
  exact ⟨y, d0, by rwa [add_sub_cancel_left]⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition
