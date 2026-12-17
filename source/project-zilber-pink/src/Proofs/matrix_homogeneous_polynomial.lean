import Proofs.analytic_subalgebra_growth
import Proofs.symmetric_invertible_pair
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

section
variable {G : ℕ} {m n k : Type}
def Hom (e : ℕ) (F : matrix_over G ℂ → ℂ) : Prop :=
  ∃ Φ : MvPolynomial (topologically_generates G × topologically_generates G) ℂ, Φ.IsHomogeneous e ∧ ∀ c : matrix_over G ℂ, eval (fun x => c x.1 x.2) Φ = F c
theorem constant_function_is_homogeneous_degree_zero (a : ℂ) : Hom 0 fun _ : matrix_over G ℂ => a :=
  ⟨_, MvPolynomial.isHomogeneous_C _ a, fun _ => MvPolynomial.eval_C _⟩
theorem matrix_entry_is_homogeneous_degree_one (i j : topologically_generates G) : Hom 1 fun c : matrix_over G ℂ => c i j :=
  ⟨_, MvPolynomial.isHomogeneous_X _ (i, j), fun _ => MvPolynomial.eval_X _⟩
theorem Hom.mul {e e' : ℕ} {F F' : matrix_over G ℂ → ℂ} (h : Hom e F) (h' : Hom e' F') : Hom (e + e') fun c => F c * F' c :=
  let ⟨_, a, b⟩ := h
  let ⟨_, a', b'⟩ := h'
  ⟨_, a.mul a', fun c => by rw [map_mul, b, b']⟩
theorem hom_preserves_sum [Fintype m] {e : ℕ} {F : m → matrix_over G ℂ → ℂ} (h : ∀ i, Hom e (F i)) : Hom e fun c => ∑ i, F i c := by
  choose Φ a b using h
  exact ⟨_, MvPolynomial.IsHomogeneous.sum Finset.univ Φ e fun i _ => a i, fun c => by simp only [map_sum, b]⟩
def matrix_homogeneous (e : ℕ) (F : matrix_over G ℂ → Matrix m n ℂ) : Prop := ∀ i j, Hom e fun c => F c i j
theorem matrix_homogeneous_zero (a : Matrix m n ℂ) : matrix_homogeneous 0 fun _ : matrix_over G ℂ => a := fun _ _ => constant_function_is_homogeneous_degree_zero _
theorem matrix_homogeneous.mul [Fintype n] {e e' : ℕ} {F : matrix_over G ℂ → Matrix m n ℂ} {F' : matrix_over G ℂ → Matrix n k ℂ} (h : matrix_homogeneous e F)
    (h' : matrix_homogeneous e' F') : matrix_homogeneous (e + e') fun c => F c * F' c := fun i j => hom_preserves_sum fun l => (h i l).mul (h' l j)
theorem matrix_homogeneous.linear_combination_of_evaluations {e : ℕ} {F : matrix_over G ℂ → matrix_over g ℂ} (h : matrix_homogeneous e F) (p : matrix_over g ℂ →ₗ[ℂ] matrix_over g ℂ) :
    matrix_homogeneous e fun c => p (F c) := fun i j => by
  have h1 := hom_preserves_sum fun a : fin_g_coproduct g × fin_g_coproduct g => (h a.1 a.2).mul (constant_function_is_homogeneous_degree_zero (p (single a.1 a.2 1) i j))
  convert h1 using 2 with c
  beta_reduce
  rw [eval_zero_one_eq_sum p, Matrix.sum_apply]
  rfl
variable {Γ : Subgroup (multiplicative_submultiplicative G)} {𝒵 : Set (matrix_over G ℂ × ℂ)}
theorem homogeneous_scalar_invariance (C : natural_params_struct Γ 𝒵) (e : ℕ) {F : matrix_over G ℂ → ℂ} (h : Hom (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * coord_is_special ℂ γ) = F z.1) :
    ∀ z ∈ 𝒵, F z.1 = z.2 ^ (2 * e) * F 1 ∧ (z.2 ≠ 0 → F (z.2⁻¹ • z.1) = F 1) := by
  obtain ⟨Φ, a, b⟩ := h
  intro z hz
  have h1 := C e Φ a (fun z hz γ hγ => by rw [b, b, hi z hz γ hγ]) z hz
  rw [b, b] at h1
  refine ⟨h1, fun h0 => ?_⟩
  rw [← b, show eval (fun x => (z.2⁻¹ • z.1) x.1 x.2) Φ = _ from hom_preserves_smul a z.2⁻¹ fun x => z.1 x.1 x.2, b, h1,
    ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
theorem matrix_homogeneous_invariance (C : natural_params_struct Γ 𝒵) (e : ℕ) {F : matrix_over G ℂ → Matrix m n ℂ} (h : matrix_homogeneous (2 * e) F)
    (hi : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, F (z.1 * coord_is_special ℂ γ) = F z.1) {z : matrix_over G ℂ × ℂ} (hz : z ∈ 𝒵) (h0 : z.2 ≠ 0) :
    F (z.2⁻¹ • z.1) = F 1 :=
  Matrix.ext fun i j => (homogeneous_scalar_invariance C e (h i j) (fun z hz γ hγ => by rw [hi z hz γ hγ]) z hz).2 h0
end

theorem block_component_extraction_symmetric_maps_and_von_mangoldt_structure {R : Type} (A : matrix_over (g + r) R) (x y : fin_g_coproduct g) : submatrix_top_left_sum_type A x y = A (g_inverse_lipschitz g r (.inl x)) (g_inverse_lipschitz g r (.inl y)) := by
  rcases x with x | x <;> rcases y with y | y <;> rfl
theorem block_mul_decomposition {c γ : matrix_over (g + r) ℂ} (h : ∀ x j, c (g_inverse_lipschitz g r (.inl x)) (.inl (Fin.natAdd g j)) = 0)
    (h' : ∀ j y, γ (g_inverse_lipschitz g r (.inr (.inr j))) (g_inverse_lipschitz g r (.inl y)) = 0) : submatrix_top_left_sum_type (c * γ) = submatrix_top_left_sum_type c * submatrix_top_left_sum_type γ := by
  ext x y
  have h1 : ∀ j, c (g_inverse_lipschitz g r (.inl x)) (g_inverse_lipschitz g r (.inr (.inl j))) = 0 := h x
  rw [block_component_extraction_symmetric_maps_and_von_mangoldt_structure, Matrix.mul_apply, Matrix.mul_apply, ← (g_inverse_lipschitz g r).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type (α₁ := Fin r)]
  simp only [h1, h', zero_mul, mul_zero, Finset.sum_const_zero, add_zero, block_component_extraction_symmetric_maps_and_von_mangoldt_structure]
def symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (x : matrix_over g ℂ) : matrix_over g ℂ := -J (Fin g) ℂ * xᵀ * J (Fin g) ℂ
theorem symplectic_conjugate_anti_mul (x y : matrix_over g ℂ) : symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (x * y) = symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure y * symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure x := by
  simp only [symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure, transpose_mul, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (J (Fin g) ℂ) (J (Fin g) ℂ), J_squared, Matrix.one_mul, neg_neg]
theorem symplectic_conjugate_one : symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (1 : matrix_over g ℂ) = 1 := by
  rw [symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure, transpose_one, Matrix.mul_one, Matrix.neg_mul, J_squared, neg_neg]

theorem opaque_hypothesis_chain_e_holds : lie_algebra_scalar_nonzero_hypothesis_chain := by
  intro _ le_H_plus_one_times_pi double_poly_map g r Γ 𝒵 𝔫 τ C hn hΓ z hz h0
  obtain ⟨nd, p, hp⟩ := lie_nilpotent_trace_decomposition le_H_plus_one_times_pi hn
  have ne : ∀ (x : fin_g_coproduct g) (j : Fin r), g_inverse_lipschitz g r (.inl x) ≠ .inl (Fin.natAdd g j) := fun x j h =>
    Sum.inl_ne_inr ((g_inverse_lipschitz g r).injective (a₂ := .inr (.inl j)) h)
  have col : ∀ γ ∈ Γ, ∀ j i, coord_is_special ℂ γ i (.inl (Fin.natAdd g j)) = (1 : matrix_over (g + r) ℂ) i (.inl (Fin.natAdd g j)) := by
    intro γ hγ j i
    have h1 := congrFun ((hΓ γ hγ).1 j) i
    rw [low, mulVec_single_one, col_apply, Pi.single_apply] at h1
    rw [coord_is_special, map_apply, h1, one_apply, apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero]
  have row : ∀ γ ∈ Γ, (∀ j y, coord_is_special ℂ γ (g_inverse_lipschitz g r (.inr (.inr j))) (g_inverse_lipschitz g r (.inl y)) = 0) ∧
      symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type (coord_is_special ℂ γ)) * submatrix_top_left_sum_type (coord_is_special ℂ γ) = 1 := by
    intro γ hγ
    obtain ⟨-, γ₀, b, c, q_bracket_bound, pm_identity⟩ := (double_poly_map g r).2.2.1 γ (hΓ γ hγ).1
    refine ⟨fun j y => ?_, ?_⟩
    · rw [← toC_of_equals, pm_identity]
      simp [theta_series_lie_algebra.toC, six_zero_instance, fromBlocks_2]
    · rw [show submatrix_top_left_sum_type (coord_is_special ℂ γ) = coord_is_special ℂ γ₀ by rw [coord_is_special, coord_is_special, q_bracket_bound]; rfl, symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (coord_is_special ℂ γ₀)ᵀ, SymplecticGroup.mem_iff'.1 (matrix_in_symplectic_group ℂ γ₀), Matrix.neg_mul, J_squared, neg_neg]
  have sq := fun j i => homogeneous_scalar_invariance C 1 ((matrix_entry_is_homogeneous_degree_one i (.inl (Fin.natAdd g j))).mul (matrix_entry_is_homogeneous_degree_one i (.inl (Fin.natAdd g j))))
    fun z _ γ hγ => by
      have h1 : (z.1 * coord_is_special ℂ γ) i (.inl (Fin.natAdd g j)) = z.1 i (.inl (Fin.natAdd g j)) := by
        conv_rhs => rw [← Matrix.mul_one z.1]
        simp only [Matrix.mul_apply, col γ hγ]
      rw [h1]
  have pm : ∀ z ∈ 𝒵, ∀ γ ∈ Γ, submatrix_top_left_sum_type (z.1 * coord_is_special ℂ γ) = submatrix_top_left_sum_type z.1 * submatrix_top_left_sum_type (coord_is_special ℂ γ) := fun z hz γ hγ =>
    block_mul_decomposition (fun x j => by
      have h1 := (sq j (g_inverse_lipschitz g r (.inl x)) z hz).1
      rw [one_apply_ne (ne x j), mul_zero, mul_zero] at h1
      exact mul_self_eq_zero.1 h1) (row γ hγ).1
  have hp1 : matrix_homogeneous 1 fun c : matrix_over (g + r) ℂ => submatrix_top_left_sum_type c := fun i j => matrix_entry_is_homogeneous_degree_one _ _
  have moller_column_decomposition : matrix_homogeneous 1 fun c : matrix_over (g + r) ℂ => symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type c) :=
    ((matrix_homogeneous_zero _).mul (e' := 1) fun i j => hp1 j i).mul (matrix_homogeneous_zero _)
  have unit_shift_lemma : ∀ y : matrix_over g ℚ, (∀ a ∈ 𝔫, y * a = a * y) →
      submatrix_top_left_sum_type (z.2⁻¹ • z.1) * theta_series_lie_algebra.toC y * symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type (z.2⁻¹ • z.1)) = theta_series_lie_algebra.toC y := fun y hy => by
    have h1 := matrix_homogeneous_invariance C 1 ((hp1.mul (matrix_homogeneous_zero (theta_series_lie_algebra.toC y))).mul moller_column_decomposition) (fun z hz γ hγ => by
      rw [pm z hz γ hγ, symplectic_conjugate_anti_mul, Matrix.mul_assoc (submatrix_top_left_sum_type z.1), (hΓ γ hγ).2.1 y hy, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (submatrix_top_left_sum_type (coord_is_special ℂ γ)), mul_eq_one_comm.1 (row γ hγ).2, Matrix.mul_one]) hz h0
    rwa [truncation_preserves_one, symplectic_conjugate_one, Matrix.one_mul, Matrix.mul_one] at h1
  have pair_four_eq_neg_2 : ∀ y : matrix_over g ℂ, submatrix_top_left_sum_type (z.2⁻¹ • z.1) * p (symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type (z.2⁻¹ • z.1)) * y * submatrix_top_left_sum_type (z.2⁻¹ • z.1)) *
      symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type (z.2⁻¹ • z.1)) = p y := fun y => by
    have h1 := matrix_homogeneous_invariance C 2 ((hp1.mul (((moller_column_decomposition.mul (matrix_homogeneous_zero y)).mul hp1).linear_combination_of_evaluations p)).mul moller_column_decomposition) (fun z hz γ hγ => by
      have i_two_ge_one := (row γ hγ).2
      have inv_gamma_mul_eq_one := mul_eq_one_comm.1 i_two_ge_one
      have iterate_three_eq_compose : submatrix_top_left_sum_type (coord_is_special ℂ γ⁻¹) = symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type (coord_is_special ℂ γ)) := (left_inv_eq_right_inv i_two_ge_one (by
        rw [← block_mul_decomposition (fun x j => by rw [col γ hγ, one_apply_ne (ne x j)]) (row _ (Γ.inv_mem hγ)).1, ← norm_mul_group_action_estimates,
          mul_inv_cancel, norm_one_group_action_estimates, truncation_preserves_one])).symm
      have f1 := (hΓ γ hγ).2.2
      have f2 := (hΓ _ (Γ.inv_mem hγ)).2.2
      rw [iterate_three_eq_compose, Matrix.inv_eq_right_inv i_two_ge_one] at f2
      rw [Matrix.inv_eq_right_inv inv_gamma_mul_eq_one] at f1
      rw [pm z hz γ hγ, symplectic_conjugate_anti_mul]
      generalize symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type (coord_is_special ℂ γ)) = x' at *
      generalize submatrix_top_left_sum_type (coord_is_special ℂ γ) = x at *
      have e : ∀ Y, p (x' * Y * x) = x' * p Y * x := fun Y =>
        sub_eq_zero.1 (nd _ (sub_mem (hp _).1 (f2 _ (hp Y).1)) fun Z one_point_weighted_sum_probabilistic_independence_bounds => by
          have t1 := (hp (x' * Y * x)).2 Z one_point_weighted_sum_probabilistic_independence_bounds
          have t2 := (hp Y).2 _ (f1 Z one_point_weighted_sum_probabilistic_independence_bounds)
          rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm] at t2
          simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_assoc] at t1 t2 ⊢
          linear_combination t2 - t1)
      rw [show x' * symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type z.1) * y * (submatrix_top_left_sum_type z.1 * x) = x' * (symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type z.1) * y * submatrix_top_left_sum_type z.1) * x by
        simp only [Matrix.mul_assoc], e]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x x', inv_gamma_mul_eq_one, Matrix.one_mul]) hz h0
    rwa [truncation_preserves_one, symplectic_conjugate_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at h1
  have matrix_right_inverse := unit_shift_lemma 1 fun a _ => by rw [Matrix.one_mul, Matrix.mul_one]
  rw [complexification_preserves_one, Matrix.mul_one] at matrix_right_inverse
  have matrix_left_inverse := mul_eq_one_comm.1 matrix_right_inverse
  refine ⟨SymplecticGroup.mem_iff.2 ?_, fun j => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · have h1 : matrix_homogeneous 1 fun c : matrix_over (g + r) ℂ => c := matrix_entry_is_homogeneous_degree_one
    have h2 := matrix_homogeneous_invariance C 1 (F := fun c => c * J (Fin (g + r)) ℂ * cᵀ)
      ((h1.mul (matrix_homogeneous_zero _)).mul (e' := 1) fun i j => h1 j i) (fun z _ γ _ => by
        conv_rhs => rw [← SymplecticGroup.mem_iff.1 (matrix_in_symplectic_group ℂ γ)]
        simp only [transpose_mul, Matrix.mul_assoc]) hz h0
    rwa [transpose_one, Matrix.mul_one, Matrix.one_mul] at h2
  · have h1 := fun i => (sq j i z hz).2 h0
    have h2 := h1 (.inl (Fin.natAdd g j))
    rw [one_apply_eq, mul_self_eq_mul_self_iff] at h2
    generalize z.2⁻¹ • z.1 = c at h1 h2
    have h3 : ∀ i, i ≠ .inl (Fin.natAdd g j) → c i (.inl (Fin.natAdd g j)) = 0 := fun i hi => by
      have h4 := h1 i
      rw [one_apply_ne hi, mul_zero] at h4
      exact mul_self_eq_zero.1 h4
    refine h2.imp (fun h => funext fun i => ?_) fun h => funext fun i => ?_ <;>
    · by_cases hi : i = .inl (Fin.natAdd g j)
      · simp [low, hi, h]
      · simp [low, hi, h3 i hi]
  · conv_rhs => rw [← unit_shift_lemma y hy, Matrix.mul_assoc, matrix_left_inverse, Matrix.mul_one]
  · have h1 := pair_four_eq_neg_2 (submatrix_top_left_sum_type (z.2⁻¹ • z.1) * a * symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type (z.2⁻¹ • z.1)))
    have h2 : p a = a := (sub_eq_zero.1 (nd _ (sub_mem ha (hp a).1) (hp a).2)).symm
    rw [Matrix.inv_eq_right_inv matrix_right_inverse]
    generalize symplectic_conjugate_symmetric_maps_and_von_mangoldt_structure (submatrix_top_left_sum_type (z.2⁻¹ • z.1)) = x' at *
    generalize submatrix_top_left_sum_type (z.2⁻¹ • z.1) = x at *
    rw [show x' * (x * a * x') * x = a by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc x' x, matrix_left_inverse, Matrix.one_mul, Matrix.mul_one], h2] at h1
    rw [h1]
    exact (hp _).1

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
