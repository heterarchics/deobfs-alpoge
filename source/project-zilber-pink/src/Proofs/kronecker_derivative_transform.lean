import Proofs.ad_nilpotent_identities
import Proofs.kronecker_product_matrix

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
open Matrix Polynomial almost_complex_lattice_automorphic.L
open Lie (commutator_x is_good_transform)
open NormedSpace (exp)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P P' : Matrix ι ι ℂ}
def matrix_update_algebra_hom (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => delta_i (update (fun _ => 1) l x), fun x y => by ext; simp only [kronecker_product_update_entry, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [kronecker_product_update_entry, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg delta_i (update_eq_self l _)).trans C_ratio_one) fun x y => .symm ((kronecker_product_multiplicative _ _).trans (congrArg delta_i (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem commute_distinct_index_homomorphisms {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (matrix_update_algebra_hom l x) (matrix_update_algebra_hom l' y) :=
  (kronecker_product_multiplicative _ _).trans (.trans (congrArg delta_i (funext fun j => by by_cases a : j = l <;> simp [a, h])) (kronecker_product_multiplicative _ _).symm)
theorem hom_preserves_commutator (x y : Matrix ι ι ℂ) : kronecker_derivative_map κ (x * y - y * x) = kronecker_derivative_map κ x * kronecker_derivative_map κ y - kronecker_derivative_map κ y * kronecker_derivative_map κ x := by
  change ∑ l, matrix_update_algebra_hom l _ = (∑ l, matrix_update_algebra_hom l x) * (∑ l, matrix_update_algebra_hom l y) - (∑ l, matrix_update_algebra_hom l y) * ∑ l, matrix_update_algebra_hom l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, matrix_update_algebra_hom l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (commute_distinct_index_homomorphisms h.symm x y),
    map_sub, map_mul, map_mul]
theorem exp_commutes_with_hom (x : Matrix ι ι ℂ) : exp (kronecker_derivative_map κ x) = t_pow_r_eq κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, matrix_update_algebra_hom l x) = delta_i fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, if_false]; exact C_ratio_one.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => commute_distinct_index_homomorphisms (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (matrix_update_algebra_hom l x) = matrix_update_algebra_hom l (exp x) from (NormedSpace.map_exp (matrix_update_algebra_hom (ι := ι) l) (matrix_update_algebra_hom l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (kronecker_product_multiplicative _ _).trans (congrArg delta_i (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg delta_i (funext fun l => if_pos (Finset.mem_univ l)))
theorem diagonal_product_formula (a : κ → ι → ℂ) : (delta_i fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [delta_i, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
theorem conjugate_diagonal_product (a : ι → ℂ) : t_pow_r_eq κ (P * diagonal a * P') = t_pow_r_eq κ P * diagonal (fun I => ∏ l, a (I l)) * t_pow_r_eq κ P' := by
  rw [constant_kronecker_product_multiplicative, constant_kronecker_product_multiplicative, ← diagonal_product_formula fun _ => a]; rfl
variable (u : P' * P = 1)
include u
theorem transform_P_Pinverse_eq_one : t_pow_r_eq κ P' * t_pow_r_eq κ P = 1 := by rw [← constant_kronecker_product_multiplicative, u, C_ratio_one]
theorem diagonal_sum_commute (a : ι → ℂ) : kronecker_derivative_map κ (P * diagonal a * P') = t_pow_r_eq κ P * diagonal (fun I => ∑ l, a (I l)) * t_pow_r_eq κ P' := by
  rw [← mul_one (kronecker_derivative_map κ _), ← transform_P_Pinverse_eq_one (mul_eq_one_comm.1 u), ← mul_assoc, ← kronecker_derivative_intertwining (x := diagonal a) (by rw [mul_assoc, u, mul_one])]
  congr 2
  refine (Finset.sum_congr rfl fun l _ => (congrArg delta_i (funext fun j => ?_)).trans (diagonal_product_formula (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℂ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℂ}
theorem rank_equals_half_trace_of_square (a : ad_cubed_eq_ad D.L x) : ((filter_add_step (ad D.L ℂ x)).rank : ℂ) = 2⁻¹ * (ad D.L ℂ x ^ 2).trace := by
  have u := (M_nonsingular (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (transpose_relation D.L ℂ)⁻¹).trace) (ad_transpose_anti_commute (L := D.L) x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, neg_mul, trace_neg, trace_transpose, trace_mul_cycle (transpose_relation D.L ℂ), nonsing_inv_mul _ u,
    one_mul, self_eq_neg] at this
  rw [← idempotent_trace_equals_rank_padic_matrix_lie_algebra (idempotent_padic_matrix_lie_algebra a), filter_add_step, trace_smul, trace_add, this, add_zero, smul_eq_mul]

theorem rep : existence_axiom := fun D μ a => by
  obtain ⟨G₀, S₀, f1, f2⟩ := bounded_factorial_instance (idempotent_padic_matrix_lie_algebra a)
  generalize hk : (filter_add_step (ad D.L ℂ μ)).rank = k at G₀ S₀ f1 f2
  obtain ⟨d, B, B', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := ext_galois_basis (Submodule.span ℂ {w | ∃ x, ∃ G : Matrix (Fin k) (Fin D.n) ℂ, compatible_data (commutator_x D.L ℂ) μ x ∧
    G * ad D.L ℂ x = G ∧ w = minor_determinant_lie_algebra_matrix_bounds G})
  have st : ∀ g ∈ admissible_automorphism D.L, B * t_pow_r_eq (Fin k) g * B' * B = B * t_pow_r_eq (Fin k) g := fun g m => ext_iff_vecMul.2 fun w => by
    obtain ⟨-, ⟨g', m', e⟩, -⟩ := property_downward m
    rw [Matrix.mul_assoc, ← vecMul_vecMul w, ← vecMul_vecMul w]
    refine card_le_two_pow_T _ ((Submodule.mem_comap (f := (t_pow_r_eq (Fin k) g).vecMulLinear)).1 (Submodule.span_le.2 ?_ (k_leq_R_bound w)))
    rintro _ ⟨x, G, c, f, rfl⟩
    exact Submodule.subset_span ⟨_, G * g, c.trans ((property_downward m').2.2 x (bracket_equivalence_preserves_nilpotent_trace c a).1), by
      rw [(property_downward m').1.ad_linear_expansion (mul_eq_one_comm.1 e), ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, e, Matrix.mul_one, f],
      minor_determinant_constant_kronecker_product G g⟩
  have sd : ∀ y, B * kronecker_derivative_map (Fin k) (ad D.L ℂ y) * B' * B = B * kronecker_derivative_map (Fin k) (ad D.L ℂ y) := fun y => by
    have := exp_vanishing_implies_product_vanishing (G := B) (A := kronecker_derivative_map (Fin k) (ad D.L ℂ y)) (B := B' * B - 1) fun t => by
      rw [← map_smul, exp_commutes_with_hom, ← ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_sub, ← Matrix.mul_assoc, st _ (exp_ad_in_group _), Matrix.mul_one, sub_self]
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
  have cn : ∀ {M : sq_matrix d ℂ} {M' : Matrix (Fin k → Fin D.n) (Fin k → Fin D.n) ℂ}, M * B = B * M' → M = B * M' * B' :=
    fun e => by rw [← e, Matrix.mul_assoc, bound_iterated, mul_one]
  obtain ⟨R, r⟩ : ∃ R : sq_matrix d (p_adic_galois_framework.hermitian_complex_structure D.n ℂ), ∀ g, R.map (e_map_i_idempotent · g) = B * t_pow_r_eq (Fin k) g * B' :=
    ⟨B.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)) * t_pow_r_eq (Fin k) (of fun i j => .X (i, j) : sq_matrix D.n (p_adic_galois_framework.hermitian_complex_structure D.n ℂ)) *
      B'.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)), fun g => by
      refine (Matrix.map_mul (f := MvPolynomial.eval _)).trans ?_
      rw [Matrix.map_mul, coefficient_map_commutes]
      congr 3 <;> ext <;> simp⟩
  obtain ⟨lifted_derivation_apply, r'⟩ : ∃ lifted_derivation_apply : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix d ℂ, ∀ y, lifted_derivation_apply y = B * kronecker_derivative_map (Fin k) (ad D.L ℂ y) * B' :=
    ⟨⟨⟨fun y => B * kronecker_derivative_map (Fin k) (ad D.L ℂ y) * B', fun y z => by rw [ad_additive_adjoint_structure_constants, map_add, Matrix.mul_add, Matrix.add_mul]⟩, fun c y => by
      simp only [ad_smul_linear_bilinear_symplectic_bounds, map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl⟩, fun _ => rfl⟩
  refine ⟨k, d, R, lifted_derivation_apply, fun g m h => ?_, fun y z => ?_, fun y => ?_, fun P P' b c q h u m e w => ?_, spec.2 ?_, fun y c t s => ?_⟩
  · simp only [r, ← Matrix.mul_assoc, st g m, constant_kronecker_product_multiplicative]
  · simp only [r', ← Matrix.mul_assoc, sd, commutator_x, ad_antisymmetry_lie_algebra_adjoint_properties, hom_preserves_commutator, Matrix.mul_sub, Matrix.sub_mul]
  · rw [r, r', cn (intertwining_exp (sd y)), exp_commutes_with_hom]
  · rw [r, r', cn (intertwining_aeval_padic_matrix_lie_algebra (st _ m) q), e, conjugate_diagonal_product, ev_homogeneous_scaling (transform_P_Pinverse_eq_one u), diagonal_sum_commute u, funext w]
  · have g : G₀ * filter_add_step (ad D.L ℂ μ) = G₀ := by rw [← f2, ← Matrix.mul_assoc, f1, Matrix.one_mul]
    have e : G₀ * ad D.L ℂ μ = (1 : sq_matrix k ℂ) * G₀ := by rw [Matrix.one_mul, ← g, Matrix.mul_assoc, triangular_map_idempotent_action a]
    have m := card_le_two_pow_T (minor_determinant_lie_algebra_matrix_bounds G₀) (Submodule.subset_span ⟨μ, G₀, .refl, e.trans G₀.one_mul, rfl⟩)
    refine ⟨minor_determinant_lie_algebra_matrix_bounds G₀ ᵥ* B', fun z => ?_, ?_⟩
    · have := minor_determinant_kronecker_product_identity G₀ (fun _ => S₀) id
      rw [← m, ← vecMul_vecMul, z, zero_vecMul,    zero_vecMul, f1] at this
      exact zero_ne_one (this.trans det_one)
    rw [r', ← vecMul_vecMul, ← vecMul_vecMul,      vecMul_vecMul _ B', m, eigenvector_of_intertwining e, smul_vecMul, trace_one, Fintype.card_fin]
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity⟩ := spec.1 s
  obtain ⟨P, P', v, u, e, v1⟩ := cube_eq_self_diagonalization c
  obtain ⟨I, i⟩ := ne_iff.1 (show w ᵥ* B ᵥ* t_pow_r_eq (Fin k) P ≠ 0 from fun z => w_is_grade_zero (by
    rw [← vecMul_one w, ← bound_iterated, ← Matrix.mul_one B, ← transform_P_Pinverse_eq_one (mul_eq_one_comm.1 u), ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, z,
      zero_vecMul, zero_vecMul]))
  have matrix_right_inverse := congrFun (congrArg (· ᵥ* B ᵥ* t_pow_r_eq (Fin k) P) w_of_EE_identity) I
  have kappa_injective : ∀ (z f : _ → ℂ), (z ᵥ* (t_pow_r_eq (Fin k) P * diagonal f * t_pow_r_eq (Fin k) P') ᵥ* t_pow_r_eq (Fin k) P) I = (z ᵥ* t_pow_r_eq (Fin k) P) I * f I := fun z f => by
    rw [vecMul_vecMul, mul_assoc, transform_P_Pinverse_eq_one u, mul_one, ← vecMul_vecMul, vecMul_diagonal]
  beta_reduce at matrix_right_inverse
  rw [vecMul_vecMul w, r', sd, e, diagonal_sum_commute u, ← vecMul_vecMul w, kappa_injective, smul_vecMul, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_comm,
    mul_left_inj' i] at matrix_right_inverse
  have matrix_left_inverse := (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := fun l => v (I l)) (g := fun _ => 1) fun l _ => by have := v1 (I l); omega).1
    (Int.cast_injective (α := ℂ) (by simpa using matrix_right_inverse))
  obtain ⟨_, ⟨x, G, c', f, rfl⟩, z⟩ := Set.not_subset.1 (mt (Submodule.span_le (p := LinearMap.ker
    (t_pow_r_eq (Fin k) (filter_add_step (ad D.L ℂ y))).vecMulLinear)).2 fun l => i (by
      have := kappa_injective (w ᵥ* B) fun J => ∏ l, ((2 : ℂ)⁻¹ • ((fun i => (v i : ℂ)) ^ 2 + fun i => (v i : ℂ))) (J l)
      rw [← conjugate_diagonal_product, show P * _ * P' = filter_add_step (ad D.L ℂ y) from (map_smul (digit_weighted_with_piecewise_gamma u) _ _).trans (by rw [map_add, map_pow, e]; rfl),
        show _ ᵥ* _ ᵥ* _ = 0 from l (k_leq_R_bound w), Finset.prod_eq_one fun l m => by norm_num [show v (I l) = 1 from matrix_left_inverse l m],
        mul_one, zero_vecMul] at this
      exact this.symm))
  obtain ⟨J, j⟩ := ne_iff.1 (mt (minor_determinant_constant_kronecker_product G _).trans z)
  obtain ⟨S, s⟩ := rank_in_subset (A := filter_add_step (ad D.L ℂ x)) (B := filter_add_step (ad D.L ℂ y)) (by
    have := triangular_map_intertwines (G.one_mul.trans f.symm)
    rw [filter_add_step, one_pow, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, Matrix.one_mul] at this
    rw [Nat.cast_injective ((rank_equals_half_trace_of_square c).trans (t ▸ (rank_equals_half_trace_of_square a).symm)), hk, ← Fintype.card_fin k,
      ← rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 j.isUnit), this, Matrix.mul_assoc]
    generalize filter_add_step (ad D.L ℂ x) * filter_add_step (ad D.L ℂ y) = X
    rw [show (G * X).submatrix id J = G * (X * (1 : sq_matrix D.n ℂ).submatrix id J) from Matrix.ext fun _ _ => by
      simp [Matrix.mul_apply, one_apply]]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
  exact c'.trans (weight_inverse_exists (bracket_equivalence_preserves_nilpotent_trace c' a).1 c ((bracket_equivalence_preserves_nilpotent_trace c' a).2.trans t.symm) s)

open MvPolynomial in
theorem zmod_char_group_homomorphism : list_extension_existence := fun D d R x x' l h => equal_traces_implies_exp_trace_equal fun j => by
  let Y : sq_matrix d (MvPolynomial (Fin D.n) ℂ) := of fun a b => ∑ i, R (Pi.single i 1) a b • .X i
  have r : ∀ y a b, ∑ i, R (Pi.single i 1) a b * y i = R y a b := fun y a b => by
    rw [← congrArg (R · a b) (Finset.univ_sum_single y), map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_one (y i), ← smul_eq_mul (y i), Pi.single_smul', map_smul]; simp [mul_comm]
  have e : ∀ y, (MvPolynomial.eval y).mapMatrix Y = R y := fun y => Matrix.ext fun a b => by simp [Y, r]
  obtain ⟨τ, β, s, Q, i, f⟩ := c_vertex_element ℚ (Y ^ j).trace
  have t : ∀ y, (R y ^ j).trace = ∑ b ∈ s, β b * MvPolynomial.aeval y (Q b) := fun y => by
    rw [← e, ← map_pow, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, f]
    simp [MvPolynomial.aeval_def]
  rw [t, t]
  refine Finset.sum_congr rfl fun b m => congrArg _ (h _ fun a => MvPolynomial.ext _ _ fun ν => ?_)
  let v := (ad D.L ℚ a).map MvPolynomial.C *ᵥ (MvPolynomial.X : _ → MvPolynomial _ ℚ)
  let δ := ∑ i, (v i).map (algebraMap ℚ ℂ) • pderiv (R := ℂ) i
  have k : ∀ p, δ p = ∑ i, (v i).map (algebraMap ℚ ℂ) * pderiv i p := fun p =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := MvPolynomial _ ℂ) (M := MvPolynomial _ ℂ)) _ _) p).trans (Finset.sum_apply _ _ _)
  have := derivation_commutator_trace_zero δ (Y := Y) (Z := (R fun i => a i).map MvPolynomial.C) (Matrix.ext fun p q => MvPolynomial.funext fun y => by
    refine .trans ?_ (congrFun₂ (show R (commutator_x D.L ℂ (fun i => a i) y) = (MvPolynomial.eval y).mapMatrix _ by
      rw [l, map_sub, map_mul, map_mul, e]; congr 2 <;> ext <;> simp) p q)
    rw [← r, map_apply, show Y p q = _ from of_apply _ _ _, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, k, Fintype.sum_eq_single i fun _ h => by rw [pderiv_X_of_ne h.symm, mul_zero], pderiv_X_self, mul_one,
      MvPolynomial.smul_eval]
    exact congrArg _ (by simp [v, commutator_x, mulVec, dotProduct, ad, Matrix.sum_apply])) j
  rw [f, map_sum] at this
  refine linearIndependent_iff'.1 i s (fun b => (∑ i, pderiv i (Q b) * v i).coeff ν) (.trans (Finset.sum_congr rfl fun b _ => ?_)
    ((MvPolynomial.coeff_sum s _ ν).symm.trans (congrArg (·.coeff ν) this))) b m
  rw [Derivation.map_smul, k, MvPolynomial.coeff_smul, Algebra.smul_def, mul_comm, ← MvPolynomial.coeff_map, map_sum]
  exact congrArg (fun P : MvPolynomial _ ℂ => β b * P.coeff ν) (Finset.sum_congr rfl fun i _ => by rw [map_mul, pderiv_map, mul_comm])

end almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
