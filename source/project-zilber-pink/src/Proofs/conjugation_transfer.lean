import Proofs.bounded_geometry_decomposition
import Proofs.centralizer_embedding

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.growth_bounds_and_global_properties.polynomial_aeval_transfer
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.descent_approximation_framework almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main)

theorem volume_bound_measure {m n : ℕ} {A : sq_matrix m ℚ} {B : sq_matrix n ℚ} {ι : Matrix (Fin m) (Fin n) ℚ} (h : A * ι = ι * B) (P : Polynomial ℤ) :
    Polynomial.aeval A P * ι = ι * Polynomial.aeval B P := by
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | add p q a b => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, a, b]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem abs_bound {n : ℕ} (T : sq_matrix n ℚ) (P : Polynomial ℤ) : Polynomial.aeval (over_morphism_component_properties T) P = over_morphism_component_properties (Polynomial.aeval T P) :=
  let φ : sq_matrix n ℚ →+* sq_matrix n ℝ := (Rat.castHom ℝ).mapMatrix
  Polynomial.aeval_algHom_apply (⟨φ, fun a => by simp⟩ : sq_matrix n ℚ →ₐ[ℤ] sq_matrix n ℝ) T P
theorem from_y : existence_of_structure_for_D := fun _ _ _ _ _ _ _ T b h c a => a.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  rw [abs_bound, is_lift_unique b (t := 0) (fun ω w => (volume_bound_measure (c ω w).symm P).symm) (fun _ _ => by simp)
    (by rw [volume_bound_measure h, k.2.2.2, Matrix.mul_zero, Matrix.zero_mul])]
  exact Matrix.map_zero _ Rat.cast_zero⟩

theorem transpose_2 {D₀ D : data_bundle_almost_complex_lattice_automorphic} {b y y' t t' P P'} {π : Matrix (Fin D.n) (Fin D₀.n) ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
    (h1 : ∀ x, P' *ᵥ x = x → π *ᵥ s *ᵥ x = x ∧ P *ᵥ s *ᵥ x = s *ᵥ x ∧ (x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 → (s *ᵥ x) ⬝ᵥ transpose_relation D₀.L ℝ *ᵥ s *ᵥ x = 0))
    (h2 : ∀ v, ad D.L ℝ (π *ᵥ v) = π * ad D₀.L ℝ v * s) (h3 : ad D.L ℝ y' * π = π * ad D₀.L ℝ y) (h4 : t' * π = π * t)
    (h5 : ∀ u, evaluation_norm_bound D y' (π *ᵥ u) ≤ evaluation_norm_bound D₀ y u) (reduction_coordinate_height_dichotomy : ∀ v x z, evaluation_norm_bound D y' (π *ᵥ (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z)) = evaluation_norm_bound D₀ y (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z))
    (h : eigenspace_approximation_bound b D₀ y t P) : eigenspace_approximation_bound b D y' t' P' := fun W n w => by
  obtain ⟨_, ⟨u, rfl⟩, a1, a2, _, ⟨x, m, rfl⟩, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h (W.map s.mulVecLin)
    (fun z => n ((Submodule.eq_bot_iff _).2 fun x o => by rw [← (h1 x (w x o).1).1, show s *ᵥ x = 0 from z.le ⟨x, o, rfl⟩, mulVec_zero]))
    (by rintro _ ⟨x, o, rfl⟩; exact ⟨(h1 x (w x o).1).2.1, (h1 x (w x o).1).2.2 (w x o).2⟩)
  simp only [mulVecLin_apply] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  refine ⟨π *ᵥ ad D₀.L ℝ y *ᵥ u, ⟨π *ᵥ u, by rw [mulVecLin_apply, mulVec_mulVec, h3, mulVec_mulVec]⟩,
    by rw [mulVec_mulVec _ t', h4, ← mulVec_mulVec, a1], (h5 _).trans a2, x, m, ((h1 x (w x m).1).1 ▸ h5 (s *ᵥ x) :).trans a3, fun z o => ?_⟩
  have := a_le_t_minus_invR_times_J_with_Q (s *ᵥ z) ⟨z, o, rfl⟩
  rwa [← reduction_coordinate_height_dichotomy, mulVec_sub, (h1 z (w z o).1).1, mulVec_mulVec _ π, mulVec_mulVec x, ← h2] at this

theorem conjugation_preserves_approximation_property : conjugation_preserves_approximation_growth_bounds_and_global_properties := fun D b y t l P α a c p h => by
  have i : Is D.L D.L α α⁻¹ := ⟨mul_nonsing_inv _ a.1, a.2⟩
  have e : ∀ A, α⁻¹ * (α * A) = A := fun A => by rw [← mul_assoc, i.e', one_mul]
  have q := fun u => i.evaluation_norm_bound (m := D.mem) (m' := D.mem) y u
  refine ⟨⟨fun z => p.1 ?_, by rw [mul_assoc, mul_assoc α P α⁻¹, e, mul_assoc, ← mul_assoc P, p.2.1], fun x => ?_⟩,
    transpose_2 (fun x k => ⟨i.symm.b_matrix_equality_from_gamma x, ?_, fun z => ?_⟩) i.ad (i.h y).symm c (fun u => (q u).le) (fun _ _ _ => q _) h⟩
  · rw [← e P, ← mul_one (α * P), ← i.e', ← mul_assoc (α * P), z, zero_mul, mul_zero]
  · rw [← i.symm.b_matrix_equality_from_gamma x, i.ad]
    simp only [mul_assoc, e]
    rw [← mul_assoc P, p.2.2, mul_assoc]
  · conv_rhs => rw [← k, mulVec_mulVec, mul_assoc, e, ← mulVec_mulVec]
  · rwa [← i.symm.transpose_relation, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose] at z

theorem transfer_projection_unconditional : transfer_projection_across_intertwiner := fun D₀ D ι N Y c y t₀ t P s₀ s₁ b m E _ E' ⟨p2, two_pow_le_ack_three, p1⟩ h => by
  obtain ⟨r, e, s, p, -, -, S, k⟩ := main_application_U s₀ s₁ b
  obtain ⟨r₀, f, q, f1, -⟩ := decomposition_of_identity D₀
  obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
    (by rwa [← Finset.mul_sum, f1, mul_one])
  obtain ⟨a, u⟩ := (q j).2.2.2 P fun x => (p1 x).symm
  have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
    (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, two_pow_le_ack_three])
  obtain ⟨⟨i, g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (p_is_nonunit s₁).ne'))).1
  have general_approximation_existence := embed_to_r_vector (S i)
  refine ⟨e i, ⟨(p i).2.2.1, (p i).2.1, fun x => ((p i).1 x).symm⟩, transpose_2 (π := e i * map_to_real_x ι) (s := s i) (fun x w_of_EE_identity =>
    ⟨by rw [mulVec_mulVec, (S i).embed_to_r_vector, w_of_EE_identity], by rw [mulVec_mulVec, ← general_approximation_existence, g, ← Matrix.mul_assoc, u'], fun w_of_WEx_identity => ?_⟩) (S i).ad ?_ ?_
    (fun v => (rank_bound_group_action.equiv_under_s_g_w (p i) (S i) y v).trans_le (rank_bound_group_action.metric_decrease_under_idempotent_action m (S i).pm.1 (S i).pm.2.1 v)) (fun v x w => ?_) h⟩
  · rw [ad_trace_bilinear_form, ← w_of_EE_identity, ← (S i).embed_to_r_vector, ← mulVec_mulVec, (S i).ad, ← Matrix.mul_assoc, trace_mul_comm] at w_of_WEx_identity
    have A := (S i).pm.1.ad (s i *ᵥ x)
    rw [mulVec_mulVec, general_approximation_existence] at A
    exact (ad_trace_bilinear_form _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using w_of_WEx_identity))
  · rw [← Matrix.mul_assoc, (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, hom_equivariance_of_ad (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩]; rfl
  · change map_to_real_x t * _ = _ * map_to_real_x t₀
    rw [← Matrix.mul_assoc, ← commute_lift_to_algebra_map E' (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, ← rat_det_mul, E, rat_det_mul]
  · rw [rank_bound_group_action.equiv_under_s_g_w (p i) (S i), mulVec_sub, mulVec_mulVec _ (_ * _) (ad _ _ _), ← (S i).pm.1, ← mulVec_mulVec _ (ad _ _ _),
      mulVec_mulVec x (_ * _), mulVec_mulVec w, general_approximation_existence]

end fast_growing_bounds_algebraic.growth_bounds_and_global_properties.polynomial_aeval_transfer
