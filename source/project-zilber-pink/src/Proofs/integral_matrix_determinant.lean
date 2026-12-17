import Proofs.modular_forms_vanishing
import Proofs.holomorphic_matrix_family
import Proofs.bounded_lattice_approximation_2
import Proofs.rational_span_characterization
import Proofs.inverse_branch_analyticity

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Metric Polynomial almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {D : data_bundle_almost_complex_lattice_automorphic} {V : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} {N N' : ℕ} {α α' : sq_matrix D.n ℚ}

theorem mul_integral_extension_automorphism_2 {n : ℕ} (A B : sq_matrix n ℤ) : map_int_to_rat (A * B) = map_int_to_rat A * map_int_to_rat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem mapMatrix_mul (α β : sq_matrix D.n ℚ) : map_ofReal_formula (α * β) = map_ofReal_formula α * map_ofReal_formula β := Matrix.map_mul (f := Rat.castHom ℂ)
variable (D) in
structure integral_matrix_structure (N : ℕ) (α : sq_matrix D.n ℚ) : Prop where
  hom : D.Hom D α
  det : α.det ≠ 0
  int : 0 < N ∧ ∃ A, map_int_to_rat A = (N : ℚ) • α
theorem integral_matrix_structure.mul (h : integral_matrix_structure D N α) (h' : integral_matrix_structure D N' α') : integral_matrix_structure D (N * N') (α * α') := by
  obtain ⟨a, A, e⟩ := h.int
  obtain ⟨a', A', e'⟩ := h'.int
  refine ⟨⟨parabolic_automorphism_structure.mul h.hom.1 h'.hom.1, fun y hy => ?_⟩, (det_mul _ _).trans_ne (mul_ne_zero h.det h'.det), mul_pos a a', A * A', ?_⟩
  · show map_to_real_x (α * α') *ᵥ y ∈ D.X
    rw [rat_det_mul, ← mulVec_mulVec]
    exact h.hom.2 _ (h'.hom.2 y hy)
  · rw [mul_integral_extension_automorphism_2, e, e', smul_mul_smul_comm, Nat.cast_mul]
theorem integral_matrix_structure.int_vec_to_rat {γ : gl_int D.n} (h : preserves_structure D.L D.y₀ γ) : integral_matrix_structure D 1 (int_vec_to_rat γ) :=
  ⟨⟨ad_int_equivariance h, fun y hy => (congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) y).symm ▸ bounded_lattice_approximation.action_preserves_parabolic h hy⟩, (isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv (R := ℚ) γ).1).ne_zero,
    one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
theorem integral_matrix_structure.bounded_of_succ (h : integral_matrix_structure D N α) : is_clearable_by_scaling ((transpose_relation D.L ℤ).det.natAbs ^ 2 * N) α := by
  obtain ⟨a, A, e⟩ := h.int
  have kappa_injective : ((transpose_relation D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (M_nonsingular (R := ℚ) D.mem)
  have span_inclusion : ∀ (k : ℤ) (M : sq_matrix D.n ℤ), map_int_to_rat (k • M) = (k : ℚ) • map_int_to_rat M := fun k M => Matrix.ext fun i j => Int.cast_mul _ _
  have u := mul_nonsing_inv α h.det.isUnit
  have matrix_right_inverse : αᵀ * map_int_to_rat (transpose_relation D.L ℤ) = map_int_to_rat (transpose_relation D.L ℤ) * α⁻¹ := by
    have : αᵀ * map_int_to_rat (transpose_relation D.L ℤ) * α = map_int_to_rat (transpose_relation D.L ℤ) := parabolic_automorphism_structure.transpose_relation h.hom.1 u
    rw [← mul_one (αᵀ * _), ← u, ← mul_assoc, this]
  have matrix_left_inverse : map_int_to_rat (transpose_relation D.L ℤ).adjugate * map_int_to_rat (transpose_relation D.L ℤ) = ((transpose_relation D.L ℤ).det : ℚ) • 1 := by
    rw [← mul_integral_extension_automorphism_2, adjugate_mul, span_inclusion]; exact congrArg _ (Matrix.map_one _ Int.cast_zero Int.cast_one)
  have unit_shift_lemma : map_int_to_rat Aᵀ = (N : ℚ) • αᵀ := congrArg transpose e
  have c : (((transpose_relation D.L ℤ).det.natAbs ^ 2 * N : ℕ) : ℚ) = (transpose_relation D.L ℤ).det * ((transpose_relation D.L ℤ).det * N) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, sq, mul_assoc]
  refine ⟨mul_pos (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 kappa_injective)) 2) a, h.det, (transpose_relation D.L ℤ).det • (transpose_relation D.L ℤ).det • A,
    (transpose_relation D.L ℤ).det • ((transpose_relation D.L ℤ).adjugate * (Aᵀ * transpose_relation D.L ℤ)), ?_, ?_⟩
  · rw [span_inclusion, span_inclusion, e, c, mul_smul, mul_smul]
  · rw [span_inclusion, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, unit_shift_lemma, smul_mul_assoc, matrix_right_inverse, mul_smul_comm, ← mul_assoc, matrix_left_inverse, smul_mul_assoc, one_mul, c, mul_smul, mul_smul,
      smul_comm (N : ℚ)]

theorem valuation_comap_le (o : D.compatible_tau_lie V y) {a : vec_2 D.n ℚ} (ha : a ∈ V) (h : α ∈ Algebra.adjoin ℚ {ad D.L ℚ a})
    (f : ∀ b, ad D.L ℚ a *ᵥ b = 0 → α *ᵥ b = b) {x : vec_2 D.n ℝ} (hx : x - y ∈ real_span_lie V) : map_to_real_x α *ᵥ x - y ∈ real_span_lie V := by
  rcases eq_or_ne a 0 with rfl | a0
  · rw [show α = 1 from ext_iff_mulVec.2 fun b => (f b (by rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec])).trans (one_mulVec b).symm, coe_matrix_one, one_mulVec]
    exact hx
  have st : ∀ v ∈ real_span_lie V, map_to_real_x (ad D.L ℚ a) *ᵥ v ∈ real_span_lie V := fun v boolean_component_weight => by rw [← ad_real_commutes_with_coe]; exact sub_implies_lie_sub o.2.1 _ (coe_mem_real_span ha) v boolean_component_weight
  have s0 : map_to_real_x (ad D.L ℚ a) *ᵥ x ∈ real_span_lie V := by
    rw [← sub_add_cancel x y, mulVec_add]
    refine add_mem (st _ hx) ?_
    rw [← ad_real_commutes_with_coe, ad_antisymmetric_simultaneous_diagonalization_lie]
    exact neg_mem (o.2.2 a ha)
  have k : ∃ c : ℚ, α *ᵥ a = c • a ∧ map_to_real_x α *ᵥ x - (c : ℝ) • x ∈ real_span_lie V ∧ ∀ v ∈ real_span_lie V, map_to_real_x α *ᵥ v ∈ real_span_lie V := by
    clear f
    induction h using Algebra.adjoin_induction with
    | mem β m =>
      obtain rfl := Set.mem_singleton_iff.1 m
      exact ⟨0, (ad_self_zero a).trans (zero_smul _ _).symm, by rwa [Rat.cast_zero, zero_smul, sub_zero], st⟩
    | algebraMap r =>
      have e : ∀ v : vec_2 D.n ℝ, map_to_real_x (algebraMap ℚ (sq_matrix D.n ℚ) r) *ᵥ v = (r : ℝ) • v := fun v => by
        rw [algebraMap_eq_diagonal, map_to_real_x, diagonal_map Rat.cast_zero]
        exact funext fun i => mulVec_diagonal _ _ _
      exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by rw [e, sub_self]; exact zero_mem _,
        fun v boolean_component_weight => by rw [e]; exact Submodule.smul_mem _ _ boolean_component_weight⟩
    | add β β' _ _ i i' =>
      obtain ⟨c, c1, c2, abs_le_one_cases⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      have e : map_to_real_x (β + β') = map_to_real_x β + map_to_real_x β' := Matrix.ext fun _ _ => Rat.cast_add _ _
      refine ⟨c + d, by rw [add_mulVec, c1, d1, add_smul], ?_, fun v boolean_component_weight => by rw [e, add_mulVec]; exact add_mem (abs_le_one_cases v boolean_component_weight) (d3 v boolean_component_weight)⟩
      rw [e, add_mulVec, Rat.cast_add, add_smul, add_sub_add_comm]
      exact add_mem c2 d2
    | mul β β' _ _ i i' =>
      obtain ⟨c, c1, c2, abs_le_one_cases⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      refine ⟨d * c, by rw [← mulVec_mulVec, d1, mulVec_smul, c1, mul_smul], ?_,
        fun v boolean_component_weight => by rw [rat_det_mul, ← mulVec_mulVec]; exact abs_le_one_cases _ (d3 v boolean_component_weight)⟩
      have := add_mem (abs_le_one_cases _ d2) (Submodule.smul_mem _ (d : ℝ) c2)
      rwa [mulVec_sub, mulVec_smul, smul_sub, sub_add_sub_cancel, mulVec_mulVec, ← rat_det_mul, smul_smul, ← Rat.cast_mul] at this
  obtain ⟨c, c1, c2, -⟩ := k
  obtain rfl : 1 = c := smul_left_injective ℚ a0 ((one_smul _ _).trans ((f a (ad_self_zero a)).symm.trans c1))
  rw [Rat.cast_one, one_smul] at c2
  rw [← sub_add_sub_cancel _ x]
  exact add_mem c2 hx

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
