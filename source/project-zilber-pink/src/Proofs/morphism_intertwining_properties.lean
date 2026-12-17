import Proofs.symplectic_intertwining
import Proofs.commuting_element_lifts
import Proofs.complexify_adjoin
import Proofs.commutator_complex_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
open Matrix matrix_quadratic_form_bounds matroid_structure_entropy_decomposition_determinant_4 NormedSpace
open W (integrality_conditions_main over_morphism_component_properties height_growth_structure symplectic_structure Pair denominators_bounded_by)
open matrix_determinant_diophantine_approximation (transformed_trace_formula data_structure_height_bounds_and_theta_series_approximation evaluation_norm_bound admissible_automorphism transfer_structure_embedding_tower_proportionality threshold_count)
open matrix_determinant_diophantine_approximation.A
variable {D : data_bundle_almost_complex_lattice_automorphic} {m g g' X Y : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a e' : sq_matrix m ℚ} {z A : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {h : sq_matrix D.n ℝ} {x y v : vec_2 D.n ℝ} {q : ℚ} {i : Fin 2} {l α : sq_matrix D.n ℚ}
theorem cast_preserves_multiplication {n : ℕ} (b c : sq_matrix n ℚ) : over_morphism_component_properties (b * c) = over_morphism_component_properties b * over_morphism_component_properties c := map_mul rat_matrix_to_real_matrix b c
theorem cast_preserves_trace (b : sq_matrix m ℚ) : (over_morphism_component_properties b).trace = b.trace := (AddMonoidHom.map_trace (Rat.castHom ℝ) b).symm
theorem adjoint_pair_integral_symplectic_embedding.r {b b' : sq_matrix m ℚ} (j : adjoint_pair_integral_symplectic_embedding ψ b b') : adjoint_pair_integral_symplectic_embedding (over_morphism_component_properties ψ) (over_morphism_component_properties b) (over_morphism_component_properties b') := (cast_preserves_multiplication bᵀ ψ).symm.trans ((congrArg over_morphism_component_properties j).trans (cast_preserves_multiplication _ _))
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem commute_under_fixed_vector (f : integrality_conditions_main (t i) v = v) : Commute (linear_map_from_basis ρ v) (over_morphism_component_properties (e i)) := by
  have := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulRight ℝ (over_morphism_component_properties (e i)) ∘ₗ continuous_linear_map_pi_proj ρ ∘ₗ (over_morphism_component_properties (1 + t i)).mulVecLin)
    (f₂ := LinearMap.mulLeft ℝ (over_morphism_component_properties (e i)) ∘ₗ continuous_linear_map_pi_proj ρ ∘ₗ (over_morphism_component_properties (1 + t i)).mulVecLin) fun k => by
      have u : Pi.basisFun ℝ _ k = int_to_rat_coe (Pi.single k 1) := funext fun j => by by_cases c : j = k <;> simp [int_to_rat_coe, c]
      have := congrArg over_morphism_component_properties (((p.inv i).2.2.2.2.2.2 ((1 + t i) *ᵥ Pi.single k 1)).1 (by
        rw [mulVec_mulVec, mul_add, mul_one, (p.inv i).2.1, add_comm]))
      rwa [cast_preserves_multiplication, cast_preserves_multiplication, representation_map_on_linear_combination, ← scalar_map_commutes_with_vector_mul, ← u] at this) ((2 : ℝ)⁻¹ • v)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, rational_to_real_embedding_preserves (1 + _), map_add,
    map_one, mulVec_smul, add_mulVec, one_mulVec, show rat_matrix_to_real_matrix (t i) *ᵥ v = v from f, ← two_smul ℝ v, inv_smul_smul₀ two_ne_zero] at this
theorem negation_relation_preserved (v) : adjoint_pair_integral_symplectic_embedding (over_morphism_component_properties ψ) (linear_map_from_basis ρ v) (-linear_map_from_basis ρ v) := (anti_schur_for_representation p v).trans (mul_neg _ _).symm
theorem negation_relation_preserved_z (v) : adjoint_pair_integral_symplectic_embedding (over_morphism_component_properties ψ) (shifted_vector_descent_approximation_framework ρ z v) (-shifted_vector_descent_approximation_framework ρ z v) := by
  rw [adjoint_pair_integral_symplectic_embedding, shifted_vector_descent_approximation_framework, transpose_add, transpose_smul, add_mul, smul_mul_assoc, anti_schur_for_representation p, isometry_neg_iff.2 p.cm.2.2.2.2.1]; simp [mul_add, add_comm]
omit p in
theorem intertwining_extension {x'} (u : A * shifted_vector_descent_approximation_framework ρ z x = shifted_vector_descent_approximation_framework ρ z x' * A) : A * rotated_exponential ρ z x = rotated_exponential ρ z x' * A := by
  have : A * (Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z x = (Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z x' * A := by rw [mul_smul_comm, u, smul_mul_assoc]
  open scoped Matrix.Norms.Operator in exact SemiconjBy.exp_right this
theorem idempotent_properties (u : structure_morphism_data ρ ψ a h (e i) e') : e' * e' = e' ∧ adjoint_pair_integral_symplectic_embedding ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := lift_inv_x p u
  obtain ⟨-, -, -, bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := p.inv i
  have k : over_morphism_component_properties e' = matrix_conjugate i_two_ge_one (over_morphism_component_properties (e i)) := by rw [← mul_one (over_morphism_component_properties e'), ← inv_gamma_mul_eq_one, ← mul_assoc, w]; rfl
  have j : adjoint_pair_integral_symplectic_embedding (over_morphism_component_properties ψ) A A⁻¹ := by rw [adjoint_pair_integral_symplectic_embedding, ← mul_one (_ * _), ← inv_gamma_mul_eq_one, ← mul_assoc, u.1]
  have j' : adjoint_pair_integral_symplectic_embedding (over_morphism_component_properties ψ) A⁻¹ A := by rw [adjoint_pair_integral_symplectic_embedding, ← congrArg (A⁻¹ᵀ * ·) u.1, ← mul_assoc, ← mul_assoc, ← transpose_mul, inv_gamma_mul_eq_one, transpose_one, one_mul]
  have d : e' * e' = e' := matrix_rat_to_real_injective_commuting_element_lifts ((cast_preserves_multiplication _ _).trans (by rw [k, ← map_mul, ← cast_preserves_multiplication, bound_iterated, ← k]; rfl))
  have c : over_morphism_component_properties a = matrix_conjugate i_two_ge_one (over_morphism_component_properties a) := show over_morphism_component_properties a = A * over_morphism_component_properties a * A⁻¹ by rw [u.2.1, mul_assoc, inv_gamma_mul_eq_one, mul_one]
  refine ⟨d, matrix_rat_to_real_injective_commuting_element_lifts ((cast_preserves_multiplication _ _).trans (.trans ?_ (cast_preserves_multiplication _ _).symm)), matrix_rat_to_real_injective_commuting_element_lifts ((cast_preserves_multiplication _ _).trans (.trans ?_ (cast_preserves_multiplication _ _).symm)),
    Nat.cast_injective (R := ℚ) (Rat.cast_injective (α := ℝ) ?_)⟩
  · have := (j.mul (adjoint_pair_integral_symplectic_embedding.r k_leq_R_bound)).mul j'
    rw [← mul_assoc] at this
    exact (congrArg (fun E => adjoint_pair_integral_symplectic_embedding (over_morphism_component_properties ψ) E E) k).mpr this
  · rw [k, c, ← map_mul, ← map_mul, ← cast_preserves_multiplication, card_le_two_pow_T, cast_preserves_multiplication]
  · rw [← idempotent_trace_equals_rank_symplectic_intertwining d, ← idempotent_trace_equals_rank_symplectic_intertwining bound_iterated, ← cast_preserves_trace, ← cast_preserves_trace, k]
    exact (trace_mul_cycle A _ A⁻¹).trans (by rw [i_two_ge_one, one_mul])
omit p in
theorem make_tuple (hh : h ∈ height_growth_structure D) (c : over_morphism_component_properties l * h = h * over_morphism_component_properties (t i)) (f : integrality_conditions_main l v = v) : ∃ w, h *ᵥ w = v ∧ integrality_conditions_main (t i) w = w :=
  have I := is_conj_transpose_inverse (implies_central_idempotent_decomposition hh)
  ⟨_, I.symm.b_matrix_equality_from_gamma v, by rw [← I.b_matrix_equality_from_gamma (integrality_conditions_main _ _), integrality_conditions_main, mulVec_mulVec _ h]; exact congrArg _ (by rw [← over_morphism_component_properties, ← c, ← mulVec_mulVec, I.symm.b_matrix_equality_from_gamma]; exact f)⟩
theorem trace_commutator_entry (hh : h ∈ height_growth_structure D) (c : over_morphism_component_properties l * h = h * over_morphism_component_properties (t i)) (u : structure_morphism_data ρ ψ a h (e i) e') (f : integrality_conditions_main l v = v) : Commute (linear_map_from_basis ρ v) (over_morphism_component_properties e') := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨v, rfl, f'⟩ := make_tuple hh c f
  exact (IsUnit.of_mul_eq_one _ (lift_inv_x p u).2.1).mul_right_cancel (by
    rw [mul_assoc, w, ← mul_assoc, ← u.2.2, mul_assoc, (commute_under_fixed_vector p f').eq, mul_assoc, ← u.2.2, ← mul_assoc, ← mul_assoc, w])
end
variable (ρ ψ a z y e q i l e') in
structure OpSubgroupStructure : Prop where
  id : e' * e' = e' ∧ adjoint_pair_integral_symplectic_embedding ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank
  mapped_G_satisfies_condition : ∀ v, integrality_conditions_main l v = v → Commute (linear_map_from_basis ρ v) (over_morphism_component_properties e')
  ne : (symplectic_structure D (over_morphism_component_properties l)).Nonempty
  mv : ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), (∃ h ∈ height_growth_structure D, h *ᵥ y = x ∧ structure_morphism_data ρ ψ a h (e i) e') ∧ shifted_vector_descent_approximation_framework ρ z x ^ 2 * over_morphism_component_properties e' = -over_morphism_component_properties e' ∧
    Commute (over_morphism_component_properties e') (shifted_vector_descent_approximation_framework ρ z x) ∧ over_morphism_component_properties ψ * rotated_exponential ρ z x * over_morphism_component_properties e' = over_morphism_component_properties ψ * shifted_vector_descent_approximation_framework ρ z x * over_morphism_component_properties e' ∧
    ∀ v ∈ D.pp x, integrality_conditions_main l v = v → (linear_map_from_basis ρ v ^ 2 * over_morphism_component_properties e').trace = q * evaluation_norm_bound D x v
variable (R : lie_algebra_data ρ ψ a z y t e X q)
include R
theorem embed_to_r_vector (hx : x ∈ D.X) : (over_morphism_component_properties ψ * rotated_exponential ρ z x).PosDef := relation_transfer_on_X R.pair.1 R.cut.2.1 R.pair.2.2 hx
theorem val_in_ring_of_int (hx : x ∈ D.X) : adjoint_pair_integral_symplectic_embedding (over_morphism_component_properties ψ * rotated_exponential ρ z x) (over_morphism_component_properties a) (-over_morphism_component_properties a) := by
  rw [adjoint_pair_integral_symplectic_embedding, ← mul_assoc, anti_schur_for_a R.pair.1, mul_neg, neg_mul, mul_assoc, mul_assoc, (commute_with_rotated_exponential R.pair.1 (.refl _) (commute_representation_with_a R.pair.1 x).symm).eq]
theorem tower_10_pow_100 (n : admissible_automorphism D Y α) (c : l * α = α * t i) (r : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (over_morphism_component_properties l)) (u : structure_morphism_data ρ ψ a (over_morphism_component_properties α) (e i) e') : OpSubgroupStructure ρ ψ a e' z e y q i l := by
  have p := R.pair.1
  replace c := (cast_preserves_multiplication _ _).symm.trans ((congrArg over_morphism_component_properties c).trans (cast_preserves_multiplication _ _))
  have cm := fun v => trace_commutator_entry (v := v) p n.2.1 c u
  have x0 : over_morphism_component_properties α *ᵥ y ∈ symplectic_structure D (over_morphism_component_properties l) := ⟨(implies_central_idempotent_decomposition n.2.1).2 y R.cut.2.1, by
    rw [mulVec_mulVec, c, ← mulVec_mulVec]; exact congrArg _ (R.cut.2.2.2 i)⟩
  refine ⟨idempotent_properties p u, cm, ⟨_, x0⟩, fun x hx => ?_⟩
  obtain ⟨v, -, rfl, f⟩ := exists_g_properties x0.1 hx.1
  replace f := f _ r hx.2 x0.2
  have idempotent_commutes_with_a : Commute (over_morphism_component_properties e') (over_morphism_component_properties a) := (cast_preserves_multiplication _ _).symm.trans ((congrArg over_morphism_component_properties (idempotent_properties p u).2.2.1.symm).trans (cast_preserves_multiplication _ _))
  obtain ⟨A, u, w⟩ := u
  have u' := lift_mul_reflection_lift_homomorphism (lift_of_exponential p v) u
  have w' : over_morphism_component_properties e' * (exp (linear_map_from_basis ρ v) * A) = exp (linear_map_from_basis ρ v) * A * over_morphism_component_properties (e i) := by
    rw [← mul_assoc, ← (cm v f).exp_left.eq, mul_assoc, w, mul_assoc]
  have c' : over_morphism_component_properties l * (exp (ad D.L ℝ v) * over_morphism_component_properties α) = exp (ad D.L ℝ v) * over_morphism_component_properties α * over_morphism_component_properties (t i) := by
    rw [← mul_assoc, (Commute.exp_right (show Commute (over_morphism_component_properties l) _ from (r.1.2 v).trans (by rw [f]))).eq, mul_assoc, c, mul_assoc]
  have hh := subgroup_closed_under_mul (exp_ad_mem v) n.2.1
  rw [mulVec_mulVec] at hx ⊢
  generalize exp (linear_map_from_basis ρ v) * A = A at u' w'
  generalize exp (ad D.L ℝ v) * over_morphism_component_properties α = h at u' c' hh hx
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := lift_inv_x p u'
  have two : shifted_vector_descent_approximation_framework ρ z (h *ᵥ y) ^ 2 * over_morphism_component_properties e' = -over_morphism_component_properties e' := (IsUnit.of_mul_eq_one _ inv_gamma_mul_eq_one).mul_right_cancel (by
    rw [mul_assoc, neg_mul, w', ← mul_assoc, ← (SemiconjBy.pow_right (lift_intertwines_action p u' y) 2).eq, mul_assoc, ← mul_neg]
    exact congrArg _ (p.two i y R.cut.2.1 (R.cut.2.2.2 i)).1)
  refine ⟨⟨h, hh, rfl, A, u', w'⟩, two, commute_with_z_from_a_and_rho p idempotent_commutes_with_a (cm _ hx.2).symm, ?_, fun v predicate_from_base_condition f => ?_⟩
  · rw [mul_assoc, mul_assoc, ← congrArg (rotated_exponential ρ z _ * ·) (LT.A.is_mvpolynomial_family.exp_neg_pi_half_j_mul_jE_eq_E ((mul_assoc _ _ _).symm.trans (sq (shifted_vector_descent_approximation_framework ρ z _) ▸ two))),
      ← mul_assoc (rotated_exponential ρ z _), L.exp_delta_mul_exp_neg_delta, one_mul]
  obtain ⟨v, rfl, f'⟩ := make_tuple hh c' f
  have I := is_conj_transpose_inverse (implies_central_idempotent_decomposition hh)
  obtain ⟨s, b⟩ := predicate_from_base_condition
  rw [show evaluation_norm_bound D _ _ = evaluation_norm_bound D y v from I.evaluation_norm_bound y v, ← R.main_result_step_one.2.1 i v ⟨h⁻¹ *ᵥ s, by
    rw [← I.b_matrix_equality_from_gamma v, ← b, mulVecLin_apply, mulVecLin_apply, I.ad, ← mulVec_mulVec, ← mulVec_mulVec, I.b_matrix_equality_from_gamma]⟩ f', ← mul_one (_ * over_morphism_component_properties e'), ← inv_gamma_mul_eq_one,
    ← mul_assoc, mul_assoc _ _ A, w', ← mul_assoc, ← (SemiconjBy.pow_right (u'.2.2 v) 2).eq, mul_assoc A, trace_mul_cycle, i_two_ge_one, one_mul]
theorem z_in_odd_power_span : z ∈ Submodule.span ℝ {b | ∃ k ≤ m, Odd k ∧ b = over_morphism_component_properties a ^ k} := by
  have p := R.pair.1
  obtain ⟨P, k⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ (over_morphism_component_properties a)).le p.cm.2.2.2.2.2.1
  replace k : z = _ := k.symm.trans ((aeval_eq_aeval_mod_charpoly _ P).trans (Polynomial.aeval_eq_sum_range' (n := m + 1)
    (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le P (charpoly_monic _)).trans_eq (by simp))) _))
  generalize P %ₘ (over_morphism_component_properties a).charpoly = P at k
  have j : -z = ∑ k ∈ Finset.range (m + 1), P.coeff k • (-over_morphism_component_properties a) ^ k := (psi_is_unit p).mul_left_cancel (by
    rw [← isometry_neg_iff.2 p.cm.2.2.2.2.1, k, transpose_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, adjoint_pair_integral_symplectic_embedding.pow ((anti_schur_for_a p).trans (mul_neg _ _).symm) k])
  rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℝ), two_smul, ← sub_neg_eq_add, j, k, ← Finset.sum_sub_distrib]
  refine sum_mem fun k b => ?_
  rcases k.even_or_odd with o | o <;> rw [o.neg_pow]
  · rw [sub_self]; exact zero_mem _
  · have := Submodule.subset_span (R := ℝ) (s := {b | ∃ k ≤ m, Odd k ∧ b = over_morphism_component_properties a ^ k}) ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 b), o, rfl⟩
    exact sub_mem (Submodule.smul_mem _ _ this) (Submodule.smul_mem _ _ (neg_mem this))
theorem trace_bound_odd_powers (V : OpSubgroupStructure ρ ψ a e' z e y q i l) {k : ℕ} (b : k ≤ m) : ((-a) ^ k * a ^ k * e').trace ≤ (X + 2) ^ (2 * (m * (1 + m) + m)) := by
  have p := R.pair.1
  obtain ⟨x, hx⟩ := V.ne
  have j : adjoint_pair_integral_symplectic_embedding (over_morphism_component_properties ψ) (over_morphism_component_properties a) (-over_morphism_component_properties a) := (anti_schur_for_a p).trans (mul_neg _ _).symm
  have w := commute_with_rotated_exponential p (.refl _) (commute_representation_with_a p x).symm
  obtain ⟨P, P', o, Q⟩ := posdef_cholesky_decomposition_commuting_element_lifts (embed_to_r_vector R hx.1)
  have span_of_pair : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have j' : adjoint_pair_integral_symplectic_embedding (Pᵀ * P) (over_morphism_component_properties a) (-over_morphism_component_properties a) := Q ▸ val_in_ring_of_int R hx.1
  have bound_iterated := trace_bound_frobenius o j' (by linarith) (T := X + 2) (by
    have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
    rw [neg_mul, trace_neg, ← cast_preserves_multiplication, cast_preserves_trace]
    push_cast at this
    nlinarith [X.cast_nonneg (α := ℝ)])
  have k_leq_R_bound : ∀ k, shift_le_out (X + 2) (k * (1 + m)) (matrix_conjugate (mul_eq_one_comm.1 o) (over_morphism_component_properties a ^ k)) := fun k => by
    induction k with
    | zero => exact fun a b => by rw [pow_zero, map_one, one_apply]; split_ifs <;> simp
    | succ k ih => rw [pow_succ, map_mul, add_mul, one_mul, ← add_assoc]; exact ih.mul span_of_pair bound_iterated
  have := (index_var (embed_to_r_vector R hx.1) (embed_to_r_vector R hx.1) (w.pow_left k).eq (j.pow k) ((cast_preserves_multiplication _ _).symm.trans (congrArg over_morphism_component_properties V.id.1)) V.id.2.1.r
    ((V.mv x hx).2.2.1.smul_right _).exp_right).trans ((trace_exponential_bound o (j'.pow k) span_of_pair (k_leq_R_bound k)).trans (computable_pred_nat_le_computable_function_closure_5 span_of_pair (b := 2 * (m * (1 + m) + m)) (by nlinarith)))
  rw [rational_to_real_embedding_preserves a, rational_to_real_embedding_preserves e', ← map_neg, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← rational_to_real_embedding_preserves, cast_preserves_trace] at this
  exact_mod_cast this

end almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
