import Proofs.span_submodule_heights
import Proofs.homogeneous_monomial_decomposition
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.integral_dependence_height_bounds
open MvPolynomial Matrix Filter
variable {ι σ T : Type} [Fintype ι]

theorem sub_2 (A : (ι → Q) →ₗ[Q] σ → Q) : ∃ S : MvPolynomial σ Q →ₐ[Q] MvPolynomial ι Q, (∀ P v, eval v (S P) = eval (A v) P) ∧ ∀ P n, P.IsHomogeneous n → (S P).IsHomogeneous n := by
  classical
  refine ⟨bind₁ fun j => ∑ i, C (A (fun k => if i = k then 1 else 0) j) * X i, fun P v => ?_, fun P n h => ?_⟩
  · refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (_root_.funext fun j => ?_))
    rw [A.pi_apply_eq_sum_univ v]
    simp [Finset.sum_apply, mul_comm]
  · have := h.aeval (fun j => ∑ i, (C (A (fun k => if i = k then 1 else 0) j) * X i : MvPolynomial ι Q)) fun j => IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X _ _).C_mul _
    rwa [one_mul] at this
theorem G_composition (ε : ι ≃ σ) {e : ℕ} (p : tangent_space_structure e ι) : ∃ P : MvPolynomial σ Q, P.IsHomogeneous e ∧ ∀ y, aeval (y ∘ ε.symm) P = p ⬝ᵥ product_powers e y := by
  obtain ⟨P, a, b⟩ := main_arithmetic_geometry_results.mv_to_poly_equiv (main_arithmetic_geometry_results.zero_constant_coeff_in_span_vars Q ε) (main_arithmetic_geometry_results.monomial_product_is_homogeneous ε) p fun a => ⟨p a, rfl⟩
  exact ⟨P, a, fun y => (b _).trans (congrArg (p ⬝ᵥ ·) (_root_.funext fun w => main_arithmetic_geometry_results.monomial_product_aeval ε w y))⟩
omit [Fintype ι] in
theorem scalar_compat (e : ℕ) (c : Q) (y : ι → Q) : product_powers e (c • y) = c ^ e • product_powers e y := by
  ext w
  simp [product_powers, Finset.prod_mul_distrib]
theorem replace_form (hk : tensor_extension_with_matrix_compatibility) [Fintype σ] (ε : σ ≃ ι) (v : ι → Q) : ht (v ∘ ε) = ht v :=
  le_antisymm ((hk ι σ v _).2.2.2.2.2.1 fun j => .inr ⟨ε j, 1, .one, (one_mul _).symm⟩) ((hk σ ι _ v).2.2.2.2.2.1 fun j => .inr ⟨ε.symm j, 1, .one, by simp⟩)
theorem linear_map_preserves_reduction (hk : tensor_extension_with_matrix_compatibility) [Fintype σ] (A : (ι → Q) →ₗ[Q] σ → Q) : ∃ C, ∀ v, ht (A v) ≤ ht v + C := by
  classical
  refine ⟨ht (fun p : σ × ι => LinearMap.toMatrix' A p.1 p.2) + Real.log (Fintype.card ι), fun v => ?_⟩
  have := (hk ι σ v 0).2.2.2.2.2.2.2 (LinearMap.toMatrix' A)
  rw [LinearMap.toMatrix'_mulVec] at this
  linarith

variable [Fintype σ] (A : (ι → Q) ≃ₗ[Q] σ → Q) {x : T → ι → Q}
theorem map_aeval_2 (h : hermitian_complex_structure x) : hermitian_complex_structure (A ∘ x) := by
  obtain ⟨S, s1, s2⟩ := sub_2 A.toLinearMap
  obtain ⟨S', t1, t2⟩ := sub_2 A.symm.toLinearMap
  have v : ∀ P, divisibility_at_point (A ∘ x) P ↔ divisibility_at_point x (S P) := fun P => forall₂_congr fun a c => by rw [s1, map_smul]; rfl
  refine ⟨fun P P' o => ?_, fun P o o' => MvPolynomial.funext fun z => ?_, fun P P' n c one_le_I1 one_le_two_pow_nat one_le_Co_choice_cardinality_bounds_2 => ?_⟩
  · simp only [v, map_mul] at o ⊢
    exact h.join_adjoin_refinement _ _ o
  · have := s1 P (A.symm z)
    rw [h.lin _ ((v P).1 o) (s2 _ _ o'), map_zero] at this
    rw [map_zero, this]
    exact congrArg (eval · P) (A.apply_symm_apply z).symm
  · simp only [v, map_add, map_pow, map_sum, map_mul] at one_le_I1 one_le_Co_choice_cardinality_bounds_2
    obtain ⟨L, a, b⟩ := h.nilpotent_ideal_membership _ _ n (fun i => S (c i)) one_le_I1 (fun i => s2 _ _ (one_le_two_pow_nat i)) one_le_Co_choice_cardinality_bounds_2
    refine ⟨S' L, t2 _ _ a, (v _).2 fun z c => ?_⟩
    have e : eval (c • x z) (S (S' L)) = eval (c • x z) L := (s1 _ _).trans ((t1 _ _).trans (congrArg (eval · L) (A.symm_apply_apply _)))
    have := b z c
    simp only [map_sub, map_mul, e] at this ⊢
    exact this
theorem step_indicator_diff_orthogonal_pair_lattice_steps {β : ℕ} (h : main_sieve_estimate β x) (o : T) (z : σ → Q) (hz : ∀ P, divisibility_at_point (A ∘ x) P → P.IsHomogeneous β → eval z P = 0) : ∃ a, ∃ c : Q, z = c • A (x a) := by
  by_cases z0 : z = 0
  · exact ⟨o, 0, z0.trans (zero_smul _ _).symm⟩
  obtain ⟨S, s1, s2⟩ := sub_2 A.symm.toLinearMap
  obtain ⟨a, c, -, e⟩ := h (A.symm z) (A.symm.map_ne_zero_iff.2 z0) fun p hp => by
    obtain ⟨P, a, b⟩ := G_composition (.refl ι) p
    refine (b _).symm.trans ((s1 P z).symm.trans (hz _ (fun t c => (s1 _ _).trans ((b _).trans ?_)) (s2 _ _ a)))
    rw [map_smul, scalar_compat, dotProduct_smul]
    exact smul_eq_zero_of_right _ ((congrArg (p ⬝ᵥ product_powers β ·) (A.symm_apply_apply _)).trans (hp t))
  exact ⟨a, c, by rw [← map_smul, ← e, A.apply_symm_apply]⟩
omit [Fintype σ] in
theorem den (ne : ∀ a, x a ≠ 0) {G e : ℕ} {S : Set T} (h : ∀ b, b ∈ orthogonal_complement_set G x S) {H : MvPolynomial σ Q} (he : e ≤ G) (hH : H.IsHomogeneous e) (v : ∀ a ∈ S, eval (A (x a)) H = 0) (b : T) :
    eval (A (x b)) H = 0 := by
  obtain ⟨W, s1, s2⟩ := sub_2 A.toLinearMap
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne b)
  have : Nonempty ι := ⟨i⟩
  have ho := (s2 _ _ hH).mul (isHomogeneous_X_pow i (G - e))
  rw [Nat.add_sub_cancel' he] at ho
  obtain ⟨p, -, hp⟩ := main_arithmetic_geometry_results.homogeneous_polynomial_coefficient_decomposition_monomial_homogeneous_equiv Q (.refl ι) ho
  have k : ∀ a, p ⬝ᵥ product_powers G (x a) = eval (A (x a)) H * x a i ^ (G - e) := fun a => (hp (x a)).symm.trans (by
    show eval (x a) _ = _
    rw [map_mul, s1, map_pow, eval_X]
    rfl)
  exact (mul_eq_zero.1 ((k b).symm.trans (h b p fun a o => by rw [k, v a o, zero_mul]))).resolve_right (pow_ne_zero _ hi)

variable [AddCommGroup T]
omit [Fintype σ] in
theorem lifted_data (ε : ι ≃ σ) {y : T → ι → Q} {k : irreducible_bounded_degree} {F : Matrix ι (Fin 4 → ι) Q} (char_zero_reduction_valuation : ∀ i, closure_under_ops_analytic_closure_operations k (F i)) (hF : ∀ a, sieve_parameter_conditions (F *ᵥ product_powers 4 (y a)) (y (2 • a))) :
    ∃ F' : σ → MvPolynomial σ Q, (∀ j, (F' j).IsHomogeneous 4) ∧ (∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, (fun j => aeval (c • y a ∘ ε.symm) (F' j)) = (c ^ 4 * c') • y (2 • a) ∘ ε.symm) ∧
      ∀ z, closure_under_ops_analytic_closure_operations k z → closure_under_ops_analytic_closure_operations k fun j => aeval z (F' j) := by
  choose F' h1 h2 using fun j => G_composition ε (F (ε.symm j))
  refine ⟨F', h1, fun a => (hF a).imp fun c' o => ⟨o.1, fun c => _root_.funext fun j => (h2 j (c • y a)).trans ?_⟩, fun z hz j => ?_⟩
  · rw [scalar_compat, dotProduct_smul, mul_smul]
    exact congrArg (c ^ 4 • ·) (congrFun o.2 (ε.symm j))
  · have := h2 j (z ∘ ε)
    rw [Function.comp_assoc, ε.self_comp_symm, Function.comp_id] at this
    show aeval z (F' j) ∈ k
    rw [this]
    exact sum_mem fun w _ => mul_mem (char_zero_reduction_valuation _ w) (prod_mem fun s _ => hz _)

theorem fin_prod_equiv_pair (hk : tensor_extension_with_matrix_compatibility) (ql : frobenius_degree_bound) (near_quadratic_approximation_theorem : gowers_sphere_energy_bounds (ht ∘ x)) {U : ℝ} (up : ∀ a, ht (x a) ≤ quadratic_limit_function (ht ∘ x) a + U) {f : (σ → Q) → σ → Q}
    (hf : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, f (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a))) (a : T) {c : Q} (c0 : c ≠ 0) (l : ℕ) (ω : ℝ) :
    (∃ C : ℝ, ∀ n, l * ht (f^[n] (c • A (x a))) ≤ ω * (4 : ℕ) ^ n + C) ↔ l * quadratic_limit_function (ht ∘ x) a ≤ ω := by
  have it : ∀ n, sieve_parameter_conditions (f^[n] (c • A (x a))) (A (x (2 ^ n • a))) := fun n => by
    induction n with
    | zero => exact ⟨c, c0, by simp⟩
    | succ n ih =>
      obtain ⟨d, d0, e⟩ := ih
      obtain ⟨c', c1, e'⟩ := hf (2 ^ n • a)
      exact ⟨_, mul_ne_zero (pow_ne_zero 4 d0) c1, by rw [Function.iterate_succ_apply', e, e', pow_succ' 2 n, mul_smul 2]⟩
  have e : ∀ n, ht (f^[n] (c • A (x a))) = ht (A (x (2 ^ n • a))) := fun n => (hk σ σ _ 0).2.1 _ (it n)
  obtain ⟨C, hC⟩ := linear_map_preserves_reduction hk A.toLinearMap
  obtain ⟨C', hC'⟩ := linear_map_preserves_reduction hk A.symm.toLinearMap
  have integral_operator_analytic : (0 : ℝ) ≤ l := l.cast_nonneg
  have p : ∀ n : ℕ, ((2 ^ n : ℕ) : ℝ) ^ 2 = ((4 : ℕ) : ℝ) ^ n := fun n => by
    rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [e]
  refine ⟨fun ⟨B, h⟩ => ?_, fun h => ⟨l * (U + C), fun n => ?_⟩⟩
  · have t := (tendsto_const_nhds (x := B + l * C')).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < (4 : ℕ) by norm_num))
    refine (le_of_tendsto_of_tendsto' (((near_quadratic_approximation_theorem.1 a).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul (l : ℝ)) (t.const_add ω) fun n => ?_).trans_eq (add_zero ω)
    have u : ht (x (2 ^ n • a)) ≤ ht (A (x (2 ^ n • a))) + C' := (congrArg ht (A.symm_apply_apply _)).symm.trans_le (hC' _)
    show l * (ht (x (2 ^ n • a)) / ((2 ^ n : ℕ) : ℝ) ^ 2) ≤ _
    rw [p, ← mul_div_assoc, add_div' _ _ _ (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith [h n, mul_le_mul_of_nonneg_left u integral_operator_analytic]) (by positivity)
  · have q := (ql T _ near_quadratic_approximation_theorem.2).1 (2 ^ n : ℕ) a
    rw [natCast_zsmul, Int.cast_natCast, p] at q
    have u : ht (A (x (2 ^ n • a))) ≤ ((4 : ℕ) : ℝ) ^ n * quadratic_limit_function (ht ∘ x) a + U + C := (hC _).trans (add_le_add ((up _).trans_eq (by rw [q])) le_rfl)
    linarith [mul_le_mul_of_nonneg_left u integral_operator_analytic, mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ ((4 : ℕ) : ℝ) ^ n by positivity)]

omit [AddCommGroup T] in
theorem lift_2 (hk : tensor_extension_with_matrix_compatibility) [DecidableEq σ] (ε : ι ≃ σ) {u : Matrix σ σ Q} (h : u.det ≠ 0) : ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q, ∀ v (c : Q), c ≠ 0 → ht (g' v) = ht (u *ᵥ (c • A v)) :=
  ⟨A.trans ((Matrix.toLinearEquiv' u (invertibleOfIsUnitDet u h.isUnit)).trans (LinearEquiv.funCongrLeft Q Q ε)), fun v c c0 =>
    (replace_form hk ε (u *ᵥ A v)).trans ((hk σ σ _ 0).2.1 _ ⟨c, c0, mulVec_smul _ _ _⟩).symm⟩
theorem one_2 (K : Type) [Field K] [NumberField K] {ω : ℝ} (h : Module.finrank ℚ K + Real.log |(NumberField.discr K : ℝ)| ≤ ω) : 1 ≤ ω := by
  have a : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have b : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  linarith

end theta_abelian_variety_heights.P.integral_dependence_height_bounds
