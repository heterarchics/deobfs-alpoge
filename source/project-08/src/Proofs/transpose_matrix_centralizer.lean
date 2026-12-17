module
public import Proofs.derivative_height_vanishing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Module Polynomial IntermediateField
open scoped Matrix

section section_name_24
variable {F : Type} [Field F] {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F)

private def transpose_matrix_from_c (l : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun a b => c l b a

private def span_of_transpose_matrices : Submodule F (Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
  Submodule.span F (Set.range (transpose_matrix_from_c c))

variable {c}

private theorem matrix_at_zero_is_identity (hunit : ∀ b a, c 0 b a = if b = a then 1 else 0) :
    transpose_matrix_from_c c 0 = 1 := by
  ext a b
  simp [transpose_matrix_from_c, hunit, Matrix.one_apply, eq_comm]

private theorem matrix_product_formula
    (h_final_property : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (l l' : Fin (m + 1)) : transpose_matrix_from_c c l * transpose_matrix_from_c c l' = ∑ d, c l l' d • transpose_matrix_from_c c d := by
  ext a b
  simp only [Matrix.mul_apply, transpose_matrix_from_c, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← h_final_property l l' b a]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

private theorem matrices_commute
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_final_property : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (l l' : Fin (m + 1)) : Commute (transpose_matrix_from_c c l) (transpose_matrix_from_c c l') := by
  unfold Commute SemiconjBy
  rw [matrix_product_formula h_final_property, matrix_product_formula h_final_property]
  exact Finset.sum_congr rfl fun d _ => by rw [hcomm]

private theorem trace_formula_heights_valuations_kahler
    (h_final_property : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (htrace : ∀ l, ∑ b, c l b b = if l = 0 then ((m + 1 : ℕ) : F) else 0)
    (l l' : Fin (m + 1)) :
    (transpose_matrix_from_c c l * transpose_matrix_from_c c l').trace = ((m + 1 : ℕ) : F) * c l l' 0 := by
  rw [matrix_product_formula h_final_property, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]
  have ht : ∀ d, (transpose_matrix_from_c c d).trace = if d = 0 then ((m + 1 : ℕ) : F) else 0 := fun d => by
    rw [← htrace d]; rfl
  simp only [ht, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem centralizer_closed_under_multiplication
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_final_property : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    {N : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hN : N ∈ span_of_transpose_matrices c) (l : Fin (m + 1)) :
    N * transpose_matrix_from_c c l ∈ span_of_transpose_matrices c ∧ Commute N (transpose_matrix_from_c c l) := by
  induction hN using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    refine ⟨?_, matrices_commute hcomm h_final_property d l⟩
    rw [matrix_product_formula h_final_property]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    exact ⟨by rw [add_mul]; exact Submodule.add_mem _ hx.1 hy.1, hx.2.add_left hy.2⟩
  | smul a x _ hx =>
    exact ⟨by rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx.1, hx.2.smul_left a⟩

private theorem polynomial_eval_in_centralizer
    (hunit : ∀ b a, c 0 b a = if b = a then 1 else 0)
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_final_property : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (l : Fin (m + 1)) (p : F[X]) : aeval (transpose_matrix_from_c c l) p ∈ span_of_transpose_matrices c := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, ← matrix_at_zero_is_identity hunit]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact (centralizer_closed_under_multiplication hcomm h_final_property h l).1

private theorem nilpotent_in_centralizer_is_zero [CharZero F]
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_final_property : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (htrace : ∀ l, ∑ b, c l b b = if l = 0 then ((m + 1 : ℕ) : F) else 0)
    (det_bound_divisibility : (Matrix.of fun l l' => c l l' 0).det ≠ 0)
    {N : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hN : N ∈ span_of_transpose_matrices c) (hnil : IsNilpotent N) :
    N = 0 := by
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hN
  have hu : u ᵥ* Matrix.of (fun l l' => c l l' 0) = 0 := by
    funext b
    have pred_trace : ((∑ a, u a • transpose_matrix_from_c c a) * transpose_matrix_from_c c b).trace = 0 := by
      have hcb := (centralizer_closed_under_multiplication hcomm h_final_property hN b).2
      exact (Matrix.isNilpotent_trace_of_isNilpotent
        (hcb.isNilpotent_mul_right hnil)).eq_zero
    rw [Finset.sum_mul, Matrix.trace_sum] at pred_trace
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_formula_heights_valuations_kahler h_final_property htrace] at pred_trace
    have hm : ((m + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have : ((m + 1 : ℕ) : F) * ∑ a, u a * c a b 0 = 0 := by
      rw [Finset.mul_sum, ← pred_trace]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    exact (mul_eq_zero.1 this).resolve_left hm
  rw [Matrix.eq_zero_of_vecMul_eq_zero det_bound_divisibility hu]
  simp

private theorem minpoly_is_squarefree [CharZero F]
    (hunit : ∀ b a, c 0 b a = if b = a then 1 else 0)
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_final_property : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (htrace : ∀ l, ∑ b, c l b b = if l = 0 then ((m + 1 : ℕ) : F) else 0)
    (det_bound_divisibility : (Matrix.of fun l l' => c l l' 0).det ≠ 0) (l : Fin (m + 1)) :
    Squarefree (minpoly F (transpose_matrix_from_c c l)) := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hint : IsIntegral F (transpose_matrix_from_c c l) := IsIntegral.of_finite F _
  have hN : aeval (transpose_matrix_from_c c l) (r * q) = 0 := by
    refine nilpotent_in_centralizer_is_zero hcomm h_final_property htrace det_bound_divisibility
      (polynomial_eval_in_centralizer hunit hcomm h_final_property l _) ⟨2, ?_⟩
    have : (r * q) ^ 2 = minpoly F (transpose_matrix_from_c c l) * q := by rw [hq]; ring
    rw [← map_pow, this, map_mul, minpoly.aeval, zero_mul]
  have hdvd := minpoly.dvd F _ hN
  have kernel_nonzero : r * q ≠ 0 := by
    intro h
    apply minpoly.ne_zero hint
    rw [hq, mul_assoc, h, mul_zero]
  rw [hq] at hdvd
  have : (r * q) * r ∣ (r * q) * 1 := by
    rw [mul_one]; convert hdvd using 1; ring
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left kernel_nonzero).1 this)

private theorem generalized_eigenvector_polynomial_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (x v : Fin n → F) (lam μ : F)
    (hx : x ᵥ* A = lam • x) (boolean_component_weight : v ᵥ* A = lam • v + μ • x) (p : F[X]) :
    x ᵥ* aeval A p = p.eval lam • x ∧
      v ᵥ* aeval A p = p.eval lam • v + (μ * p.derivative.eval lam) • x := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_smul,
      Matrix.vecMul_one, Matrix.vecMul_one, eval_C, derivative_C, eval_zero, mul_zero, zero_smul,
      add_zero]
    exact ⟨rfl, rfl⟩
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · rw [map_add, Matrix.vecMul_add, hp.1, hq.1, eval_add, add_smul]
    · rw [map_add, Matrix.vecMul_add, hp.2, hq.2, eval_add, derivative_add, eval_add]
      module
  | monomial n a h =>
    have e : C a * X ^ (n + 1) = C a * X ^ n * X := by ring
    rw [e]
    generalize C a * X ^ n = q at h ⊢
    rw [map_mul, aeval_X, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h.1, h.2]
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_vecMul, hx, smul_smul]
      simp only [eval_mul, eval_X]
    · rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, hx, boolean_component_weight, derivative_mul,
        derivative_X]
      simp only [eval_mul, eval_add, eval_X, eval_one]
      module

private theorem structure_constant_uniqueness [CharZero F]
    (hunit : ∀ b a, c 0 b a = if b = a then 1 else 0)
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_final_property : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (htrace : ∀ l, ∑ b, c l b b = if l = 0 then ((m + 1 : ℕ) : F) else 0)
    (det_bound_divisibility : (Matrix.of fun l l' => c l l' 0).det ≠ 0)
    (x v : Fin (m + 1) → F) (hx0 : x 0 = 1)
    (hx : ∀ l b, x l * x b = ∑ a, c l b a * x a)
    (boolean_component_weight : ∀ l b, v l * x b + x l * v b = ∑ a, c l b a * v a) : v = 0 := by
  funext l
  have h_extra_35 : x ᵥ* transpose_matrix_from_c c l = x l • x := by
    funext b
    simp only [Matrix.vecMul, dotProduct, transpose_matrix_from_c, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      hx l b]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have norm_bound_3 : v ᵥ* transpose_matrix_from_c c l = x l • v + v l • x := by
    funext b
    simp only [Matrix.vecMul, dotProduct, transpose_matrix_from_c, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [add_comm (x l * v b), boolean_component_weight l b]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  set μ := minpoly F (transpose_matrix_from_c c l)
  have hsep : μ.Separable :=
    PerfectField.separable_iff_squarefree.2 (minpoly_is_squarefree hunit hcomm h_final_property htrace det_bound_divisibility l)
  obtain ⟨h1, h2⟩ := generalized_eigenvector_polynomial_eval _ x v (x l) (v l) h_extra_35 norm_bound_3 μ
  rw [minpoly.aeval, Matrix.vecMul_zero] at h1 h2
  have bounded_integral_power_and_root : μ.eval (x l) = 0 := by
    simpa [hx0] using (congrFun h1 0).symm
  have homogeneous_poly_deriv_at_zero : μ.derivative.eval (x l) ≠ 0 := by
    have := hsep.aeval_derivative_ne_zero (x := x l) (by rwa [coe_aeval_eq_eval])
    rwa [coe_aeval_eq_eval] at this
  have h0 := congrFun h2 0
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bounded_integral_power_and_root, hx0, zero_mul,
    zero_add, mul_one] at h0
  simpa [homogeneous_poly_deriv_at_zero] using h0.symm

end section_name_24

section matrix_filtration_data
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem algebraMap_aeval_gen_commutes (𝓑 : witt_polynomial_data F K) (r : F[X]) :
    algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) r) = aeval 𝓑.t r := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private theorem adjoin_simple_gen_injective (𝓑 : witt_polynomial_data F K) :
    Function.Injective (aeval (AdjoinSimple.gen F 𝓑.t) : F[X] →ₐ[F] F⟮𝓑.t⟯) := by
  refine transcendental_iff_injective.1 ?_
  rw [← transcendental_algebraMap_iff (algebraMap F⟮𝓑.t⟯ K).injective,
    AdjoinSimple.algebraMap_gen]
  exact 𝓑.transcendental

private theorem omega_weighted_sum_injective (𝓑 : witt_polynomial_data F K) {p q : Fin (𝓑.m + 1) → F[X]}
    (h : ∑ a, aeval 𝓑.t (p a) * 𝓑.ω a = ∑ a, aeval 𝓑.t (q a) * 𝓑.ω a) : p = q := by
  have hsum : ∑ a, aeval (AdjoinSimple.gen F 𝓑.t) (p a - q a) • 𝓑.ω a = 0 := by
    simp only [Algebra.smul_def, algebraMap_aeval_gen_commutes, map_sub, sub_mul, Finset.sum_sub_distrib,
      h, sub_self]
  funext a
  have h0 := Fintype.linearIndependent_iff.1 𝓑.ω.linearIndependent _ hsum a
  exact sub_eq_zero.1 (adjoin_simple_gen_injective 𝓑 (h0.trans (map_zero _).symm))

private theorem table_zero_is_identity (𝓑 : witt_polynomial_data F K) (b a : Fin (𝓑.m + 1)) :
    𝓑.table 0 b a = if b = a then 1 else 0 := by
  refine congrFun (omega_weighted_sum_injective 𝓑 (q := fun a => if b = a then 1 else 0) ?_) a
  rw [← 𝓑.mul_eq, 𝓑.omega_zero_eq_one, one_mul]
  simp [apply_ite, ite_mul]

private theorem table_symmetry (𝓑 : witt_polynomial_data F K) (l l' a : Fin (𝓑.m + 1)) :
    𝓑.table l l' a = 𝓑.table l' l a :=
  congrFun (omega_weighted_sum_injective 𝓑 (by rw [← 𝓑.mul_eq, ← 𝓑.mul_eq, mul_comm])) a

private theorem table_associativity (𝓑 : witt_polynomial_data F K) (l l' b a : Fin (𝓑.m + 1)) :
    ∑ e, 𝓑.table l' b e * 𝓑.table l e a = ∑ d, 𝓑.table l l' d * 𝓑.table d b a := by
  have hL : 𝓑.ω l * (𝓑.ω l' * 𝓑.ω b) =
      ∑ a, aeval 𝓑.t (∑ e, 𝓑.table l' b e * 𝓑.table l e a) * 𝓑.ω a := by
    rw [𝓑.mul_eq l' b, Finset.mul_sum]
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_left_comm, 𝓑.mul_eq l e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hR : 𝓑.ω l * 𝓑.ω l' * 𝓑.ω b =
      ∑ a, aeval 𝓑.t (∑ d, 𝓑.table l l' d * 𝓑.table d b a) * 𝓑.ω a := by
    rw [𝓑.mul_eq l l', Finset.sum_mul]
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc, 𝓑.mul_eq d b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  exact congrFun (omega_weighted_sum_injective 𝓑 (hL.symm.trans ((mul_assoc _ _ _).symm.trans hR))) a

private theorem table_diagonal_sum_zero (𝓑 : witt_polynomial_data F K) {l : Fin (𝓑.m + 1)} (hl : l ≠ 0) :
    ∑ b, 𝓑.table l b b = 0 := by
  have h := 𝓑.trace_eq_aeval_minpoly l hl
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace] at h
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul] at h
  have h_divisibility_3 : ∀ b, 𝓑.ω.repr (𝓑.ω l * 𝓑.ω b) b =
      aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l b b) := by
    intro b
    have e : 𝓑.ω l * 𝓑.ω b =
        ∑ a, aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l b a) • 𝓑.ω a := by
      simp only [Algebra.smul_def, algebraMap_aeval_gen_commutes, 𝓑.mul_eq]
    rw [e, Basis.repr_sum_self]
  simp only [h_divisibility_3, ← map_sum] at h
  exact adjoin_simple_gen_injective 𝓑 (h.trans (map_zero _).symm)

end matrix_filtration_data

theorem dual_uniqueness_implies_basis_vanishing : main_hypothesis_implies_vanishing := by
  intro hV F K _ _ _ _ 𝓑 P₀ y g H O _ hO v boolean_component_weight
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have complex_sign_to_zmod2 : ∀ f (h : f ∈ O.1), valuation_apply_x O f = φ ⟨f, h⟩ := fun f h => (hφ ⟨f, h⟩).symm
  have hconst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have ht : 𝓑.t ∈ O.1 := (hO.2.2 𝓑.t (Or.inl rfl)).1
  have hω : ∀ l, 𝓑.ω l ∈ O.1 := fun l => (hO.2.2 _ (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))).1
  have hmul : ∀ f f', f ∈ O.1 → f' ∈ O.1 → valuation_apply_x O (f * f') = valuation_apply_x O f * valuation_apply_x O f' := by
    intro f f' hf hf'
    rw [complex_sign_to_zmod2 _ (mul_mem hf hf'), complex_sign_to_zmod2 _ hf, complex_sign_to_zmod2 _ hf', ← map_mul]
    rfl
  have bound_add_diophantine_approximation_bounds_7 : ∀ f f', f ∈ O.1 → f' ∈ O.1 → valuation_apply_x O (f + f') = valuation_apply_x O f + valuation_apply_x O f' := by
    intro f f' hf hf'
    rw [complex_sign_to_zmod2 _ (add_mem hf hf'), complex_sign_to_zmod2 _ hf, complex_sign_to_zmod2 _ hf', ← map_add]
    rfl
  have coefficients_realizable_as_mvpolynomials : ∀ p : F[X], aeval 𝓑.t p ∈ O.1 ∧ valuation_apply_x O (aeval 𝓑.t p) = p.eval (valuation_apply_x O 𝓑.t) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, eval_add, bound_add_diophantine_approximation_bounds_7 _ _ hp.1 hq.1, hp.2, hq.2]
      exact ⟨add_mem hp.1 hq.1, rfl⟩
    | monomial n a =>
      have house_pow_le_pow_house : ∀ k : ℕ, 𝓑.t ^ k ∈ O.1 ∧ valuation_apply_x O (𝓑.t ^ k) = valuation_apply_x O 𝓑.t ^ k := by
        intro k
        induction k with
        | zero =>
          refine ⟨by rw [pow_zero]; exact one_mem _, ?_⟩
          rw [pow_zero, pow_zero, ← map_one (algebraMap F K), hc]
        | succ k hk =>
          rw [pow_succ, pow_succ, hmul _ _ hk.1 ht, hk.2]
          exact ⟨mul_mem hk.1 ht, rfl⟩
      rw [aeval_monomial, eval_monomial, hmul _ _ (hconst a) (house_pow_le_pow_house n).1, hc, (house_pow_le_pow_house n).2]
      exact ⟨mul_mem (hconst a) (house_pow_le_pow_house n).1, rfl⟩
  have hsum : ∀ f : Fin (𝓑.m + 1) → K, (∀ a, f a ∈ O.1) →
      valuation_apply_x O (∑ a, f a) = ∑ a, valuation_apply_x O (f a) := by
    intro f hf
    rw [complex_sign_to_zmod2 _ (sum_mem fun a _ => hf a)]
    have e : (⟨∑ a, f a, sum_mem fun a _ => hf a⟩ : O.1) = ∑ a, ⟨f a, hf a⟩ :=
      Subtype.ext (by simp)
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun a _ => (complex_sign_to_zmod2 _ (hf a)).symm
  have hx : ∀ l b, valuation_apply_x O (𝓑.ω l) * valuation_apply_x O (𝓑.ω b) =
      ∑ a, (𝓑.table l b a).eval (valuation_apply_x O 𝓑.t) * valuation_apply_x O (𝓑.ω a) := by
    intro l b
    rw [← hmul _ _ (hω l) (hω b), 𝓑.mul_eq, hsum _ fun a => mul_mem (coefficients_realizable_as_mvpolynomials _).1 (hω a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmul _ _ (coefficients_realizable_as_mvpolynomials _).1 (hω a), (coefficients_realizable_as_mvpolynomials _).2]
  have hx0 : valuation_apply_x O (𝓑.ω 0) = 1 := by
    rw [𝓑.omega_zero_eq_one, ← map_one (algebraMap F K), hc]
  have det_bound_divisibility : (Matrix.of fun l l' => (𝓑.table l l' 0).eval (valuation_apply_x O 𝓑.t)).det ≠ 0 := by
    convert hO.2.1 using 1
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
  refine structure_constant_uniqueness (c := fun l l' a => (𝓑.table l l' a).eval (valuation_apply_x O 𝓑.t))
    (fun b a => ?_) (fun l l' a => ?_) (fun l l' b a => ?_) (fun l => ?_) det_bound_divisibility
    (fun l => valuation_apply_x O (𝓑.ω l)) v hx0 hx boolean_component_weight
  · rw [table_zero_is_identity]
    split_ifs <;> simp
  · simp only [table_symmetry 𝓑 l l' a]
  · simp only [← eval_mul, ← eval_finsetSum, table_associativity]
  · by_cases hl : l = 0
    · subst hl
      simp [table_zero_is_identity]
    · simp only [← eval_finsetSum, table_diagonal_sum_zero 𝓑 hl, eval_zero, hl, ite_false]

end valuation_height_bounds_4.heights_valuations_kahler
