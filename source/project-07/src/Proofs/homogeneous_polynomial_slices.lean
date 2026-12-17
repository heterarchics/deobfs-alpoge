module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial
open scoped Polynomial

namespace uniform_bound_hasse_derivatives

def bounded_degree_support (D : ℕ) (G : lie_adjoint_and_bilinear_forms) : Prop := ∀ m ∈ G.support, m 0 + m 1 ≤ D

def homogeneous_slice (n : ℕ) (G : lie_adjoint_and_bilinear_forms) : ℚ[X] :=
  ∑ m ∈ G.support.filter (fun m => m 0 + m 1 = n), Polynomial.monomial (m 0) (G.coeff m)

def slice (w : ℝ) (G : lie_adjoint_and_bilinear_forms) : ℝ[X] := aeval ![Polynomial.C w * Polynomial.X, Polynomial.X] G

def slice_substitution_v (v : ℝ) (G : lie_adjoint_and_bilinear_forms) : ℝ[X] := aeval ![Polynomial.X, Polynomial.C v] G

theorem finsupp_two_decomposition (m : Fin 2 →₀ ℕ) : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i; fin_cases i <;> simp

theorem bounded_degree_support.mono {D D' : ℕ} {G : lie_adjoint_and_bilinear_forms} (h : bounded_degree_support D G) (hD : D ≤ D') : bounded_degree_support D' G :=
  fun m hm => (h m hm).trans hD

theorem homogeneous_slice_coeff (n j : ℕ) (G : lie_adjoint_and_bilinear_forms) : (homogeneous_slice n G).coeff j =
    if j ≤ n then G.coeff (Finsupp.single 0 j + Finsupp.single 1 (n - j)) else 0 := by
  classical
  simp only [homogeneous_slice, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (Finsupp.single 0 j + Finsupp.single 1 (n - j))]
    · simp
    · intro m hm kernel_nonzero
      rw [Finset.mem_filter] at hm
      have hj : m 0 ≠ j := fun hj => kernel_nonzero (by rw [finsupp_two_decomposition m, hj, show m 1 = n - j by omega])
      simp only [hj, ↓reduceIte]
    · intro hnot
      rw [Finset.mem_filter, not_and_or] at hnot
      rcases hnot with hnot | hnot
      · rw [notMem_support_iff.1 hnot]; simp
      · exact (hnot (by simp; omega)).elim
  · refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_filter] at hm
    have hj : m 0 ≠ j := by omega
    simp only [hj, ↓reduceIte]

theorem homogeneous_slice_vanishes_beyond_degree {D n : ℕ} {G : lie_adjoint_and_bilinear_forms} (h : bounded_degree_support D G) (hn : D < n) : homogeneous_slice n G = 0 :=
  Finset.sum_eq_zero fun m hm => by
    rw [Finset.mem_filter] at hm
    exact absurd (h m hm.1) (by omega)

theorem slice_partial_derivative (n : ℕ) (G : lie_adjoint_and_bilinear_forms) :
    homogeneous_slice n (pderiv 0 G) = Polynomial.derivative (homogeneous_slice (n + 1) G) := by
  ext j
  rw [Polynomial.coeff_derivative, homogeneous_slice_coeff, homogeneous_slice_coeff, coeff_pderiv]
  by_cases h : j ≤ n
  · have h' : j + 1 ≤ n + 1 := by omega
    simp only [h, h', ↓reduceIte]
    have e : Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (n - j) + Finsupp.single 0 1 =
        Finsupp.single 0 (j + 1) + Finsupp.single 1 (n + 1 - (j + 1)) := by
      ext i; fin_cases i <;> simp
    rw [e]
    simp
  · have h' : ¬ j + 1 ≤ n + 1 := by omega
    simp only [h, h', ↓reduceIte, zero_mul]

theorem iterated_slice_partial_derivative (j : ℕ) : ∀ (n : ℕ) (G : lie_adjoint_and_bilinear_forms),
    homogeneous_slice n ((pderiv 0)^[j] G) = Polynomial.derivative^[j] (homogeneous_slice (n + j) G) := by
  induction j with
  | zero => intro n G; rfl
  | succ j ih =>
    intro n G
    rw [Function.iterate_succ_apply, ih, slice_partial_derivative, ← Function.iterate_succ_apply,
      show n + j + 1 = n + (j + 1) by omega]

theorem degree_bound_partial_deriv_uniform_bound_hasse_derivatives {D : ℕ} {G : lie_adjoint_and_bilinear_forms} (h : bounded_degree_support (D + 1) G) : bounded_degree_support D (pderiv 0 G) := by
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul hm))
  simp at this
  omega

theorem degree_bound_iterated_partial_deriv (j : ℕ) :
    ∀ {D : ℕ} {G : lie_adjoint_and_bilinear_forms}, bounded_degree_support (D + j) G → bounded_degree_support D ((pderiv 0)^[j] G) := by
  induction j with
  | zero => intro D G h; exact h
  | succ j ih =>
    intro D G h
    rw [Function.iterate_succ_apply']
    exact degree_bound_partial_deriv_uniform_bound_hasse_derivatives (ih (by rwa [show D + 1 + j = D + (j + 1) by omega]))

theorem eval_aeval_commutes_linear_map_algebra (x : Fin 2 → ℝ[X]) (v : ℝ) (G : lie_adjoint_and_bilinear_forms) :
    (aeval x G).eval v = aeval (fun i => (x i).eval v) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem slice_eval_as_aeval (w v : ℝ) (G : lie_adjoint_and_bilinear_forms) : (slice w G).eval v = aeval ![w * v, v] G := by
  rw [slice, eval_aeval_commutes_linear_map_algebra]
  congr 1
  ext i; fin_cases i <;> simp

theorem eval_as_aeval_uniform_bound_hasse_derivatives (u v : ℝ) (G : lie_adjoint_and_bilinear_forms) : (slice_substitution_v v G).eval u = aeval ![u, v] G := by
  rw [slice_substitution_v, eval_aeval_commutes_linear_map_algebra]
  congr 1
  ext i; fin_cases i <;> simp

theorem slice_coeff (w : ℝ) (n : ℕ) (G : lie_adjoint_and_bilinear_forms) :
    (slice w G).coeff n = Polynomial.aeval w (homogeneous_slice n G) := by
  classical
  conv_lhs => rw [slice, G.as_sum]
  simp only [map_sum, aeval_monomial, Polynomial.finsetSum_coeff, homogeneous_slice, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
    ← Polynomial.C_pow, Polynomial.algebraMap_apply]
  rw [show Polynomial.C (algebraMap ℚ ℝ (G.coeff m)) * (Polynomial.C (w ^ m 0) *
      Polynomial.X ^ m 0 * Polynomial.X ^ m 1) =
      Polynomial.C (algebraMap ℚ ℝ (G.coeff m) * w ^ m 0) * Polynomial.X ^ (m 0 + m 1) by
    rw [Polynomial.C_mul, pow_add]; ring]
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : m 0 + m 1 = n
  · simp [h, Polynomial.aeval_monomial]
  · simp [h, Ne.symm h]

theorem slice_natDegree_le_degree_bound {D : ℕ} {G : lie_adjoint_and_bilinear_forms} (h : bounded_degree_support D G) (w : ℝ) : (slice w G).natDegree ≤ D :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [slice_coeff, homogeneous_slice_vanishes_beyond_degree h hn, map_zero]

theorem natDegree_le_degree_bound_uniform_bound_hasse_derivatives {D : ℕ} {G : lie_adjoint_and_bilinear_forms} (h : bounded_degree_support D G) (v : ℝ) :
    (slice_substitution_v v G).natDegree ≤ D := by
  classical
  rw [slice_substitution_v, G.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow,
    Polynomial.algebraMap_apply]
  rw [show Polynomial.C (algebraMap ℚ ℝ (G.coeff m)) *
        (Polynomial.X ^ m 0 * Polynomial.C (v ^ m 1)) =
      Polynomial.C (algebraMap ℚ ℝ (G.coeff m) * v ^ m 1) * Polynomial.X ^ m 0 by
    rw [Polynomial.C_mul]; ring]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ((Nat.le_add_right _ _).trans (h m hm))

theorem derivative_eq_pderiv (v : ℝ) (G : lie_adjoint_and_bilinear_forms) :
    Polynomial.derivative (slice_substitution_v v G) = slice_substitution_v v (pderiv 0 G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [slice_substitution_v, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [slice_substitution_v, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [slice_substitution_v, map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
      smul_eq_mul, map_add] at hp ⊢
    rw [hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem iterated_derivative_eq_iterated_pderiv (v : ℝ) (j : ℕ) (G : lie_adjoint_and_bilinear_forms) :
    Polynomial.derivative^[j] (slice_substitution_v v G) = slice_substitution_v v ((pderiv 0)^[j] G) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, derivative_eq_pderiv, Function.iterate_succ_apply']

theorem taylor_expansion_hasse_deriv_uniform_bound_hasse_derivatives (P : ℝ[X]) (M : ℕ) (hM : P.natDegree < M) (x s : ℝ) :
    P.eval (x + s) = ∑ i ∈ Finset.range M, (Polynomial.hasseDeriv i P).eval x * s ^ i := by
  rw [add_comm, ← Polynomial.taylor_eval,
    Polynomial.eval_eq_sum_range' (by rwa [Polynomial.natDegree_taylor])]
  simp [Polynomial.taylor_coeff]

theorem hasse_deriv_abs_le_iterated_derivative_abs (P : ℝ[X]) (i : ℕ) (x : ℝ) :
    |(Polynomial.hasseDeriv i P).eval x| ≤ |(Polynomial.derivative^[i] P).eval x| := by
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := i)) P
  rw [LinearMap.smul_apply] at h
  rw [← h, Polynomial.eval_smul, nsmul_eq_mul, abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero i))

theorem eval_bound_by_coeff_sum_evaluation_bounds_and_jacobian (p : ℝ[X]) (k : ℕ) (hp : p.natDegree ≤ k) (v : ℝ) (boolean_component_weight : 1 ≤ v) :
    |p.eval v| ≤ (∑ i ∈ Finset.range (k + 1), |p.coeff i|) * v ^ k := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < v)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ boolean_component_weight (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (abs_nonneg _)

theorem slice_pderiv_coeff_formula (f : lie_adjoint_and_bilinear_forms) (D j : ℕ) (hj : j ≤ D) (w : ℝ) :
    (slice w ((pderiv 0)^[j] f)).coeff (D - j) =
      (Polynomial.derivative^[j] ((homogeneous_slice D f).map (algebraMap ℚ ℝ))).eval w := by
  rw [slice_coeff, iterated_slice_partial_derivative, Nat.sub_add_cancel hj, Polynomial.iterate_derivative_map,
    Polynomial.eval_map_algebraMap]

theorem root_multiplicity_growth_bound (f : lie_adjoint_and_bilinear_forms) (k : ℕ) (a : ℝ) (hk : 1 ≤ k) (hf : bounded_degree_support (2 * k + 1) f)
    (hm : ((homogeneous_slice (2 * k + 1) f).map (algebraMap ℚ ℝ)).rootMultiplicity a = k) :
    ∃ b K : ℝ, ∀ v : ℝ, 1 ≤ v → |aeval ![a * v + b, v] ((pderiv 0)^[k - 1] f)| ≤ K * v ^ k := by
  generalize hE : (homogeneous_slice (2 * k + 1) f).map (algebraMap ℚ ℝ) = E at hm
  have h_e_eq_zero : E ≠ 0 := by
    intro h
    rw [h, Polynomial.rootMultiplicity_zero] at hm
    omega
  generalize hg : (pderiv 0)^[k - 1] f = g
  have hgi : ∀ i, (pderiv 0)^[i] g = (pderiv 0)^[i + (k - 1)] f := fun i => by
    rw [← hg, Function.iterate_add_apply]
  have total_coeff_degree : ∀ i, bounded_degree_support (k + 2 - i) ((pderiv 0)^[i] g) := fun i => by
    rw [hgi]
    exact degree_bound_iterated_partial_deriv _ (hf.mono (by omega))
  have hpg : pderiv 0 g = (pderiv 0)^[k] f :=
    calc pderiv 0 g = (pderiv 0)^[1] g := rfl
      _ = (pderiv 0)^[k] f := by rw [hgi, show 1 + (k - 1) = k by omega]
  have h0 : (slice a g).coeff (k + 2) = 0 := by
    have := slice_pderiv_coeff_formula f (2 * k + 1) (k - 1) (by omega) a
    rw [show 2 * k + 1 - (k - 1) = k + 2 by omega, hE, hg] at this
    rw [this]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [hm]; omega)
  have h1 : (slice a (pderiv 0 g)).coeff (k + 1) ≠ 0 := by
    have := slice_pderiv_coeff_formula f (2 * k + 1) k (by omega) a
    rw [show 2 * k + 1 - k = k + 1 by omega, hE, ← hpg] at this
    rw [this]
    have e1 := Polynomial.eval_iterate_derivative_rootMultiplicity (p := E) (t := a)
    have e2 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero a h_e_eq_zero
    rw [hm] at e1 e2
    rw [e1, nsmul_eq_mul]
    exact mul_ne_zero (by positivity) e2
  have moller_character_formula : (slice a g).natDegree ≤ k + 2 := slice_natDegree_le_degree_bound (total_coeff_degree 0) a
  have moller_column_decomposition : (slice a (pderiv 0 g)).natDegree ≤ k + 1 :=
    slice_natDegree_le_degree_bound (by simpa using total_coeff_degree 1) a
  obtain ⟨b, hb⟩ : ∃ b : ℝ,
      (slice a g).coeff (k + 1) + b * (slice a (pderiv 0 g)).coeff (k + 1) = 0 :=
    ⟨-(slice a g).coeff (k + 1) / (slice a (pderiv 0 g)).coeff (k + 1), by
      rw [div_mul_cancel₀ _ h1]; ring⟩
  have hq : (slice a g + Polynomial.C b * slice a (pderiv 0 g)).natDegree ≤ k := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rcases (show n = k + 1 ∨ n = k + 2 ∨ k + 2 < n by omega) with rfl | rfl | hn'
    · exact hb
    · rw [h0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
  refine ⟨b,
      (∑ i ∈ Finset.range (k + 1),
          |(slice a g + Polynomial.C b * slice a (pderiv 0 g)).coeff i|) +
      ∑ i ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (k + 1), |(slice a ((pderiv 0)^[i + 2] g)).coeff j|) * |b| ^ (i + 2),
      fun v boolean_component_weight => ?_⟩
  have hP : (slice_substitution_v v g).natDegree < k + 1 + 1 + 1 :=
    (natDegree_le_degree_bound_uniform_bound_hasse_derivatives (total_coeff_degree 0) v).trans_lt (by omega)
  have hF0 : (slice_substitution_v v g).eval (a * v) = (slice a g).eval v := by rw [eval_as_aeval_uniform_bound_hasse_derivatives, slice_eval_as_aeval]
  have spectrum_map_composition_2 : (Polynomial.derivative (slice_substitution_v v g)).eval (a * v) = (slice a (pderiv 0 g)).eval v := by
    rw [derivative_eq_pderiv, eval_as_aeval_uniform_bound_hasse_derivatives, slice_eval_as_aeval]
  have hFi : ∀ i, |(Polynomial.hasseDeriv (i + 1 + 1) (slice_substitution_v v g)).eval (a * v) * b ^ (i + 1 + 1)| ≤
      (∑ j ∈ Finset.range (k + 1), |(slice a ((pderiv 0)^[i + 2] g)).coeff j|) * |b| ^ (i + 2) *
        v ^ k := by
    intro i
    have e : (Polynomial.derivative^[i + 1 + 1] (slice_substitution_v v g)).eval (a * v) =
        (slice a ((pderiv 0)^[i + 2] g)).eval v := by
      rw [iterated_derivative_eq_iterated_pderiv, eval_as_aeval_uniform_bound_hasse_derivatives, slice_eval_as_aeval]
    have hs := eval_bound_by_coeff_sum_evaluation_bounds_and_jacobian (slice a ((pderiv 0)^[i + 2] g)) k
      (slice_natDegree_le_degree_bound ((total_coeff_degree (i + 2)).mono (by omega)) a) v boolean_component_weight
    rw [abs_mul, abs_pow]
    calc _ ≤ |(Polynomial.derivative^[i + 1 + 1] (slice_substitution_v v g)).eval (a * v)| * |b| ^ (i + 1 + 1) :=
          mul_le_mul_of_nonneg_right (hasse_deriv_abs_le_iterated_derivative_abs _ _ _) (by positivity)
      _ = |(slice a ((pderiv 0)^[i + 2] g)).eval v| * |b| ^ (i + 2) := by rw [e]
      _ ≤ (∑ j ∈ Finset.range (k + 1), |(slice a ((pderiv 0)^[i + 2] g)).coeff j|) * v ^ k *
            |b| ^ (i + 2) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by ring
  have hqv := eval_bound_by_coeff_sum_evaluation_bounds_and_jacobian _ k hq v boolean_component_weight
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hqv
  rw [← eval_as_aeval_uniform_bound_hasse_derivatives, taylor_expansion_hasse_deriv_uniform_bound_hasse_derivatives _ _ hP,
    Finset.sum_range_succ', Finset.sum_range_succ', zero_add, pow_one, pow_zero, mul_one,
    Polynomial.hasseDeriv_one, Polynomial.hasseDeriv_zero, LinearMap.id_apply, spectrum_map_composition_2, hF0, add_assoc,
    show ∀ x y : ℝ, x * b + y = y + b * x from fun x y => by ring]
  have hS := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.range (k + 1)) => hFi i)
  refine (abs_add_le _ _).trans ?_
  rw [← Finset.sum_mul] at hS
  rw [add_mul]
  linarith

end uniform_bound_hasse_derivatives
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
