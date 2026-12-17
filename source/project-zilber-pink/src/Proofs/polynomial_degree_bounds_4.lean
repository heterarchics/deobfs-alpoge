import Proofs.derivative_bilinear_matrix
import Proofs.poly_lie_span_rank
import Proofs.analytic_polynomial_approximation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_polynomial_separation
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric MvPolynomial theta_series_lie_algebra.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem bind1_degree_bound_theta_function_analytic_deformation {σ τ : Type} {f : σ → MvPolynomial τ ℂ} {P : MvPolynomial σ ℂ} {a b : ℕ} (hP : P.totalDegree ≤ a)
    (hf : ∀ i, (f i).totalDegree ≤ b) : (bind₁ f P).totalDegree ≤ a * b := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((le_totalDegree hm).trans hP)
theorem matrix_mul_total_degree_bound_lie_algebra_polynomial_separation {σ l m n : Type} [Fintype m] {A : Matrix l m (MvPolynomial σ ℂ)} {B : Matrix m n (MvPolynomial σ ℂ)} {a b : ℕ}
    (h : ∀ i j, (A i j).totalDegree ≤ a) (h' : ∀ i j, (B i j).totalDegree ≤ b) (i : l) (j : n) :
    ((A * B) i j).totalDegree ≤ a + b :=
  totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (Nat.add_le_add (h i k) (h' k j))
theorem hermitian_complex_structure.degree_2 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℂ} (h : hermitian_complex_structure a fun x => eval x P) : P.totalDegree ≤ a :=
  let ⟨_, q, e⟩ := h
  MvPolynomial.funext e ▸ q

open theta_series_lie_algebra.centralizer_submonoid in
theorem rank_constrained_polynomial_system (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ) : ∃ (L : Type) (P : L → MvPolynomial (ι × κ) ℂ),
    (∀ l, (P l).totalDegree ≤ μ + 1) ∧
    ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x)) := by
  refine ⟨(Fin (μ + 1) → ι → ℂ) × ((κ → ℂ) →ₗ[ℂ] Fin (μ + 1) → ℂ), fun p => (q_nonneg p.1 p.2).det, fun p => hermitian_complex_structure.degree_2 ?_,
    fun x => ⟨⟨fun h => by_contra fun c => ?_, fun h p => det_vanishes_low_rank p.1 p.2 x h⟩, fun e y h a ha => by_contra fun c => ?_⟩⟩
  · simp only [det_apply', map_sum, map_mul, map_prod, map_intCast]
    exact hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 fun s => ((hermitian_complex_structure.const (a := 0) _).mul (hermitian_complex_structure.height_prod_le (a := 1) fun i => ⟨q_nonneg p.1 p.2 (s i) i,
      totalDegree_finsetSum_le fun e _ => (isHomogeneous_C_mul_X _ _).totalDegree_le, fun _ => rfl⟩)).mono (by omega)
  · obtain ⟨A, hA⟩ := independent_combinations_exist x (not_le.1 c)
    obtain ⟨L, hL⟩ := linear_independent_iff_dual_exists hA
    have : eval (fun e => x e.1 e.2) (q_nonneg A L).det = 0 := h (A, L)
    rw [RingHom.map_det, show (eval fun e => x e.1 e.2).mapMatrix (q_nonneg A L) = 1 from Matrix.ext fun k l =>
      (matrix_polynomial_eval_recovers_linear_map A L x k l).trans (by rw [hL, one_apply, Pi.single_apply]; simp only [eq_comm]), det_one] at this
    exact one_ne_zero this
  · obtain ⟨A, hA⟩ := independent_combinations_exist x e.ge
    obtain ⟨L, hL⟩ := linear_independent_iff_dual_exists (hA.finCons fun m => c (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) m))
    have e1 : ∀ l, eval (fun e => x e.1 e.2) (q_nonneg (Fin.cons a A) L 0 l) = 0 := fun l => by
      rw [matrix_polynomial_eval_recovers_linear_map, Fin.cons_zero, ha, map_zero]; rfl
    have e2 : ∀ l, dvd_map (fun e => x e.1 e.2) (fun e => y e.1 e.2) (q_nonneg (Fin.cons a A) L 0 l) = if l = 0 then 1 else 0 :=
      fun l => (derivative_bilinear_linear_eval _ _ _).trans ((matrix_polynomial_eval_recovers_linear_map (Fin.cons a A) L y 0 l).trans
        ((congrFun (hL 0) l).trans (Pi.single_apply _ _ _)))
    have g_inverse_lipschitz : (eval fun e => x e.1 e.2).mapMatrix ((q_nonneg (Fin.cons a A) L).submatrix Fin.succ Fin.succ) = 1 :=
      Matrix.ext fun k l => (matrix_polynomial_eval_recovers_linear_map (Fin.cons a A) L x k.succ l.succ).trans ((congrFun (hL k.succ) l.succ).trans (by
        rw [one_apply, Pi.single_apply]; simp only [Fin.succ_inj, eq_comm]))
    have : dvd_map (fun e => x e.1 e.2) (fun e => y e.1 e.2) (q_nonneg (Fin.cons a A) L).det = 0 := h (Fin.cons a A, L)
    simp only [det_succ_row_zero, map_sum, frechet_deriv_mul, map_mul, e1, e2, mul_zero, zero_mul,
      add_zero, zero_add, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.succAbove_zero,
      RingHom.map_det, g_inverse_lipschitz] at this
    simp at this

theorem extended_rank_constrained_system (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type)
    (R : L → MvPolynomial ((K × fin_g_coproduct n × fin_g_coproduct n) ⊕ grid_pair n) ℂ), (∀ l, (R l).totalDegree ≤ (μ + μ' + 1) * 3) ∧ ∀ d T,
    ((∀ l, eval (Sum.elim d (eval_grid_pair T)) (R l) = 0) ↔ module_finite_bound (exists_decomposition d) T ≤ μ ∧ bilinear_rank (exists_decomposition d) T ≤ μ') ∧ (module_finite_bound (exists_decomposition d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (eval_grid_pair (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ exists_decomposition d, tau_matrix T * Y * extract_row_from_torus T = 0 →
        (tau_matrix Δ - tau_matrix 0) * Y * extract_row_from_torus T + tau_matrix T * Y * (extract_row_from_torus Δ - extract_row_from_torus 0) ∈
          Submodule.span ℂ ((fun A : matrix_over n ℂ => tau_matrix T * A * extract_row_from_torus T) '' exists_decomposition d)) := by
  obtain ⟨n₀, P₀, d₀, h₀⟩ := rank_constrained_polynomial_system K (grid_pair n) μ
  obtain ⟨n₁, P₁, d₁, h₁⟩ := rank_constrained_polynomial_system K (Fin n × fin_g_coproduct n ⊕ fin_g_coproduct n × Fin n) μ'
  obtain ⟨L', R', H', ⟨lie_algebra_map_abbrev, lifted_derivation_apply, hom_exists⟩, e⟩ : ∃ (L' : Matrix (Fin n) (fin_g_coproduct n) _) (R' : Matrix (fin_g_coproduct n) (Fin n) _) (H' : K → matrix_over n _),
      ((∀ i j, totalDegree (L' i j) ≤ 1) ∧ (∀ i j, totalDegree (R' i j) ≤ 1) ∧ ∀ k i j, totalDegree (H' k i j) ≤ 1) ∧ ∀ d T,
      L'.map (eval (Sum.elim d (eval_grid_pair T))) = tau_matrix T ∧ R'.map (eval (Sum.elim d (eval_grid_pair T))) = extract_row_from_torus T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (eval_grid_pair T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), ⟨by
        rintro i (j | j) <;> simp [one_apply, apply_ite totalDegree], by
        rintro (i | i) j <;> simp [one_apply, apply_ite totalDegree], fun _ _ _ => (totalDegree_X _).le⟩, fun d T => ⟨by
        ext i (j | j) <;> simp [tau_matrix, eval_grid_pair, one_apply, apply_ite (eval _)], by
        ext (i | i) j <;> simp [extract_row_from_torus, eval_grid_pair, one_apply, apply_ite (eval _)], fun k => by ext; simp⟩⟩
  let h_iso_2 : triplet_structure n →ₗ[ℂ] grid_pair n → ℂ := ⟨⟨eval_grid_pair, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ψ₁ : Matrix (Fin n) (fin_g_coproduct n) ℂ × Matrix (fin_g_coproduct n) (Fin n) ℂ →ₗ[ℂ] Fin n × fin_g_coproduct n ⊕ fin_g_coproduct n × Fin n → ℂ :=
    ⟨⟨fun A => Sum.elim (fun e => A.1 e.1 e.2) fun e => A.2 e.1 e.2, fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩,
      fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have i0 : Function.Injective h_iso_2 := fun _ _ h => Matrix.ext fun i j => congrFun h (i, j)
  have e0 : ∀ d T l, eval (Sum.elim d (eval_grid_pair T)) (bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) =
      eval (fun p => h_iso_2 (tau_matrix T * (Matrix.of fun i j => d (p.1, i, j)) * extract_row_from_torus T) p.2) (P₀ l) := fun d T l => by
    rw [eval_bind_eval]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    rfl
  refine ⟨_, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), Sum.rec
      (fun l => (bind1_degree_bound_theta_function_analytic_deformation (d₀ l) fun p => matrix_mul_total_degree_bound_lie_algebra_polynomial_separation (matrix_mul_total_degree_bound_lie_algebra_polynomial_separation lie_algebra_map_abbrev (hom_exists _)) lifted_derivation_apply _ _).trans (by omega))
      (fun l => (bind1_degree_bound_theta_function_analytic_deformation (b := 1 + 1) (d₁ l) fun ⟨_, q⟩ => by
        cases q
        exacts [matrix_mul_total_degree_bound_lie_algebra_polynomial_separation lie_algebra_map_abbrev (hom_exists _) _ _, matrix_mul_total_degree_bound_lie_algebra_polynomial_separation (hom_exists _) lifted_derivation_apply _ _]).trans (by omega)), fun d T => ?_⟩
  obtain ⟨r1, r2⟩ := as_sum_smul (f := fun A : matrix_over n ℂ => tau_matrix T * A * extract_row_from_torus T) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ h_iso_2 i0
    fun k => Matrix.of fun i j => d (k, i, j)
  obtain ⟨-, minimum_exponential_sum_implies_zero_derivative⟩ := as_sum_smul (f := fun A : matrix_over n ℂ => (tau_matrix T * A, A * extract_row_from_torus T)) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ ψ₁
    (fun _ _ h => Prod.ext (Matrix.ext fun i j => congrFun h (.inl (i, j))) (Matrix.ext fun i j => congrFun h (.inr (i, j))))
    fun k => Matrix.of fun i j => d (k, i, j)
  rw [module_finite_bound, bilinear_rank, exists_decomposition, r2, minimum_exponential_sum_implies_zero_derivative, ← (h₀ _).1, ← (h₁ _).1, Sum.forall]
  refine ⟨and_congr (forall_congr' fun l => Eq.congr_left (e0 d T l)) (forall_congr' fun l => Eq.congr_left ?_),
    fun h Δ h' Y hY h0 => ?_⟩
  · rw [Sum.elim_inr, eval_bind_eval]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    exact congrArg (eval · _) (funext fun ⟨_, q⟩ => by cases q <;> rfl)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hY
  have one_le_I_one : ∀ t : ℂ, tau_matrix (T + t • Δ) = tau_matrix T + t • (tau_matrix Δ - tau_matrix 0) := fun t => by ext i (j | j) <;> simp [tau_matrix, add_comm]
  have one_le_two_pow_nat : ∀ t : ℂ, extract_row_from_torus (T + t • Δ) = extract_row_from_torus T + t • (extract_row_from_torus Δ - extract_row_from_torus 0) := fun t => by ext (i | i) j <;> simp [extract_row_from_torus]
  replace h' := fun l => h' (.inl l)
  simp only [Sum.elim_inl, e0, one_le_I_one, one_le_two_pow_nat] at h'
  generalize tau_matrix Δ - tau_matrix 0 = A, extract_row_from_torus Δ - extract_row_from_torus 0 = B, tau_matrix T = A₀, extract_row_from_torus T = B₀ at *
  have dvd_map : ∀ (H : matrix_over n ℂ) p, HasDerivAt (fun t : ℂ => h_iso_2 ((A₀ + t • A) * H * (B₀ + t • B)) p)
      (h_iso_2 (A * H * B₀ + A₀ * H * B) p) 0 := fun H p => by
    convert (((hasDerivAt_id' (0 : ℂ)).mul_const (h_iso_2 (A * H * B₀ + A₀ * H * B) p)).fun_add (((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hasDerivAt_id' (0 : ℂ))).mul_const (h_iso_2 (A * H * B) p))).const_add (h_iso_2 (A₀ * H * B₀) p) using 1
    · funext t
      simp [Matrix.add_mul, Matrix.mul_add]
      ring
    · simp
  obtain ⟨_, a1, a2⟩ := r1.ge ((h₀ _).2 h (fun k => h_iso_2 (A * (Matrix.of fun i j => d (k, i, j)) * B₀ +
    A₀ * (Matrix.of fun i j => d (k, i, j)) * B)) (fun l => by
      simpa only [zero_smul, add_zero] using (error_bound_for_injective_evaluation (fun p : K × grid_pair n => dvd_map _ p.2) (P₀ l)).deriv.symm.trans (h' l)) a (by
        simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_zero]
          using congrArg h_iso_2 h0))
  refine (congrArg (· ∈ _) (i0 (a2.trans ?_))).mp a1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_add, smul_add,
    Finset.sum_add_distrib]

end theta_series_lie_algebra.lie_algebra_polynomial_separation
