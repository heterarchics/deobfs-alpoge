import Proofs.analytic_lie_extension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem error_bound_for_injective_evaluation {κ : Type} [Fintype κ] {x : ℂ → κ → ℂ} {y : κ → ℂ} (h : ∀ k, HasDerivAt (x · k) (y k) 0) (P : MvPolynomial κ ℂ) :
    HasDerivAt (fun t => eval (x t) P) (∑ k, eval (x 0) (pderiv k P) * y k) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    convert hp.fun_mul (h i) using 1
    · simp
    · simp [pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite, Finset.sum_mul, add_comm, mul_comm,
        mul_left_comm, Finset.mul_sum, mul_add]
theorem as_sum_smul {V W W' ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {f : V → W} (hf : IsLinearMap ℂ f) (ψ : W →ₗ[ℂ] W') (hψ : Function.Injective ψ) (H : ι → V) :
    (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))).map ψ = Submodule.span ℂ (Set.range fun k => ψ (f (H k))) ∧
      Module.finrank ℂ (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))) = (Set.range fun k => ψ (f (H k))).finrank ℂ := by
  refine (and_iff_left_of_imp fun e => ?_).2 ?_
  · rw [Set.finrank, ← e]
    exact (Submodule.equivMapOfInjective ψ hψ _).finrank_eq
  · rw [show f = hf.mk' f from rfl, Submodule.span_image, Submodule.span_eq, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    rfl
def exists_decomposition {n : ℕ} {K : Type} (d : K × fin_g_coproduct n × fin_g_coproduct n → ℂ) : Submodule ℂ (matrix_over n ℂ) :=
  Submodule.span ℂ (Set.range fun k => Matrix.of fun i j => d (k, i, j))
theorem choose_bounded_ideal_data (k : transcendence_rank_axioms_bundle) (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type) (_ : Fintype L)
    (R : L → MvPolynomial ((K × fin_g_coproduct n × fin_g_coproduct n) ⊕ grid_pair n) ℂ), ∀ d T,
    ((∀ l, eval (Sum.elim d (eval_grid_pair T)) (R l) = 0) ↔ module_finite_bound (exists_decomposition d) T ≤ μ ∧ bilinear_rank (exists_decomposition d) T ≤ μ') ∧ (module_finite_bound (exists_decomposition d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (eval_grid_pair (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ exists_decomposition d, tau_matrix T * Y * extract_row_from_torus T = 0 →
        (tau_matrix Δ - tau_matrix 0) * Y * extract_row_from_torus T + tau_matrix T * Y * (extract_row_from_torus Δ - extract_row_from_torus 0) ∈
          Submodule.span ℂ ((fun A : matrix_over n ℂ => tau_matrix T * A * extract_row_from_torus T) '' exists_decomposition d)) := by
  obtain ⟨n₀, P₀, h₀⟩ := k.rank_variety_poly K (grid_pair n) μ
  obtain ⟨n₁, P₁, h₁⟩ := k.rank_variety_poly K (Fin n × fin_g_coproduct n ⊕ fin_g_coproduct n × Fin n) μ'
  obtain ⟨L', R', H', e⟩ : ∃ (L' : Matrix (Fin n) (fin_g_coproduct n) _) (R' : Matrix (fin_g_coproduct n) (Fin n) _) (H' : K → matrix_over n _), ∀ d T,
      L'.map (eval (Sum.elim d (eval_grid_pair T))) = tau_matrix T ∧ R'.map (eval (Sum.elim d (eval_grid_pair T))) = extract_row_from_torus T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (eval_grid_pair T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), fun d T => ⟨by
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
  refine ⟨_, inferInstance, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), fun d T => ?_⟩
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
end N
end theta_series_lie_algebra
