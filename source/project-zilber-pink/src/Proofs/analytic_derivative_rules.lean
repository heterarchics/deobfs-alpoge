import Proofs.directional_derivative_analytic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.level_k_data
open Filter Topology
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ι → E → E} {p : E} {F G : E → ℂ} {x : ι} {σ : ℂ ≃+* ℂ}

theorem iterated_derivative_append (u w : List ι) : cons_vector_def V (u ++ w) F = cons_vector_def V u (cons_vector_def V w F) := List.foldr_append
theorem derivative_respects_eventual_eq (h : F =ᶠ[𝓝 p] G) : dvd_map V x F =ᶠ[𝓝 p] dvd_map V x G := (h.fderiv (𝕜 := ℂ)).mono fun q e => by rw [dvd_map, dvd_map, e]
theorem function_agreement_preserves_evaluation (h : F =ᶠ[𝓝 p] G) (w : List ι) : cons_vector_def V w F =ᶠ[𝓝 p] cons_vector_def V w G := by
  induction w with
  | nil => exact h
  | cons _ _ ih => exact derivative_respects_eventual_eq ih
theorem single_var_derivative_of_const (a : ℂ) : dvd_map V x (fun _ => a) = 0 := funext fun q => by simp [dvd_map]
theorem frechet_deriv_add (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : dvd_map V x (F + G) =ᶠ[𝓝 p] dvd_map V x F + dvd_map V x G :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [dvd_map, fderiv_add h.1.differentiableAt h.2.differentiableAt]; rfl
theorem frechet_deriv_mul (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ G p) : dvd_map V x (F * G) =ᶠ[𝓝 p] F * dvd_map V x G + G * dvd_map V x F :=
  (a.eventually_analyticAt.and b.eventually_analyticAt).mono fun q h => by
    rw [dvd_map, fderiv_mul h.1.differentiableAt h.2.differentiableAt]; rfl
theorem frechet_deriv_analytic (v : AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) : AnalyticAt ℂ (dvd_map V x F) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ a.fderiv v
theorem iterated_deriv_analytic (v : ∀ x, AnalyticAt ℂ (V x) p) (a : AnalyticAt ℂ F p) (w : List ι) : AnalyticAt ℂ (cons_vector_def V w F) p := by
  induction w with
  | nil => exact a
  | cons _ _ ih => exact frechet_deriv_analytic (v _) ih

inductive multiplicative_submultiplicative (Γ : Set (E → ℂ)) (p : E) : ℕ → ℕ → (E → ℂ) → Prop
  | gen {g} : g ∈ Γ → multiplicative_submultiplicative Γ p 1 1 g
  | zero : multiplicative_submultiplicative Γ p 0 0 0
  | add {N N' d F G} : multiplicative_submultiplicative Γ p N d F → multiplicative_submultiplicative Γ p N' d G → multiplicative_submultiplicative Γ p (N + N') d (F + G)
  | mul {N N' d d' F G} : multiplicative_submultiplicative Γ p N d F → multiplicative_submultiplicative Γ p N' d' G → multiplicative_submultiplicative Γ p (N * N') (d + d') (F * G)
  | mono {N N' d d' F G} : multiplicative_submultiplicative Γ p N d F → N ≤ N' → d ≤ d' → F =ᶠ[𝓝 p] G → multiplicative_submultiplicative Γ p N' d' G
variable {Γ : Set (E → ℂ)} {N d M : ℕ}
theorem multiplicative_submultiplicative.analytic (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (h : multiplicative_submultiplicative Γ p N d F) : AnalyticAt ℂ F p := by
  induction h with
  | gen m => exact a _ m
  | zero => exact analyticAt_const
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | mono _ _ _ e u => exact u.congr e
theorem multiplicative_submultiplicative.lift_zero_mem {S : Subring ℂ} (a : ∀ g ∈ Γ, g p ∈ S) (h : multiplicative_submultiplicative Γ p N d F) : F p ∈ S := by
  induction h with
  | gen m => exact a _ m
  | zero => exact zero_mem S
  | add _ _ u v => exact add_mem u v
  | mul _ _ u v => exact mul_mem u v
  | mono _ _ _ e u => exact e.eq_of_nhds ▸ u
theorem multiplicative_submultiplicative.le {R : ℝ} (r : 1 ≤ R) (a : ∀ g ∈ Γ, ‖σ (g p)‖ ≤ R) (h : multiplicative_submultiplicative Γ p N d F) : ‖σ (F p)‖ ≤ N * R ^ d := by
  induction h with
  | gen m => simpa using a _ m
  | zero => simp
  | add _ _ u v => rw [Pi.add_apply, map_add, Nat.cast_add, add_mul]; exact norm_add_le_of_le u v
  | mul _ _ u v =>
    rw [Pi.mul_apply, map_mul, Nat.cast_mul, pow_add, mul_mul_mul_comm]; exact norm_mul_le_of_le u v
  | mono _ i j e u => exact e.eq_of_nhds ▸ u.trans (by gcongr)
theorem multiplicative_submultiplicative.dvd_map (a : ∀ g ∈ Γ, AnalyticAt ℂ g p) (b : ∀ g ∈ Γ, multiplicative_submultiplicative Γ p M M (dvd_map V x g)) (h : multiplicative_submultiplicative Γ p N d F) :
    multiplicative_submultiplicative Γ p (N * d * M) (d + M) (dvd_map V x F) := by
  induction h with
  | gen m => exact (b _ m).mono (by omega) (by omega) .rfl
  | zero => exact multiplicative_submultiplicative.zero.mono zero_le zero_le (single_var_derivative_of_const 0).symm.eventuallyEq
  | add s t u v => exact (u.add v).mono (le_of_eq (by ring)) le_rfl (frechet_deriv_add (s.analytic a) (t.analytic a)).symm
  | mul s t u v =>
    exact ((s.mul v).add ((t.mul u).mono le_rfl (by omega) .rfl)).mono (le_of_eq (by ring)) (by omega)
      (frechet_deriv_mul (s.analytic a) (t.analytic a)).symm
  | mono _ i j e u => exact u.mono (by gcongr) (by omega) (derivative_respects_eventual_eq e)

theorem real_quadratic_operator : uniform_positivity_on_compact := by
  rintro E ι _ _ _ V v p F ⟨m, u, i₀, e, h⟩ s
  choose P hP using fun i => (h i).2
  let Γ := fun b : Finset ℂ => Set.range (fun i q => u q i) ∪ Function.const E '' b
  have k : ∀ Q : MvPolynomial (Fin m) ℂ, ∀ᶠ b in atTop, ∀ᶠ N in atTop, multiplicative_submultiplicative (Γ b) p N N fun q => MvPolynomial.eval (u q) Q := by
    have l : ∀ {b N d F G}, multiplicative_submultiplicative (Γ b) p N d F → F = G → ∀ᶠ N in atTop, multiplicative_submultiplicative (Γ b) p N N G := fun h e =>
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono fun _ c => h.mono c.1 c.2 e.eventuallyEq
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => exact (eventually_ge_atTop {a}).mono fun b c => l (.gen (.inr ⟨a, c (Finset.mem_singleton_self a), rfl⟩))
              (funext fun q => (MvPolynomial.eval_C a).symm)
    | add _ _ i j => exact (i.and j).mono fun b c => (c.1.and c.2).exists.elim fun _ c => l (c.1.add c.2)
                      (funext fun q => (map_add _ _ _).symm)
    | mul_X _ n i => exact i.mono fun b c => c.exists.elim fun _ c => l (c.mul (.gen (.inl ⟨n, rfl⟩)))
                      (funext fun q => by simp)
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := ((eventually_all.2 fun i => (eventually_all_finset s).2 fun x _ => k (P i x)).and
    (eventually_all.2 fun i => eventually_ge_atTop {u p i})).exists
  obtain ⟨M, hM⟩ := (eventually_all.2 fun i => (eventually_all_finset s).2 (bound_iterated i)).exists
  have g : ∀ g ∈ Γ b, AnalyticAt ℂ g p ∧ g p ∈ b ∧ ∀ x ∈ s, multiplicative_submultiplicative (Γ b) p M M (dvd_map V x g) := by
    rintro _ (⟨i, rfl⟩ | ⟨a, m, rfl⟩)
    · exact ⟨(h i).1, k_leq_R_bound i (Finset.mem_singleton_self _), fun x c => (hM i x c).mono le_rfl le_rfl (hP i x).symm⟩
    · exact ⟨analyticAt_const, m, fun x _ => multiplicative_submultiplicative.zero.mono zero_le zero_le (single_var_derivative_of_const a).symm.eventuallyEq⟩
  have j : ∀ w : List ι, (∀ x ∈ w, x ∈ s) → multiplicative_submultiplicative (Γ b) p (((M + 1) ^ 2) ^ (w.length + 1) * w.length.factorial)
      ((M + 1) * (w.length + 1)) (cons_vector_def V w F) := fun w c => by
    induction w with
    | nil => exact (multiplicative_submultiplicative.gen (.inl ⟨i₀, rfl⟩)).mono (Nat.succ_le_of_lt (by positivity)) (by simp) e.symm
    | cons x w ih =>
      refine ((ih fun y m => c y (.tail _ m)).dvd_map (fun a m => (g a m).1) fun a m => (g a m).2.2 x (c x (.head _))).mono
        ((Nat.mul_le_mul_left _ M.le_succ).trans_eq ?_) ?_ .rfl
      · rw [List.length_cons, Nat.factorial_succ, Nat.succ_eq_add_one]; ring
      · rw [List.length_cons, mul_add_one _ (w.length + 1)]; omega
  refine ⟨b, fun w c => (j w c).lift_zero_mem fun a m => Subring.subset_closure (g a m).2.1, fun R =>
    ⟨(M + 1) ^ 2 * max R 1 ^ (M + 1), fun σ r w c => ((j w c).le (le_max_right R 1) fun a m =>
      (r _ (g a m).2.1).trans (le_max_left _ _)).trans_eq ?_⟩⟩
  rw [mul_pow, pow_mul]; push_cast; ring

end almost_complex_lattice_automorphic.galois_descent_framework.level_k_data
