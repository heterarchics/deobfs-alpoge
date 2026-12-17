import Proofs.solution_data_polynomial_eval

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.S
open Matrix MvPolynomial Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ κ' ι : Type}

theorem error_bound_for_injective_evaluation [Fintype κ] (σ : ℂ →+* ℂ) {u : κ → E → ℂ} {q : E} (h : ∀ i, DifferentiableAt ℂ (u i) q) (P : MvPolynomial κ ℂ) :
    HasFDerivAt (fun q => eval₂ σ (u · q) P) (∑ i, eval₂ σ (u · q) (pderiv i P) • fderiv ℂ (u i) q) q := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (σ a) q
  | add P Q a b => simpa [add_smul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [eval₂_mul, eval₂_X]
    refine (a.fun_mul (h i).hasFDerivAt).congr_fderiv ?_
    simp [pderiv_X, Pi.single_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, apply_ite (eval₂ σ _)]
theorem fderiv_eval2_mv_polynomial [Fintype κ] (σ : ℂ →+* ℂ) {u : κ → E → ℂ} {q : E} (h : ∀ i, DifferentiableAt ℂ (u i) q) (P : MvPolynomial κ ℂ)
    (v : E) : fderiv ℂ (fun q => eval₂ σ (u · q) P) q v = ∑ i, eval₂ σ (u · q) (pderiv i P) * fderiv ℂ (u i) q v := by
  simp [(error_bound_for_injective_evaluation σ h P).fderiv]
theorem has_deriv_at_inverse {F : E → ℂ} {q : E} (h : DifferentiableAt ℂ F q) (n : F q ≠ 0) (v : E) :
    fderiv ℂ (fun q => (F q)⁻¹) q v = -((F q)⁻¹ ^ 2 * fderiv ℂ F q v) :=
  (DFunLike.congr_fun ((hasDerivAt_inv n).comp_hasFDerivAt q h.hasFDerivAt).fderiv v).trans (by simp)
def analytic_at_subalgebra_analytic_approximation_and_hat_transform (p : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {F | AnalyticAt ℂ F p}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const

section
variable {n r N : ℕ}
def height_bind_le (t : Fin r → E → ℂ) (g : Fin n → Fin n → E → ℂ) (u : Matrix (Fin n) (Fin n) ℂ) :
    Fin r ⊕ (Fin n × Fin n) ⊕ Unit → E → ℂ :=
  Sum.elim t (Sum.elim (fun j q => ∑ l, u j.1 l * g l j.2 q) fun _ q => (of (g · · q)).det⁻¹)
theorem loc_product_form_transfer (Q : hermitian_complex_structure n r) (α : Fin n → Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin N) ℂ) (k k' : ℕ) :
    ∃ R : ℂ × (Fin n → ℂ) → _ → MvPolynomial (Fin r ⊕ (Fin n × Fin n) ⊕ Unit) ℂ, ∀ (σ : ℂ →+* ℂ) (p : E)
      (W : ℂ × (Fin n → ℂ) → E → E) (t : Fin r → E → ℂ) (g : Fin n → Fin n → E → ℂ) (w : Matrix (Fin n) (Fin n) ℂ),
      w.det = 1 → (∀ q, IsLinearMap ℂ (W · q)) → (∀ i, AnalyticAt ℂ (t i) p) → (∀ i j, AnalyticAt ℂ (g i j) p) →
      (of (g · · p)).det ≠ 0 → (∀ᶠ q in 𝓝 p, (∃ ω, zeta_measure_structure Q α B k σ (t · q) (of (g · · q))
        (fun l i => fderiv ℂ (t i) q (W (0, Pi.single l 1) q)) (fun l i j => fderiv ℂ (g i j) q (W (0, Pi.single l 1) q)) ω) ∧
        (∀ i, fderiv ℂ (t i) q (W (1, 0) q) = k * t i q) ∧ ∀ i j, fderiv ℂ (g i j) q (W (1, 0) q) = k' * g i j q) →
      ∀ j, AnalyticAt ℂ (height_bind_le t g w⁻¹ j) p ∧ ∀ x : ℂ × (Fin n → ℂ), (fun q => fderiv ℂ (height_bind_le t g w⁻¹ j) q
        (W (σ x.1, w *ᵥ (σ ∘ x.2)) q)) =ᶠ[𝓝 p] fun q => eval₂ σ (height_bind_le t g w⁻¹ · q) (R x j) := by
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin r ⊕ (Fin n × Fin n) ⊕ Unit) ℂ) := of fun i j => X (.inr (.inl (i, j)))
  let β := fun (x : ℂ × (Fin n → ℂ)) a => X (.inr (.inr ())) * ∑ l, G.adjugate a l * C (x.2 l)
  let valuation_bounded_by_prime_power : _ → _ → MvPolynomial (Fin r ⊕ (Fin n × Fin n) ⊕ Unit) ℂ := fun (x : ℂ × (Fin n → ℂ)) i =>
    C x.1 * (C (k : ℂ) * X (Sum.inl i)) + ∑ a, β x a * rename Sum.inl (Q.gaussian_sum_period_domain a i)
  refine ⟨fun x => Sum.elim (valuation_bounded_by_prime_power x) (Sum.elim (fun j => C x.1 * (C (k' : ℂ) * G j.1 j.2) + ∑ a, β x a * (X (.inr (.inr ())) *
    ∑ l, G j.1 l * rename .inl (Q.least_value_vanishing a l j.2))) fun _ => -(X (.inr (.inr ())) ^ 2 * ∑ i, rename .inl (pderiv i Q.poly_q) * valuation_bounded_by_prime_power x i)),
    fun σ p W t g w w_of_EE_identity lin a1 a2 d h j => ?_⟩
  have a3 : AnalyticAt ℂ (fun q => (of (g · · q)).det) p := (det_adjugate_in_subalgebra (𝓡 := analytic_at_subalgebra_analytic_approximation_and_hat_transform p) (F := fun q => of (g · · q)) a2).1
  refine ⟨?_, fun x => ?_⟩
  · rcases j with j | j | j
    exacts [a1 j, Finset.analyticAt_fun_sum Finset.univ fun l _ => (analyticAt_const (v := w⁻¹ j.1 l)).fun_mul (a2 l j.2), a3.inv d]
  filter_upwards [h.eventually_nhds, eventually_all.2 fun i => (a1 i).eventually_analyticAt, eventually_all.2 fun i =>
    eventually_all.2 fun j => (a2 i j).eventually_analyticAt, a3.eventually_analyticAt, a3.continuousAt.eventually_ne d]
    with q h a1 a2 a3 d
  obtain ⟨⟨ω, S⟩, u1, double_submodule_via_product⟩ := h.self_of_nhds
  have unit_of_not_dvd : IsUnit w.det := w_of_EE_identity ▸ isUnit_one
  let χ := eval₂Hom σ (height_bind_le t g w⁻¹ · q)
  have c0 : ∀ P, χ (rename .inl P) = eval₂ σ (t · q) P := fun P => eval₂_rename _ _ _ _
  have c1 : ∀ i, χ (X i) = height_bind_le t g w⁻¹ i q := fun i => eval₂_X _ _ _
  have c2 : ∀ a, χ (C a) = σ a := fun i => eval₂_C _ _ _
  have abs_le_one_cases : χ.mapMatrix G = w⁻¹ * of (g · · q) := Matrix.ext fun i j => c1 _
  have main_result_step_three : w *ᵥ (σ ∘ x.2) = of (g · · q) *ᵥ fun a => χ (β x a) := by
    have : (fun a => χ (β x a)) = (of (g · · q)).det⁻¹ • (χ.mapMatrix G.adjugate *ᵥ (σ ∘ x.2)) := funext fun a => by
      simp only [β, map_mul, map_sum, c1, c2]
      rfl
    rw [this, χ.map_adjugate, abs_le_one_cases, adjugate_mul_distrib, mulVec_smul, mulVec_mulVec, ← mul_assoc, mul_adjugate, Matrix.smul_mul,
      smul_mulVec, inv_smul_smul₀ d, one_mul, ← mul_nonsing_inv_cancel_left w w⁻¹.adjugate unit_of_not_dvd, mul_adjugate, det_nonsing_inv, w_of_EE_identity]
    simp
  have linear_bound_coefficient : ∀ F : E → ℂ, fderiv ℂ F q (W (σ x.1, w *ᵥ (σ ∘ x.2)) q) = σ x.1 * fderiv ℂ F q (W (1, 0) q) +
      ∑ a, χ (β x a) * ∑ l, g l a q * fderiv ℂ F q (W (0, Pi.single l 1) q) := fun F => by
    have : (σ x.1, w *ᵥ (σ ∘ x.2)) = σ x.1 • (1, 0) + ∑ a, χ (β x a) • ∑ l, g l a q • ((0 : ℂ), Pi.single l (1 : ℂ)) := by
      rw [main_result_step_three]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply, mulVec, dotProduct, mul_comm, -coe_eval₂Hom]
    refine (congrArg ((fderiv ℂ F q).toLinearMap ∘ₗ (lin q).mk') this).trans ?_
    simp only [map_add, map_sum, map_smul]
    rfl
  have main_result_final : ∀ i, fderiv ℂ (t i) q (W (σ x.1, w *ᵥ (σ ∘ x.2)) q) = χ (valuation_bounded_by_prime_power x i) := fun i => by
    simp only [linear_bound_coefficient, u1, valuation_bounded_by_prime_power, map_add, map_sum, map_mul, c0, c1, c2, map_natCast, ← S.g_inverse_lipschitz]
    rfl
  show _ = χ _
  rcases j with j | ⟨i, j⟩ | j
  · exact main_result_final j
  · have e : ∀ a l, ∑ m, g m a q * fderiv ℂ (g l j) q (W (0, Pi.single m 1) q) =
        (of (g · · q)).det⁻¹ * ∑ m, g l m q * eval₂ σ (t · q) (Q.least_value_vanishing a m j) := fun a l => by
      simp only [← S.eventually_property_c_at_top]
      refine (eq_inv_mul_iff_mul_eq₀ d).2 (Eq.trans ?_ (congrFun (congrFun (mul_assoc (of (g · · q)) _ _) l) j))
      rw [mul_adjugate, Matrix.smul_mul, one_mul]
      rfl
    refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (a2 l j).differentiableAt.hasFDerivAt.const_mul (w⁻¹ i l)).fderiv _).trans ?_
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, linear_bound_coefficient, double_submodule_via_product, e, Sum.elim_inr,
      Sum.elim_inl, G, of_apply, map_add, map_sum, map_mul, c0, c1, c2, map_natCast, height_bind_le, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)))
  · refine (has_deriv_at_inverse a3.differentiableAt d _).trans ?_
    rw [EventuallyEq.fderiv_eq (h.mono fun q h => h.1.elim fun _ h => h.e1), fderiv_eval2_mv_polynomial σ fun i => (a1 i).differentiableAt]
    simp only [Sum.elim_inr, map_neg, map_mul, map_pow, map_sum, c0, c1, main_result_final]
    rfl
end

section
variable (V : ι → E → E) (p : E) (U : κ → E → ℂ)
def monotone_predicate_le : Subalgebra ℂ (E → ℂ) where
  carrier := {F | ∃ R : MvPolynomial κ ℂ, F =ᶠ[𝓝 p] fun q => eval (U · q) R}
  mul_mem' := fun ⟨P, a⟩ ⟨Q, b⟩ => ⟨P * Q, (a.mul b).trans (.of_forall fun _ => (map_mul _ _ _).symm)⟩
  add_mem' := fun ⟨P, a⟩ ⟨Q, b⟩ => ⟨P + Q, (a.add b).trans (.of_forall fun _ => (map_add _ _ _).symm)⟩
  algebraMap_mem' a := ⟨C a, .of_forall fun _ => (eval_C _).symm⟩
def hypothesis_structure_nonzero_weights (F : E → ℂ) : Prop := AnalyticAt ℂ F p ∧ ∀ x, (fun q => fderiv ℂ F q (V x q)) ∈ monotone_predicate_le p U
variable {V p U} {W : κ' → E → ℂ} {F G : E → ℂ}
theorem monotone_predicate_le.projection_2 (j : κ) : U j ∈ monotone_predicate_le p U := ⟨X j, .of_forall fun q => (eval_X (f := (U · q)) j).symm⟩
theorem monotone_predicate_le.congr (h : G ∈ monotone_predicate_le p U) (e : F =ᶠ[𝓝 p] G) : F ∈ monotone_predicate_le p U := h.imp fun _ => e.trans
omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem eval_mvpolynomial_in_subalgebra {𝓡 : Subalgebra ℂ (E → ℂ)} (h : ∀ j, W j ∈ 𝓡) (R : MvPolynomial κ' ℂ) : (fun q => eval (W · q) R) ∈ 𝓡 := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact 𝓡.algebraMap_mem a
  | add P Q a b => simp only [map_add]; exact add_mem a b
  | mul_X P i a => simp only [map_mul, eval_X]; exact mul_mem a (h i)
theorem monotone_predicate_le.le (h : ∀ j, W j ∈ monotone_predicate_le p U) : monotone_predicate_le p W ≤ monotone_predicate_le p U := fun _ ⟨R, e⟩ => monotone_predicate_le.congr (eval_mvpolynomial_in_subalgebra h R) e
omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem map_finset_sum_matrix [Fintype κ'] {𝓡 : Subalgebra ℂ (E → ℂ)} {W' : κ' → E → ℂ} (h : ∀ j, W j ∈ 𝓡) (h' : ∀ j, W' j ∈ 𝓡) :
    (fun q => ∑ j, W j q * W' j q) ∈ 𝓡 :=
  (congrArg (· ∈ 𝓡) (funext fun _ => Finset.sum_apply _ _ _)).mp (sum_mem fun j _ => mul_mem (h j) (h' j))
theorem fderiv_eval_mvpolynomial_eventually_eq [Fintype κ'] (h : ∀ j, AnalyticAt ℂ (W j) p) {R : MvPolynomial κ' ℂ} (e : F =ᶠ[𝓝 p] fun q => eval (W · q) R) (x : ι) :
    (fun q => fderiv ℂ F q (V x q)) =ᶠ[𝓝 p] fun q => ∑ j, eval (W · q) (pderiv j R) * fderiv ℂ (W j) q (V x q) := by
  filter_upwards [e.fderiv (𝕜 := ℂ), eventually_all.2 fun j => (h j).eventually_analyticAt] with q a b
  exact a ▸ fderiv_eval2_mv_polynomial (.id ℂ) (fun j => (b j).differentiableAt) R _
theorem hypothesis_structure_nonzero_weights.of_exists_and_bound [Fintype κ'] (h : ∀ j, W j ∈ monotone_predicate_le p U) (h' : ∀ j, hypothesis_structure_nonzero_weights V p U (W j)) (m : F ∈ monotone_predicate_le p W) : hypothesis_structure_nonzero_weights V p U F :=
  let ⟨R, e⟩ := m
  ⟨AnalyticAt.congr (eval_mvpolynomial_in_subalgebra (𝓡 := analytic_at_subalgebra_analytic_approximation_and_hat_transform p) (fun j => (h' j).1) R) e.symm, fun x =>
    monotone_predicate_le.congr (map_finset_sum_matrix (fun _ => eval_mvpolynomial_in_subalgebra h _) fun j => (h' j).2 x) (fderiv_eval_mvpolynomial_eventually_eq (fun j => (h' j).1) e x)⟩
variable [Fintype κ] (h : ∀ j, hypothesis_structure_nonzero_weights V p U (U j))
include h
theorem lie_ideal_is_full (m : F ∈ monotone_predicate_le p U) : ∃ (m : ℕ) (u : E → Fin m → ℂ) (i₀ : Fin m), F =ᶠ[𝓝 p] (u · i₀) ∧ ∀ i, AnalyticAt ℂ (u · i) p ∧
    ∀ x, ∃ P : MvPolynomial (Fin m) ℂ, (fun q => fderiv ℂ (u · i) q (V x q)) =ᶠ[𝓝 p] fun q => eval (u q) P := by
  let e := Fintype.equivFin (Option κ)
  have le : monotone_predicate_le p U ≤ monotone_predicate_le p fun i => (e.symm i).elim F U := monotone_predicate_le.le fun j => by
    simpa using monotone_predicate_le.projection_2 (p := p) (U := fun i => (e.symm i).elim F U) (e (some j))
  have g : ∀ o : Option κ, hypothesis_structure_nonzero_weights V p U (o.elim F U) := fun o => o.rec (hypothesis_structure_nonzero_weights.of_exists_and_bound monotone_predicate_le.projection_2 h m) h
  exact ⟨_, fun q i => (e.symm i).elim F U q, e none, by simp, fun i => ⟨(g _).1, fun x => le ((g _).2 x)⟩⟩
theorem factorization_exponent_stability_result [Fintype κ'] (m : ∀ j, W j ∈ monotone_predicate_le p U) (a : AnalyticAt ℂ G p) (P Q : Polynomial (MvPolynomial κ' ℂ))
    (e : ∀ᶠ q in 𝓝 p, (P.map (eval (W · q))).eval (G q) = 0 ∧
      F q * (P.derivative.map (eval (W · q))).eval (G q) = (Q.map (eval (W · q))).eval (G q))
    (n : (P.derivative.map (eval (W · p))).eval (G p) ≠ 0) :
    ∃ U' : Option (Option κ) → E → ℂ, (∀ j, hypothesis_structure_nonzero_weights V p U' (U' j)) ∧ F ∈ monotone_predicate_le p U' := by
  obtain ⟨P, rfl⟩ := (optionEquivLeft ℂ κ').surjective P
  obtain ⟨Q, rfl⟩ := (optionEquivLeft ℂ κ').surjective Q
  have d : ∀ P : MvPolynomial (Option κ') ℂ, (optionEquivLeft ℂ κ' P).derivative = optionEquivLeft ℂ κ' (pderiv none P) :=
    fun P => by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add P Q a b => simp [a, b]
      | mul_X P i a => cases i <;> simp [a, mul_comm, add_comm]
  have k : ∀ q, (fun o : Option κ' => o.elim (G q) (W · q)) = fun o => o.elim G W q := fun q =>
    funext fun o => o.rec rfl fun _ => rfl
  simp only [d, ← optionEquivLeft_elim_eval, k] at e n
  let U' : Option (Option κ) → E → ℂ := fun o => o.elim (fun q => (eval (fun o : Option κ' => o.elim G W q) (pderiv none P))⁻¹)
    fun o => o.elim G U
  have le : monotone_predicate_le p U ≤ monotone_predicate_le p U' := monotone_predicate_le.le fun j => monotone_predicate_le.projection_2 (U := U') (some (some j))
  have g_at_base := fun j => hypothesis_structure_nonzero_weights.of_exists_and_bound monotone_predicate_le.projection_2 h (m j)
  have m1 : ∀ o : Option κ', o.elim G W ∈ monotone_predicate_le p U' := fun o => o.rec (monotone_predicate_le.projection_2 (U := U') (some none)) fun j => le (m j)
  have a1 : ∀ o : Option κ', AnalyticAt ℂ (o.elim G W) p := fun o => o.rec a fun j => (g_at_base j).1
  have a2 : AnalyticAt ℂ _ p := eval_mvpolynomial_in_subalgebra (𝓡 := analytic_at_subalgebra_analytic_approximation_and_hat_transform p) a1 (pderiv none P)
  have n' := a2.continuousAt.eventually_ne n
  have g1 : hypothesis_structure_nonzero_weights V p U' G := ⟨a, fun x => monotone_predicate_le.congr (neg_mem (mul_mem (monotone_predicate_le.projection_2 none)
    (map_finset_sum_matrix (fun j => eval_mvpolynomial_in_subalgebra m1 (pderiv (some j) P)) fun j => le ((g_at_base j).2 x)))) (by
      filter_upwards [fderiv_eval_mvpolynomial_eventually_eq (V := V) (F := fun _ => 0) a1 (e.mono fun _ h => h.1.symm) x, n'] with q b c
      rw [Fintype.sum_option, fderiv_const_apply] at b
      exact eq_neg_of_add_eq_zero_left (mul_left_cancel₀ c (by
        rw [mul_add, Pi.mul_apply, mul_zero]
        exact (congrArg _ (mul_inv_cancel_left₀ c _)).trans b.symm)))⟩
  have g2 := hypothesis_structure_nonzero_weights.of_exists_and_bound (V := V) m1 (fun o => o.rec g1 fun j => ⟨(g_at_base j).1, fun x => le ((g_at_base j).2 x)⟩) (eval_mvpolynomial_in_subalgebra monotone_predicate_le.projection_2 (pderiv none P))
  refine ⟨U', fun o => o.rec ⟨a2.inv n, fun x => monotone_predicate_le.congr (neg_mem (mul_mem (pow_mem (monotone_predicate_le.projection_2 none) 2) (g2.2 x)))
    ((a2.eventually_analyticAt.and n').mono fun q b => has_deriv_at_inverse b.1.differentiableAt b.2 _)⟩ fun o => o.rec g1 fun j =>
      ⟨(h j).1, fun x => le ((h j).2 x)⟩, monotone_predicate_le.congr (mul_mem (eval_mvpolynomial_in_subalgebra m1 Q) (monotone_predicate_le.projection_2 none))
        ((e.and n').mono fun q b => (eq_mul_inv_iff_mul_eq₀ b.2).2 b.1.2)⟩
end

theorem det_is_involution {n : ℕ} (g : GL (Fin n) ℤ) (h : ∀ i j, ((3 : ℕ) : ℤ) ∣ (g.1 - 1) i j) : (g.1.map (Int.cast : ℤ → ℂ)).det = 1 := by
  have a : (Int.castRingHom (ZMod 3)).mapMatrix (g.1 - 1) = 0 := Matrix.ext fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 (h i j)
  have b := (Int.castRingHom (ZMod 3)).map_det g.1
  rw [map_sub, map_one, sub_eq_zero] at a
  rw [a, det_one] at b
  rw [← Int.cast_det, (Int.isUnit_iff.1 (isUnits_det_units g)).resolve_right fun e => absurd (e ▸ b) (by decide), Int.cast_one]
theorem scaled_matrix_entry_expansion {n k m j : ℕ} {s : ℂ} {g : Matrix (Fin n) (Fin n) ℂ} (d : (s ^ (k * m) • g).det ≠ 0) (G : Matrix (Fin n) (Fin n) ℂ)
    (a b : Fin n) : s ^ (k * j) * G a b = (s ^ (k * m) • g).det⁻¹ * ∑ l, (∑ i, (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ a i *
      (s ^ (k * m) * g i l)) * ((s ^ k) ^ (m * (n - 1) + j) * (g.adjugate * G) l b) := by
  refine (eq_inv_mul_iff_mul_eq₀ d).2 (Eq.trans ?_ (mul_apply (M := (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ * s ^ (k * m) • g)
    (N := (s ^ k) ^ (m * (n - 1) + j) • (g.adjugate * G)) (i := a) (k := b)))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.pos.ne'
  simp [← mul_assoc g, mul_adjugate]
  ring
theorem analytic_fderiv_composition_analytic_approximation_and_hat_transform {F : E → ℂ} {v : E → E} {p : E} (a : AnalyticAt ℂ F p) (b : AnalyticAt ℂ v p) :
    AnalyticAt ℂ (fun q => fderiv ℂ F q (v q)) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ a.fderiv b
theorem singletons_iInf [Fintype κ] {u : κ → E → ℂ} {F : E → ℂ} {p : E} (h : ∀ i, AnalyticAt ℂ (u i) p) {c : κ → ℂ}
    (e : ∀ᶠ q in 𝓝 p, F q = ∑ i, c i * u i q) (v : E) : fderiv ℂ F p v = ∑ i, c i * fderiv ℂ (u i) p v := by
  simp [EventuallyEq.fderiv_eq e, (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (h i).differentiableAt.hasFDerivAt.const_mul (c i)).fderiv]
theorem insert_root {n N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (h : M.det ≠ 0) (L : Matrix (Fin N) (Fin n) ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin N) ℂ) (b c : ℂ) :
    (c / (M.det * b))⁻¹ * (L * (H * F * M⁻¹)).det = b * c⁻¹ * (L * H * F).det := by
  rw [← Matrix.mul_assoc, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', ← Matrix.mul_assoc, inv_div]
  field_simp
omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem val {n r : ℕ} {σ : ℂ ≃+* ℂ} {t t' : Fin r → E → ℂ} {g g' : Fin n → Fin n → E → ℂ} {w : Matrix (Fin n) (Fin n) ℂ}
    {p p' : E} (a : (t' · p') = σ ∘ (t · p)) (b : w.det = 1) (c : w * (of (g · · p)).map σ = of (g' · · p')) (j) :
    σ (height_bind_le t g 1⁻¹ j p) = height_bind_le t' g' w⁻¹ j p' := by
  rcases j with j | ⟨i, j⟩ | j
  · exact (congrFun a j).symm
  · show σ (((1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ * of (g · · p)) i j) = (w⁻¹ * of (g' · · p')) i j
    rw [← c, nonsing_inv_mul_cancel_left _ _ (b ▸ isUnit_one), inv_one, one_mul]
    rfl
  · show σ (of (g · · p)).det⁻¹ = (of (g' · · p')).det⁻¹
    rw [← c, det_mul, b, one_mul, map_inv₀, σ.map_det]
    rfl
theorem invariant_submodule_trivial {A : Type} {s : Finset A} {a : A → ℂ} (h : Set.InjOn a s) {P : Polynomial (MvPolynomial κ ℂ)} {x : κ → ℂ}
    (e : P.map (eval x) = ∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))) {z : ℂ} (z0 : (P.map (eval x)).eval z = 0) :
    (P.derivative.map (eval x)).eval z ≠ 0 := by
  rw [← Polynomial.derivative_map]
  exact (e ▸ Polynomial.separable_prod_X_sub_C_iff'.2 h : (P.map (eval x)).Separable).eval₂_derivative_ne_zero (.id ℂ) z0
theorem fderiv_scalar_mul_analytic {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : F → ℂ} {v : F} (h : AnalyticAt ℂ f v) (z : ℂ × F) :
    fderiv ℂ (fun p : ℂ × F => p.1 ^ 1 * f p.2) (1, v) z = z.1 * f v + fderiv ℂ f v z.2 := by
  simp only [pow_one]
  refine (DFunLike.congr_fun (hasFDerivAt_fst.fun_mul (h.differentiableAt.hasFDerivAt.comp (1, v) hasFDerivAt_snd)).fderiv z).trans ?_
  simp [mul_comm, add_comm]
theorem cocycle_ray_open [FiniteDimensional ℂ E] {M : ℕ} (e : Module.finrank ℂ E = M) {u : Fin M → E → ℂ} {p : E}
    (a : ∀ i, AnalyticAt ℂ (u i) p) (h : ∀ v, (∀ i, fderiv ℂ (u i) p v = 0) → v = 0) :
    Function.Injective (fderiv ℂ (fun q i => u i q) p) ∧ map (fun q i => u i q) (𝓝 p) = 𝓝 (u · p) := by
  have := FiniteDimensional.complete ℂ E
  have i : Function.Injective (fderiv ℂ (fun q i => u i q) p) := (injective_iff_map_eq_zero _).2 fun v z => h v fun i => by
    rw [fderiv_pi fun i => (a i).differentiableAt] at z
    exact congrFun z i
  exact ⟨i, (analyticAt_pi_iff.2 a).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using e)).1 i))⟩

theorem one_point_case_split_teichmuller_lift_aggregation [FiniteDimensional ℂ E] {M : ℕ} (e : Module.finrank ℂ E = M) (φ : κ → E →ₗ[ℂ] ℂ) (h : ∀ v, (∀ i, φ i v = 0) → v = 0) :
    ∃ I : Fin M → κ, ∀ v, (∀ a, φ (I a) v = 0) → v = 0 := by
  have t : Submodule.span ℂ (Set.range φ) = ⊤ := Submodule.span_eq_top_of_ne_zero fun v n =>
    let ⟨i, a⟩ := not_forall.1 (mt (h v) n); ⟨_, ⟨i, rfl⟩, a⟩
  have := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range φ)
  rw [t, finrank_top, Subspace.dual_finrank_eq, e] at this
  obtain ⟨f, a, b, -⟩ := this
  choose I hI using a
  exact ⟨I, fun v k => h v fun i => (b.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => hI a ▸ k a) :
    _ ≤ LinearMap.ker (Module.Dual.eval ℂ E v))) Submodule.mem_top⟩

theorem rel [Fintype κ] {S : Set (Option κ → ℂ)} {w₀ : κ → ℂ} (h : ∀ᶠ w in 𝓝 w₀, ∃ s : ℂ, ∃ x ∈ S, w = s • x ∘ some)
    {R : MvPolynomial (Option κ) ℂ} (pair_relation_def : R ≠ 0) (z : ∀ s : ℂ, s ≠ 0 → ∀ x ∈ S, eval (s • x) R = 0) :
    ∃ (j : ℕ) (P : MvPolynomial (Option κ) ℂ), P.IsHomogeneous j ∧ (∀ x ∈ S, eval x P = 0) ∧
      ∃ x ∈ S, eval x (pderiv none P) ≠ 0 := by
  obtain ⟨j, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent R).trans_ne pair_relation_def)
  have hm := fun j => homogeneousComponent_isHomogeneous j R
  have v : ∀ x ∈ S, eval x (homogeneousComponent j R) = 0 := fun x u => by
    have := congrArg (·.coeff j) (Polynomial.eq_zero_of_infinite_isRoot (∑ i ∈ Finset.range (R.totalDegree + 1),
      Polynomial.monomial i (eval x (homogeneousComponent i R))) ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
        have := z s s0 x u
        rw [← sum_homogeneousComponent R, map_sum] at this
        simpa [Polynomial.eval_finset_sum, P_holds_for_algebra_map (hm _), mul_comm] using this))
    simpa [Polynomial.coeff_monomial, m, -Finset.mem_range] using this
  specialize hm j
  clear m
  generalize homogeneousComponent j R = P at n hm v
  induction j using Nat.strong_induction_on generalizing P with
  | _ j ih =>
  by_cases k : ∃ x ∈ S, eval x (pderiv none P) ≠ 0
  · exact ⟨j, P, hm, v, k⟩
  by_cases d : pderiv none P = 0
  · have c : ∀ (x : Option κ → ℂ), eval x P = eval (fun o : Option κ => o.elim 0 (x ∘ some)) P := fun x => by
      have a := fun q : ℂ => error_bound_for_injective_evaluation (.id ℂ) (u := fun o : Option κ => o.elim id fun i _ => x (some i)) (q := q)
        (fun o => o.rec differentiableAt_id fun _ => differentiableAt_const _) P
      simp only [Fintype.sum_option, d, eval₂_zero, zero_smul, Option.elim_some, fderiv_const_apply, smul_zero,
        Finset.sum_const_zero, add_zero] at a
      convert is_const_of_fderiv_eq_zero (fun q => (a q).differentiableAt) (fun q => (a q).fderiv) (x none) 0 using 1 <;>
        exact congrArg (eval · P) (funext fun o => o.rec rfl fun _ => rfl)
    have analytic : AnalyticOnNhd ℂ (fun w : κ → ℂ => eval (fun o : Option κ => o.elim 0 w) P) Set.univ := fun w _ =>
      eval_mvpolynomial_in_subalgebra (𝓡 := analytic_at_subalgebra_analytic_approximation_and_hat_transform w) (W := fun (o : Option κ) (w : κ → ℂ) => o.elim 0 w) (fun o => o.rec analyticAt_const
        fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt w) P
    refine absurd (MvPolynomial.funext fun x => (c x).trans ((analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ w₀) (h.mono ?_) (Set.mem_univ _)).trans (map_zero _).symm)) n
    rintro _ ⟨s, x, u, rfl⟩
    exact (c (s • x)).symm.trans (by rw [P_holds_for_algebra_map hm, v x u, mul_zero]; rfl)
  · refine ih (j - 1) (Nat.sub_one_lt fun e => d ?_) _ d hm.pderiv fun x u => by_contra fun a => k ⟨x, u, a⟩
    rw [totalDegree_eq_zero_iff_eq_C.1 ((hm.totalDegree n).trans e), pderiv_C]

end almost_complex_lattice_automorphic.galois_descent_framework.S
