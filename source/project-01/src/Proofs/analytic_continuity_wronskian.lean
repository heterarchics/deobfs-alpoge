import Proofs.matrix_gramian_commutator
set_option autoImplicit false

noncomputable section
open Filter Topology derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
open Matrix hiding vec
open scoped InnerProductSpace
namespace ideal_saturation_main_theorems.tangent_space_analytic_derivative
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p m ρ j : ℕ}

theorem lifts_to_property {X ι : Type} [Fintype ι] (x : X → ι → H) (h : ∃ φ I, x φ I ≠ 0) : ∃ (ρ : ℕ) (I₀ : Fin ρ → ι), 0 < ρ ∧
    (∃ φ, LinearIndependent ℂ fun a => x φ (I₀ a)) ∧ ∀ φ, LinearIndependent ℂ (fun a => x φ (I₀ a)) →
      ∀ I, ∃ c : Fin ρ → ℂ, ∑ a, c a • x φ (I₀ a) = x φ I := by
  classical
  have ex : ∃ r, ¬ ∃ (φ : X) (I₀ : Fin (r + 1) → ι), LinearIndependent ℂ fun a => x φ (I₀ a) := ⟨Fintype.card ι, by
    rintro ⟨φ, I₀, l⟩
    simpa using Fintype.card_le_of_injective I₀ (Function.Injective.of_comp (f := x φ) l.injective)⟩
  have h1 := Nat.find_spec ex
  have h2 := fun r => Nat.find_min ex (m := r)
  generalize Nat.find ex = r at h1 h2
  rcases r with _ | r
  · obtain ⟨φ, I, n⟩ := h
    exact (h1 ⟨φ, fun _ => I, (linearIndependent_unique_iff (ι := Fin 1)).2 n⟩).elim
  obtain ⟨φ, I₀, l⟩ := not_not.1 (h2 r r.lt_succ_self)
  refine ⟨r + 1, I₀, r.succ_pos, ⟨φ, l⟩, fun φ l I => (Submodule.mem_span_range_iff_exists_fun ℂ).1 ?_⟩
  by_contra n
  refine h1 ⟨φ, Fin.cons I I₀, ?_⟩
  convert linearIndependent_finCons.2 ⟨l, n⟩ using 1
  exact funext fun a => Fin.cases rfl (fun _ => rfl) a

theorem dehomogenization (μ : MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) H) (v : Fin j → Fin p → ℂ) :
    μ v = ∑ I : Fin j → Fin p, (∏ i, v i (I i)) • μ fun i => Pi.single (I i) 1 := by
  conv_lhs => rw [show v = fun i => ∑ a, v i a • Pi.single a (1 : ℂ) from funext fun i => pi_eq_sum_univ' (v i)]
  rw [μ.map_sum]
  exact Finset.sum_congr rfl fun I _ => μ.map_smul_univ _ _

theorem lift_complexity_bound (gp : gramian_properties) (μ : MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) H) (y : Fin ρ → H)
    (c : (Fin j → Fin p) → Fin ρ → ℂ) (h : ∀ I, ∑ a, c I a • y a = μ fun i => Pi.single (I i) 1)
    (v : Fin ρ × Fin j → Fin p → ℂ) : gram_determinant_derivation_frame_existence (fun a => μ fun i => v (a, i)) =
      ‖∑ K : Fin ρ × Fin j → Fin p, (Matrix.of fun a => c fun i => K (a, i)).det * ∏ i, v i (K i)‖ ^ 2 * gram_determinant_derivation_frame_existence y := by
  have e : (Matrix.of fun a => ∑ I : Fin j → Fin p, (∏ i, v (a, i) (I i)) • c I).det =
      ∑ K : Fin ρ × Fin j → Fin p, (Matrix.of fun a => c fun i => K (a, i)).det * ∏ i, v i (K i) := by
    refine ((detRowAlternating (n := Fin ρ) (R := ℂ)).toMultilinearMap.map_sum _).trans ?_
    rw [← (Equiv.curry (Fin ρ) (Fin j) (Fin p)).sum_comp]
    refine Finset.sum_congr rfl fun K _ => (MultilinearMap.map_smul_univ _ _ _).trans ?_
    rw [smul_eq_mul, mul_comm, Fintype.prod_prod_type]
    rfl
  rw [← e, ← (gp H ρ y).2.2.2.1]
  refine congrArg gram_determinant_derivation_frame_existence (funext fun a => ?_)
  rw [dehomogenization]
  simp only [← h, of_apply, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, smul_eq_mul]
  exact Finset.sum_comm

theorem analytic_det_of_analytic_entries {w : Fin p → ℂ} {M : (Fin p → ℂ) → Matrix (Fin ρ) (Fin ρ) ℂ} (h : ∀ a b, AnalyticAt ℂ (fun w' => M w' a b) w) :
    AnalyticAt ℂ (fun w' => (M w').det) w := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun π _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem ex (T : (Fin m → ℂ) →ₗ[ℂ] H) (u : Fin m → ℂ) : T u = ∑ i, u i • T (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' u]
  simp only [map_sum, map_smul]

variable {w : Fin p → ℂ} {T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] H}
  (bound_card_product_function_space : ∀ a b, ContinuousAt (fun w' => ⟪T w' a, T w' b⟫_ℂ) w)
include bound_card_product_function_space

theorem continuous_inner_product_composition {α β : (Fin p → ℂ) → Fin m → ℂ} (a : ContinuousAt α w) (b : ContinuousAt β w) :
    ContinuousAt (fun w' => ⟪T w' (α w'), T w' (β w')⟫_ℂ) w := by
  have e : (fun w' => ⟪T w' (α w'), T w' (β w')⟫_ℂ) = fun w' =>
      ∑ i, star (α w' i) * ∑ l, β w' l * ⟪T w' (Pi.single i 1), T w' (Pi.single l 1)⟫_ℂ := funext fun w' => by
    rw [ex _ (α w'), ex _ (β w'), sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_sum]
    simp only [inner_smul_right]
    rfl
  rw [e]
  exact tendsto_finsetSum _ fun i _ => (continuousAt_pi.1 a i).star.tendsto.mul
    (tendsto_finsetSum _ fun l _ => (continuousAt_pi.1 b l).tendsto.mul (bound_card_product_function_space _ _).tendsto)

theorem count_ones {α : (Fin p → ℂ) → Fin m → ℂ} (a : ContinuousAt α w) : ContinuousAt (fun w' => ‖T w' (α w')‖) w := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ) (E := H)]
  exact (RCLike.continuous_re.continuousAt.comp (continuous_inner_product_composition bound_card_product_function_space a a)).sqrt

theorem pred_iff_subst {η : Fin ρ → (Fin p → ℂ) → Fin m → ℂ} (a : ∀ b, ContinuousAt (η b) w) :
    ContinuousAt (fun w' => gram_determinant_derivation_frame_existence fun b => T w' (η b w')) w :=
  ContinuousAt.comp (g := fun M : Matrix (Fin ρ) (Fin ρ) ℂ => M.det.re) (f := fun w' => gram ℂ fun b => T w' (η b w'))
    (Complex.continuous_re.comp continuous_id.matrix_det).continuousAt
    (continuousAt_pi.2 fun b => continuousAt_pi.2 fun b' => continuous_inner_product_composition bound_card_product_function_space (a b) (a b'))

variable (gp : gramian_properties) (inj : Function.Injective (T w)) {η : Fin ρ → (Fin p → ℂ) → Fin m → ℂ}
  (and_of_pred : ∀ b, AnalyticAt ℂ (η b) w)
include gp inj and_of_pred

theorem realized_L_lipschitz (z : gram_determinant_derivation_frame_existence (fun b => T w (η b w)) = 0) :
    ∃ C : ℝ, ∀ᶠ w' in 𝓝 w, gram_determinant_derivation_frame_existence (fun b => T w' (η b w')) ≤ C * ‖w' - w‖ := by
  obtain ⟨l, s, a, integral_operator_analytic⟩ := Fintype.not_linearIndependent_iff.1 fun h => ((gp H ρ _).1.2 h).ne' z
  let g : Matrix (Fin ρ) (Fin ρ) ℂ := (1 : Matrix (Fin ρ) (Fin ρ) ℂ).updateRow a l
  have dg : g.det = l a := by
    have := det_updateRow_sum (1 : Matrix (Fin ρ) (Fin ρ) ℂ) a l
    rw [det_one, smul_eq_mul, mul_one] at this
    refine (congrArg (fun u => ((1 : Matrix (Fin ρ) (Fin ρ) ℂ).updateRow a u).det) (funext fun b => ?_)).trans this
    simp [Finset.sum_apply, one_apply]
  let ξ : Fin ρ → (Fin p → ℂ) → Fin m → ℂ := fun b w' => ∑ b', g b b' • η b' w'
  have h_intro_param_3 : ∀ b, AnalyticAt ℂ (ξ b) w := fun b => Finset.analyticAt_fun_sum _ fun b' _ => analyticAt_const.fun_smul (and_of_pred b')
  have e : ∀ b w', T w' (ξ b w') = ∑ b', g b b' • T w' (η b' w') := fun b w' => by simp only [ξ, map_sum, map_smul]
  have h_k_witness_2 : ξ a w = 0 := inj (by
    rw [e, map_zero, ← s]
    simp only [g, updateRow_self])
  obtain ⟨K, K0, hK⟩ := (h_intro_param_3 a).differentiableAt.isBigO_sub.exists_nonneg
  let F : (Fin p → ℂ) → ℝ := fun w' => (∏ b ∈ Finset.univ.erase a, ‖T w' (ξ b w')‖ ^ 2) * ‖T w' (ξ a w')‖ *
    ∑ i, ‖T w' (Pi.single i 1)‖
  have cF : ContinuousAt F w := ((tendsto_finsetProd _ fun b _ => (count_ones bound_card_product_function_space (h_intro_param_3 b).continuousAt).tendsto.pow 2).mul
    (count_ones bound_card_product_function_space (h_intro_param_3 a).continuousAt).tendsto).mul (tendsto_finsetSum _ fun i _ => (count_ones bound_card_product_function_space continuousAt_const).tendsto)
  have p0 : 0 < ‖l a‖ ^ 2 := by positivity
  refine ⟨(F w + 1) * K / ‖l a‖ ^ 2, ?_⟩
  filter_upwards [hK.bound, cF.eventually_lt_const (lt_add_one _)] with w' h1 h2
  rw [h_k_witness_2, sub_zero] at h1
  have h3 := (gp H ρ fun b => T w' (ξ b w')).2.2.1
  have h4 : ‖T w' (ξ a w')‖ ≤ (∑ i, ‖T w' (Pi.single i 1)‖) * ‖ξ a w'‖ := by
    rw [ex _ (ξ a w'), Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg _)
  have ackermann_13 : 0 ≤ F w' := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀' p0, ← dg, ← (gp H ρ fun b => T w' (η b w')).2.2.2.1]
  simp only [← e]
  refine h3.trans (le_trans (b := F w' * ‖ξ a w'‖) ?_ ?_)
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), sq ‖T w' (ξ a w')‖, ← mul_assoc, mul_assoc _ _ ‖ξ a w'‖]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · rw [mul_assoc (F w + 1)]
    exact mul_le_mul h2.le h1 (norm_nonneg _) (ackermann_13.trans h2.le)

theorem analytic_det_from_analytic_coefficients (pos : 0 < gram_determinant_derivation_frame_existence fun b => T w (η b w)) {ζ : Fin ρ → (Fin p → ℂ) → Fin m → ℂ} (analytic_at_zeta : ∀ b, AnalyticAt ℂ (ζ b) w)
    {c : (Fin p → ℂ) → Matrix (Fin ρ) (Fin ρ) ℂ} (e : ∀ᶠ w' in 𝓝 w, ∀ a, ∑ b, c w' a b • T w' (η b w') = T w' (ζ a w')) :
    AnalyticAt ℂ (fun w' => (c w').det) w := by
  have i0 : 0 < gram_determinant_derivation_frame_existence fun i => T w (Pi.single i 1) := (gp H m _).1.2 (Fintype.linearIndependent_iff.2 fun u z =>
    congrFun (inj ((ex _ u).trans (z.trans (map_zero _).symm))))
  let l : Fin ρ → (Fin m → ℂ) →L[ℂ] ℂ := fun b => LinearMap.toContinuousLinearMap (innerₛₗ ℂ (T w (η b w)) ∘ₗ T w)
  have a1 := analytic_det_of_analytic_entries (M := fun w' => Matrix.of fun a b => l b (η a w')) fun a b => ((l b).analyticAt _).comp (and_of_pred a)
  have a2 := analytic_det_of_analytic_entries (M := fun w' => Matrix.of fun a b => l b (ζ a w')) fun a b => ((l b).analyticAt _).comp (analytic_at_zeta a)
  have d0 : (Matrix.of fun a b => l b (η a w)).det ≠ 0 := fun z => pos.ne' (by
    rw [← det_transpose] at z
    exact congrArg Complex.re z)
  refine (a2.fun_div a1 d0).congr ?_
  filter_upwards [e, a1.continuousAt.eventually_ne d0,
    (pred_iff_subst bound_card_product_function_space (η := fun i _ => Pi.single i 1) fun _ => continuousAt_const).eventually_const_lt i0] with w' h1 h2 h3
  have choice_I2_lower_bound : Function.Injective (T w') := (injective_iff_map_eq_zero _).2 fun u z =>
    funext (Fintype.linearIndependent_iff.1 ((gp H m _).1.1 h3) u ((ex _ u).symm.trans z))
  rw [div_eq_iff h2, ← det_mul]
  refine congrArg det (Matrix.ext fun a b => ?_)
  have h4 : ζ a w' = ∑ b, c w' a b • η b w' := choice_I2_lower_bound (by simp only [← h1, map_sum, map_smul])
  simp only [mul_apply, of_apply, h4, map_sum, map_smul, smul_eq_mul]

end ideal_saturation_main_theorems.tangent_space_analytic_derivative
