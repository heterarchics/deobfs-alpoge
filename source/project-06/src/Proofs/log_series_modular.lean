module

public import Proofs.gauss_sum_orthogonality
public import Proofs.fourier_modular_norm
public import Proofs.sl2_canonical_decomp
public import Proofs.double_qparam_series

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

private noncomputable def log_series_coeff (α : ℕ) (e w : ℂ) (M : ℕ) : ℂ :=
  if α ∣ M then -((α : ℂ) / M) * e * w ^ (M / α) else 0

private theorem log_series_term_simplify {α : ℕ} (hα : 0 < α) (e w T : ℂ) (k : ℕ) :
    log_series_coeff α e w (α * k) * T ^ (α * k) = -e * ((w * T ^ α) ^ k / k) := by
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  rw [log_series_coeff, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hα, mul_pow, pow_mul,
    Nat.cast_mul, ← div_div, div_self ha]
  ring

private theorem log_series_has_sum_valuation_height_bounds_5 {α : ℕ} (hα : 0 < α) (e : ℂ) {w T : ℂ} (hy : ‖w * T ^ α‖ < 1) :
    HasSum (fun M => log_series_coeff α e w M * T ^ M) (e * Complex.log (1 - w * T ^ α)) := by
  have hg : Function.Injective fun k : ℕ => α * k := mul_right_injective₀ hα.ne'
  rw [← hg.hasSum_iff]
  · have h := (Complex.hasSum_taylorSeries_neg_log hy).mul_left (-e)
    rw [neg_mul_neg] at h
    exact h.congr_fun fun k => log_series_term_simplify hα e w T k
  · exact fun M hM => by simp [log_series_coeff, show ¬ α ∣ M from fun ⟨k, hk⟩ => hM ⟨k, hk.symm⟩]

private theorem multi_log_series_swap {ι : Type*} {α : ι → ℕ} (hα : ∀ i, 0 < α i) {e w : ι → ℂ} {T : ℂ}
    (hy : ∀ i, ‖w i * T ^ α i‖ ≤ 1 / 2) (hs : Summable fun i => ‖e i‖ * ‖w i * T ^ α i‖)
    {h : ℕ → ℂ} (hh : ∀ M, HasSum (fun i => log_series_coeff (α i) (e i) (w i) M) (h M)) :
    ∃ S, HasSum (fun i => e i * Complex.log (1 - w i * T ^ α i)) S ∧
      HasSum (fun M => h M * T ^ M) S := by
  let f : ι × ℕ → ℂ := fun x => log_series_coeff (α x.1) (e x.1) (w x.1) x.2 * T ^ x.2
  have hg : Function.Injective fun x : ι × ℕ => (x.1, α x.1 * x.2) := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, h2⟩ := hx
    rw [Nat.eq_of_mul_eq_mul_left (hα i) h2]
  have hf : Summable f := by
    rw [← hg.summable_iff]
    · refine Summable.of_norm_bounded (hs.mul_of_nonneg
        ((summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)).mul_left 2)
        (fun i => by positivity) (fun k => by positivity)) ?_
      rintro ⟨i, k⟩
      simp only [f, Function.comp_apply, log_series_term_simplify (hα i), norm_mul (-e i), norm_neg, norm_div,
        norm_pow, Complex.norm_natCast]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rcases k with _ | k
      · simp only [Nat.cast_zero, div_zero]; positivity
      · have h1 : ‖w i * T ^ α i‖ ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hy i) k
        have h2 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        refine (div_le_self (by positivity) h2).trans ?_
        rw [pow_succ', pow_succ, mul_comm 2, mul_assoc, one_div_mul_cancel two_ne_zero, mul_one]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    · rintro ⟨i, M⟩ hM
      have : ¬ α i ∣ M := fun ⟨k, hk⟩ => hM ⟨(i, k), by rw [hk]⟩
      simp [f, log_series_coeff, this]
  obtain ⟨S, hS⟩ := hf
  have hf' : HasSum (fun x : ℕ × ι => f x.swap) S := (Equiv.prodComm ℕ ι).hasSum_iff.2 hS
  refine ⟨S, HasSum.prod_fiberwise (f := f) hS fun i => ?_,
    HasSum.prod_fiberwise (f := fun x : ℕ × ι => f x.swap) hf' fun M => ?_⟩
  · simpa only [f] using log_series_has_sum_valuation_height_bounds_5 (hα i) (e i) ((hy i).trans_lt (by norm_num))
  · simpa only [f, Prod.swap_prod_mk] using (hh M).mul_right (T ^ M)

private noncomputable def def_modified_sum (F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ) (ψ : subgroup_type p) (M : ℕ)
    (τ : ℍ) : ℂ :=
  -((p : ℂ) / M) * ∑ x ∈ reduced_fraction_pairs M,
    p_trace_formula F ψ ((canonical_matrix_from_pair M x).map ((↑) : ℤ → ZMod p)) (matrix_action_on_upper_half_plane (canonical_matrix_from_pair M x) τ)

private theorem matrix_map_mul_valuation_height_bounds_5 (X Y : Matrix (Fin 2) (Fin 2) ℤ) :
    (X * Y).map ((↑) : ℤ → ZMod p) = X.map ((↑) : ℤ → ZMod p) * Y.map ((↑) : ℤ → ZMod p) := by
  simpa using Matrix.map_mul (f := Int.castRingHom (ZMod p)) (L := X) (M := Y)

private theorem sl2z_det_mod_p (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at this
  simpa using this.symm

private theorem good_coefficient_system.F_invariance_under_SL (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {G : mat2_zmod_p p} (hG : G.det = 1) (X : mat2_zmod_p p) (τ : ℍ) : F (G * ψ) (G * X) τ = F ψ X τ := by
  have h_comp_kronecker : (G * ψ).submodule_predicate_via_naturals t := hψ.left (by simp [hG])
  obtain ⟨exp_nilpotent_intertiner, -, -, -, -, -, -, hiso, -⟩ := H.2.2 ψ hψ
  have hc : ∀ m, c (G * ψ) m (G * X) = c ψ m X := fun m => by
    simpa using hiso ⟨G, hG⟩ 1 m X
  have h1 := ((H.2.2 _ h_comp_kronecker).1 (G * X)).2 τ
  simp only [hc] at h1
  exact mul_left_cancel₀ (pow_ne_zero _ (qParam_ne_zero _)) (h1.unique ((exp_nilpotent_intertiner X).2 τ))

private theorem good_coefficient_system.invariance_under_SL (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {G : mat2_zmod_p p} (hG : G.det = 1) (Y : mat2_zmod_p p) (τ : ℍ) :
    p_trace_formula F (G * ψ) (G * Y) τ = p_trace_formula F ψ Y τ := by
  have hb : Function.Bijective G.mulVec :=
    (Finite.injective_iff_bijective).1 (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det G).2 (hG ▸ isUnit_one)))
  unfold p_trace_formula
  congr 1
  rw [← hb.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← H.F_invariance_under_SL hψ hG]
  rw [Matrix.det_fin_two] at hG
  congr 2
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (v 0 * Y 1 1 - v 1 * Y 0 1) * hG

private theorem good_coefficient_system.theta_coeff_SL2_invariance (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (g : SL(2, ℤ)) (M : ℕ) (τ : ℍ) :
    def_modified_sum F (g.1.map ((↑) : ℤ → ZMod p) * ψ) M (g • τ) = def_modified_sum F ψ M τ := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp [def_modified_sum]
  have h_measurable_rep : (g.1.map ((↑) : ℤ → ZMod p) * ψ).submodule_predicate_via_naturals t := by
    exact hψ.left (by simp [sl2z_det_mod_p])
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  unfold def_modified_sum
  congr 1
  rw [← sum_invariant_under_sl2_action hM (fun Z => p_trace_formula F (g.1.map ((↑) : ℤ → ZMod p) * ψ)
    (Z.map ((↑) : ℤ → ZMod p)) (matrix_action_on_upper_half_plane Z (g • τ))) ?_ g]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [mobius_sl2_invariance (by rwa [canonical_matrix_det_eq_M hx]), matrix_map_mul_valuation_height_bounds_5,
      H.invariance_under_SL hψ (sl2z_det_mod_p g)]
  · intro Z morphism_evaluation_at_points γ
    rw [mobius_mul_equiv_sl2_action (by rwa [morphism_evaluation_at_points]), matrix_map_mul_valuation_height_bounds_5, H.equivariant_under_all_SL2Z h_measurable_rep]

private theorem mdiff_composed_mobius {f : ℍ → ℂ} (hf : MDiff f) {M : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ reduced_fraction_pairs M) : MDiff fun τ => f (matrix_action_on_upper_half_plane (canonical_matrix_from_pair M x) τ) := by
  have hM : M ≠ 0 := (Nat.mem_divisors.1 (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1).2
  have det_bound_divisibility : 0 < (canonical_matrix_from_pair M x).det := by
    rw [canonical_matrix_det_eq_M hx]; exact_mod_cast Nat.pos_of_ne_zero hM
  have complex_sign_to_zmod2 : ∀ z : ℂ, 0 < z.im → (matrix_action_on_upper_half_plane (canonical_matrix_from_pair M x) (ofComplex z) : ℂ) =
      (((M / x.1 : ℕ) : ℂ) * z - x.2) / x.1 := by
    intro z hz
    rw [matrix_action_complex_representation det_bound_divisibility, ofComplex_apply_of_im_pos hz]
    simp only [canonical_matrix_from_pair, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_natCast, Int.cast_zero, zero_mul,
      sub_zero]
  rw [UpperHalfPlane.mdifferentiable_iff] at hf ⊢
  refine (hf.comp (f := fun z : ℂ => (((M / x.1 : ℕ) : ℂ) * z - x.2) / x.1) (by fun_prop)
    fun z hz => ?_).congr fun z hz => ?_
  · have h := (matrix_action_on_upper_half_plane (canonical_matrix_from_pair M x) (ofComplex z)).im_pos
    rwa [← UpperHalfPlane.coe_im, complex_sign_to_zmod2 z hz] at h
  · simp only [Function.comp_apply, ← complex_sign_to_zmod2 z hz, ofComplex_apply]

private theorem good_coefficient_system.modified_sum_meromorphic (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) (M : ℕ) :
    MDiff (def_modified_sum F ψ M) := by
  have h : ∀ X, ∀ x ∈ reduced_fraction_pairs M, DifferentiableOn ℂ
      ((fun τ => F ψ X (matrix_action_on_upper_half_plane (canonical_matrix_from_pair M x) τ)) ∘ ofComplex) {z | 0 < z.im} := fun X x hx =>
    UpperHalfPlane.mdifferentiable_iff.1 (mdiff_composed_mobius ((H.2.2 ψ hψ).1 X).1 hx)
  rw [UpperHalfPlane.mdifferentiable_iff]
  unfold def_modified_sum p_trace_formula
  refine (DifferentiableOn.fun_sum fun x hx => ?_).const_mul _
  exact (DifferentiableOn.fun_sum fun v _ => (h _ x hx).mul_const _).const_mul _

private def fourier_index_shift (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) (x : ℕ × ZMod p × ℕ) : ℤ :=
  cocycle_eval c ψ (x.1 + 1 : ℕ) x.2.1 ((m₀ : ℤ) - x.2.2)

private noncomputable def qparam_power_term (m₀ : ℕ) (τ : ℍ) (x : ℕ × ZMod p × ℕ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p τ ^ ((x.2.2 : ℤ) - m₀)

private theorem qparam_tends_to_zero {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → ‖qParam p τ‖ ≤ δ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨-(p * Real.log δ) / (2 * π), fun τ hτ => ?_⟩
  rw [div_lt_iff₀ (by positivity)] at hτ
  rw [norm_qParam, ← Real.le_log_iff_exp_le hδ, div_le_iff₀ hp, UpperHalfPlane.coe_im]
  linarith

private theorem good_coefficient_system.qexp_tail_bound_summable (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      (∀ x : ℕ × ZMod p × ℕ, ‖qparam_power_term m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1)‖ ≤ 1 / 2) ∧
      Summable fun x : ℕ × ZMod p × ℕ =>
        ‖(fourier_index_shift c ψ m₀ x : ℂ)‖ * ‖qparam_power_term m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1)‖ := by
  obtain ⟨C, K₀, hc⟩ := H.fourier_coefficient_subexponential_bound
  replace hc := hc ψ hψ
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hc 0 0)
  obtain ⟨K, hK, k_subset_k'⟩ : ∃ K : ℝ, 0 < K ∧ K₀ ≤ K := ⟨|K₀| + 1, by positivity, by
    linarith [le_abs_self K₀]⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨u, hu⟩ : ∃ u, u = ‖qParam p τ₂‖ := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ norm_pos_iff.2 (qParam_ne_zero _)
  have hu1 : u < 1 := hu ▸ norm_qParam_lt_one hp τ₂.im_pos
  obtain ⟨r, hr⟩ : ∃ r, r = -Real.log u / (2 * K) := ⟨_, rfl⟩
  have nonvanishing_log_representation : Real.log u < 0 := Real.log_neg hu0 hu1
  have hr0 : 0 < r := hr ▸ div_pos (by linarith) (by positivity)
  have hρ : exp (K * r) * u < 1 := by
    rw [← Real.exp_log hu0, ← Real.exp_add, Real.exp_lt_one_iff, hr]
    have : K * (-Real.log u / (2 * K)) = -Real.log u / 2 := by field_simp
    linarith
  obtain ⟨Y, hY⟩ := qparam_tends_to_zero (p := p)
    (δ := min (u ^ m₀ / 2) (exp (-(K / (4 * r))) / 2)) (by positivity)
  refine ⟨Y, fun τ₁ hτ => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ‖qParam p τ₁‖ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ norm_nonneg _
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := le_min_iff.1 (hs ▸ hY τ₁ hτ)
  have hum : u ^ m₀ ≤ 1 := pow_le_one₀ hu0.le hu1.le
  have hn : ∀ x : ℕ × ZMod p × ℕ, ‖qparam_power_term m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1)‖ =
      u ^ x.2.2 / u ^ m₀ * s ^ (x.1 + 1) := by
    intro x
    rw [qparam_power_term, norm_mul, norm_mul, norm_zpow, norm_pow, ← hu, ← hs, zpow_sub₀ hu0.ne',
      ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, zpow_natCast, zpow_natCast]
  have hE : exp (K / (4 * r)) * s ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div, div_right_comm, le_div_iff₀ (exp_pos _)] at pfaffian_as_determinant_of_submatrix
    linarith
  refine ⟨fun x => ?_, ?_⟩
  · rw [hn, pow_succ', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : u ^ x.2.2 ≤ 1 := pow_le_one₀ hu0.le hu1.le
    have h2 : s ^ x.1 ≤ 1 := pow_le_one₀ hs0 (by linarith)
    calc u ^ x.2.2 * (s * s ^ x.1) ≤ 1 * (s * 1) := by gcongr
      _ ≤ _ := by linarith
  · have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * (exp (K * r) * u) ^ y.2 :=
      Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) Summable.of_finite
        (summable_geometric_of_lt_one (by positivity) hρ) (fun _ => zero_le_one)
        (fun _ => by positivity)
    have g₁ : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) :=
      (summable_nat_add_iff 1).mpr summable_geometric_two
    refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
      ((g₁.mul_of_nonneg g₃ (fun _ => by positivity) (fun _ => by positivity)).mul_left
        (C / u ^ m₀))
    obtain ⟨i, b, j⟩ := x
    have hsq : √((-(((i + 1 : ℕ) : ℤ) * ((m₀ : ℤ) - j)) : ℤ) : ℝ) ≤
        (i + 1 : ℕ) / (4 * r) + r * j := by
      rw [Real.sqrt_le_left (by positivity)]
      push_cast
      have e : (((i : ℝ) + 1) / (4 * r) + r * j) ^ 2 =
          (((i : ℝ) + 1) / (4 * r) - r * j) ^ 2 + (i + 1) * j := by field_simp; ring
      have : (0 : ℝ) ≤ (i + 1) * m₀ := by positivity
      nlinarith [sq_nonneg (((i : ℝ) + 1) / (4 * r) - r * j)]
    have he : ‖(fourier_index_shift c ψ m₀ (i, b, j) : ℂ)‖ ≤
        C * (exp (K / (4 * r)) ^ (i + 1) * exp (K * r) ^ j) := by
      rw [Complex.norm_intCast, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      refine (hc _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      calc _ ≤ K * _ := mul_le_mul_of_nonneg_right k_subset_k' (Real.sqrt_nonneg _)
        _ ≤ K * ((i + 1 : ℕ) / (4 * r) + r * j) := mul_le_mul_of_nonneg_left hsq hK.le
        _ = _ := by ring
    rw [hn]
    calc _ ≤ C * (exp (K / (4 * r)) ^ (i + 1) * exp (K * r) ^ j) * (u ^ j / u ^ m₀ * s ^ (i + 1)) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ = C / u ^ m₀ * ((exp (K / (4 * r)) * s) ^ (i + 1) * (1 * (exp (K * r) * u) ^ j)) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by gcongr

private theorem triple_sum_decomposition {β : Type*} [Fintype β] {G : ℕ × β × ℕ → ℂ} {S : ℂ} (n : ℕ)
    (hG : HasSum G S) (h0 : ∀ i b j, n ≤ i → j < n → G (i, b, j) = 0) :
    S = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ b, G (i, b, j) +
      (∑' x : ℕ × β × ℕ, G (x.1, x.2.1, x.2.2 + 1 + n) + ∑' x : ℕ × β, G (x.1, x.2, n)) := by
  have i₁ : Function.Injective fun x : ℕ × β × ℕ => (x.1, x.2.1, x.2.2 + 1 + n) := by
    rintro ⟨a, b, j⟩ ⟨a', b', j'⟩ h; simpa using h
  have i₂ : Function.Injective fun x : ℕ × β => (x.1, x.2, n) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; simpa using h
  have s₁ : HasSum (fun x => if n < x.2.2 then G x else 0)
      (∑' x : ℕ × β × ℕ, G (x.1, x.2.1, x.2.2 + 1 + n)) := by
    rw [← i₁.hasSum_iff]
    · exact (hG.summable.comp_injective i₁).hasSum.congr_fun fun x => ite_eq_left (by dsimp; omega)
    · rintro ⟨a, b, j⟩ hx
      refine ite_eq_right fun h => hx ⟨(a, b, j - n - 1), ?_⟩
      simp only [Prod.mk.injEq, true_and] at h ⊢
      omega
  have s₂ : HasSum (fun x => if x.2.2 = n then G x else 0) (∑' x : ℕ × β, G (x.1, x.2, n)) := by
    rw [← i₂.hasSum_iff]
    · exact (hG.summable.comp_injective i₂).hasSum.congr_fun fun x => by simp
    · rintro ⟨a, b, j⟩ hx
      exact ite_eq_right fun h => hx ⟨(a, b), by rw [← show j = n from h]⟩
  have s₃ : HasSum (fun x => if x.2.2 < n then G x else 0)
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ b, G (i, b, j)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _)
      (f := fun x => if x.2.2 < n then G x else 0)
      (s := Finset.range n ×ˢ (Finset.univ ×ˢ Finset.range n)) (by
        rintro ⟨a, b, j⟩ hx
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and] at hx
        simp only [ite_eq_right_iff]
        exact fun hj => h0 a b j (by omega) hj)
    convert h using 1
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product_right]
    exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.1 hj]
  refine hG.unique ((s₃.add (s₁.add s₂)).congr_fun fun x => ?_)
  rcases lt_trichotomy x.2.2 n with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

private theorem prod_Icc_eq_prod_range_shift (n : ℕ) (f : ℕ → ℂ) :
    ∏ a ∈ Finset.Icc 1 n, f a = ∏ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add' f 0 n 1]
  rfl

private theorem good_coefficient_system.log_exp_identity (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {τ₁ τ₂ : ℍ} {S : ℂ}
    (hy : ∀ x : ℕ × ZMod p × ℕ, ‖qparam_power_term m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1)‖ ≤ 1 / 2)
    (hS : HasSum (fun x : ℕ × ZMod p × ℕ => (fourier_index_shift c ψ m₀ x : ℂ) *
      Complex.log (1 - qparam_power_term m₀ τ₂ x * qParam p τ₁ ^ (x.1 + 1))) S) :
    eisenstein_series_factor c ψ m₀ τ₁ τ₂ = Complex.exp S := by
  obtain ⟨-, -, -, ideal_restriction_norm_bound, -⟩ := H.2.2 ψ hψ
  have hq : qParam p τ₂ ≠ 0 := qParam_ne_zero _
  rw [triple_sum_decomposition m₀ hS fun i b j hi hj => by
    have h1 : (1 : ℤ) ≤ (m₀ : ℤ) - j := by omega
    have h2 : (m₀ : ℤ) + 1 ≤ (i + 1 : ℕ) := by omega
    rw [fourier_index_shift, cocycle_eval, ideal_restriction_norm_bound _ _ (by nlinarith), Int.cast_zero, zero_mul], Complex.exp_add,
    eisenstein_series_factor]
  congr 1
  · have hβ : qParam p τ₂ ^ (-weighted_cocycle_sum 1 c ψ m₀) = ∏ a ∈ Finset.Icc 1 m₀,
        ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
          (qParam p τ₂ ^ (-(d : ℤ))) ^ cocycle_eval c ψ a b d := by
      simp only [qParam, ← Complex.exp_int_mul, ← Complex.exp_sum, weighted_cocycle_sum]
      simp [Finset.sum_mul, mul_assoc, mul_left_comm]
    rw [hβ, triple_product_valuation_height_bounds_5, ← Finset.prod_mul_distrib, prod_Icc_eq_prod_range_shift, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib, prod_Icc_eq_prod_range_shift, Complex.exp_sum, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [← Finset.prod_mul_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hd : ((m₀ - 1 - j + 1 : ℕ) : ℤ) = (m₀ : ℤ) - j := by
      rw [Finset.mem_range] at hj; omega
    have kernel_nonzero : 1 - qparam_power_term m₀ τ₂ (i, b, j) * qParam p τ₁ ^ (i + 1) ≠ 0 :=
      fun h => absurd (sub_eq_zero.1 h ▸ hy (i, b, j)) (by norm_num)
    rw [Complex.exp_int_mul, Complex.exp_log kernel_nonzero, ← mul_zpow, ← zpow_natCast (qParam p τ₂), hd,
      mul_sub, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, neg_sub, fourier_index_shift, qparam_power_term]
    congr 2; ring
  · congr 2
    · refine tsum_congr fun x => ?_
      have e₁ : (m₀ : ℤ) - (x.2.2 + 1 + m₀ : ℕ) = -((x.2.2 + 1 : ℕ) : ℤ) := by push_cast; ring
      have e₂ : ((x.2.2 + 1 + m₀ : ℕ) : ℤ) - m₀ = (x.2.2 + 1 : ℕ) := by push_cast; ring
      simp only [fourier_index_shift, qparam_power_term, e₁, e₂, zpow_natCast]
      rw [mul_right_comm]
    · exact tsum_congr fun x => by simp [fourier_index_shift, qparam_power_term, cocycle_eval]

private theorem good_coefficient_system.fourier_expansion_of_F (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (X : mat2_zmod_p p) (τ : ℍ) :
    HasSum (fun m : ℤ => (c ψ m X : ℂ) * qParam p τ ^ m) (F ψ X τ) := by
  obtain ⟨exp_nilpotent_intertiner, -, -, ideal_restriction_norm_bound, -⟩ := H.2.2 ψ hψ
  have hq : qParam p τ ≠ 0 := qParam_ne_zero _
  have h1 := ((exp_nilpotent_intertiner X).2 τ).mul_left (qParam p τ ^ (-(m₀ : ℤ)))
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_mul] at h1
  have hg : Function.Injective (fun n : ℕ => (n : ℤ) - m₀) := fun a b h => by simpa using h
  refine (hg.hasSum_iff fun m hm => ?_).1 (h1.congr_fun fun n => ?_)
  · rw [ideal_restriction_norm_bound m X (by by_contra h; exact hm ⟨(m + m₀).toNat, by simp; omega⟩), Int.cast_zero,
      zero_mul]
  · rw [Function.comp_apply, zpow_sub₀ hq, zpow_natCast, _root_.zpow_neg, zpow_natCast]
    ring

private theorem geometric_sum_roots_of_unity_valuation_height_bounds_5_2 {a : ℕ} (ha : 0 < a) (s : ℤ) :
    ∑ b ∈ Finset.range a, Complex.exp (-(2 * π * Complex.I * b * s / a)) =
      if (a : ℤ) ∣ s then (a : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp a ha.ne'
  have house_pow_le_pow_house : ∀ b : ℕ, Complex.exp (-(2 * π * Complex.I * b * s / a)) =
      (Complex.exp (2 * π * Complex.I / a) ^ (-s)) ^ b := fun b => by
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [house_pow_le_pow_house, ← Int.dvd_neg (b := s), ← hζ.zpow_eq_one_iff_dvd]
  split_ifs with hd
  · simp [hd]
  · rw [geom_sum_eq hd, ← zpow_natCast, ← _root_.zpow_mul, mul_comm (-s), _root_.zpow_mul,
      zpow_natCast, hζ.pow_eq_one, _root_.one_zpow, sub_self, zero_div]

private theorem good_coefficient_system.coefficient_support_divisibility (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {a : ℕ} (ha : 0 < a) (v₀ v₁ : ZMod p) {m : ℤ} (hc : c ψ m !![(a : ZMod p), v₀; 0, v₁] ≠ 0) :
    ∃ s : ℤ, m + a * (v₁.val : ℤ) = p * s ∧
      ((a : ℤ) ∣ s ↔ (a : ℤ) ∣ m ∧ v₁ = ((-(m / a) : ℤ) : ZMod p)) := by
  obtain ⟨-, -, -, -, hcong, -⟩ := H.2.2 ψ hψ
  have hm : (m : ZMod p) = -((a : ZMod p) * v₁) := by
    by_contra h
    exact hc (hcong m _ (by simpa [Matrix.det_fin_two_of] using h))
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have h0 : ((m + a * (v₁.val : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast; rw [hm, ZMod.natCast_zmod_val]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0
  refine ⟨s, hs, ⟨fun ⟨k, hk⟩ => ?_, fun ⟨⟨n, hn⟩, boolean_component_weight⟩ => ?_⟩⟩
  · have main_conjunction_third_group_holds : m = a * (p * k - v₁.val) := by rw [hk] at hs; linear_combination hs
    exact ⟨⟨_, main_conjunction_third_group_holds⟩, by rw [main_conjunction_third_group_holds, Int.mul_ediv_cancel_left _ ha0]; simp⟩
  · rw [hn, Int.mul_ediv_cancel_left _ ha0] at boolean_component_weight
    have h1 : ((n + (v₁.val : ℤ) : ℤ) : ZMod p) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, boolean_component_weight]; push_cast; ring
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
    exact ⟨k, mul_left_cancel₀ hp0 (by rw [← hs, hn]; linear_combination (a : ℤ) * hk)⟩

private theorem gauss_sum_evaluation {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (v₀ v₁ : ZMod p)
    {m s : ℤ} (hs : m + a * (v₁.val : ℤ) = p * s) (τ : ℍ) :
    ∑ b ∈ Finset.range a, qParam p (matrix_action_on_upper_half_plane (canonical_matrix_from_pair (a * d) (a, b)) τ) ^ m *
        ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p)) =
      ZMod.stdAddChar v₀ ^ d * Complex.exp (2 * π * Complex.I * m * d * τ / (a * p)) *
        if (a : ℤ) ∣ s then (a : ℂ) else 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [← geometric_sum_roots_of_unity_valuation_height_bounds_5_2 ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h_matrix_def : canonical_matrix_from_pair (a * d) (a, b) = !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] := by
    rw [canonical_matrix_from_pair, Nat.mul_div_cancel_left _ ha]
  have det_bound_divisibility : 0 < (canonical_matrix_from_pair (a * d) (a, b)).det := by
    rw [h_matrix_def, Matrix.det_fin_two_of, mul_zero, sub_zero]; positivity
  have boolean_component_weight : -(v₁ * (b : ZMod p)) = ((-(v₁.val * b) : ℤ) : ZMod p) := by simp
  have hm : (m : ℂ) = p * s - a * v₁.val :=
    eq_sub_of_add_eq (by exact_mod_cast hs)
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm v₀, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow,
    boolean_component_weight, ZMod.stdAddChar_coe, matrix_action_complex_representation det_bound_divisibility, h_matrix_def, qParam, ← Complex.exp_int_mul, mul_left_comm,
    mul_assoc (ZMod.stdAddChar v₀ ^ d), ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  rw [hm, zero_mul, sub_zero]
  field_simp
  ring

private theorem good_coefficient_system.double_sum_coefficient_identity_valuation_height_bounds_5 (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (v₀ : ZMod p) (τ : ℍ) (m : ℤ) :
    ∑ b ∈ Finset.range a, ∑ v₁ : ZMod p, (c ψ m !![(a : ZMod p), v₀; 0, v₁] : ℂ) *
        qParam p (matrix_action_on_upper_half_plane (canonical_matrix_from_pair (a * d) (a, b)) τ) ^ m *
        ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p)) =
      if (a : ℤ) ∣ m then (a : ℂ) * c ψ m (matrix_entry_valuation_height_bounds_5 a v₀ (-(m / a))) *
        (ZMod.stdAddChar v₀ * qParam p τ ^ (m / a)) ^ d else 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have key : ∀ v₁ : ZMod p, ∑ b ∈ Finset.range a, (c ψ m !![(a : ZMod p), v₀; 0, v₁] : ℂ) *
        qParam p (matrix_action_on_upper_half_plane (canonical_matrix_from_pair (a * d) (a, b)) τ) ^ m *
        ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p)) =
      if v₁ = ((-(m / a) : ℤ) : ZMod p) then if (a : ℤ) ∣ m then
        (a : ℂ) * c ψ m !![(a : ZMod p), v₀; 0, v₁] *
          (ZMod.stdAddChar v₀ * qParam p τ ^ (m / a)) ^ d else 0 else 0 := by
    intro v₁
    by_cases hc : c ψ m !![(a : ZMod p), v₀; 0, v₁] = 0
    · simp [hc]
    obtain ⟨s, hs, hiff⟩ := H.coefficient_support_divisibility hψ ha v₀ v₁ hc
    simp_rw [mul_assoc (c ψ m _ : ℂ)]
    rw [← Finset.mul_sum, gauss_sum_evaluation ha hd v₀ v₁ hs, ← ite_and]
    by_cases h : (a : ℤ) ∣ s
    · obtain ⟨⟨n, rfl⟩, boolean_component_weight⟩ := hiff.1 h
      rw [ite_eq_left h, ite_eq_left ⟨boolean_component_weight, dvd_mul_right _ _⟩, mul_pow,
        Int.mul_ediv_cancel_left _ (by exact_mod_cast ha.ne'), qParam, ← Complex.exp_int_mul,
        ← Complex.exp_nat_mul]
      rw [show (d : ℂ) * (n * (2 * π * Complex.I * τ / (p : ℝ))) =
        2 * π * Complex.I * ((a * n : ℤ) : ℂ) * d * τ / (a * p) by push_cast; field_simp]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h'.symm), mul_zero, mul_zero]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun v₁ _ => key v₁, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), matrix_entry_valuation_height_bounds_5, Int.cast_natCast]

private theorem good_coefficient_system.hasSum_power_series_coefficient (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (i : ℕ) {d : ℕ} (hd : 0 < d) (v₀ : ZMod p) (τ : ℍ) :
    HasSum (fun j : ℕ => ((i + 1 : ℕ) : ℂ) * fourier_index_shift c ψ m₀ (i, v₀, j) * qparam_power_term m₀ τ (i, v₀, j) ^ d)
      (∑ b ∈ Finset.range (i + 1), ∑ v₁ : ZMod p, F ψ !![((i + 1 : ℕ) : ZMod p), v₀; 0, v₁]
        (matrix_action_on_upper_half_plane (canonical_matrix_from_pair ((i + 1) * d) (i + 1, b)) τ) *
        ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p))) := by
  have ha : ((i + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have h := hasSum_sum (s := Finset.range (i + 1)) fun b _ =>
    hasSum_sum (s := Finset.univ) fun (v₁ : ZMod p) _ =>
      (H.fourier_expansion_of_F hψ !![((i + 1 : ℕ) : ZMod p), v₀; 0, v₁]
        (matrix_action_on_upper_half_plane (canonical_matrix_from_pair ((i + 1) * d) (i + 1, b)) τ)).mul_right
        (ZMod.stdAddChar (v₀ * (d : ZMod p) - v₁ * (b : ZMod p)))
  simp only [H.double_sum_coefficient_identity_valuation_height_bounds_5 hψ i.succ_pos hd] at h
  have hg : Function.Injective fun j : ℕ => ((i + 1 : ℕ) : ℤ) * ((j : ℤ) - m₀) := fun j k hjk => by
    simpa using mul_left_cancel₀ ha hjk
  rw [← hg.hasSum_iff] at h
  · refine h.congr_fun fun j => ?_
    simp only [Function.comp_apply, fourier_index_shift, qparam_power_term, cocycle_eval]
    rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ ha, ← mul_neg, neg_sub,
      neg_sub]
  · intro m hm
    refine ite_eq_right_iff.2 fun ⟨n, hn⟩ => ?_
    have h1 : n < -(m₀ : ℤ) := by
      by_contra h1; exact hm ⟨(n + m₀).toNat, by simp only [hn]; congr 1; omega⟩
    rw [(H.2.2 ψ hψ).2.2.2.1 m _ (by rw [hn]; push_cast; nlinarith), Int.cast_zero, mul_zero,
      zero_mul]

private theorem good_coefficient_system.triple_sum_to (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (τ : ℍ) (M : ℕ) :
    HasSum (fun x : ℕ × ZMod p × ℕ => log_series_coeff (x.1 + 1) (fourier_index_shift c ψ m₀ x) (qparam_power_term m₀ τ x) M)
      (def_modified_sum F ψ M τ) := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp [log_series_coeff, def_modified_sum]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let R : ℕ → ZMod p → ℂ := fun a v₀ => ∑ b ∈ Finset.range a, ∑ v₁ : ZMod p,
    F ψ !![(a : ZMod p), v₀; 0, v₁] (matrix_action_on_upper_half_plane (canonical_matrix_from_pair M (a, b)) τ) *
      ZMod.stdAddChar (v₀ * ((M / a : ℕ) : ZMod p) - v₁ * (b : ZMod p))
  have hR : def_modified_sum F ψ M τ = ∑ a ∈ M.divisors, ∑ v₀, -(M : ℂ)⁻¹ * R a v₀ := by
    rw [def_modified_sum, reduced_fraction_pairs, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hf : (Finset.range M).filter (· < a) = Finset.range a := by
      have := Nat.divisor_le ha
      ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hf, ← Finset.mul_sum, Finset.sum_comm]
    simp only [p_trace_formula]
    rw [← Finset.mul_sum, ← mul_assoc, show -((p : ℂ) / M) * (p : ℂ)⁻¹ = -(M : ℂ)⁻¹ by field_simp]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [canonical_matrix_from_pair, finTwoArrowEquiv_symm_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_natCast, Int.cast_zero]
  rw [hR]
  refine (hasSum_sum fun a ha => hasSum_sum fun v₀ _ => (?_ : HasSum (fun x : ℕ × ZMod p × ℕ =>
    if a = x.1 + 1 then if v₀ = x.2.1 then
      log_series_coeff (x.1 + 1) (fourier_index_shift c ψ m₀ x) (qparam_power_term m₀ τ x) M else 0 else 0) _)).congr_fun
    fun x => ?_
  · obtain ⟨d, rfl⟩ := Nat.dvd_of_mem_divisors ha
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_mem_divisors ha).ne'
    have hg : Function.Injective fun j : ℕ => (i, v₀, j) := fun j k h => by simpa using h
    rw [← hg.hasSum_iff]
    · have h := (H.hasSum_power_series_coefficient hψ i (Nat.pos_of_mul_pos_left hM) v₀ τ).mul_left
        (-(((i + 1) * d : ℕ) : ℂ)⁻¹)
      simp only [R, Nat.mul_div_cancel_left _ i.succ_pos]
      refine h.congr_fun fun j => ?_
      simp only [Function.comp_apply, ite_true, log_series_coeff, dvd_mul_right,
        Nat.mul_div_cancel_left _ i.succ_pos]
      ring
    · rintro ⟨i', b, j⟩ hx
      simp only [ite_eq_right_iff, add_left_inj]
      rintro rfl rfl
      exact absurd ⟨j, rfl⟩ hx
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Nat.mem_divisors]
    by_cases h : x.1 + 1 ∣ M <;> simp [h, hM.ne', log_series_coeff]

theorem good_coefficient_system.existence_modular_function_properties (H : good_coefficient_system t N₀ m₀ c F) :
    ∃ h : subgroup_type p → ℕ → ℍ → ℂ, (∀ ψ M, MDiff (h ψ M)) ∧
      (∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ (g : SL(2, ℤ)) M τ,
        h (g.1.map ((↑) : ℤ → ZMod p) * ψ) M (g • τ) = h ψ M τ) ∧
      ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ τ₂ : ℍ, ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
        Summable (fun M => h ψ M τ₂ * qParam p τ₁ ^ M) ∧
          eisenstein_series_factor c ψ m₀ τ₁ τ₂ = Complex.exp (∑' M, h ψ M τ₂ * qParam p τ₁ ^ M) := by
  classical
  refine ⟨fun ψ M => if ψ.submodule_predicate_via_naturals t then def_modified_sum F ψ M else 0, fun ψ M => ?_,
    fun ψ hψ g M τ => ?_, fun ψ hψ τ₂ => ?_⟩
  · dsimp only
    split_ifs with hψ
    · exact H.modified_sum_meromorphic hψ M
    · exact mdifferentiable_const
  · simp only [hψ.left (ne_of_eq_of_ne (sl2z_det_mod_p g) one_ne_zero), hψ, ite_true, H.theta_coeff_SL2_invariance hψ]
  · obtain ⟨Y, hY⟩ := H.qexp_tail_bound_summable hψ τ₂
    refine ⟨Y, fun τ₁ hτ => ?_⟩
    obtain ⟨hy, hs⟩ := hY τ₁ hτ
    obtain ⟨S, h₁, h₂⟩ := multi_log_series_swap (fun x : ℕ × ZMod p × ℕ => x.1.succ_pos) hy hs
      (H.triple_sum_to hψ τ₂)
    simp only [hψ, ite_true]
    exact ⟨h₂.summable, by rw [h₂.tsum_eq, H.log_exp_identity hψ hy h₁]⟩

end modular_forms_core.E
