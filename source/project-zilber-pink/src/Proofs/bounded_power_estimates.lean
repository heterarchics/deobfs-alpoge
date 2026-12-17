import Proofs.matrix_det_nullspace
import Proofs.gaussian_sum_period_domain
import Proofs.theta_norm_integrality
import Proofs.matrix_submodule_closure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series hiding map_ofReal_formula over_morphism_component_properties cast_vec_int_to_rat
open W (bounded_integral_element_conjecture_hypothesis_coercions)
open W.matrix_determinant_and_nullspace
variable {g : ℕ} {τ : triplet_structure g} {s : ℂ} {B : ℝ}

theorem root_bound {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : bounded_integral_element_conjecture_hypothesis_coercions 0 z :=
  ⟨IsIntegral.of_pow hn (h ▸ isIntegral_one), fun σ => by
    rw [norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) hn.ne', Real.exp_zero]⟩
theorem algebraic_integer_scaling (q : ℚ) : bounded_integral_element_conjecture_hypothesis_coercions 0 (ex q) := root_bound q.den_pos (by
  rw [← zpow_natCast, ← exp_mul_int, ← exp_int_one q.num]
  congr 1
  exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (Rat.den_mul_eq_num q))
theorem sum_bounded_by_exp {ι : Type} [Fintype ι] {B' : ℝ} (f : ι → ℂ) (h : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    bounded_integral_element_conjecture_hypothesis_coercions (B' + B) (∑ i, f i) := by
  simpa using linear_combination_of_evaluations (B' := B') Finset.univ (fun _ => 1) f (fun i _ => h i) (by simpa using hc)
theorem integer_bounded_in_field (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : bounded_integral_element_conjecture_hypothesis_coercions B n :=
  ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩
theorem nat_pow_le_exp (R k : ℕ) : (R : ℝ) ^ k ≤ Real.exp (k * R) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg R) (by linarith [Real.add_one_le_exp (R : ℝ)]) k
theorem height_bound_for_power (R k : ℕ) : bounded_integral_element_conjecture_hypothesis_coercions (k * R) ((R : ℂ) ^ k) := by
  simpa using integer_bounded_in_field (B := k * R) (R ^ k) (by simpa using nat_pow_le_exp R k)
theorem bounded_root {x : ℂ} {n : ℕ} (hn : 0 < n) (hB : 0 ≤ B) (h : bounded_integral_element_conjecture_hypothesis_coercions B (x ^ n)) : bounded_integral_element_conjecture_hypothesis_coercions B x :=
  ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))⟩
theorem poly_eval_comp (C k : ℕ) {x : ℝ} (h : 2 ≤ x) : C * x ^ k ≤ x ^ (C + k) := by
  rw [pow_add]
  have : (C : ℝ) ≤ 2 ^ C := by exact_mod_cast Nat.lt_two_pow_self.le
  exact mul_le_mul_of_nonneg_right (this.trans (pow_le_pow_left₀ zero_le_two h C)) (by positivity)

def holds_free_lattice_evaluation (s : ℂ) (B : ℝ) (τ : triplet_structure g) : Prop := ∀ y : fin_g_coproduct g → ℚ, bounded_integral_element_conjecture_hypothesis_coercions B (s * coefficient_true_branch τ y)

theorem all (d : gaussian_sum_period_domain.standard_and_rational_evaluation) (hτ : τ ∈ symm_implies g) {M : ℕ} (hM : 0 < M) (s0 : s ≠ 0) (h : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (s * rational_theta_series (2 * M) τ i)) :
    holds_free_lattice_evaluation (2 ^ g * s) (6 * g + B) τ := fun y => by
  obtain ⟨t1, t2⟩ := (d g).2 τ hτ
  obtain ⟨d1, d2, -⟩ := bilinear_form_shift_operator.zero_linear_map _ (-J (Fin g) ℤ) (-cast_to_complex τ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) s s0
  have hh : ∀ c, bounded_integral_element_conjecture_hypothesis_coercions B ((s • gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) (bilinear_form_shift_operator.unit_factor_two c)) := fun c => by
    have := h fun i => ⟨c i * M, by have := (c i).2; nlinarith⟩
    rw [rational_theta_series, ← t2] at this
    change bounded_integral_element_conjecture_hypothesis_coercions B (s * gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ (bilinear_form_shift_operator.unit_factor_two c))
    convert this using 3
    ext i
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [bilinear_form_shift_operator.unit_factor_two]
    push_cast
    field_simp
  choose m hm using fun i => Finset.dvd_prod_of_mem (fun i => (y i).den) (Finset.mem_univ i)
  have p : 0 < ∏ i, (y i).den := Finset.prod_pos fun i _ => (y i).den_pos
  have e : (s • gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) (bilinear_form_shift_operator.apply_group_element_at_index (∏ i, (y i).den) fun i => (y i).num * m i) = s * coefficient_true_branch τ y := by
    rw [← t2, Pi.smul_apply, smul_eq_mul]
    congr 2
    ext i
    have m0 : (m i : ℝ) ≠ 0 := by
      have := hm i ▸ p
      exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
    rw [bilinear_form_shift_operator.apply_group_element_at_index, hm i, Rat.cast_def]
    push_cast
    rw [mul_div_mul_right _ _ m0]
  rw [mul_assoc, ← e]
  refine ⟨bilinear_form_shift_operator.D.int (d1 t1) (d2 g (gaussian_sum_period_domain.two_pow_d_le_D g τ hτ)) (fun c => (hh c).1) p _, fun σ => ?_⟩
  have := bilinear_form_shift_operator.D.valuation_power_decay (d1 t1) (d2 g (gaussian_sum_period_domain.two_pow_d_le_D g τ hτ)) σ (fun c => (hh c).2 σ) p fun i => (y i).num * m i
  rw [map_mul, norm_mul, map_pow, map_ofNat, norm_pow, Complex.norm_ofNat, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
  rw [← mul_assoc, ← pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  convert nat_pow_le_exp 2 (g + Fintype.card (fin_g_coproduct g)) using 2
  simp
  ring

def vector_x {R : ℕ} (k : Fin g → Fin R) : Fin g → ℤ := fun j => (k j : ℕ)
theorem eigenspace_product_zero {R : ℕ} (hR : 0 < R) (n : ℤ) : ∑ k : Fin R, ex (n * (k : ℕ) / R) = if (R : ℤ) ∣ n then (R : ℂ) else 0 := by
  have height_zero_real : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e : ∀ k : ℕ, ex (n * k / R) = ex (n / R) ^ k := fun k => by
    rw [← zpow_natCast, ← exp_mul_int]; congr 1; push_cast; ring
  simp only [e]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have : ex (n / R) = 1 := by rw [← exp_int_one m, hm]; congr 1; push_cast; field_simp
    simp [this]
  · rw [Fin.sum_univ_eq_sum_range (fun k => ex (n / R) ^ k), geom_sum_eq, ← e, mul_div_cancel_right₀ _ height_zero_real, exp_int_one, sub_self,
      zero_div]
    intro h1
    obtain ⟨m, hm⟩ := complex_exp_eq_one_iff_int h1
    rw [div_eq_iff height_zero_real] at hm
    exact h ⟨m, by rw [mul_comm]; exact_mod_cast hm⟩
theorem multidim_character_sum {R : ℕ} (hR : 0 < R) (n : Fin g → ℤ) :
    ∑ k : Fin g → Fin R, ex (torus_fourier_theta_series.cast_vec_int_to_rat n ⬝ᵥ torus_fourier_theta_series.cast_vec_int_to_rat (vector_x k) / R) = if ∀ j, (R : ℤ) ∣ n j then (R : ℂ) ^ g else 0 := by
  have := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin R))) fun j k => ex (n j * (k : ℕ) / R)
  simp only [eigenspace_product_zero hR, Fintype.piFinset_univ, Finset.prod_ite_zero, Finset.mem_univ, true_imp_iff, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at this
  convert this.symm using 2
  simp only [ex, dotProduct, Finset.sum_div, Finset.mul_sum, exp_sum, int_vec_to_complex_entry, vector_x, Int.cast_natCast]
theorem four_R_le_A1R {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (w : Fin g → ℤ) :
    (R : ℂ) ^ g * F w = ∑ k : Fin g → Fin R, ∑ r : Fin g → Fin R, F (vector_x r) * ex (torus_fourier_theta_series.cast_vec_int_to_rat (w - vector_x r) ⬝ᵥ torus_fourier_theta_series.cast_vec_int_to_rat (vector_x k) / R) := by
  have bad_reduction_condition : (0 : ℤ) < R := Int.natCast_pos.2 hR
  obtain ⟨c, m, hc⟩ : ∃ (c : Fin g → Fin R) (m : Fin g → ℤ), w = vector_x c + (R : ℤ) • m :=
    ⟨fun i => ⟨(w i % R).toNat, (Int.toNat_lt (Int.emod_nonneg _ bad_reduction_condition.ne')).2 (Int.emod_lt_of_pos _ bad_reduction_condition)⟩, fun i => w i / R,
      funext fun i => by simp [vector_x, Int.toNat_of_nonneg (Int.emod_nonneg _ bad_reduction_condition.ne'), Int.emod_add_mul_ediv]⟩
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, multidim_character_sum hR]
  rw [Finset.sum_eq_single c, if_pos fun j => ⟨m j, by simp [hc]⟩, hc, hp, mul_comm]
  · refine fun r _ hr => (congrArg _ (if_neg fun H => hr (funext fun j => Fin.ext ?_))).trans (mul_zero _)
    have := (H j).sub (dvd_mul_right (R : ℤ) (m j))
    have := Int.eq_zero_of_abs_lt_dvd this (by
      have := (r j).2; have := (c j).2
      simp only [hc, vector_x, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_lt]; omega)
    simp only [hc, vector_x, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    omega
  · simp

def E (τ : triplet_structure g) (v : Fin g → ℂ) : ℂ := ex (v ⬝ᵥ τ *ᵥ v / 2)
theorem affine_transform (hτ : τ ∈ symm_implies g) (h : holds_free_lattice_evaluation s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, bounded_integral_element_conjecture_hypothesis_coercions 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) :
    bounded_integral_element_conjecture_hypothesis_coercions (2 * g * R + B) (R ^ g * s * ∑' w, F w * E τ (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ))) := by
  let y : (Fin g → Fin R) → fin_g_coproduct g → ℚ := fun k => Sum.elim (fun j => (vector_x k j : ℚ) / R) a
  let q : (Fin g → Fin R) × (Fin g → Fin R) → ℚ := fun p => (∑ j, (a j / 2 - vector_x p.2 j) * vector_x p.1 j) / R
  have e : ∀ w, (R : ℂ) ^ g * s * (F w * E τ (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ))) =
      ∑ p, F (vector_x p.2) * ex (q p) * (s * term τ (fun i => y p.1 i) w) := fun w => by
    rw [mul_mul_mul_comm, four_R_le_A1R hR hp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (ex _), E, term, ← exp_addition_formula, ← exp_addition_formula]
    congr 2
    change _ = _ + ((torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ)) / 2 + _ + _)
    generalize (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (torus_fourier_theta_series.cast_vec_int_to_rat w - fun i => (a i : ℂ)) / 2 = t
    rw [add_comm, add_assoc, add_left_comm]
    congr 1
    simp only [q, y, dotProduct, Finset.sum_div, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [int_vec_to_complex_entry]
    ring
  rw [← tsum_mul_left, tsum_congr e, Summable.tsum_finsetSum fun p _ =>
    ((term_series_abs_summable hτ _).of_norm.mul_left _).mul_left _]
  refine sum_bounded_by_exp _ (fun p => ?_) (by convert nat_pow_le_exp R (2 * g) using 1 <;> simp [two_mul, pow_add])
  rw [tsum_mul_left, tsum_mul_left]
  simpa [eval_monomial_eq_theta, base_scale_factor] using mul (mul (hF (vector_x p.2)) (algebraic_integer_scaling (q p))) (h (y p.1))

theorem split {N : ℕ} (hN : 0 < N) {G : (Fin g → ℤ) → ℂ} (hG : Summable G) :
    ∑' n, G n = ∑ r : Fin g → Fin N, ∑' m, G (vector_x r + (N : ℤ) • m) := by
  have : NeZero N := ⟨hN.ne'⟩
  let e : (Fin g → Fin N) × (Fin g → ℤ) ≃ (Fin g → ℤ) := (Equiv.prodComm _ _).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => (Int.divModEquiv N).symm))
  rw [← e.tsum_eq, Summable.tsum_prod (f := fun c => G (e c)) (e.summable_iff.2 hG), tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => tsum_congr fun m => congrArg G (funext fun j => ?_)
  simp [e, vector_x, Int.divModEquiv, mul_comm, add_comm]

theorem three_way_shifted_sum (hτ : τ ∈ symm_implies g) (h : holds_free_lattice_evaluation s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (X D S : Matrix (Fin g) (Fin g) ℤ)
    (hX : X * D = ((N : ℤ) ^ 2) • 1) {τ' : triplet_structure g} (h' : τ' ∈ symm_implies g)
    (e : τ' = ((N : ℂ) ^ 2)⁻¹ • ((torus_fourier_theta_series.map_ofReal_formula X)ᵀ * τ * torus_fourier_theta_series.map_ofReal_formula X + torus_fourier_theta_series.map_ofReal_formula S)) (c : separating_model_data g M) :
    bounded_integral_element_conjecture_hypothesis_coercions (g * N + (2 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + B)) ((2 * N ^ 4 * M ^ 2 : ℕ) ^ g * s * rational_theta_series M τ' c) := by
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have m0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inj : Function.Injective X.mulVec := fun a b hab => by
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := X) (fun h0 => ?_) (by rw [mulVec_sub, hab, sub_self]))
    have := congrArg det hX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact absurd this.symm (by positivity)
  rw [rational_theta_series, eval_monomial_eq_theta, base_scale_factor, split hN (term_series_abs_summable h' _).of_norm, Finset.mul_sum]
  refine sum_bounded_by_exp _ (fun r => ?_) (by simpa using nat_pow_le_exp N g)
  let u : (Fin g → ℤ) → Fin g → ℤ := fun m => (M : ℤ) • (vector_x r + (N : ℤ) • m) - vector_x (c ∘ .inr)
  let φ : (Fin g → ℤ) → ℂ := fun m => ex ((((u m ⬝ᵥ S *ᵥ u m + 2 * N ^ 2 * (u m ⬝ᵥ vector_x (c ∘ .inl)) +
    N ^ 2 * (vector_x (c ∘ .inr) ⬝ᵥ vector_x (c ∘ .inl)) : ℤ) : ℚ) / (2 * N ^ 2 * M ^ 2) : ℚ))
  have h_vanishing_factor : ∀ m v, φ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = φ m := fun m v => by
    obtain ⟨t, ht⟩ : ∃ t, u (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = u m + (2 * N ^ 2 * M ^ 2 : ℤ) • t :=
      ⟨(M * N : ℤ) • v, funext fun j => by simp [u]; ring⟩
    refine ex_periodic_mod_two (t ⬝ᵥ S *ᵥ u m + u m ⬝ᵥ S *ᵥ t + 2 * N ^ 2 * M ^ 2 * (t ⬝ᵥ S *ᵥ t) + 2 * N ^ 2 * (t ⬝ᵥ vector_x (c ∘ .inl))) ?_
    simp only [ht, add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have sh : ∀ m v, X *ᵥ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • D *ᵥ v) = X *ᵥ m + ((2 * N ^ 4 * M ^ 2 : ℕ) : ℤ) • v := fun m v => by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hX, smul_mulVec, one_mulVec, smul_smul]
    congr 2
    push_cast
    ring
  convert affine_transform hτ h (R := 2 * N ^ 4 * M ^ 2) (by positivity) (F := Function.extend X.mulVec φ 0) (fun w => ?_) (fun w v => ?_)
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) using 2
  · refine Eq.trans (tsum_congr fun m => ?_) (inj.tsum_eq fun w hw => by_contra fun H => hw
      (mul_eq_zero_of_left (Function.extend_apply' φ (0 : (Fin g → ℤ) → ℂ) w H) _))
    have e1 : torus_fourier_theta_series.cast_vec_int_to_rat (vector_x r + (N : ℤ) • m) - (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ .inr = (M : ℂ)⁻¹ • torus_fourier_theta_series.cast_vec_int_to_rat (u m) := by
      ext j; simp [u, int_vec_to_complex_entry, vector_x]; field_simp
    have e2 : ∀ f : Fin g → fin_g_coproduct g, (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ f = (M : ℂ)⁻¹ • torus_fourier_theta_series.cast_vec_int_to_rat (vector_x (c ∘ f)) := fun f => by
      ext j; simp [int_vec_to_complex_entry, vector_x]; field_simp
    have g_inverse_lipschitz : (torus_fourier_theta_series.cast_vec_int_to_rat (X *ᵥ m) - fun i => ((-((X *ᵥ u 0) i : ℚ) / (N * M) : ℚ) : ℂ)) = ((N : ℂ) * M)⁻¹ • torus_fourier_theta_series.map_ofReal_formula X *ᵥ torus_fourier_theta_series.cast_vec_int_to_rat (u m) := by
      have : u m = u 0 + (N * M : ℤ) • m := funext fun j => by simp [u]; ring
      rw [int_matrix_vec_mul_compat_complex, this, mulVec_add, mulVec_smul]
      ext j; simp [int_vec_to_complex_entry]; field_simp; ring
    rw [inj.extend_apply, E, g_inverse_lipschitz, term, e1, e2, e2, ← exp_addition_formula, e]
    congr 1
    simp only [smul_mulVec, add_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec _ (torus_fourier_theta_series.map_ofReal_formula X)ᵀ, vecMul_transpose, int_matrix_vec_mul_compat_complex S, dot_product_preserves_integers]
    push_cast
    field_simp
    ring
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [inj.extend_apply]
      exact algebraic_integer_scaling _
    · rw [Function.extend_apply' _ _ _ H]
      exact integrable_zero_2
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, h_vanishing_factor]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
