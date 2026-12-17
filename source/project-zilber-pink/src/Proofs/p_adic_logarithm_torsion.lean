import Mathlib
import Proofs.lie_adjugation_intertwining_2
import Proofs.matrix_mod_three
import Proofs.padic_exponential_convergence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular NormedSpace IsUltrametricDist
open scoped Nat

variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def units_ball_submonoid (l : ℕ) [Fact l.Prime] (n : ℕ) : Submonoid (sq_matrix n ℚ_[l]) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ∃ x', ‖x'‖ ≤ 1 ∧ x * x' = 1 ∧ x' * x = 1}
  mul_mem' := by
    rintro a b ⟨ha, a', ha', e1, e2⟩ ⟨hb, b', hb', f1, f2⟩
    refine ⟨(matrix_norm_mul_le a b).trans (mul_le_one₀ ha (norm_nonneg _) hb), b' * a', (matrix_norm_mul_le b' a').trans
      (mul_le_one₀ hb' (norm_nonneg _) ha'), ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc b, f1, one_mul, e1]
    · rw [mul_assoc, ← mul_assoc a', e2, one_mul, f2]
  one_mem' := ⟨sum_cubic_bound, 1, sum_cubic_bound, one_mul 1, one_mul 1⟩

theorem units_ball_is_is_dedekind_ring : shift_le_out (units_ball_submonoid l n) := fun x ⟨h, x', h', e1, e2⟩ => ⟨h, x', ⟨h', x, h, e2, e1⟩, e1, e2⟩

theorem integral_element_power {L : structure_alt_jac n} {g : sq_matrix n ℚ_[l]} (h : parabolic_automorphism_structure L g) (k : ℕ) : parabolic_automorphism_structure L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem padic_log_convergence {δ : sq_matrix n ℚ_[l]} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ X, Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (δ ^ (l ^ j) - 1)) atTop (𝓝 X) := by
  obtain ⟨a, X, ha, hX, -⟩ := theta_log_map h
  refine ⟨X, hX.congr fun j => ?_⟩
  rw [← ha j, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ p_adic_prime_nonzero), one_smul]

theorem torsion_element_power_close_to_one {L : structure_alt_jac n} {g : sq_matrix n ℚ_[l]} (hK : unitary_condition L g) :
    ∃ m : ℕ, 0 < m ∧ ‖g ^ m - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
  have hu : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hK.1.1
  have mem : g ∈ units_ball_submonoid l n := ⟨(nat_le_pow_T zero_le_one).2 hK.2.1, g⁻¹, (nat_le_pow_T zero_le_one).2 hK.2.2,
    Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩
  have e : (0 : ℝ) < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos height_zero_real 2
  obtain ⟨j, hj, d⟩ := nat_poly_bound_growth_bound_predicates units_ball_is_is_dedekind_ring mem e
  exact ⟨j, hj, d.le⟩

theorem existence_logarithm_element {L : structure_alt_jac n} {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {g : sq_matrix n ℚ_[l]} (hK : unitary_condition L g) : ∃ a, auxiliary_structure_hypotheses_transcendence_flatness_framework L g a := by
  obtain ⟨m, hm, hd⟩ := torsion_element_power_close_to_one hK
  obtain ⟨a, X, ha, hX, -⟩ := theta_log_map hd
  have hg : parabolic_automorphism_structure L g := hK.1.2
  obtain ⟨y, hy⟩ := almost_complex_lattice_automorphic.E.mod_three_cancellation_stabilizer.shift_deriv left_kernel_of_one_minus_eps X (fun k => (l : ℚ_[l]) ^ k) a
    (fun k => ⟨pow_ne_zero _ p_adic_prime_nonzero, by rw [ha k]; exact integral_element_power (integral_element_power hg m) _⟩) l_pow_tendsto_zero hX
  refine ⟨y, m, hm, ?_⟩
  rw [← hy]
  refine hX.congr fun j => ?_
  rw [pow_mul, ← ha j, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ p_adic_prime_nonzero), one_smul]

theorem scaling_limit_by_integer {h Y : sq_matrix n ℚ_[l]}
    (hY : Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (l ^ j) - 1)) atTop (𝓝 Y)) (k : ℕ) :
    Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (k * l ^ j) - 1)) atTop (𝓝 ((k : ℚ_[l]) • Y)) := by
  set A := fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (l ^ j) - 1) with hA
  set x := fun j : ℕ => ((l : ℚ_[l]) ^ j) • A j with hx
  have hxe : ∀ j, h ^ (l ^ j) = 1 + x j := fun j => by
    simp only [hx, hA, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (p_adic_prime_nonzero (l := l))), one_smul, add_sub_cancel]
  have x0 : Tendsto x atTop (𝓝 0) := by simpa using (l_pow_tendsto_zero (l := l)).smul hY
  have norm_x_tendsto_zero : Tendsto (fun j => ‖x j‖) atTop (𝓝 0) := by simpa using x0.norm
  have ev : ∀ᶠ j in atTop, ‖x j‖ ≤ 1 := norm_x_tendsto_zero.eventually (Iic_mem_nhds zero_lt_one)
  have : ∀ j, ∃ c : sq_matrix n ℚ_[l], ‖x j‖ ≤ 1 → ‖c‖ ≤ ‖x j‖ ∧ (1 + x j) ^ k = 1 + k • x j + c * x j := fun j => by
    by_cases hj : ‖x j‖ ≤ 1
    · obtain ⟨c, hc⟩ := nat_pow_le_exp hj k
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' hj⟩
  choose c hc using this
  have c0 : Tendsto c atTop (𝓝 0) := squeeze_zero_norm' (ev.mono fun j hj => (hc j hj).1) norm_x_tendsto_zero
  have lim := (hY.const_smul (k : ℚ_[l])).add (c0.mul hY)
  rw [zero_mul, add_zero] at lim
  clear_value x A
  refine lim.congr' (ev.mono fun j hj => ?_)
  have e2 := (hc j hj).2
  show (k : ℚ_[l]) • A j + c j * A j = ((l : ℚ_[l]) ^ j)⁻¹ • (h ^ (k * l ^ j) - 1)
  have hl : ((l : ℚ_[l]) ^ j) ≠ 0 := pow_ne_zero _ p_adic_prime_nonzero
  have ex : x j = (l : ℚ_[l]) ^ j • A j := by rw [hx]
  rw [mul_comm k, pow_mul, hxe, e2, add_assoc, add_sub_cancel_left, ex, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ_[l]]
  simp only [smul_add, smul_smul]
  rw [inv_mul_cancel₀ hl, one_smul, mul_left_comm, inv_mul_cancel₀ hl, mul_one]

theorem logarithm_unique_up_to_rational {L : structure_alt_jac n} {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {g : sq_matrix n ℚ_[l]} {a a' : vec_2 n ℚ_[l]}
    (ha : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a) (ha' : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a') : ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a := by
  obtain ⟨m, hm, ta⟩ := ha
  obtain ⟨m', hm', chain_tails_property⟩ := ha'
  have t1 := scaling_limit_by_integer (h := g ^ m) (ta.congr fun j => by rw [pow_mul]) m'
  have t2 := scaling_limit_by_integer (h := g ^ m') (chain_tails_property.congr fun j => by rw [pow_mul]) m
  have e : (m' : ℚ_[l]) • ad L ℚ_[l] a = (m : ℚ_[l]) • ad L ℚ_[l] a' := by
    refine tendsto_nhds_unique t1 (t2.congr fun j => ?_)
    rw [← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc, mul_comm m m']
  have hm0 : (m : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  refine ⟨(m' : ℚ) / m, by positivity, ad_L_injective_char_zero left_kernel_of_one_minus_eps ?_⟩
  rw [ad_smul_linear_bilinear_symplectic_bounds, show ad L ℚ_[l] a' = (m : ℚ_[l])⁻¹ • ((m : ℚ_[l]) • ad L ℚ_[l] a') by
    rw [smul_smul, inv_mul_cancel₀ hm0, one_smul], ← e, smul_smul]
  congr 1
  push_cast
  rw [div_eq_mul_inv, mul_comm]

theorem adjoins_to_algebra_generated_by_g {L : structure_alt_jac n} {g : sq_matrix n ℚ_[l]} {a : vec_2 n ℚ_[l]} (ha : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a) :
    ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} := by
  obtain ⟨m, -, ta⟩ := ha
  have hc : IsClosed ((Algebra.adjoin ℚ_[l] {g}).toSubmodule : Set (sq_matrix n ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  refine hc.mem_of_tendsto ta (Eventually.of_forall fun j => ?_)
  show _ ∈ Algebra.adjoin ℚ_[l] {g}
  exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _
    (Algebra.self_mem_adjoin_singleton _ _) _) (Subalgebra.one_mem _)) _


theorem factorial_norm_lower_bound (m : ℕ) (hm : m ≠ 0) : ‖(l : ℚ_[l])‖ ^ (m - 1) ≤ ‖((m ! : ℕ) : ℚ_[l])‖ := by
  have boolean_component_weight := padicValNat_factorial_lt_of_ne_zero (p := l) hm
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have nd : ¬ ((l : ℤ) ^ (padicValNat l m ! + 1) ∣ (m ! : ℤ)) := fun h =>
    pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero m) (by exact_mod_cast h)
  have h1 : ¬ ‖((m ! : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((padicValNat l m ! + 1 : ℕ) : ℤ)) := fun h =>
    nd ((Padic.norm_int_le_pow_iff_dvd _ _).1 h)
  rw [Padic.norm_le_pow_iff_norm_lt_pow_add_one] at h1
  push_neg at h1
  have e : (-((padicValNat l m ! + 1 : ℕ) : ℤ) + 1) = -((padicValNat l m ! : ℕ) : ℤ) := by push_cast; ring
  rw [e, _root_.zpow_neg, zpow_natCast] at h1
  rw [Padic.norm_p, inv_pow]
  calc ((l : ℝ) ^ (m - 1))⁻¹ ≤ ((l : ℝ) ^ (padicValNat l m !))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ l_ne_one (by omega))
    _ ≤ _ := by simpa using h1

theorem scaled_power_norm_bound_lie_adjugation_intertwining {x : sq_matrix n ℚ_[l]} (m : ℕ) (hm : m ≠ 0) :
    ‖((m ! : ℚ_[l]))⁻¹ • x ^ m‖ ≤ ‖x‖ * (‖x‖ / ‖(l : ℚ_[l])‖) ^ (m - 1) := by
  have p0 := height_zero_real (l := l)
  rw [norm_smul, norm_inv]
  have f := factorial_norm_lower_bound (l := l) m hm
  have fpos : 0 < ‖((m ! : ℕ) : ℚ_[l])‖ := lt_of_lt_of_le (by positivity) f
  have witt_index_inl : ‖x ^ m‖ ≤ ‖x‖ * ‖x‖ ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)]
    exact norm_pow_le' x (Nat.pos_of_ne_zero hm)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, ← mul_assoc]
  calc ‖(l : ℚ_[l])‖ ^ (m - 1) * ‖((m ! : ℕ) : ℚ_[l])‖⁻¹ * ‖x ^ m‖
      ≤ ‖((m ! : ℕ) : ℚ_[l])‖ * ‖((m ! : ℕ) : ℚ_[l])‖⁻¹ * ‖x ^ m‖ := by gcongr
    _ = ‖x ^ m‖ := by rw [mul_inv_cancel₀ fpos.ne', one_mul]
    _ ≤ _ := witt_index_inl


theorem close_to_one_norm_bound {g : sq_matrix n ℚ_[l]} (h : E.approx_pair_polynomial_approximation_bounds_2 (l : ℝ)⁻¹ g 1) : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
  have p2 : (0 : ℝ) ≤ ‖(l : ℚ_[l])‖ ^ 2 := by positivity
  refine (nat_le_pow_T p2).2 fun i j => ?_
  have hij := h i j
  rw [Padic.norm_p, inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Padic.norm_le_pow_iff_norm_lt_pow_add_one]
  convert hij using 1
  rw [show (-((2 : ℕ) : ℤ) + 1) = -1 by norm_num, _root_.zpow_neg, zpow_one]

theorem power_close_to_one_bound {g : sq_matrix n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (k : ℕ) :
    ‖g ^ (l ^ k) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) := by
  have p0 := height_zero_real (l := l)
  have p1 := height_one_real (l := l)
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨y, hy⟩ : ∃ y, y = g ^ l ^ k - 1 := ⟨_, rfl⟩
    have hg : g ^ l ^ k = 1 + y := by rw [hy]; abel
    rw [← hy] at ih
    have hx1 : ‖y‖ ≤ 1 := ih.trans (pow_le_one₀ p0.le p1.le)
    obtain ⟨c, hc, e⟩ := nat_pow_le_exp hx1 l
    have eq : g ^ l ^ (k + 1) - 1 = (l : ℚ_[l]) • y + c * y := by
      rw [pow_succ, pow_mul, hg, e, ← Nat.cast_smul_eq_nsmul ℚ_[l]]
      abel
    rw [eq]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · calc ‖(l : ℚ_[l]) • y‖ = ‖y‖ * ‖(l : ℚ_[l])‖ := by rw [norm_smul, mul_comm]
        _ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) * ‖(l : ℚ_[l])‖ := mul_le_mul_of_nonneg_right ih p0.le
        _ = _ := by ring
    · calc ‖c * y‖ ≤ ‖c‖ * ‖y‖ := norm_mul_le _ _
        _ ≤ ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) * ‖(l : ℚ_[l])‖ ^ (k + 2) := mul_le_mul ih ih (norm_nonneg _) (by positivity)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_of_le_one p0.le p1.le (by omega)

theorem limit_of_scaled_sequence_bound {g X : sq_matrix n ℚ_[l]} {b : ℕ → sq_matrix n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (hb : ∀ k, 1 + (l : ℚ_[l]) ^ k • b k = g ^ l ^ k) (hX : Tendsto b atTop (𝓝 X)) : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
  have p0 := height_zero_real (l := l)
  have make_tuple : ∀ k, ‖b k‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := fun k => by
    have e : b k = ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1) := by
      rw [← hb k, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ p_adic_prime_nonzero), one_smul]
    rw [e, norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact power_close_to_one_bound h k
  exact le_of_tendsto' hX.norm make_tuple

theorem exp_series_radius_lower_bound {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸] :
    ((‖(l : ℚ_[l])‖₊ : NNReal) : ENNReal) ≤ (expSeries ℚ_[l] 𝔸).radius :=
  (expSeries ℚ_[l] 𝔸).le_radius_of_bound (‖(l : ℚ_[l])‖⁻¹ * max 1 ‖(1 : 𝔸)‖) fun m => by
    have h : ‖expSeries ℚ_[l] 𝔸 m‖ ≤ ‖((m ! : ℚ_[l]))⁻¹‖ * max 1 ‖(1 : 𝔸)‖ :=
      (norm_smul_le _ (ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[l] m 𝔸)).trans
        (mul_le_mul_of_nonneg_left ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (bounded_factorial_instance m) (by positivity)

theorem exp_series_converges_small_norm {x : sq_matrix n ℚ_[l]} (h : ‖x‖ < ‖(l : ℚ_[l])‖) :
    x ∈ Metric.eball (0 : sq_matrix n ℚ_[l]) (expSeries ℚ_[l] (sq_matrix n ℚ_[l])).radius := by
  rw [Metric.mem_eball, edist_zero_right]
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 (by simpa using h))) exp_series_radius_lower_bound

theorem exp_series_summable_bound {x : sq_matrix n ℚ_[l]} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    Summable fun m : ℕ => ((m ! : ℚ_[l]))⁻¹ • x ^ m := (exp_series_summable_small_norm h).of_norm

theorem exp_equals_tsum (x : sq_matrix n ℚ_[l]) : exp x = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • x ^ m :=
  congrFun (exp_eq_tsum (𝕂 := ℚ_[l])) x

theorem norm_tsum_le_uniform_bound {f : ℕ → sq_matrix n ℚ_[l]} (hf : Summable f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ‖f m‖ ≤ C) :
    ‖∑' m, f m‖ ≤ C :=
  le_of_tendsto' hf.hasSum.tendsto_sum_nat.norm fun k =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun m _ => h m

theorem exp_minus_one_minus_x_bound {x : sq_matrix n ℚ_[l]} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ‖exp x - 1 - x‖ ≤ ‖x‖ * (‖x‖ / ‖(l : ℚ_[l])‖) := by
  have p0 := height_zero_real (l := l)
  have p1 := height_one_real (l := l)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → sq_matrix n ℚ_[l], f = fun m => ((m ! : ℚ_[l]))⁻¹ • x ^ m := ⟨_, rfl⟩
  have s : Summable f := by rw [hf]; exact exp_series_summable_bound h
  have s1 : Summable fun m => f (m + 1) := (summable_nat_add_iff 1).2 s
  have s2 : Summable fun m => f (m + 1 + 1) := (summable_nat_add_iff 1).2 s1
  have f_i_nonzero : f 0 = 1 := by rw [hf]; simp
  have f1 : f (0 + 1) = x := by rw [hf]; simp
  have single_dot_prod : ‖x‖ / ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [div_le_one p0]
    exact h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  have ex : exp x = ∑' m, f m := by rw [exp_equals_tsum, hf]
  rw [ex, s.tsum_eq_zero_add, s1.tsum_eq_zero_add, f_i_nonzero, f1]
  have ad_orthogonality : ∀ T : sq_matrix n ℚ_[l], 1 + (x + T) - 1 - x = T := fun T => by abel
  rw [ad_orthogonality]
  refine norm_tsum_le_uniform_bound s2 (by positivity) fun m => ?_
  have tm : f (m + 1 + 1) = ((((m + 1 + 1) ! : ℕ) : ℚ_[l]))⁻¹ • x ^ (m + 1 + 1) := by rw [hf]
  rw [tm]
  refine (scaled_power_norm_bound_lie_adjugation_intertwining (m + 1 + 1) (by omega)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show m + 1 + 1 - 1 = m + 1 by omega]
  exact pow_le_of_le_one (by positivity) single_dot_prod (by omega)

theorem exp_minus_one_norm_le_x {x : sq_matrix n ℚ_[l]} (h : ‖x‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ‖exp x - 1‖ ≤ ‖x‖ := by
  have p0 := height_zero_real (l := l)
  have p1 := height_one_real (l := l)
  have single_dot_prod : ‖x‖ / ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [div_le_one p0]
    exact h.trans (pow_le_of_le_one p0.le p1.le two_ne_zero)
  have := norm_add_le_max (exp x - 1 - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le ((exp_minus_one_minus_x_bound h).trans (mul_le_of_le_one_right (norm_nonneg _) single_dot_prod)) le_rfl)

theorem exp_nsmul_eq_pow {x : sq_matrix n ℚ_[l]} (h : ‖x‖ < ‖(l : ℚ_[l])‖) (N : ℕ) : exp (N • x) = exp x ^ N := by
  induction N with
  | zero => simp [exp_zero]
  | succ N ih =>
    rw [succ_nsmul]
    have cm : Commute (N • x) x := by simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]
    refine (exp_add_of_commute_of_mem_ball (𝕂 := ℚ_[l]) cm
      (exp_series_converges_small_norm ((IsUltrametricDist.norm_nsmul_le x N).trans_lt h)) (exp_series_converges_small_norm h)).trans ?_
    exact (congrArg (· * exp x) ih).trans (pow_succ _ _).symm

theorem exp_in_adjoin (y : sq_matrix n ℚ_[l]) : exp y ∈ Algebra.adjoin ℚ_[l] {y} := by
  rw [exp_equals_tsum]
  by_cases hs : Summable fun m : ℕ => ((m ! : ℚ_[l]))⁻¹ • y ^ m
  · have hc : IsClosed ((Algebra.adjoin ℚ_[l] {y}).toSubmodule : Set (sq_matrix n ℚ_[l])) :=
      Submodule.closed_of_finiteDimensional _
    refine hc.mem_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun k => ?_)
    show _ ∈ Algebra.adjoin ℚ_[l] {y}
    exact Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _
      (Algebra.self_mem_adjoin_singleton _ _) _) _
  · rw [tsum_eq_zero_of_not_summable hs]
    exact Subalgebra.zero_mem _

theorem adjoin_element_commutes {g y : sq_matrix n ℚ_[l]} (hy : y ∈ Algebra.adjoin ℚ_[l] {g}) : Commute y g := by
  have h := Algebra.adjoin_le_centralizer_centralizer ℚ_[l] ({g} : Set (sq_matrix n ℚ_[l])) hy
  rw [Subalgebra.mem_centralizer_iff] at h
  have hg : g ∈ (Subalgebra.centralizer ℚ_[l] ({g} : Set (sq_matrix n ℚ_[l])) : Set (sq_matrix n ℚ_[l])) :=
    (Subalgebra.mem_centralizer_iff _).2 fun z hz => by rw [Set.mem_singleton_iff.1 hz]
  exact (h g hg).symm

theorem adjoin_lie_element_in_adjoin {L : structure_alt_jac n} {J : vec_2 n ℝ} {g : sq_matrix n ℚ_[l]} {a : vec_2 n ℚ_[l]} (ha : auxiliary_structure_hypotheses_transcendence_flatness_framework L g a)
    (hN : E.approx_pair_polynomial_approximation_bounds_2 (l : ℝ)⁻¹ g 1) : g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a} := by
  have p0 := height_zero_real (l := l)
  have p1 := height_one_real (l := l)
  have hg := close_to_one_norm_bound hN
  obtain ⟨b, X, hb, hX, -⟩ := theta_log_map hg
  have h_witness_72 := limit_of_scaled_sequence_bound hg hb hX
  have linear_le_tower : ‖(l : ℚ_[l])‖ ^ 2 < ‖(l : ℚ_[l])‖ := by nlinarith
  have h_aeval_zero_2 : ‖X‖ < ‖(l : ℚ_[l])‖ := h_witness_72.trans_lt linear_le_tower
  have h_n_le_x_2 : ‖-X‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by rwa [norm_neg]
  have tX : Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (l ^ j) - 1)) atTop (𝓝 X) :=
    hX.congr fun j => by rw [← hb j, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ p_adic_prime_nonzero), one_smul]
  obtain ⟨m, hm, ta⟩ := ha
  have h_dvd_count : ad L ℚ_[l] a = (m : ℚ_[l]) • X := tendsto_nhds_unique ta (scaling_limit_by_integer tX m)
  have h_analytic_at : X ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a} := by
    have hm0 : (m : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [show X = (m : ℚ_[l])⁻¹ • ad L ℚ_[l] a by rw [h_dvd_count, smul_smul, inv_mul_cancel₀ hm0, one_smul]]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
  have sub : Algebra.adjoin ℚ_[l] {X} ≤ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 h_analytic_at)
  have h_idempotent : exp X * exp (-X) = 1 := by
    have := exp_add_of_commute_of_mem_ball (𝕂 := ℚ_[l]) (Commute.neg_right (Commute.refl X)) (exp_series_converges_small_norm h_aeval_zero_2)
      (exp_series_converges_small_norm (by rwa [norm_neg]))
    rw [add_neg_cancel, exp_zero] at this
    exact this.symm
  have indep_transfer_2 : X ∈ Algebra.adjoin ℚ_[l] {g} := by
    have hc : IsClosed ((Algebra.adjoin ℚ_[l] {g}).toSubmodule : Set (sq_matrix n ℚ_[l])) :=
      Submodule.closed_of_finiteDimensional _
    refine hc.mem_of_tendsto tX (Eventually.of_forall fun j => ?_)
    show _ ∈ Algebra.adjoin ℚ_[l] {g}
    exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _
      (Algebra.self_mem_adjoin_singleton _ _) _) (Subalgebra.one_mem _)) _
  have h_g_matrix_form : exp (-X) ∈ Algebra.adjoin ℚ_[l] {g} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (Subalgebra.neg_mem _ indep_transfer_2)) (exp_in_adjoin (-X))
  have exp_neg_commute : Commute (exp (-X)) g := adjoin_element_commutes h_g_matrix_form
  obtain ⟨u, hu⟩ : ∃ u, u = exp (-X) * g := ⟨_, rfl⟩
  have h_encode_eq : ‖exp (-X) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := (exp_minus_one_norm_le_x h_n_le_x_2).trans h_n_le_x_2
  have h_error_bounds_2 : ‖exp (-X)‖ ≤ 1 := by
    have := norm_add_le_max (exp (-X) - 1) 1
    rw [sub_add_cancel] at this
    exact this.trans (max_le (h_encode_eq.trans (pow_le_one₀ p0.le p1.le)) sum_cubic_bound)
  have hu1 : ‖u - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := by
    have e : u - 1 = exp (-X) * (g - 1) + (exp (-X) - 1) := by rw [hu]; noncomm_ring
    rw [e]
    exact (norm_add_le_max _ _).trans (max_le ((coordinate_cell h_error_bounds_2 _).trans hg) h_encode_eq)
  have e1 : ∀ k : ℕ, u ^ (l ^ k) = exp (-((l : ℚ_[l]) ^ k • X)) * (1 + (l : ℚ_[l]) ^ k • b k) := fun k => by
    rw [hu, exp_neg_commute.mul_pow, hb k, ← exp_nsmul_eq_pow (by rwa [norm_neg]) (l ^ k), ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_neg]
    push_cast
    rfl
  have key : ∀ k : ℕ, ((l : ℚ_[l]) ^ k)⁻¹ • (u ^ (l ^ k) - 1) =
      ((l : ℚ_[l]) ^ k)⁻¹ • (exp (-((l : ℚ_[l]) ^ k • X)) - 1 - -((l : ℚ_[l]) ^ k • X)) + -X +
        exp (-((l : ℚ_[l]) ^ k • X)) * b k := fun k => by
    have hl : ((l : ℚ_[l]) ^ k) ≠ 0 := pow_ne_zero _ p_adic_prime_nonzero
    rw [e1 k]
    simp only [smul_sub, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hl, one_smul, mul_add, mul_one, mul_smul_comm]
    abel
  have ny : ∀ k : ℕ, ‖-((l : ℚ_[l]) ^ k • X)‖ = ‖(l : ℚ_[l])‖ ^ k * ‖X‖ := fun k => by
    rw [norm_neg, norm_smul, norm_pow]
  have h_norm_bound_5 : ∀ k : ℕ, ‖-((l : ℚ_[l]) ^ k • X)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := fun k => by
    rw [ny]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ p0.le p1.le)).trans h_witness_72
  have module_finite_bound : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (exp (-((l : ℚ_[l]) ^ k • X)) - 1 - -((l : ℚ_[l]) ^ k • X)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (((scaling_factor_existence (l := l)).mul_const (‖X‖ * ‖X‖ / ‖(l : ℚ_[l])‖)).trans_eq (by simp) :
      Tendsto (fun k : ℕ => ‖(l : ℚ_[l])‖ ^ k * (‖X‖ * ‖X‖ / ‖(l : ℚ_[l])‖)) atTop (𝓝 0))
    have conditional_select : 0 < ‖(l : ℚ_[l])‖ ^ k := by positivity
    rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ conditional_select]
    refine (exp_minus_one_minus_x_bound (h_norm_bound_5 k)).trans (le_of_eq ?_)
    rw [ny]
    field_simp
  have ek1 : Tendsto (fun k : ℕ => exp (-((l : ℚ_[l]) ^ k • X))) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => (exp_minus_one_norm_le_x (h_norm_bound_5 k)).trans_eq (ny k)) ?_
    simpa using (scaling_factor_existence (l := l)).mul_const ‖X‖
  have unit_l_adic_element : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (u ^ (l ^ k) - 1)) atTop (𝓝 0) := by
    have := (module_finite_bound.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => -X) atTop (𝓝 (-X)))).add (ek1.mul hX)
    rw [zero_add, one_mul, neg_add_cancel] at this
    exact this.congr fun k => (key k).symm
  obtain ⟨b', X', hb', hX', existence_of_differentiable_determinant_function⟩ := theta_log_map hu1
  have h_transcendence_basis_3 : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (u ^ (l ^ k) - 1)) atTop (𝓝 X') :=
    hX'.congr fun k => by rw [← hb' k, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ p_adic_prime_nonzero), one_smul]
  have h_x_prime_zero : X' = 0 := tendsto_nhds_unique h_transcendence_basis_3 unit_l_adic_element
  have u1 : u = 1 := by
    have := existence_of_differentiable_determinant_function 1 (by rw [h_x_prime_zero, zero_mul])
    rwa [mul_one, sub_eq_zero] at this
  have mem_pow_mul_E : g = exp X := by
    have : exp X * u = g := by rw [hu, ← mul_assoc, h_idempotent, one_mul]
    rw [← this, u1, mul_one]
  rw [mem_pow_mul_E]
  exact sub (exp_in_adjoin X)
theorem adjoin_generator_property_holds : p_adic_log_spectrum_bound := by
  intro n L l _ g ⟨J, left_kernel_of_one_minus_eps⟩ hK
  refine ⟨existence_logarithm_element left_kernel_of_one_minus_eps hK, fun a ha => ⟨adjoins_to_algebra_generated_by_g ha, fun a' ha' => logarithm_unique_up_to_rational left_kernel_of_one_minus_eps ha ha', fun hN => adjoin_lie_element_in_adjoin (J := J) ha hN⟩⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining
