module
public import Proofs.modular_valuation_height
public import Proofs.q_expansion_conjecture_2
import Proofs.sl2z_theta_modular_action
import Proofs.valuation_ramification_sum
import Proofs.q_expansion_conjecture
import Proofs.q_expansion_algebra

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal Manifold

section Helpers

private lemma sl2z_mul_vec_mul_compat {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma sl2z_one_mul_vec_id {p : ℕ} (b : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b := by
  simp

private lemma sl2z_inv_mul_vec_left {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← sl2z_mul_vec_mul_compat, mul_inv_cancel, sl2z_one_mul_vec_id]

private lemma sl2z_inv_mul_vec_right {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← sl2z_mul_vec_mul_compat, inv_mul_cancel, sl2z_one_mul_vec_id]

private lemma sl2_int_mulVec_nonzero_valuation_height_bounds_5_2 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := fun h =>
  hb (by rw [← sl2z_inv_mul_vec_right g b, h, Matrix.mulVec_zero])

private lemma equivariant_function_sl2_action (det_bound : theta_modular_covariance) (k : Fin 3) {p : ℕ} [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (z : ℍ) :
    scaled_weierstrass_triple k p a (γ • z) = scaled_weierstrass_triple k p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z := by
  have h := det_bound k p γ ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z
  rwa [sl2z_inv_mul_vec_left] at h

private lemma valuation_nat_le_one_valuation_height_bounds_5_2 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private theorem delta_is_approximation (p : ℕ) :
    qparam_expansion_property p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem qparam_expansion_property.approximation_sub_constant {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : qparam_expansion_property p B f φ) (c : ℂ) :
    qparam_expansion_property p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem qparam_expansion_property.approximation_scalar_mult_valuation_height_bounds_5 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : qparam_expansion_property p B f φ) (u : ℂ) :
    qparam_expansion_property p B (fun τ => u * f τ) fun n => u * φ n := by
  refine ⟨mdifferentiable_const.mul hf.1, fun τ => ?_⟩
  convert (hf.2 τ).mul_left u using 1
  · funext n
    ring
  · ring

private theorem qparam_expansion_property.approximation_product_valuation_height_bounds_5 {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : qparam_expansion_property p a f φ) (hg : qparam_expansion_property p b g ψ) :
    qparam_expansion_property p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.hassum_cauchy_product (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private def has_approximation_in_subring (p : ℕ) (A : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ qparam_expansion_property p B f φ

private lemma qexp_one_in_subring (p : ℕ) (A : Subring ℂ) : has_approximation_in_subring p A fun _ => 1 :=
  ⟨0, fun n => if n = 0 then 1 else 0, fun n => by beta_reduce; split_ifs; exacts [A.one_mem, A.zero_mem],
    delta_is_approximation p⟩

private lemma has_approximation_in_subring.mul {p : ℕ} {A : Subring ℂ} {f g : ℍ → ℂ}
    (hf : has_approximation_in_subring p A f) (hg : has_approximation_in_subring p A g) :
    has_approximation_in_subring p A fun z => f z * g z := by
  obtain ⟨B, φ, hφ, h⟩ := hf
  obtain ⟨B', ψ, hψ, h'⟩ := hg
  exact ⟨B + B', _, fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (hψ _), qparam_expansion_property.approximation_product_valuation_height_bounds_5 h h'⟩

private lemma has_approximation_in_subring.pow {p : ℕ} {A : Subring ℂ} {f : ℍ → ℂ}
    (hf : has_approximation_in_subring p A f) (μ : ℕ) : has_approximation_in_subring p A fun z => f z ^ μ := by
  induction μ with
  | zero => simpa using qexp_one_in_subring p A
  | succ m ih => simpa only [pow_succ] using ih.mul hf

private lemma qexp_in_subring_finprod {p : ℕ} {A : Subring ℂ} {ι : Type} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, has_approximation_in_subring p A (f i)) :
    has_approximation_in_subring p A fun z => ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simpa using qexp_one_in_subring p A
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma jacobian_minus_constant_approximation (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (k : Fin 3) {p : ℕ}
    [Fact p.Prime] (A : Subring ℂ) (hA : (cyclotomic_subring p : Set ℂ) ⊆ A)
    (hM : ((power_of_twelve_p k p : ℂ))⁻¹ ∈ A) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) {c : ℂ}
    (hc : c ∈ A) : has_approximation_in_subring p A fun z => scaled_weierstrass_triple k p v z - c := by
  obtain ⟨β, hβ, exp_nilpotent_intertiner⟩ := h_w_le_lift k p v boolean_component_weight
  have omega1_relation : (power_of_twelve_p k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  refine ⟨p, fun n => ((power_of_twelve_p k p : ℂ))⁻¹ *
    (β n - if n = p then (power_of_twelve_p k p : ℂ) * c else 0), fun n => ?_, ?_⟩
  · refine A.mul_mem hM (A.sub_mem (hA (hβ n)) ?_)
    split_ifs
    exacts [A.mul_mem (natCast_mem A _) hc, A.zero_mem]
  · convert qparam_expansion_property.approximation_scalar_mult_valuation_height_bounds_5 (qparam_expansion_property.approximation_sub_constant exp_nilpotent_intertiner ((power_of_twelve_p k p : ℂ) * c))
      ((power_of_twelve_p k p : ℂ))⁻¹ using 1
    funext τ
    field_simp

private lemma jacobian_meromorphic_diff (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {b : Fin 2 → ZMod p} (hb : b ≠ 0) : MDiff (scaled_weierstrass_triple k p b) := by
  obtain ⟨β, -, exp_nilpotent_intertiner⟩ := h_w_le_lift k p b hb
  have omega1_relation : (power_of_twelve_p k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h := (qparam_expansion_property.approximation_scalar_mult_valuation_height_bounds_5 exp_nilpotent_intertiner ((power_of_twelve_p k p : ℂ))⁻¹).1
  convert h using 1
  funext τ
  field_simp

private lemma mdiff_lipschitz_local {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ z : ℍ, dist z z₀ < ε → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (z₀ : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.1 (hf z₀)
  obtain ⟨c, hc, hO⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hO.bound
  have hasFDeriv_im_of_hasDerivAt := z₀.im_pos
  refine ⟨c * (2 * z₀.im), min 1 (ε / (4 * z₀.im)), by positivity,
    lt_min one_pos (by positivity), fun z hz => ?_⟩
  have coordinate_satisfies_H : dist z z₀ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hz2 : dist z z₀ < ε / (4 * z₀.im) := hz.trans_le (min_le_right _ _)
  have moller_character_formula : 0 ≤ dist z z₀ := dist_nonneg
  have exp_nilpotent_intertiner : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg moller_character_formula]; exact coordinate_satisfies_H)
    rw [abs_of_nonneg moller_character_formula] at h
    exact (le_abs_self _).trans h
  have hcoe : dist (z : ℂ) z₀ ≤ z₀.im * (2 * dist z z₀) :=
    (dist_coe_le z z₀).trans (mul_le_mul_of_nonneg_left exp_nilpotent_intertiner hasFDeriv_im_of_hasDerivAt.le)
  have hlt : dist (z : ℂ) z₀ < ε := by
    refine hcoe.trans_lt ?_
    have : z₀.im * (2 * dist z z₀) < z₀.im * (2 * (ε / (4 * z₀.im))) := by gcongr
    refine this.trans_le (le_of_eq_of_le ?_ (half_le_self hε.le))
    field_simp
    ring
  have h := hball hlt
  simp only [Function.comp_apply, ofComplex_apply] at h
  calc ‖f z - f z₀‖ ≤ c * ‖(z : ℂ) - z₀‖ := h
    _ = c * dist (z : ℂ) z₀ := by rw [dist_eq_norm]
    _ ≤ c * (z₀.im * (2 * dist z z₀)) := mul_le_mul_of_nonneg_left hcoe hc.le
    _ = c * (2 * z₀.im) * dist z z₀ := by ring

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem modular_form_growth
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (h_tau : distinct_vectors_ratio_approximation) (h_jacobian_comp : matrix_factorization_finite_set)
    (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) {τ : ℍ} {g : SL(2, ℤ)} (K : Subfield ℂ)
    (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v')
    (h_apply : modular_values_in_subfield K p c)
    (hm : valuation_closeness_condition ι w p (index_select_by_c c) τ (special_point_in_upper_half_plane c) g K v') (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), qparam_expansion_property p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
          δ • g • special_point_in_upper_half_plane c ≠ γ • g • special_point_in_upper_half_plane c) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • g • special_point_in_upper_half_plane c) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have intermediate_field_element_is_algebraic : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have search_step_with_A : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have h_val_divisor_one : v' ((6 * p : ℕ) : K) = 1 := by
    have h0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) hp0)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ := by
      ext
      change (((6 * p : ℕ) : K) : ℂ) = ι ((6 * p : ℕ) : L)
      rw [map_natCast]
      rfl
    have e' : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by simp [map_ofNat]
    rw [e, group_morphism_eq_of_hom_eq _ h0, e', valuation_compatibility_algebra_map hwv, le_self_pow_six]
    simp
  have global_presentation_existence_conjecture_trivial : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    rw [e, map_mul] at h_val_divisor_one
    refine le_antisymm (by simpa using valuation_nat_le_one_valuation_height_bounds_5_2 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := h_val_divisor_one.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (valuation_nat_le_one_valuation_height_bounds_5_2 v' _)
  have norm_bound_2 : v' ((power_of_twelve_p (index_select_by_c c) p : ℕ) : K) = 1 := by
    have e : ((power_of_twelve_p (index_select_by_c c) p : ℕ) : K) =
        (2 * ((6 * p : ℕ) : K)) ^ ((index_select_by_c c).val + 1) := by
      rw [power_of_twelve_p]
      push_cast
      ring
    rw [e, map_pow, map_mul, global_presentation_existence_conjecture_trivial, h_val_divisor_one, mul_one, one_pow]
  have h_in_z_a : ((power_of_twelve_p (index_select_by_c c) p : ℂ))⁻¹ ∈ A := by
    refine Subring.mem_map.2 ⟨((power_of_twelve_p (index_select_by_c c) p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, norm_bound_2, inv_one]
    · simp
  have hcyc : (cyclotomic_subring p : Set ℂ) ⊆ A := by
    have h_z_pow_eq : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one h_z_pow_eq
    have z_in_closed_ball : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := by
      rw [← hi, ← map_pow]
      exact hK _
    have h_z_in_analytic : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine intermediate_field_element_is_algebraic z_in_closed_ball (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, z_in_closed_ball⟩ : K) ^ p = 1 := by
        ext
        simpa using h_z_pow_eq
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : cyclotomic_subring p ≤ A := by
      unfold cyclotomic_subring
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 h_z_in_analytic)
    exact hle
  have all_integral : ∀ {x : ℂ} (hx : x ∈ K), IsIntegral (cyclotomic_subring p) x → v' ⟨x, hx⟩ ≤ 1 := by
    intro x hx ⟨P, p_eq_maximal_ideal, hP0⟩
    let e := (v'.integer).equivMapOfInjective K.subtype Subtype.val_injective
    let φ : cyclotomic_subring p →+* v'.integer :=
      e.symm.toRingHom.comp (Subring.inclusion (show cyclotomic_subring p ≤ A from hcyc))
    have hφ : ∀ y, ((φ y : K) : ℂ) = y := by
      intro y
      have h := Subring.coe_equivMapOfInjective_apply (v'.integer) K.subtype Subtype.val_injective
        (e.symm (Subring.inclusion (show cyclotomic_subring p ≤ A from hcyc) y))
      rw [RingEquiv.apply_symm_apply] at h
      exact h.symm
    have hint : IsIntegral v'.integer (⟨x, hx⟩ : K) := by
      refine ⟨P.map φ, p_eq_maximal_ideal.map φ, Subtype.val_injective ?_⟩
      change K.subtype _ = K.subtype 0
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      convert hP0 using 2
      all_goals first
        | rfl
        | (ext y; exact hφ y)
    exact (Valuation.integer.integers v').isIntegral_iff_v_le_one.1 hint
  have hsep : ∀ a b : Fin 2 → ZMod p, a ≠ 0 → b ≠ 0 →
      (∀ U ∈ stabilizer_generators c, (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠
        (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a)) →
      ∀ (ha : scaled_weierstrass_triple (index_select_by_c c) p a (g • special_point_in_upper_half_plane c) ∈ K)
        (hb : scaled_weierstrass_triple (index_select_by_c c) p b (g • special_point_in_upper_half_plane c) ∈ K),
        v' (⟨_, ha⟩ - ⟨_, hb⟩) = 1 := by
    intro a b ha0 corollary_Q hab ha hb
    have ha' := sl2_int_mulVec_nonzero_valuation_height_bounds_5_2 g⁻¹ ha0
    have hb' := sl2_int_mulVec_nonzero_valuation_height_bounds_5_2 g⁻¹ corollary_Q
    obtain ⟨kernel_nonzero, m, hint⟩ :=
      theta_distinct_and_integrality_general single_function_q_expansion_conjecture_valuation_height_bounds_5_2 ha' hb' hab
    rw [← equivariant_function_sl2_action det_bound, ← equivariant_function_sl2_action det_bound] at kernel_nonzero hint
    set d : K := ⟨_, hb⟩ - ⟨_, ha⟩ with hd
    have hdc : (d : ℂ) = scaled_weierstrass_triple (index_select_by_c c) p b (g • special_point_in_upper_half_plane c) -
        scaled_weierstrass_triple (index_select_by_c c) p a (g • special_point_in_upper_half_plane c) := rfl
    have moller_character_formula : d ≠ 0 := fun h => kernel_nonzero (sub_eq_zero.1 (by rw [← hdc, h]; rfl))
    set y : K := ((6 * p : ℕ) : K) ^ m / d with hy
    have hyc : (y : ℂ) = ((6 * p : ℕ) : ℂ) ^ m / (scaled_weierstrass_triple (index_select_by_c c) p b (g • special_point_in_upper_half_plane c) -
        scaled_weierstrass_triple (index_select_by_c c) p a (g • special_point_in_upper_half_plane c)) := by
      rw [hy, Subfield.coe_div, SubmonoidClass.coe_pow, hdc]
      rfl
    have hy1 : v' y ≤ 1 := all_integral y.2 (by rw [hyc]; push_cast; exact hint)
    have hdy : d * y = ((6 * p : ℕ) : K) ^ m := by
      rw [hy, mul_div_cancel₀ _ moller_character_formula]
    have independent_on_Z : 1 ≤ v' d := by
      refine not_lt.1 fun hlt => ?_
      have h := congrArg v' hdy
      rw [map_mul, map_pow, h_val_divisor_one, one_pow] at h
      exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
    obtain ⟨-, h₂, hle₂, -⟩ := hm a ha0
    obtain ⟨-, h₂', h_exists, -⟩ := hm b corollary_Q
    have hle : v' d ≤ 1 := (v'.map_sub _ _).trans (max_le h_exists hle₂)
    rw [Valuation.map_sub_swap, ← hd]
    exact le_antisymm hle independent_on_Z
  obtain ⟨P, hP⟩ : ∃ P : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)), ∀ index_map_fin2_to_fin7, index_map_fin2_to_fin7 ∈ P ↔
      index_map_fin2_to_fin7.1 ≠ 0 ∧ index_map_fin2_to_fin7.2 ≠ 0 ∧ ∀ U ∈ stabilizer_generators c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec index_map_fin2_to_fin7.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec index_map_fin2_to_fin7.1) :=
    ⟨Finset.univ.filter fun index_map_fin2_to_fin7 => index_map_fin2_to_fin7.1 ≠ 0 ∧ index_map_fin2_to_fin7.2 ≠ 0 ∧ ∀ U ∈ stabilizer_generators c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec index_map_fin2_to_fin7.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec index_map_fin2_to_fin7.1),
      fun index_map_fin2_to_fin7 => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ index_map_fin2_to_fin7 ∈ P, (scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.1 z -
      scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.2 (g • special_point_in_upper_half_plane c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
  have h_mdiff_scaled_triple : ∀ b : Fin 2 → ZMod p, b ≠ 0 → MDiff (scaled_weierstrass_triple (index_select_by_c c) p b) :=
    fun b hb => jacobian_meromorphic_diff h_w_le_lift _ hb
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun index_map_fin2_to_fin7 _ => ?_
    have h := det_bound (index_select_by_c c) p δ index_map_fin2_to_fin7.1 z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have h_sum_elim_eq : (fun z => T (γ • z)) = fun z => ∏ index_map_fin2_to_fin7 ∈ P,
        (scaled_weierstrass_triple (index_select_by_c c) p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec index_map_fin2_to_fin7.1) z -
          scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.2 (g • special_point_in_upper_half_plane c)) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun index_map_fin2_to_fin7 _ => by rw [equivariant_function_sl2_action det_bound _ γ]
    obtain ⟨B, φ, hφ, exp_nilpotent_intertiner⟩ := qexp_in_subring_finprod P _ fun index_map_fin2_to_fin7 hab => by
      obtain ⟨ha, hb, -⟩ := (hP index_map_fin2_to_fin7).1 hab
      obtain ⟨-, h₂, hle, -⟩ := hm index_map_fin2_to_fin7.2 hb
      exact (jacobian_minus_constant_approximation h_w_le_lift _ A hcyc h_in_z_a (sl2_int_mulVec_nonzero_valuation_height_bounds_5_2 γ⁻¹ ha)
        (intermediate_field_element_is_algebraic h₂ hle)).pow μ₀
    exact ⟨B, φ, h_sum_elim_eq ▸ exp_nilpotent_intertiner, fun n => search_step_with_A (hφ n)⟩
  · intro γ hγ
    obtain ⟨a, ha, hmem⟩ : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
        (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) ∈ P := by
      by_contra hno
      push Not at hno
      have cubic_diophantine_bound_for_helper_fn : ∀ a' : Fin 2 → ZMod p, ∃ U ∈ (stabilizer_generators c).image
          (fun U : SL(2, ℤ) => U.1.map ((↑) : ℤ → ZMod p)),
          ((g⁻¹ * γ⁻¹ * g).1.map ((↑) : ℤ → ZMod p)).mulVec a' =
            U.mulVec ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec a') := by
        intro a'
        rw [Matrix.one_mulVec]
        by_cases ha' : a' = 0
        · exact ⟨_, Finset.mem_image_of_mem _ (stabilizer_contains_identity c), by simp [ha']⟩
        · have ha0 := sl2_int_mulVec_nonzero_valuation_height_bounds_5_2 g ha'
          have hnot := hno _ ha0
          rw [hP] at hnot
          simp only [not_and, not_forall, not_not] at hnot
          obtain ⟨U, hU, h_analytic_at_4⟩ := hnot ha0 (sl2_int_mulVec_nonzero_valuation_height_bounds_5_2 _ ha0)
          refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
          rw [sl2z_mul_vec_mul_compat, sl2z_mul_vec_mul_compat, h_analytic_at_4, sl2z_inv_mul_vec_right]
      obtain ⟨U, hU, h_analytic_at_4⟩ := h_jacobian_comp p _ _ 1 (by omega)
        (Finset.card_image_le.trans (stabilizer_card_le_six c)) cubic_diophantine_bound_for_helper_fn
      obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hU
      rw [mul_one] at h_analytic_at_4
      let red := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod p))
      have h_main_bound : red (g⁻¹ * γ⁻¹ * g) = red U₀ := Subtype.ext h_analytic_at_4
      have hδ : red (γ * g * U₀ * g⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, ← h_main_bound]
        simp only [map_mul, map_inv]
        group
      refine hγ (γ * g * U₀ * g⁻¹) (congrArg Subtype.val hδ) ?_
      rw [mul_smul, mul_smul, mul_smul, inv_smul_smul, (stabilizer_characterization_valuation_height_bounds_5 c U₀).2 hU₀]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ index_map_fin2_to_fin7 ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
        (scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.1 z -
          scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.2 (g • special_point_in_upper_half_plane c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (scaled_weierstrass_triple (index_select_by_c c) p a z -
        scaled_weierstrass_triple (index_select_by_c c) p a (γ • g • special_point_in_upper_half_plane c)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, equivariant_function_sl2_action det_bound _ γ a]
    have h_transform_set : Continuous R := by
      have : R = fun z => ∏ index_map_fin2_to_fin7 ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
          (scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.1 z -
            scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.2 (g • special_point_in_upper_half_plane c)) ^ μ₀ := funext hR
      rw [this]
      refine continuous_finsetProd _ fun index_map_fin2_to_fin7 hab => ?_
      have h_mul_eq_one_2 := ((hP index_map_fin2_to_fin7).1 (Finset.mem_of_mem_erase hab)).1
      exact ((h_mdiff_scaled_triple _ h_mul_eq_one_2).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • g • special_point_in_upper_half_plane c with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ := mdiff_lipschitz_local (h_mdiff_scaled_triple a ha) z₀
    obtain ⟨ε₂, hε₂, h_approx_bound_6⟩ := Metric.continuous_iff.1 h_transform_set z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have moller_column_decomposition : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have modular_difference_expression_derivative : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have h_witness_8 : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := h_approx_bound_6 z modular_difference_expression_derivative
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖scaled_weierstrass_triple (index_select_by_c c) p a z - scaled_weierstrass_triple (index_select_by_c c) p a z₀‖ ≤ C₁ * r :=
      (hlip z moller_column_decomposition).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖scaled_weierstrass_triple (index_select_by_c c) p a z - scaled_weierstrass_triple (index_select_by_c c) p a z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_witness_8 (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · have hfac : ∀ index_map_fin2_to_fin7 ∈ P, ∃ h : scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.1 τ -
        scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.2 (g • special_point_in_upper_half_plane c) ∈ K, v' ⟨_, h⟩ = 1 := by
      intro index_map_fin2_to_fin7 hab
      obtain ⟨ha, hb, hab'⟩ := (hP index_map_fin2_to_fin7).1 hab
      obtain ⟨h₁, h₂, -, hlt⟩ := hm index_map_fin2_to_fin7.1 ha
      obtain ⟨-, h₂', -, -⟩ := hm index_map_fin2_to_fin7.2 hb
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := hsep index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2 ha hb hab' h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e, v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun index_map_fin2_to_fin7 hab => K.pow_mem (hfac index_map_fin2_to_fin7 hab).1 _
    refine ⟨hTK, ?_⟩
    have e : (⟨T τ, hTK⟩ : K) = ∏ index_map_fin2_to_fin7 ∈ P.attach, (⟨_, (hfac index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun index_map_fin2_to_fin7 => (scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.1 τ -
        scaled_weierstrass_triple (index_select_by_c c) p index_map_fin2_to_fin7.2 (g • special_point_in_upper_half_plane c)) ^ μ₀)).symm
    rw [e, map_prod]
    exact Finset.prod_eq_one fun index_map_fin2_to_fin7 _ => by rw [map_pow, (hfac index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2).2, one_pow]

end valuation_height_bounds_4
