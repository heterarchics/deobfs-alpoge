module

public import Proofs.factorization_triple_complex
public import Proofs.eta_product_ratio
public import Proofs.qexp_modular_form
import Proofs.modular_polynomial_invariance
import Proofs.modular_form_level_reduction

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

variable {l : ℕ}

private lemma qseries_expansion_iff_hasSum {N a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ} :
    hasSum_qexp_modular_form N a c f ↔ ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam N τ ^ n)
      (Function.Periodic.qParam N τ ^ a * f τ) := by
  simp only [hasSum_qexp_modular_form, Algebra.algebraMap_self, RingHom.id_apply]

private lemma qseries_expansion_implies_summable {N a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hN : 0 < N) (h : hasSum_qexp_modular_form N a c f) (τ : ℍ) :
    Summable fun n ↦ ‖c n * Function.Periodic.qParam N τ ^ n‖ := by
  rw [qseries_expansion_iff_hasSum] at h
  let σ : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  set w := Function.Periodic.qParam N σ
  set z := Function.Periodic.qParam N τ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hzw : ‖z‖ < ‖w‖ := by
    simp only [z, w, Function.Periodic.norm_qParam, Real.exp_lt_exp]
    have hσ : (σ : ℂ).im = τ.im / 2 := by simp [σ]
    rw [hσ, coe_im]
    have := τ.im_pos
    apply div_lt_div_of_pos_right _ hN'
    nlinarith [Real.pi_pos]
  obtain ⟨C, hC⟩ := exists_norm_le_of_cauchySeq (h σ).tendsto_sum_nat.cauchySeq
  have hw : 0 < ‖w‖ := (norm_nonneg z).trans_lt hzw
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hw).mpr hzw)).mul_left C)
  calc ‖c n * z ^ n‖ = ‖c n * w ^ n‖ * (‖z‖ / ‖w‖) ^ n := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow]
        field_simp
    _ ≤ C * (‖z‖ / ‖w‖) ^ n := by gcongr; exact hC n

private lemma qseries_shift_coefficients {N a b : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (h : hasSum_qexp_modular_form N a c f) (hab : a ≤ b) :
    hasSum_qexp_modular_form N b (fun n ↦ if b - a ≤ n then c (n - (b - a)) else 0) f := by
  rw [qseries_expansion_iff_hasSum] at h ⊢
  intro τ
  set z := Function.Periodic.qParam N τ
  refine ((add_left_injective (b - a)).hasSum_iff fun n hn ↦ ?_).mp ?_
  · have hn' : n < b - a := by
      by_contra hnk
      exact hn ⟨n - (b - a), by simp only; omega⟩
    simp [show ¬b - a ≤ n by omega]
  · have hb : b = (b - a) + a := by omega
    convert (h τ).mul_left (z ^ (b - a)) using 1
    · ext n
      simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, ite_true,
        Nat.add_sub_cancel, pow_add]
      ring
    · rw [hb, pow_add, Nat.add_sub_cancel]
      ring

private lemma qseries_subtraction {N a : ℕ} {c d : ℕ → ℂ} {f g : ℍ → ℂ}
    (hf : hasSum_qexp_modular_form N a c f) (hg : hasSum_qexp_modular_form N a d g) :
    hasSum_qexp_modular_form N a (fun n ↦ c n - d n) fun τ ↦ f τ - g τ := by
  rw [qseries_expansion_iff_hasSum] at hf hg ⊢
  intro τ
  convert (hf τ).sub (hg τ) using 1
  · ext n
    ring
  · ring

private lemma qseries_multiplication {N a b : ℕ} {c d : ℕ → ℂ} {f g : ℍ → ℂ} (hN : 0 < N)
    (hf : hasSum_qexp_modular_form N a c f) (hg : hasSum_qexp_modular_form N b d g) :
    hasSum_qexp_modular_form N (a + b) (fun n ↦ ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2)
      fun τ ↦ f τ * g τ := by
  have sf := qseries_expansion_implies_summable hN hf
  have sg := qseries_expansion_implies_summable hN hg
  rw [qseries_expansion_iff_hasSum] at hf hg ⊢
  intro τ
  have h_sf_applied := sf τ
  have h_sg := sg τ
  set z := Function.Periodic.qParam N τ
  have log_height_bound : ∀ n, ∑ p ∈ Finset.antidiagonal n, c p.1 * z ^ p.1 * (d p.2 * z ^ p.2) =
      (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring
  have key : Summable fun n ↦ ‖(∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n‖ := by
    simpa only [log_height_bound] using summable_norm_sum_mul_antidiagonal_of_summable_norm h_sf_applied h_sg
  have e : (z ^ a * f τ) * (z ^ b * g τ) =
      ∑' n, (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n := by
    rw [← (hf τ).tsum_eq, ← (hg τ).tsum_eq]
    simpa only [log_height_bound] using tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h_sf_applied h_sg
  convert key.of_norm.hasSum using 1
  rw [← e, pow_add]
  ring

private lemma qseries_expansion_of_constant_one (N : ℕ) :
    hasSum_qexp_modular_form N 0 (fun n ↦ if n = 0 then (1 : ℂ) else 0) fun _ ↦ 1 := by
  rw [qseries_expansion_iff_hasSum]
  intro τ
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  · ext n
    split_ifs <;> simp [*]
  · simp

private lemma qseries_finite_product {ι : Type*} {N : ℕ} (hN : 0 < N) (s : Finset ι)
    (a : ι → ℕ) (u : ι → ℂ) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, ∃ c : ℕ → ℂ, c 0 = u i ∧ hasSum_qexp_modular_form N (a i) c (F i)) :
    ∃ c : ℕ → ℂ, c 0 = ∏ i ∈ s, u i ∧
      hasSum_qexp_modular_form N (∑ i ∈ s, a i) c fun τ ↦ ∏ i ∈ s, F i τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun n ↦ if n = 0 then (1 : ℂ) else 0, by simp, by simpa using qseries_expansion_of_constant_one N⟩
  | insert i s hi ih =>
    obtain ⟨c, hc0, hc⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨d, moller_character_formula, hd⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    refine ⟨fun n ↦ ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2, ?_, ?_⟩
    rotate_left
    · simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using
        qseries_multiplication hN hc hd
    · simp [Finset.prod_insert hi, hc0, moller_character_formula]

private lemma qseries_expansion_of_composed_function {N k : ℕ} (hk : 0 < k) (w : ℍ → ℍ)
    (u : ℂ) (hu : u ≠ 0)
    (hw : ∀ τ : ℍ, Function.Periodic.qParam 1 (w τ) = u * Function.Periodic.qParam N τ ^ k) :
    ∃ c : ℕ → ℂ, c 0 = u⁻¹ ∧ hasSum_qexp_modular_form N k c fun τ ↦ e4_cubed_over_discriminant (w τ) := by
  obtain ⟨e, he0, -, he⟩ := j_function_integer_coefficients
  refine ⟨fun n ↦ if k ∣ n then u⁻¹ * ((e (n / k) : ℂ) * u ^ (n / k)) else 0, by simp [he0], ?_⟩
  rw [qseries_expansion_iff_hasSum]
  intro τ
  set z := Function.Periodic.qParam N τ
  refine ((mul_right_injective₀ hk.ne').hasSum_iff fun n hn ↦ ?_).mp ?_
  · have : ¬k ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [this]
  · have := (he (w τ)).mul_left u⁻¹
    rw [hw τ] at this
    convert this using 1
    · ext n
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left n hk]
      rw [mul_pow, ← pow_mul]
      ring
    · rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

private lemma qparam_power_identity_modular_forms_q_expansion_3 (hl : l ≠ 0) (z : ℂ) :
    Function.Periodic.qParam 1 z = Function.Periodic.qParam l z ^ l := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma qparam_scaled_argument_identity (hl : l ≠ 0) (z : ℂ) :
    Function.Periodic.qParam 1 (l * z) = Function.Periodic.qParam l z ^ (l * l) := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma qparam_shifted_argument_identity (hl : l ≠ 0) (b : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((z + b) / l) =
      Function.Periodic.qParam l b * Function.Periodic.qParam l z ^ 1 := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, pow_one, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma slash_action_on_tau_scales_by_l (hl : 0 < l) (τ : ℍ) :
    (triple_to_upper_half_plane (l, 0, 1) τ : ℂ) = l * τ := by
  have h : ((l : ℂ) * τ + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ) = l * τ := by simp
  have hasFDeriv_im_of_hasDerivAt : 0 < ((l : ℂ) * τ).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hl : (0 : ℝ) < l) τ.im_pos
  simp only [triple_to_upper_half_plane]
  rw [h, ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]

private lemma modular_transform_triple_value (hl : 0 < l) (b : ℕ) (τ : ℍ) :
    (triple_to_upper_half_plane (1, b, l) τ : ℂ) = (τ + b) / l := by
  have h : (((1 : ℕ) : ℂ) * τ + (b : ℂ)) / (l : ℂ) = (τ + b) / l := by simp
  have hasFDeriv_im_of_hasDerivAt : 0 < (((τ : ℂ) + b) / l).im := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have hτ := τ.im_pos
    simp only [Complex.div_natCast_im, Complex.add_im, coe_im, Complex.natCast_im, add_zero]
    positivity
  simp only [triple_to_upper_half_plane]
  rw [h, ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]

private lemma prime_level_cusps_decomposition (hl : l.Prime) :
    divisors_antidiagonal_triple_set l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
  ext ⟨a, b, d⟩
  simp only [divisors_antidiagonal_triple_set, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a', d', ⟨block_sign_matrix, -⟩, x, hx, rfl, rfl, rfl⟩
    rcases hl.eq_one_or_self_of_dvd a' ⟨d', block_sign_matrix.symm⟩ with rfl | rfl
    · exact Or.inr ⟨x, by omega, rfl, rfl, by omega⟩
    · have : d' = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (block_sign_matrix.trans (mul_one a').symm)
      subst this
      exact Or.inl ⟨rfl, by omega, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨x, hx, rfl, rfl, rfl⟩)
    · exact ⟨_, _, ⟨mul_one _, hl.ne_zero⟩, 0, one_pos, rfl, rfl, rfl⟩
    · exact ⟨_, _, ⟨one_mul _, hl.ne_zero⟩, x, hx, rfl, rfl, rfl⟩

private lemma jacobian_difference_l_squared (hl : 1 < l) :
    ∃ c : ℕ → ℂ, c 0 = -1 ∧ hasSum_qexp_modular_form l (l * l) c
      fun τ ↦ e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane (l, 0, 1) τ) := by
  have h_last_bound : 0 < l := by omega
  obtain ⟨c, -, hc⟩ := qseries_expansion_of_composed_function (N := l) h_last_bound (fun τ ↦ τ) 1
    one_ne_zero fun τ ↦ by rw [one_mul, qparam_power_identity_modular_forms_q_expansion_3 h_last_bound.ne']
  obtain ⟨d, moller_character_formula, hd⟩ := qseries_expansion_of_composed_function (N := l) (k := l * l)
    (Nat.mul_pos h_last_bound h_last_bound) (triple_to_upper_half_plane (l, 0, 1)) 1 one_ne_zero fun τ ↦ by
      rw [one_mul, slash_action_on_tau_scales_by_l h_last_bound, qparam_scaled_argument_identity h_last_bound.ne']
  have hlt : l < l * l := Nat.lt_mul_self_iff.mpr hl
  refine ⟨_, ?_, qseries_subtraction (qseries_shift_coefficients hc (Nat.le_mul_self l)) hd⟩
  simp [Nat.sub_ne_zero_of_lt hlt, moller_character_formula]

private lemma jacobian_difference_level_l (hl : 1 < l) (b : ℕ) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ hasSum_qexp_modular_form l l c
      fun τ ↦ e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, l) τ) := by
  have h_last_bound : 0 < l := by omega
  obtain ⟨c, hc0, hc⟩ := qseries_expansion_of_composed_function (N := l) h_last_bound (fun τ ↦ τ) 1
    one_ne_zero fun τ ↦ by rw [one_mul, qparam_power_identity_modular_forms_q_expansion_3 h_last_bound.ne']
  obtain ⟨d, -, hd⟩ := qseries_expansion_of_composed_function (N := l) (k := 1) one_pos
    (triple_to_upper_half_plane (1, b, l)) _ (Function.Periodic.qParam_ne_zero _) fun τ ↦ by
      rw [modular_transform_triple_value h_last_bound, qparam_shifted_argument_identity h_last_bound.ne']
  refine ⟨_, ?_, qseries_subtraction hc (qseries_shift_coefficients hd h_last_bound)⟩
  simp [show l - 1 ≠ 0 by omega, hc0]

theorem product_jacobian_prime_level (hl : l.Prime) :
    ∃ c : ℕ → ℂ, c 0 = -1 ∧ hasSum_qexp_modular_form 1 (2 * l) c
      fun τ ↦ ∏ x ∈ divisors_antidiagonal_triple_set l, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)) := by
  have h_last_bound : 0 < l := hl.pos
  have l_ne_one : 1 < l := hl.one_lt
  set F : ℍ → ℂ := fun τ ↦ ∏ x ∈ divisors_antidiagonal_triple_set l, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ))
  obtain ⟨e, he0, he⟩ : ∃ e : ℕ → ℂ, e 0 = -1 ∧ hasSum_qexp_modular_form l (l * (2 * l)) e F := by
    have hnot : (l, 0, 1) ∉ (Finset.range l).image fun b ↦ (1, b, l) := by
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq, not_exists, not_and]
      intro b _ h
      omega
    have hinj : Function.Injective fun b : ℕ ↦ (1, b, l) := fun b b' h ↦ by
      simpa using h
    have hF : F = fun τ ↦ (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane (l, 0, 1) τ)) *
        ∏ b ∈ Finset.range l, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, l) τ)) := by
      ext τ
      simp only [F, prime_level_cusps_decomposition hl, Finset.prod_insert hnot, Finset.prod_image
        fun b _ b' _ h ↦ hinj h]
    obtain ⟨c, hc0, hc⟩ := jacobian_difference_l_squared l_ne_one
    obtain ⟨d, moller_character_formula, hd⟩ := qseries_finite_product h_last_bound (Finset.range l) (fun _ ↦ l)
      (fun _ ↦ 1) (fun b τ ↦ e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, l) τ))
      fun b _ ↦ jacobian_difference_level_l l_ne_one b
    have degree_bound_eq_2 : l * l + ∑ _b ∈ Finset.range l, l = l * (2 * l) := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [hF, ← degree_bound_eq_2]
    refine ⟨_, ?_, qseries_multiplication h_last_bound hc hd⟩
    simp [hc0, moller_character_formula]
  have hT : ∀ τ, F (ModularGroup.T • τ) = F τ := by
    have hP : ∀ τ, F τ = (class_polynomial l τ).eval (e4_cubed_over_discriminant τ) := fun τ ↦ by
      simp [F, class_polynomial, Polynomial.eval_prod]
    intro τ
    rw [hP, hP, modular_polynomial_sl2_invariance, modular_form_sl2_invariance]
  have hq := he.bounded_nat_induction h_last_bound hT
  rw [Nat.mul_div_cancel_left _ h_last_bound] at hq
  exact ⟨_, by simp [he0], hq⟩

end modular_forms_q_expansion
