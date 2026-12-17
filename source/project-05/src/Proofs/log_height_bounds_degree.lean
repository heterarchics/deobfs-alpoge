module
public import Proofs.diophantine_approximation_3
public import Proofs.monomial_degree_bound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_monomial_system

namespace log_height_bounds_and_degree

theorem log_divisor_le {x a : ℤ} (ha : a ≠ 0) (h : x ∣ a) : negation_vector x ≤ negation_vector a := by
  have : |x| ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs x a).2 h)
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast this))

theorem log_height_quotient_bound_log_height_bounds_and_degree {a b : ℤ} (hb : b ≠ 0) {B : ℝ} (h₁ : negation_vector a ≤ B) (h₂ : negation_vector b ≤ B) :
    Height.logHeight₁ ((a : ℚ) / b) ≤ B := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using (valuation_nonneg_witt_vector_weight_filtration b).trans h₂
  have key : ∀ x : ℤ, negation_vector x ≤ B → Real.log (x.natAbs : ℝ) ≤ B := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simpa using (valuation_nonneg_witt_vector_weight_filtration b).trans h₂
    · rw [Nat.cast_natAbs, Int.cast_abs]
      exact (Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 h0)) (le_max_right _ _)).trans hx
  have h3 := key _ ((log_divisor_le ha (Rat.num_dvd a hb)).trans h₁)
  have h4 := key _ ((log_divisor_le hb (Rat.den_dvd a b)).trans h₂)
  rw [Int.natAbs_natCast] at h4
  rw [← Rat.divInt_eq_div, Rat.logHeight₁_eq_log_max]
  rcases le_total (Rat.divInt a b).num.natAbs (Rat.divInt a b).den with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem p_adic_pow_le_mul (x : ℤ) (a : ℕ) : negation_vector (x ^ a) ≤ a * negation_vector x := by
  induction a with
  | zero => simp [negation_vector]
  | succ a ih =>
    rw [pow_succ]
    push_cast
    linarith [p_adic_mul_le_add (x ^ a) x]

theorem log_height_eq_log {x : ℤ} (h : 0 < x) : negation_vector x = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast h
  rw [negation_vector, abs_of_pos (by linarith), max_eq_right this]

theorem eval_int_cast_eq_aeval_log_height_bounds_and_degree {ι : Type} (x : ι → ℤ) (F : MvPolynomial ι ℤ) :
    ((eval x F : ℤ) : ℚ) = aeval (fun l => (x l : ℚ)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

theorem degree_bounded_monomial_decomposition {σ : Type} {f : MvPolynomial σ ℤ} {e : ℕ} (h : is_monomial_bounded_degree_height_bound_monomial_system_2 f e) :
    ∃ a : σ →₀ ℕ, f = monomial a 1 ∧ a.degree ≤ e := by
  obtain ⟨⟨a, rfl⟩, h⟩ := h
  rw [totalDegree_monomial a one_ne_zero] at h
  exact ⟨a, rfl, h⟩

variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ]

omit [DecidableEq φ] in
theorem constructed_poly_degree_bound_log_height_bounds_and_degree (T : Finset φ) : is_monomial_bounded_degree_height_bound_monomial_system_2 (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 σ ν T) (2 * Fintype.card φ + 2) := by
  refine (((X_is_monomial_degree_one _).mul (is_monomial_bounded_degree_finset_prod _ fun f _ => X_is_monomial_degree_one _)).mul (is_monomial_bounded_degree_finset_prod _ fun f _ => X_is_monomial_degree_one _)).mono ?_
  have := Finset.card_le_univ T
  rw [Finset.card_univ, Fintype.card_option]
  omega

theorem parameter_increasing_step (hS : rename_multiply_height_bound_filtered_submodule_main_theorem_2) {k a k' Q : ℕ} {J : ℝ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (left_kernel_of_one_minus_eps : 3 * Q ≤ J)
    (hk : k + (2 * Fintype.card φ + a + 5) ≤ k') (hD : height_bound_algebraic_independence k (3 * Q) J (hom k D))
    (hb : ∀ f w, height_bound_algebraic_independence k (3 * Q) J (hom k (b f w))) :
    height_bound_algebraic_independence k' Q J (main_polynomial_filtered_submodule_main_theorem k D bi) ∧ ∀ l, height_bound_algebraic_independence k' Q J (auxiliary_polynomial_family k a D b bi l) := by
  have two : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g g' : MvPolynomial (independent_pair_structure σ ν φ) ℤ} {e e' : ℕ},
      height_bound_algebraic_independence k (3 * Q) J F → is_monomial_bounded_degree_height_bound_monomial_system_2 g e → is_monomial_bounded_degree_height_bound_monomial_system_2 g' e' → k + e ≤ k' → k + e' ≤ k' →
      height_bound_algebraic_independence k' Q J (rename .inl F * g) ∧ height_bound_algebraic_independence k' Q J (rename .inl F * (g - g')) := by
    intro F g g' e e' hF hg hg' he coroot_commutes_with_other_e
    obtain ⟨x, rfl, hx⟩ := degree_bounded_monomial_decomposition hg
    obtain ⟨y, rfl, hy⟩ := degree_bounded_monomial_decomposition hg'
    exact hS _ _ _ k k' Q J F x y Sum.inl_injective left_kernel_of_one_minus_eps hF (by omega) (by omega)
  have one : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g : MvPolynomial (independent_pair_structure σ ν φ) ℤ} {e : ℕ},
      height_bound_algebraic_independence k (3 * Q) J F → is_monomial_bounded_degree_height_bound_monomial_system_2 g e → k + e ≤ k' → height_bound_algebraic_independence k' Q J (rename .inl F * g) :=
    fun hF hg he => (two hF hg hg he he).1
  have h_monomial_degree : ∀ f, is_monomial_bounded_degree_height_bound_monomial_system_2 (count_in_set bi σ f) 1 := fun f => X_is_monomial_degree_one _
  refine ⟨one hD ((h_monomial_degree none).mul (constructed_poly_degree_bound_log_height_bounds_and_degree _)) (by omega), ?_⟩
  rintro (⟨f, w⟩ | ⟨f, i⟩)
  · exact one (hb f w) (((X_is_monomial_degree_one _).mul (h_monomial_degree none)).mul (constructed_poly_degree_bound_log_height_bounds_and_degree _)) (by omega)
  · rw [auxiliary_polynomial_family]
    split_ifs
    · exact one hD ((constructed_poly_degree_bound_log_height_bounds_and_degree _).mul (((X_is_monomial_degree_one _).mul (h_monomial_degree _)).mul ((X_is_monomial_degree_one _).pow a))) (by omega)
    · rw [mul_sub, mul_sub, mul_one]
      exact (two hD ((constructed_poly_degree_bound_log_height_bounds_and_degree _).mul (h_monomial_degree none)) ((constructed_poly_degree_bound_log_height_bounds_and_degree _).mul ((h_monomial_degree none).mul
        (((X_is_monomial_degree_one _).mul (X_is_monomial_degree_one _)).mul ((X_is_monomial_degree_one _).pow a)))) (by omega) (by omega)).2

theorem witt_vector_condition_monotone {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {τ ψ : Type} {e : τ → α}
    {u : ψ → α} {k k' : ℕ} {P : witt_mv_polynomial K n (α ⊕ β)} (h : localization_condition_witt_vector_polynomial_idioms p K n den num e u k P) (hk : k ≤ k') :
    localization_condition_witt_vector_polynomial_idioms p K n den num e u k' P := by
  have m : ∀ {ι : Type} {A : witt_mv_polynomial K n ι}, A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := fun hA =>
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hA a ha).trans (Nat.cast_le.2 hk)
  obtain ⟨Q, γ, A, j, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := h.top
  exact ⟨m h.deg, fun f => (h.loc f).imp fun R hR => ⟨m hR.1, hR.2⟩, Q, γ, A, j, h1.trans hk, h2, h3,
    h4.trans (Nat.cast_le.2 hk), m h5, reduction_coordinate_height_dichotomy⟩

theorem explicit_lower_bound (n k k' degree_param h_card_bound_18 n_param homogeneous_dynamical_system : ℕ) :
    (degree_param + h_card_bound_18) * k + (n * k + 1) * (n_param * ((degree_param + h_card_bound_18) * k * k + 2)) + 1 ≤ degree_bound_formula_filtered_submodule_main_theorem n k k' degree_param h_card_bound_18 n_param homogeneous_dynamical_system ∧
    k' + 2 * k + 2 * homogeneous_dynamical_system + n * k + 5 ≤ degree_bound_formula_filtered_submodule_main_theorem n k k' degree_param h_card_bound_18 n_param homogeneous_dynamical_system := by
  rw [degree_bound_formula_filtered_submodule_main_theorem]
  generalize degree_param + h_card_bound_18 = c
  generalize n * k = a
  obtain ⟨W, hW⟩ : ∃ W, W = (c + 2) ^ 2 * (k + 1) ^ 3 := ⟨_, rfl⟩
  have h0 : (c + 2) * (k + 1) ^ 2 ≤ W :=
    hW ▸ Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num))
  have h1 : c * k * k + 2 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k), Nat.zero_le (k * k)]) h0
  have h2 : c * k + 1 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k * k), Nat.zero_le (k * k)]) h0
  have h3 : (a + 1) * (n_param * (c * k * k + 2)) ≤ (a + 2) * ((n_param + 1) * W) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h1)
  have h4 : W ≤ (a + 2) * ((n_param + 1) * W) :=
    (Nat.le_mul_of_pos_left W (Nat.succ_pos n_param)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e : 8 * (a + 2) * (n_param + 1) * (c + 2) ^ 2 * (k + 1) ^ 3 = 8 * ((a + 2) * ((n_param + 1) * W)) := by rw [hW]; ring
  rw [e]
  omega
end log_height_bounds_and_degree
open log_height_bounds_and_degree

theorem cardinality_bound_main_result : main_theorem_statement_filtered_submodule_main_theorem := by
  intro hH hS hC hP hR hV σ ν ζ φ _ _ _ _ _ n k k' w_fintype_var κ m n_kappa n_count _ hk hI hM h_degree_bound_19 J t D b bi cls M left_kernel_of_one_minus_eps ht h_remaining_11 eval_sum_poly hD main_hypothesis_chain_two_unconditional
    hint hinf cl_plus_aj_bound M0 diophantine_approximation_property_matrix_quadratic_form_bounds hpr
  obtain ⟨n1, shift_two⟩ := explicit_lower_bound n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ)
  replace n1 := (Nat.cast_le (α := ℝ)).2 (n1.trans h_degree_bound_19)
  replace shift_two := shift_two.trans h_degree_bound_19
  have hc : Fintype.card σ + Fintype.card ν = Fintype.card (σ ⊕ ν) := Fintype.card_sum.symm
  rw [hc] at n1 left_kernel_of_one_minus_eps
  have aeval_ring_hom_transcendence_composite_result : k * (Fintype.card (σ ⊕ ν) + 1) ≤ w_fintype_var * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have wronskian_valuation_bound_derivation_valuation_bounds_6 : ∀ x : ℕ, x ≤ n_kappa + w_fintype_var * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) + 3 * n_count + 1 →
    (x : ℝ) ≤ J := fun x hx => (Nat.cast_le.2 hx).trans left_kernel_of_one_minus_eps
  have analytic_function_properties : 1 ≤ J := by exact_mod_cast wronskian_valuation_bound_derivation_valuation_bounds_6 1 (by omega)
  have majorant_and_smoothness := wronskian_valuation_bound_derivation_valuation_bounds_6 _ (show 3 * n_count ≤ _ by omega)
  have modular_form_estimates := wronskian_valuation_bound_derivation_valuation_bounds_6 _ (show k * (Fintype.card (σ ⊕ ν) + 1) ≤ _ by omega)
  have eisenstein_lambert_series : 0 < J := by linarith
  have drop_first_var_aeval : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * n_count + 2 * n * k ^ 2 + 1 := ⟨_, rfl⟩
  rw [← hQ] at h_remaining_11 eval_sum_poly hinf
  have product_manifold_block_decomposition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have from_good : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ} {Q' : ℕ}, height_bound_algebraic_independence k Q J F → Q' ≤ Q → height_bound_algebraic_independence k Q' J (hom k F) := by
    intro F Q' hF hQ'
    obtain ⟨h1, h2, -⟩ := (hH _ k).1 F hF.1
    refine ⟨h1, fun a => ?_⟩
    rcases h2 a with h | ⟨c, h⟩ <;> rw [h]
    · simpa [negation_vector] using eisenstein_lambert_series.le
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ') (valuation_nonneg_witt_vector_weight_filtration _)).trans (hF.2 c)
  obtain ⟨N, x, valuation_bound_submodule, hx, s_eq_lam, lx, -⟩ := hC _ t (k * J) ht (by positivity)
  obtain ⟨x₀, x_zero_def, x_extension⟩ : ∃ x₀ : Option (σ ⊕ ν) → ℤ, x₀ none = N ∧ ∀ l, x₀ (some l) = x l :=
    ⟨fun o => o.elim N x, rfl, fun _ => rfl⟩
  generalize hcd : (Fintype.card (σ ⊕ ν) : ℝ) = c at s_eq_lam lx
  have c0 : 0 ≤ c := hcd ▸ Nat.cast_nonneg _
  push_cast at n1 majorant_and_smoothness modular_form_estimates
  rw [hcd] at n1 modular_form_estimates
  have n_ne_zero_2 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 valuation_bound_submodule.ne'
  have neg_vec_bound : ∀ o, negation_vector (x₀ o) ≤ c * (k * J) := by
    rintro (_ | l)
    exacts [x_zero_def ▸ s_eq_lam, x_extension l ▸ lx l]
  have val : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ}, height_bound_algebraic_independence k Q J F →
      ((eval x₀ (hom k F) : ℤ) : ℚ) = (N : ℚ) ^ k * aeval t F ∧ negation_vector (eval x₀ (hom k F)) ≤ (c * k * k + 2) * J := by
    intro F hF
    refine ⟨?_, ?_⟩
    · rw [eval_int_cast_eq_aeval_log_height_bounds_and_degree, ((hH _ k).1 F hF.1).2.2 ℚ _ t fun l => by rw [x_zero_def, x_extension, hx], x_zero_def]
    · have h1 := from_good (Q' := 1) hF (by omega)
      have := hV _ _ x₀ k J _ h1.1 eisenstein_lambert_series.le (by positivity) (fun a => by simpa using h1.2 a) neg_vec_bound
      rw [Fintype.card_option, Nat.cast_succ, hcd] at this
      linarith
  have norm_quotient_bound : eval x₀ (hom k D) ≠ 0 := fun h => by
    have := (val h_remaining_11).1
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero (pow_ne_zero _ n_ne_zero_2) hD this.symm
  have normalize_to_unit_interval : ∀ f w, aeval t (b f w) / aeval t D = ((eval x₀ (hom k (b f w)) : ℤ) : ℚ) / (eval x₀ (hom k D) : ℤ) :=
    fun f w => by rw [(val h_remaining_11).1, (val (eval_sum_poly f w)).1, mul_div_mul_left _ _ (pow_ne_zero _ n_ne_zero_2)]
  choose d y d0 hy ld ly hd using fun f => hC ζ (fun w => aeval t (b f w) / aeval t D) ((c * k * k + 2) * J)
    (fun w => by rw [normalize_to_unit_interval]; exact log_height_quotient_bound_log_height_bounds_and_degree norm_quotient_bound (val (eval_sum_poly f w)).2 (val h_remaining_11).2) (by positivity)
  have morphism_evaluation_at_points : ∀ f w, eval x₀ (hom k D) * y f w = eval x₀ (hom k (b f w)) * d f := fun f w => by
    have h0 : ((eval x₀ (hom k D) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 norm_quotient_bound
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_mul, hy, normalize_to_unit_interval]
    field_simp
  have weighted_assignment_eval : ∀ f, x (.inr (bi f)) ≠ 0 := fun f h => by
    have := hx (.inr (bi f))
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero n_ne_zero_2 (main_hypothesis_chain_two_unconditional f) this.symm
  obtain ⟨u, A, B, lam, mu, hu, frobenius_composition, power_param⟩ := hP φ cls (fun f => x (.inr (bi (some f))) * d none ^ (n * k))
    (fun f => d (some f) ^ (n * k)) (x (.inr (bi none))) (weighted_assignment_eval none)
    (fun f => ⟨mul_ne_zero (weighted_assignment_eval _) (pow_ne_zero _ (d0 _).ne'), pow_ne_zero _ (d0 _).ne'⟩)
    fun q h => hd _ q q.2 (hint q) ((Nat.prime_iff_prime_int.1 q.2).dvd_of_dvd_pow h)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Fintype.card ζ * (c * k * k + 2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  simp only [← mul_assoc (Fintype.card ζ : ℝ), ← hs] at ld ly
  rw [← hs] at n1
  have a0 : (0 : ℝ) ≤ n * k := by positivity
  have sigma_tendsto_at_top := mul_le_mul_of_nonneg_right n1 eisenstein_lambert_series.le
  have p1 : 0 ≤ c * (k * J) := by positivity
  have p2 : 0 ≤ s * J := by positivity
  have two_pow_le_ack_three : 0 ≤ n * k * (s * J) := by positivity
  have inv_pow_bound : ∀ f, negation_vector (d f ^ (n * k)) ≤ n * k * (s * J) := fun f =>
    (p_adic_pow_le_mul _ _).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (ld f) a0)
  have la : ∀ f, negation_vector (x (.inr (bi (some f))) * d none ^ (n * k)) ≤ w_fintype_var * J := fun f => by
    linarith [p_adic_mul_le_add (x (.inr (bi (some f)))) (d none ^ (n * k)), lx (.inr (bi (some f))), inv_pow_bound none]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = negation_vector (d none) / J + 1 / Q := ⟨_, rfl⟩
  have transpose_J_fromRows_identity : t₀ * J = negation_vector (d none) + J / Q := by rw [ht₀]; field_simp
  have t0 : 0 ≤ t₀ := by have := valuation_nonneg_witt_vector_weight_filtration (d none); rw [ht₀]; positivity
  have h_decomp_11 : J / Q ≤ J := div_le_self eisenstein_lambert_series.le product_manifold_block_decomposition
  have h_jq_nonneg : 0 ≤ J / Q := by positivity
  have joint_vanishing_ideal : t₀ ≤ w_fintype_var := le_of_mul_le_mul_right (by linarith [ld none]) eisenstein_lambert_series
  have neg_vec_bound_3 : ∀ w, negation_vector (y none w) ≤ t₀ * J := fun w => by
    have h1 : Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J / Q :=
      (le_div_iff₀' (by linarith)).2 (hinf w)
    have h2 : (y none w : ℝ) = d none * ((aeval t (b none w) / aeval t D : ℚ) : ℝ) := by exact_mod_cast hy none w
    have h3 : negation_vector (y none w) ≤ negation_vector (d none) + Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) := by
      rw [negation_vector, negation_vector, ← Real.log_mul (by positivity) (by positivity), h2, abs_mul]
      exact Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)))
    linarith
  have km : ∀ {v : ℤ}, negation_vector v ≤ w_fintype_var * J → negation_vector v ≤ w_fintype_var * J ∧ (0 : ℝ) ≤ w_fintype_var ∧ (w_fintype_var : ℝ) ≤ w_fintype_var :=
    fun h => ⟨h, Nat.cast_nonneg _, le_rfl⟩
  obtain ⟨z, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound_2⟩ : ∃ z : independent_pair_structure σ ν φ → ℤ, z ∘ .inl = x₀ ∧ (∀ f, z (.inr (.inl f)) = d f) ∧
      (∀ f, z (.inr (.inr (f, 0))) = u f) ∧ (∀ f, z (.inr (.inr (f, 1))) = B f) ∧ ∀ f, z (.inr (.inr (f, 2))) = lam f :=
    ⟨Sum.elim x₀ (Sum.elim d fun q => ![u q.1, B q.1, lam q.1] q.2), rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  have z0 : ∀ o, z (.inl o) = x₀ o := congrFun derivation_pair_in_closure
  have em : ∀ T, eval z (fin_to_finsupp_bounded_degree_polynomial_finiteness_3 σ ν T) = N * (∏ f, d f) * ∏ f ∈ T, u f := fun T => by
    simp only [fin_to_finsupp_bounded_degree_polynomial_finiteness_3, map_mul, map_prod, eval_X, z0, total_scale, power_p_minus_one_in_closure, x_zero_def]
  have en : ∀ f, eval z (count_in_set bi σ f) = x (.inr (bi f)) := fun f => by rw [count_in_set, eval_X, z0, x_extension]
  have scaled_product_param : eval z (main_polynomial_filtered_submodule_main_theorem k D bi) = eval x₀ (hom k D) * (x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f)) := by
    rw [main_polynomial_filtered_submodule_main_theorem, map_mul, map_mul, eval_rename, derivation_pair_in_closure, en, em]
  obtain ⟨h_step_result_3, h_step_result⟩ := parameter_increasing_step hS (a := n * k) (k' := w_fintype_var) bi majorant_and_smoothness (by omega) (from_good h_remaining_11 (by omega))
    fun f w => from_good (eval_sum_poly f w) (by omega)
  obtain ⟨H, H0, gauge_maps_and_lattice_decompositions, lattice_reindexing_linear_maps, matrix_degree_bounds_and_growth⟩ := hM J (Sum.elim z (Sum.elim (fun q => y q.1 q.2) fun q => ![A q.1, mu q.1] q.2))
    (main_polynomial_filtered_submodule_main_theorem k D bi) (auxiliary_polynomial_family k (n * k) D b bi) (fun s => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0)))
    (Sum.elim (Sum.elim (fun _ => w_fintype_var) (Sum.elim (fun f => f.elim t₀ fun _ => w_fintype_var) fun _ => w_fintype_var))
      (Sum.elim (fun q => q.1.elim t₀ fun _ => w_fintype_var) fun _ => w_fintype_var)) (t₀ * (n * k : ℕ)) M (wronskian_valuation_bound_derivation_valuation_bounds_6 _ (by omega))
    (Sum.inl_injective.comp (Option.map_injective Sum.inl_injective))
    (by
      rintro ((o | (_ | f) | ⟨f, i⟩) | ⟨_ | f, w⟩ | ⟨f, i⟩)
      · exact km (v := z (.inl o)) (by rw [z0]; linarith [neg_vec_bound o])
      · exact ⟨show negation_vector (z (.inr (.inl none))) ≤ t₀ * J by rw [total_scale]; linarith, t0, joint_vanishing_ideal⟩
      · exact km (v := z (.inr (.inl (some f)))) (by rw [total_scale]; linarith [ld (some f)])
      · obtain ⟨-, -, -, h1, -, h2, h3, -⟩ := hu f
        refine km (v := z (.inr (.inr (f, i)))) ?_
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        · exact power_p_minus_one_in_closure f ▸ h1.trans (la f)
        · rw [four_vector_interleave]
          linarith [lx (.inr (bi none))]
        · exact convexity_bound_2 f ▸ h3.trans (la f)
      · exact ⟨neg_vec_bound_3 w, t0, joint_vanishing_ideal⟩
      · exact km (v := y (some f) w) (by linarith [ly (some f) w])
      · obtain ⟨-, -, -, -, h1, -, -, h2⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact km (v := A f) (h1.trans (la f))
        · exact km (v := mu f) (by linarith [lx (.inr (bi none)), inv_pow_bound (some f)]))
    h_step_result_3 h_step_result
    (by
      rw [Sum.elim_comp_inl, scaled_product_param]
      exact mul_ne_zero norm_quotient_bound (mul_ne_zero (weighted_assignment_eval _) (mul_ne_zero (mul_ne_zero valuation_bound_submodule.ne'
        (Finset.prod_ne_zero_iff.2 fun f _ => (d0 f).ne')) (Finset.prod_ne_zero_iff.2 fun f _ => (hu f).1.ne'))))
    (by
      rw [Sum.elim_comp_inl, scaled_product_param]
      rintro (⟨f, w⟩ | ⟨f, i⟩)
      · rw [auxiliary_polynomial_family, map_mul, map_mul, map_mul, eval_rename, derivation_pair_in_closure, en, em, eval_X, total_scale]
        show _ * y f w = _
        linear_combination x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f) * morphism_evaluation_at_points f w
      · rw [auxiliary_polynomial_family, map_mul, map_mul, eval_rename, derivation_pair_in_closure, em, ← Finset.mul_prod_erase _ u (Finset.mem_univ f)]
        obtain ⟨-, h1, h2, -⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [if_pos rfl, map_mul, map_mul, map_pow, en, eval_X, eval_X, four_vector_interleave, total_scale]
          show _ * A f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') * h1
        · rw [if_neg (by decide), map_mul, map_sub, map_one, map_mul, map_mul, map_pow, en, eval_X, eval_X, eval_X, convexity_bound_2,
            four_vector_interleave, total_scale]
          show _ * mu f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') *
            x (.inr (bi none)) * h2)
    (fun f => show 0 < z _ from power_p_minus_one_in_closure f ▸ (hu f).1)
    (fun f f' h => show IsCoprime (z _) (z _) from power_p_minus_one_in_closure f ▸ power_p_minus_one_in_closure f' ▸ frobenius_composition h) (by positivity)
    (by
      have dq : (d none : ℚ) ≠ 0 := Int.cast_ne_zero.2 (d0 none).ne'
      have height_data_distance : (0 : ℝ) < d none := Int.cast_pos.2 (d0 none)
      have h1 := hR φ cls (fun f => t (.inr (bi (some f)))) ((d none : ℚ) ^ (n * k) / t (.inr (bi none)))
        (fun f => main_hypothesis_chain_two_unconditional _) (div_ne_zero (pow_ne_zero _ dq) (main_hypothesis_chain_two_unconditional _))
      have h2 : ∀ f, ((x (.inr (bi (some f))) * d none ^ (n * k) : ℤ) : ℚ) / (x (.inr (bi none)) : ℤ) =
          t (.inr (bi (some f))) * ((d none : ℚ) ^ (n * k) / t (.inr (bi none))) := fun f => by
        have := main_hypothesis_chain_two_unconditional none
        rw [Int.cast_mul, Int.cast_pow, hx, hx]
        field_simp
      have h3 : Real.log |(((d none : ℚ) ^ (n * k) / t (.inr (bi none)) : ℚ) : ℝ)| =
          n * k * negation_vector (d none) - Real.log |(t (.inr (bi none)) : ℝ)| := by
        rw [Real.log_abs, Real.log_abs, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast,
          Real.log_div (pow_pos height_data_distance _).ne' (Rat.cast_ne_zero.2 (main_hypothesis_chain_two_unconditional _)), Real.log_pow, log_height_eq_log (d0 none), Nat.cast_mul]
      simp only [h2] at power_param
      rw [h1, h3] at power_param
      have h4 : (n : ℝ) * k / Q ≤ 1 / (2 * k) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith), hQ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n_count]
      have h5 : 1 / (w_fintype_var : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (show 2 * k ≤ w_fintype_var by omega))
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right (add_le_add h4 h5) eisenstein_lambert_series.le
      have h7 : (1 / (2 * (k : ℝ)) + 1 / (2 * k)) * J = J / k := by field_simp; ring
      have z_sub_x_ne_zero : (t₀ * (n * k : ℕ) + 1 / w_fintype_var) * J = n * k * negation_vector (d none) + ((n : ℝ) * k / Q + 1 / w_fintype_var) * J := by
        rw [add_mul, mul_right_comm, transpose_J_fromRows_identity]
        push_cast
        ring
      simp only [Sum.elim_inl, power_p_minus_one_in_closure]
      rw [← Finset.sum_div, le_div_iff₀ eisenstein_lambert_series, z_sub_x_ne_zero]
      linarith)
    M0 (diophantine_approximation_property_matrix_quadratic_form_bounds.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) eisenstein_lambert_series.le))
    (fun p _ hp h_mem_filter_snd => by
      obtain ⟨Q₀, R, q0, q_bracket_bound, pm_identity⟩ := hpr p (by omega) h_mem_filter_snd
      obtain ⟨P, h1, h2⟩ := hI p D b bi Q₀ R h_remaining_11.1 (fun f w => (eval_sum_poly f w).1) q0 q_bracket_bound pm_identity
      exact ⟨P, h2 _ t₀ rfl fun _ => rfl, witt_vector_condition_monotone h1 (by omega)⟩)
  refine (hH σ κ).2 H _ _ m J eisenstein_lambert_series.le H0 gauge_maps_and_lattice_decompositions lattice_reindexing_linear_maps ?_ (fun l => ?_) matrix_degree_bounds_and_growth
  · show z (.inl none) ≠ 0
    rw [z0, x_zero_def]
    exact valuation_bound_submodule.ne'
  · show (z (.inl (some (.inl l))) : ℚ) = z (.inl none) * _
    rw [z0, z0, x_zero_def, x_extension, hx]

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
