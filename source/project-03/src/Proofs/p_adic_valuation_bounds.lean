module
public import Proofs.witt_vector_height

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

namespace p_adic_valuation_integer_bounds

theorem p_adic_zero_eq_zero : negation_vector 0 = 0 := by simp [negation_vector]

theorem log_height_mul_le_add_gaussian_theta_transformations_3 (x y : ℤ) : negation_vector (x * y) ≤ negation_vector x + negation_vector y := by
  unfold negation_vector
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem p_adic_mono_abs {x y : ℤ} (h : |x| ≤ |y|) : negation_vector x ≤ negation_vector y := by
  unfold negation_vector
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

theorem p_adic_abs_eq (x : ℤ) : negation_vector |x| = negation_vector x := by
  unfold negation_vector
  rw [Int.cast_abs, abs_abs]

theorem p_adic_pow_le_mul (x : ℤ) (n : ℕ) : negation_vector (x ^ n) ≤ n * negation_vector x := by
  induction n with
  | zero => simp [negation_vector]
  | succ n ih =>
    rw [pow_succ]
    have := log_height_mul_le_add_gaussian_theta_transformations_3 (x ^ n) x
    push_cast
    linarith

theorem p_adic_unit_mul_eq (b : Prop) [Decidable b] (r : ℤ) : negation_vector ((if b then 1 else -1) * r) = negation_vector r := by
  split_ifs
  · rw [one_mul]
  · unfold negation_vector
    rw [neg_one_mul, Int.cast_neg, abs_neg]

theorem one_le_factorial (k : ℕ) : 1 ≤ cubic_degree_bound_bounded_height_framework k := Nat.succ_le_of_lt (by unfold cubic_degree_bound_bounded_height_framework; positivity)

theorem factorial_monotone {d k : ℕ} (h : d ≤ k) : cubic_degree_bound_bounded_height_framework d ≤ cubic_degree_bound_bounded_height_framework k := by
  unfold cubic_degree_bound_bounded_height_framework
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem binomial_monotone_p_adic_valuation_integer_bounds {d k : ℕ} (h : d ≤ k) : quintic_degree_bound_bounded_height_framework d ≤ quintic_degree_bound_bounded_height_framework k := by
  unfold quintic_degree_bound_bounded_height_framework
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem mixed_degree_bound_monotone_in_first_arg {d k : ℕ} (h : d ≤ k) : mixed_degree_bound_bounded_height_framework d k ≤ mixed_degree_bound_bounded_height_framework k k := by
  unfold mixed_degree_bound_bounded_height_framework
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem quadratic_bound_by (k : ℕ) : 32 * (k + 1) ^ 2 * cubic_degree_bound_bounded_height_framework k ≤ combined_degree_bound_bounded_height_framework k := by
  unfold combined_degree_bound_bounded_height_framework
  exact Nat.mul_le_mul_left _ (by omega)

theorem sum_bound_by (k : ℕ) : mixed_degree_bound_bounded_height_framework k k + cubic_degree_bound_bounded_height_framework k ≤ combined_degree_bound_bounded_height_framework k := by
  unfold combined_degree_bound_bounded_height_framework
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc mixed_degree_bound_bounded_height_framework k k + cubic_degree_bound_bounded_height_framework k ≤ 1 * (mixed_degree_bound_bounded_height_framework k k + quintic_degree_bound_bounded_height_framework k + cubic_degree_bound_bounded_height_framework k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (mixed_degree_bound_bounded_height_framework k k + quintic_degree_bound_bounded_height_framework k + cubic_degree_bound_bounded_height_framework k) := Nat.mul_le_mul_right _ h1

theorem le_p_adic_valuation_integer_bounds (k : ℕ) : quintic_degree_bound_bounded_height_framework k ≤ combined_degree_bound_bounded_height_framework k := by
  unfold combined_degree_bound_bounded_height_framework
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc quintic_degree_bound_bounded_height_framework k ≤ 1 * (mixed_degree_bound_bounded_height_framework k k + quintic_degree_bound_bounded_height_framework k + cubic_degree_bound_bounded_height_framework k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (mixed_degree_bound_bounded_height_framework k k + quintic_degree_bound_bounded_height_framework k + cubic_degree_bound_bounded_height_framework k)    := Nat.mul_le_mul_right _ h1

theorem combined_bounds_by {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * cubic_degree_bound_bounded_height_framework d ≤ combined_degree_bound_bounded_height_framework k ∧ mixed_degree_bound_bounded_height_framework d k + 1 ≤ combined_degree_bound_bounded_height_framework k ∧ quintic_degree_bound_bounded_height_framework d ≤ combined_degree_bound_bounded_height_framework k ∧ 20 * d * cubic_degree_bound_bounded_height_framework d ≤ combined_degree_bound_bounded_height_framework k ∧
      2 * k + 2 ≤ combined_degree_bound_bounded_height_framework k ∧ cubic_degree_bound_bounded_height_framework d ≤ combined_degree_bound_bounded_height_framework k := by
  have b := quadratic_bound_by k
  have c1 := factorial_monotone hdk
  have t1 := one_le_factorial k
  have ceil_t_pow : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * cubic_degree_bound_bounded_height_framework d ≤ 32 * (k + 1) ^ 2 * cubic_degree_bound_bounded_height_framework k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (binomial_monotone_p_adic_valuation_integer_bounds hdk).trans (le_p_adic_valuation_integer_bounds k), ?_, ?_, ?_⟩
  · have := mixed_degree_bound_monotone_in_first_arg (k := k) hdk
    have := sum_bound_by k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans ceil_t_pow))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * cubic_degree_bound_bounded_height_framework k := Nat.mul_le_mul_left _ t1
    have eval_rename_sum_inr_eq_aeval_map : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : cubic_degree_bound_bounded_height_framework d ≤ 20 * k ^ 2 * cubic_degree_bound_bounded_height_framework d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)

theorem eval_int_cast_commutes_p_adic_valuation_integer_bounds {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eval_aeval_commute_gaussian_theta_transformations_2 {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem homogenize_eval_scales {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (scaled_polynomial Δ e P) = Δ ^ e * eval x P := by
  unfold scaled_polynomial
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have total_coeff_degree : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel total_coeff_degree]
  rw [this]
  ring

theorem norm_of_integer_in_number_field_p_adic_valuation_integer_bounds {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1

end p_adic_valuation_integer_bounds

open p_adic_valuation_integer_bounds in
theorem main_congruence_condition_result : main_congruence_condition_bounded_height_framework := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk quadratic_form_real_part_nonnegativity hnk _ h_exists_n h_main nf_exists w_bound_trans h_gen_w h_eval_eq_7 hC hJ₀ left_kernel_of_one_minus_eps hz hρ hst hM h_main_3
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, pair_five_eq_ex, G_property_6⟩ := combined_bounds_by hdk hk
  have hD : 1 ≤ minkowski_bound_base F := discriminant_lower_bound_number_field F
  have hD0 : 0 ≤ minkowski_bound_base F := by linarith only [hD]
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (combined_degree_bound_bounded_height_framework k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (positivity_bounded_height_framework k)
  have h_span : (((Q + 1) * combined_degree_bound_bounded_height_framework k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (combined_degree_bound_bounded_height_framework k : ℝ) := by push_cast; ring
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_intro_35 : (((Q + 1) * combined_degree_bound_bounded_height_framework k : ℕ) : ℝ) * minkowski_bound_base F ≤ J := left_kernel_of_one_minus_eps
  have h_weighted_bound_3 : (combined_degree_bound_bounded_height_framework k : ℝ) * minkowski_bound_base F ≤ J := by
    have : (combined_degree_bound_bounded_height_framework k : ℝ) ≤ (((Q + 1) * combined_degree_bound_bounded_height_framework k : ℕ) : ℝ) := by
      rw [h_span]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [h_log_height_nonneg_2])
    exact (mul_le_mul_of_nonneg_right this hD0).trans h_intro_35
  have j_squared_eq_neg_one : 0 < J := by nlinarith only [h_weighted_bound_3, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ combined_degree_bound_bounded_height_framework k → (c : ℝ) * minkowski_bound_base F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans h_weighted_bound_3
  have hQ : ∀ y : ℝ, y ≤ (combined_degree_bound_bounded_height_framework k : ℝ) * minkowski_bound_base F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((combined_degree_bound_bounded_height_framework k : ℝ) * minkowski_bound_base F) := mul_le_mul_of_nonneg_left hy h_log_height_nonneg_2
    have h2 : 0 ≤ (combined_degree_bound_bounded_height_framework k : ℝ) * minkowski_bound_base F := mul_nonneg (by positivity) hD0
    rw [h_span] at h_intro_35
    linarith only [h1, h2, h_intro_35]
  generalize h_first_3 : (((Q + 1) * combined_degree_bound_bounded_height_framework k : ℕ) : ℝ) = W at h_span h_intro_35 h_gen_w
  have h_derivation_vanishes : inverse_square_bound_bounded_height_framework k * J = J / (20 * (k : ℝ) ^ 2) := by unfold inverse_square_bound_bounded_height_framework; ring
  have h_height_bound_7 : inverse_square_bound_bounded_height_framework k ≤ 1 / 20 := by
    unfold inverse_square_bound_bounded_height_framework
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [h_k_le_d]
  have h_inverse_sq_bound : 0 ≤ inverse_square_bound_bounded_height_framework k := by unfold inverse_square_bound_bounded_height_framework; positivity
  have hzC : ∀ q : ι × Fin d, negation_vector (co (z q.1) q.2) ≤ (τ q.1 + inverse_square_bound_bounded_height_framework k) * J ∧ τ q.1 + inverse_square_bound_bounded_height_framework k ≤ 1 / 4 := by
    intro q
    have h1 := hT.w_negation_bound (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (cubic_degree_bound_bounded_height_framework d : ℝ) * minkowski_bound_base F ≤ inverse_square_bound_bounded_height_framework k * J := by
      rw [h_derivation_vanishes, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, h_height_bound_7]⟩
  have rho_le_bound_2 : ∀ q : κ × Fin d, height_bound_algebraic_independence (combined_degree_bound_bounded_height_framework k) Q J (ρ' q) := by
    intro q
    refine ⟨(w_bound_trans q).trans (by omega), fun m => ?_⟩
    have h1 := h_gen_w q m
    have w_pos_2 : 0 < W := by rw [h_span]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg j_squared_eq_neg_one.le w_pos_2.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J w_pos_2.ne'
    have rep_zero_witness : minkowski_bound_base F ≤ J / W := by rw [le_div_iff₀ w_pos_2]; linarith only [h_intro_35]
    have c2 : (1 : ℝ) + mixed_degree_bound_bounded_height_framework d k ≤ combined_degree_bound_bounded_height_framework k := by exact_mod_cast (by omega : 1 + mixed_degree_bound_bounded_height_framework d k ≤ combined_degree_bound_bounded_height_framework k)
    have h2 : (mixed_degree_bound_bounded_height_framework d k : ℝ) * minkowski_bound_base F ≤ mixed_degree_bound_bounded_height_framework d k * (J / W) :=
      mul_le_mul_of_nonneg_left rep_zero_witness (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + mixed_degree_bound_bounded_height_framework d k) * (J / W) ≤ combined_degree_bound_bounded_height_framework k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : negation_vector ((ρ' q).coeff m) ≤ combined_degree_bound_bounded_height_framework k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * negation_vector ((ρ' q).coeff m) ≤ Q * (combined_degree_bound_bounded_height_framework k * (J / W)) := mul_le_mul_of_nonneg_left h4 h_log_height_nonneg_2
    have h_degree_weight_eq : ((Q : ℝ) + 1) * combined_degree_bound_bounded_height_framework k * (J / W) = J := by rw [← h_span]; exact hxW
    have reduction_coordinate_height_dichotomy : 0 ≤ (combined_degree_bound_bounded_height_framework k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, h_degree_weight_eq, reduction_coordinate_height_dichotomy]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (h_eval_eq_7 i)
    rw [eval_aeval_commute_gaussian_theta_transformations_2] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, homogenize_eval_scales _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, eval_int_cast_commutes_p_adic_valuation_integer_bounds]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [nf_exists, ← hT.coord x, map_mul, norm_of_integer_in_number_field_p_adic_valuation_integer_bounds, hT.rank]
  have h_u_good : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_renamed_polynomial co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold sign_renamed_polynomial
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have h_height_bound_24 : ∀ j < s, (∀ _f : Unit, height_bound_algebraic_independence (combined_degree_bound_bounded_height_framework k) Q J (sign_renamed_polynomial co Nf z u j) ∧ g j ≤ combined_degree_bound_bounded_height_framework k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_renamed_polynomial co Nf z u j) ∧
        negation_vector (eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_renamed_polynomial co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_renamed_polynomial co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_renamed_polynomial co Nf z u j))) ∧
      0 ≤ γ j + inverse_square_bound_bounded_height_framework k * k ∧
      γ j + inverse_square_bound_bounded_height_framework k * k + 1 / (combined_degree_bound_bounded_height_framework k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (negation_vector (eval (fun q : ι × Fin d => co (z q.1) q.2) (sign_renamed_polynomial co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, abs_norm_pos_2, h_diag_bound, sieve_nonzero_cond⟩ := hst j hj
    have valuation_bound_submodule_2 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, p_adic_zero_eq_zero, zero_div, mul_zero] at sieve_nonzero_cond
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [sieve_nonzero_cond, h_diag_bound, this]
    have cons_le_sum_pairs : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) valuation_bound_submodule_2
    have ideal_restriction_norm_bound : negation_vector (Algebra.norm ℤ (z (u j))) ≤ negation_vector (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply p_adic_mono_abs
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have bound_monotone_exponent : negation_vector (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := log_height_mul_le_add_gaussian_theta_transformations_3 (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := p_adic_pow_le_mul Δ d
      have eval_rename_sum_inr_eq_aeval_map : (d : ℝ) * negation_vector Δ ≤ d * (cubic_degree_bound_bounded_height_framework d * minkowski_bound_base F) :=
        mul_le_mul_of_nonneg_left hT.negation_vector_bound_5 (Nat.cast_nonneg _)
      have bounded_rational_projection_from_linear_map := hA _ pair_four_eq_and
      push_cast at bounded_rational_projection_from_linear_map
      linarith only [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, abs_norm_pos_2]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      add_nonneg h_diag_bound (mul_nonneg h_inverse_sq_bound (Nat.cast_nonneg _)), ?_⟩
    · unfold sign_renamed_polynomial
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold sign_renamed_polynomial
      rw [coeff_C_mul, p_adic_unit_mul_eq]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : negation_vector ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ quintic_degree_bound_bounded_height_framework d * minkowski_bound_base F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact h_main b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), p_adic_zero_eq_zero]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (quintic_degree_bound_bounded_height_framework d : ℝ) ≤ combined_degree_bound_bounded_height_framework k := by exact_mod_cast parametric_hypotheses_imply_cardinality_bound
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [h_u_good]
      exact abs_pos.mpr cons_le_sum_pairs
    · rw [h_u_good, p_adic_abs_eq]
      exact bound_monotone_exponent
    · rw [Fintype.sum_unique, h_u_good, p_adic_abs_eq]
      have transition_matrix_existence : (k : ℝ) ≠ 0 := by positivity
      have e1 : inverse_square_bound_bounded_height_framework k * k = 1 / 20 * (1 / k) := by
        unfold inverse_square_bound_bounded_height_framework
        field_simp
      have two_pow_k_bound : (2 * k : ℝ) ≤ combined_degree_bound_bounded_height_framework k := by exact_mod_cast (by omega : 2 * k ≤ combined_degree_bound_bounded_height_framework k)
      have e2 : 1 / (combined_degree_bound_bounded_height_framework k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) two_pow_k_bound
      have eval_rename_sum_inr_eq_aeval_map : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (negation_vector (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (negation_vector (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ideal_restriction_norm_bound j_squared_eq_neg_one.le) (Nat.cast_nonneg _)
      have from_membership : (0 : ℝ) < 1 / k := by positivity
      linarith only [sieve_nonzero_cond, e1, e2, eval_rename_sum_inr_eq_aeval_map, hmono, from_membership]
  have h_one_le_mul : negation_vector (M * Δ) ≤ (combined_degree_bound_bounded_height_framework k : ℝ) * J := by
    have e1 := log_height_mul_le_add_gaussian_theta_transformations_3 M Δ
    have e2 := hT.negation_vector_bound_5
    have eval_rename_sum_inr_eq_aeval_map := hA _ G_property_6
    have bounded_rational_projection_from_linear_map : ((k : ℝ) + 1) * J ≤ combined_degree_bound_bounded_height_framework k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ combined_degree_bound_bounded_height_framework k)) j_squared_eq_neg_one.le
    linarith only [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, h_main_3]
  obtain ⟨p, hp, h_mem_filter_snd, hpk, boolean_component_weight⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => sign_renamed_polynomial co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + inverse_square_bound_bounded_height_framework k) (fun j => γ j + inverse_square_bound_bounded_height_framework k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨rho_le_bound_2 q, house_zero_eq_zero_house_function_and_theta_polynomials q⟩) h_height_bound_24 (mul_ne_zero hM hT.ne) h_one_le_mul
  exact ⟨p, hp, h_mem_filter_snd, hpk, fun G hG => boolean_component_weight G hG⟩

end bounded_height_framework
