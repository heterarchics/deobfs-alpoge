import Proofs.valid_partition_conjecture
import Proofs.analytic_local_inverse
import Proofs.symplectic_theta_conjecture

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.extended_scheme_height_properties
open bounded_height_framework_2.gaussian_theta_transformations Matrix Complex MvPolynomial

variable {g : ℕ}

theorem ex_additive_law (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl

theorem exp_int_one (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩

theorem exp_complex_nonzero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _

theorem exp_integer_power (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← exp_int_mul]; congr 1; ring

theorem formula_submodule_weight_bounds {M : ℕ} (τ : valuation_ring_structure g) (y : fin_g_coproduct g → ℚ) (c : derivation_rank_kernel_structure g M) (p q : Fin g → ℤ)
    (ha : ∀ j, -(y (.inr j) : ℂ) = ((c.1 j : ℕ) : ℂ) / M + p j)
    (hb : ∀ j, (y (.inl j) : ℂ) = ((c.2 j : ℕ) : ℂ) / M + q j) :
    coefficient_true_branch τ y = ex (∑ j, ((y (.inr j) : ℂ) * (y (.inl j) : ℂ) / 2 + ((c.1 j : ℕ) : ℂ) / M * q j)) *
      theta_series_zero_linear_term M τ c := by
  rw [coefficient_true_branch, theta_series_zero_linear_term, theta_series_with_shift_gaussian_theta_transformations_3, ← tsum_mul_left, ← (Equiv.addRight p).tsum_eq
    (fun n : Fin g → ℤ => ex _ * _)]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) =
      fun j => (((Equiv.addRight p n) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    ext j
    rw [ha j]; simp only [Equiv.coe_addRight, Pi.add_apply]; push_cast; ring
  simp only []
  rw [← hu, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j + p j) * q j, ?_⟩
  have e1 : ((fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (y (.inl j) : ℂ)) -
      ((fun j => -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (y (.inl j) : ℂ)) / 2 =
      ∑ j, ((y (.inr j) : ℂ) * (y (.inl j) : ℂ) / 2 + ((c.1 j : ℕ) : ℂ) / M * q j) +
      ((fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) +
      ∑ j, ((n j : ℂ) + p j) * q j := by
    simp only [dotProduct, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.zero_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((n j : ℂ) - (y (.inr j) : ℂ)) * hb j + (q j : ℂ) * ha j
  push_cast
  linear_combination (2 * Real.pi * I) * e1

section Level
variable {M : ℕ} [NeZero M]

def negation_equiv : extended_index_type_sieve_bilinear_intersection_axioms g M ≃ derivation_rank_kernel_structure g M where
  toFun c := (fun j => -c (.inr j), fun j => c (.inl j))
  invFun c := Sum.elim c.2 fun j => -c.1 j
  left_inv c := by ext (j | j) <;> simp
  right_inv c := by ext j <;> simp

def sigma_ratio (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : ℂ := ex ((∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ) / (2 * M ^ 2))

omit [NeZero M] in
theorem frame_nonzero (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : sigma_ratio c ≠ 0 := exp_complex_nonzero _

theorem exp_power_identity (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : sigma_ratio c ^ (8 * M ^ 2) = 1 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [sigma_ratio, ← zpow_natCast, ← exp_integer_power, ← exp_int_one (4 * (∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ))]
  congr 1
  generalize (∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ) = S
  push_cast; field_simp; ring

theorem root_of_unity_unit_norm_theta_modular_forms_and_root_of_unity (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : ‖sigma_ratio c‖ = 1 :=
  norm_eq_one_of_pow_eq_one (exp_power_identity c) (by have := NeZero.ne M; positivity)

theorem fin_neg_cases (a : Fin M) : ((a : ℕ) = 0 ∧ ((-a : Fin M) : ℕ) = 0) ∨ ((-a : Fin M) : ℕ) + a = M := by
  have h : ((-a : Fin M) : ℕ) = (M - a) % M := Fin.val_neg' a
  have := a.2
  rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | h0
  · left; rw [h, h0]; simp
  · right; rw [h, Nat.mod_eq_of_lt (by omega)]; omega

theorem coefficient_sum_formula (τ : valuation_ring_structure g) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : rational_theta_series M τ c = sigma_ratio c * theta_series_zero_linear_term M τ (negation_equiv c) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [rational_theta_series, formula_submodule_weight_bounds τ _ (negation_equiv c) (fun j => if (c (.inr j) : ℕ) = 0 then 0 else -1) 0]
  · congr 2
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    field_simp
  · intro j
    show _ = (((-c (.inr j) : Fin M) : ℕ) : ℂ) / M + _
    rcases fin_neg_cases (c (.inr j)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr j) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr j)).2; omega
      have h' : (((-c (.inr j) : Fin M) : ℕ) : ℂ) + (c (.inr j) : ℕ) = M := by exact_mod_cast h
      rw [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  · intro j
    show _ = ((c (.inl j) : ℕ) : ℂ) / M + _
    simp

theorem div_four_negation_parity (a : Fin M) (h : M ∣ 4 * (a : ℕ)) :
    M ∣ 4 * ((-a : Fin M) : ℕ) ∧ 4 * ((-a : Fin M) : ℕ) / M % 2 = 4 * (a : ℕ) / M % 2 := by
  have hM := Nat.pos_of_ne_zero (NeZero.ne M)
  rcases fin_neg_cases a with ⟨h1, h2⟩ | h1
  · simp [h1, h2]
  · obtain ⟨t, ht⟩ := h
    have galois_descent_main_group_action_analytic_chart_data : t < 4 := by
      have := a.2
      by_contra hc
      have : M * 4 ≤ M * t := Nat.mul_le_mul_left _ (by omega)
      omega
    have e : 4 * ((-a : Fin M) : ℕ) = M * (4 - t) := by
      rw [Nat.mul_sub]; omega
    rw [e, ht, Nat.mul_div_cancel_left _ hM, Nat.mul_div_cancel_left _ hM]
    exact ⟨⟨_, rfl⟩, by omega⟩

theorem bij_on_equiv_transfer {α α' β β' : Type} (e : α ≃ α') (w : β ≃ β') {f : α → β} {f' : α' → β'} {T : Set α}
    {S : Set β} {S' : Set β'} (h : ∀ c ∈ T, f' (e c) = w (f c)) (hS : ∀ x, w x ∈ S' ↔ x ∈ S) :
    Set.BijOn f T S ↔ Set.BijOn f' (e '' T) S' := by
  constructor
  · rintro ⟨m, i, s⟩
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      rw [h c hc, hS]; exact m hc
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd
      rw [h c hc, h d hd] at hcd
      rw [i hc hd (w.injective hcd)]
    · obtain ⟨c, hc, e1⟩ := s ((hS (w.symm y)).1 (by simpa using hy))
      exact ⟨e c, ⟨c, hc, rfl⟩, by rw [h c hc, e1, w.apply_symm_apply]⟩
  · rintro ⟨m, i, s⟩
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_, fun y hy => ?_⟩
    · rw [← hS, ← h c hc]; exact m ⟨c, hc, rfl⟩
    · exact e.injective (i ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ (by rw [h c hc, h d hd, hcd]))
    · obtain ⟨_, ⟨c, hc, rfl⟩, e1⟩ := s ((hS y).2 hy)
      exact ⟨c, hc, w.injective (by rw [← h c hc, e1])⟩

theorem finset_property_equiv_transfer (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) : valid_partition_condition_matrix_quadratic_form_bounds T ↔ good_finset_gaussian_theta_transformations M (T.map negation_equiv.toEmbedding) := by
  have hq : (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ↔ ∀ c ∈ T.map negation_equiv.toEmbedding, divisibility_condition_gaussian_theta_transformations M c := by
    rw [Finset.forall_mem_map]
    refine forall₂_congr fun c _ => ⟨fun h j => ⟨(div_four_negation_parity _ (h _)).1, h _⟩, fun h i => ?_⟩
    rcases i with j | j
    · exact (h j).2
    · have := (div_four_negation_parity _ (h j).1).1
      rwa [show -(negation_equiv.toEmbedding c).1 j = c (.inr j) from neg_neg _] at this
  rw [valid_partition_condition_matrix_quadratic_form_bounds, good_finset_gaussian_theta_transformations, ← hq]
  refine and_congr_right fun h => ?_
  rw [Finset.coe_map]
  refine bij_on_equiv_transfer negation_equiv ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodComm _ _)) (fun c hc => ?_)
    fun x => ⟨fun hx i => ?_, fun hx j => ⟨hx (.inr j), hx (.inl j)⟩⟩
  · exact Prod.ext (funext fun j => (div_four_negation_parity _ (h c hc (.inr j))).2) rfl
  · rcases i with j | j
    · exact (hx j).2
    · exact (hx j).1

theorem finset_property_inverse_transfer (T : Finset (derivation_rank_kernel_structure g M)) (h : good_finset_gaussian_theta_transformations M T) :
    valid_partition_condition_matrix_quadratic_form_bounds (T.map negation_equiv.symm.toEmbedding) ∧ (T.map negation_equiv.symm.toEmbedding).map negation_equiv.toEmbedding = T := by
  have e : (T.map (negation_equiv (g := g)).symm.toEmbedding).map negation_equiv.toEmbedding = T := by ext c; simp
  exact ⟨(finset_property_equiv_transfer _).2 (by rwa [e]), e⟩

omit [NeZero M] in
theorem finset_card_four_pow_g {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} (h : valid_partition_condition_matrix_quadratic_form_bounds T) : T.card = 4 ^ g := by
  have h2 := h.2
  have e : {e : fin_g_coproduct g → ℕ | ∀ i, e i < 2} = ↑(Fintype.piFinset fun _ : fin_g_coproduct g => Finset.range 2) := by
    ext x; simp
  rw [e] at h2
  rw [Finset.card_nbij _ h2.1 h2.2.1 h2.2.2, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  rw [pow_add, ← mul_pow]; rfl

def toauxiliary_sequence_data : (extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ) →ₗ[ℂ] derivation_rank_kernel_structure g M → ℂ :=
  LinearMap.pi fun c => (sigma_ratio (negation_equiv.symm c))⁻¹ • LinearMap.proj (negation_equiv.symm c)

theorem dft_inverse_scaling (x : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ) (i : extended_index_type_sieve_bilinear_intersection_axioms g M) : sigma_ratio i * toauxiliary_sequence_data x (negation_equiv i) = x i := by
  simp [toauxiliary_sequence_data, frame_nonzero]

theorem dft_of_gauss_sum (τ : valuation_ring_structure g) : toauxiliary_sequence_data (rational_theta_series M τ) = theta_series_zero_linear_term M τ := by
  ext c
  obtain ⟨i, rfl⟩ := negation_equiv.surjective c
  exact mul_left_cancel₀ (frame_nonzero i) (by rw [dft_inverse_scaling, coefficient_sum_formula])

theorem tow_map_injective : Function.Injective (toauxiliary_sequence_data : (extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ) → _) := fun x y h =>
  funext fun i => by rw [← dft_inverse_scaling x, ← dft_inverse_scaling y, h]

theorem prod_eq (x : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) :
    ∏ i ∈ T, x i = (∏ i ∈ T, sigma_ratio i) * eval (toauxiliary_sequence_data x) (product_of_variables_gaussian_theta_transformations (T.map negation_equiv.toEmbedding)) := by
  rw [product_of_variables_gaussian_theta_transformations, map_prod, Finset.prod_map, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [eval_X]; exact (dft_inverse_scaling x i).symm

theorem equivalence_iff_scalar_multiple (τ τ' : valuation_ring_structure g) : sieve_parameter_conditions (rational_theta_series M τ) (rational_theta_series M τ') ↔
    ∃ κ : ℂ, κ ≠ 0 ∧ theta_series_zero_linear_term M τ' = κ • theta_series_zero_linear_term M τ := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← dft_of_gauss_sum, ← dft_of_gauss_sum, ← map_smul, tow_map_injective.eq_iff]

end Level

theorem weighted_eval_identity {ι : Type} (P : MvPolynomial ι ℂ) (v : ι → ℂ) (h : ∀ s : ℂ, eval (s • v) P = 0) (k : ℕ) :
    eval v (homogeneousComponent k P) = 0 := by
  by_cases hk : P.totalDegree < k
  · rw [homogeneousComponent_eq_zero _ _ hk, map_zero]
  have hq : (∑ j ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial j (eval v (homogeneousComponent j P))) = 0 := by
    refine Polynomial.funext fun s => ?_
    rw [Polynomial.eval_zero, ← h s, Polynomial.eval_finset_sum]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, elementary_equivalence.eval_homogeneous_smul_smooth_theta_and_homogeneous_polynomials (homogeneousComponent_isHomogeneous j P), mul_comm]
  have := congrArg (fun q => Polynomial.coeff q k) hq
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 hk] using this

end matrix_quadratic_form_bounds.extended_scheme_height_properties
