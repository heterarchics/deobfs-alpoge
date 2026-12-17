module
public import Proofs.valuation_index_map_exists

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.adelic_transcendence_setup

section Helpers
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

private theorem valuation_of_zero_is_zero_valuation_approximation_bounds_3 : z.val 0 = 0 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ

private theorem valuation_multiplicative_valuation_approximation_bounds_3 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.mul_mem ha hc, ha, hc, dite_true]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem valuation_of_power_valuation_approximation_bounds_3 {a : K} (ha : a ∈ z.A) (e : ℕ) : z.val (a ^ e) = z.val a ^ e := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.pow_mem ha e, ha, dite_true]
  exact map_pow z.φ ⟨a, ha⟩ e

end Helpers
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem main_valuation_bound_existence_valuation_approximation_bounds_3 (hG : good_function_structure_probabilistic_independence_bounds G) (mem_v : transcendence_height_bounds.valuation_lower_bound_approximation_derivation_extension G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : bounded_orthonormal_frame P m k u f) (log_height_upper_bound_height_bounds_and_monotonicity : field_extension_data P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : valuation_data_diophantine_approximation_framework_2 P.K F) (hz : exponent_bound_membership (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ height_bound_specialization.bad_finite_place_condition P (fun b => z.val (P.x b)) w) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.determinant_ratio (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧ (∀ l, w (z.val (u (I l))) = 1) ∧
      ∀ i, w (z.val (f i)) ≤ w (z.val (P.x b)) ^ k * w (z.val (P.determinant_ratio (u ∘ I))) ^ m := by
  classical
  have hA : ∀ c, bounded_dependence_with_constant g₁ (P.x ∘ T) c → c ∈ z.A := fun c hc => coeff_in_valuation_ring_valuation_approximation_bounds_3 z hG hz hc
  obtain ⟨b, -, hb'⟩ :=
    Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b)) := fun b' => hb' b' (Finset.mem_univ _)
  obtain ⟨j, hj0, hj1⟩ := exists_nonvanishing_eval_with_unit_norm hG log_height_upper_bound_height_bounds_and_monotonicity z hz w hD b hb
  let U : Set (Fin t) := {l | w (z.val (u l)) = 1}
  obtain ⟨I₀, h_index_map_2, h_index_map⟩ := exists_index_map_with_unit_valuation hG mem_v hind hF log_height_upper_bound_height_bounds_and_monotonicity z hz w hN hD
  obtain ⟨I, hIS, h_max_valuation⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Fin P.n → Fin t => (∀ l, I l ∈ U) ∧ P.determinant_ratio (u ∘ I) ≠ 0)
    (fun I => w (z.val (P.determinant_ratio (u ∘ I)))) ⟨I₀, by simpa [U, h_index_map_2] using h_index_map⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIS h_max_valuation
  obtain ⟨h_remainder_8, hI0⟩ := hIS
  refine ⟨b, I, hI0, hb, h_remainder_8, fun i => ?_⟩
  by_cases hfi : f i = 0
  · rw [hfi, valuation_of_zero_is_zero_valuation_approximation_bounds_3, map_zero]
    positivity
  obtain ⟨val_inv_2, h_val_nonzero⟩ := val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.coord b).1 (log_height_upper_bound_height_bounds_and_monotonicity.coord b).2 (P.x_ne b)
  obtain ⟨hJi, j_squared_eq_neg_one⟩ := val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.jac I I).1 (log_height_upper_bound_height_bounds_and_monotonicity.jac I I).2.1 hI0
  have w_pos_3 : 0 < w (z.val (P.x b)) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 h_val_nonzero).symm
  have h_pos_weight : 0 < w (z.val (P.determinant_ratio (u ∘ I))) :=
    lt_of_le_of_ne (apply_nonneg w _) ((map_ne_zero w).2 j_squared_eq_neg_one).symm
  let α := Fin (P.M + 1) ⊕ Unit ⊕ {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U}
  let a : α → P.K := Sum.elim (fun i' => P.x i' / P.x b) (Sum.elim
    (fun _ => (aeval (fun i' => P.x i' / P.x b) (P.g j))⁻¹)
    fun I' => P.determinant_ratio (u ∘ I'.1) / P.determinant_ratio (u ∘ I))
  let c : Option {l : Fin t // l ∉ U} → P.K := fun o => o.elim
    (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m / f i)
    fun l => if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹
  have hcard := log_height_upper_bound_height_bounds_and_monotonicity.card
  have hτ : Fintype.card (alg_indep_from_pair P T hind).τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have hα : Fintype.card α ≤ g₁ := by
    have h2 : Fintype.card {I' : Fin P.n → Fin t // ∀ l, I' l ∈ U} ≤ t ^ P.n :=
      (Fintype.card_subtype_le _).trans (by simp)
    simp only [α, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hβ : Fintype.card (Option {l : Fin t // l ∉ U}) ≤ g₁ := by
    have h1 : Fintype.card {l : Fin t // l ∉ U} ≤ t :=
      (Fintype.card_subtype_le _).trans (Fintype.card_fin t).le
    rw [Fintype.card_option]
    omega
  have hsa : ∀ l, bounded_dependence_with_constant g₁ (P.x ∘ T) (a l) := by
    rintro (i' | _ | I')
    · exact log_height_upper_bound_height_bounds_and_monotonicity.ratio i' b
    · exact (log_height_upper_bound_height_bounds_and_monotonicity.form j b).2
    · exact (log_height_upper_bound_height_bounds_and_monotonicity.jac I I'.1).2.2
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ o, bounded_dependence_with_constant g₁ (P.x ∘ T) (c o) := by
    rintro (_ | l)
    · exact log_height_upper_bound_height_bounds_and_monotonicity.quot I b i
    · simp only [c, Option.elim]
      split_ifs
      · exact (log_height_upper_bound_height_bounds_and_monotonicity.unit l.1).1
      · exact (log_height_upper_bound_height_bounds_and_monotonicity.unit l.1).2
  have imaginary_part_inequality : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | _ | I')
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, valuation_multiplicative_valuation_approximation_bounds_3 z (hA _ (log_height_upper_bound_height_bounds_and_monotonicity.coord i').1) (hA _ (log_height_upper_bound_height_bounds_and_monotonicity.coord b).2), val_inv_2,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (hb i') w_pos_3.le
    · exact hj1
    · change w (z.val (P.determinant_ratio (u ∘ I'.1) / P.determinant_ratio (u ∘ I))) ≤ 1
      by_cases h0 : P.determinant_ratio (u ∘ I'.1) = 0
      · rw [h0, zero_div, valuation_of_zero_is_zero_valuation_approximation_bounds_3, map_zero]
        exact zero_le_one
      rw [div_eq_mul_inv, valuation_multiplicative_valuation_approximation_bounds_3 z (hA _ (log_height_upper_bound_height_bounds_and_monotonicity.jac I'.1 I).1) (hA _ (log_height_upper_bound_height_bounds_and_monotonicity.jac I I).2.1), hJi,
        map_mul, map_inv₀]
      exact mul_inv_le_one_of_le₀ (h_max_valuation I'.1 ⟨I'.2, h0⟩) h_pos_weight.le
  have complex_sign_to_zmod2 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ l, algebraMap P.K _ (a l) ∈ O) →
      ∃ o, 1 ≤ O.valuation (algebraMap P.K _ (c o)) := by
    intro O hQ ha
    let h_valuation_subring := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hm : ∀ y, y ∈ h_valuation_subring ↔ algebraMap P.K _ y ∈ O := fun y => ValuationSubring.mem_comap
    have prod_monic : ∀ q : ℚ, (q : P.K) ∈ h_valuation_subring := fun q => (hm _).2 (by rw [map_ratCast]; exact hQ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ h_valuation_subring := fun i' => (hm _).2 (ha (Sum.inl i'))
    have sieve_bound := (hm _).2 (ha (Sum.inr (Sum.inl ())))
    have hI₀ : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.determinant_ratio (u ∘ I') ≠ 0 →
        P.determinant_ratio (u ∘ I') / P.determinant_ratio (u ∘ I) ∈ h_valuation_subring := fun I' h _ =>
      (hm _).2 (ha (Sum.inr (Sum.inr ⟨I', h⟩)))
    rcases ratio_in_subring_or_unit_exists hF h_valuation_subring prod_monic b hb₀ j hj0 sieve_bound U I hI0 hI₀ i with
      h | ⟨l, h_remaining_15, h_last_bound, l_ne_one, linear_le_tower⟩
    · refine ⟨none, valuation_ge_one_if_inverse_in_subring_valuation_approximation_bounds_3 O ((map_ne_zero _).2 (div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi)) ?_⟩
      change (algebraMap P.K _ (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact (hm _).1 h
    · refine ⟨some ⟨l, h_remaining_15⟩, ?_⟩
      change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
      split_ifs
      · refine (valuation_eq_one_if_unit_in_subring O ((map_ne_zero _).2 h_last_bound) ((hm _).1 l_ne_one) ?_).ge
        rw [← map_inv₀]
        exact (hm _).1 linear_le_tower
      · refine (valuation_eq_one_if_unit_in_subring O ((map_ne_zero _).2 (inv_ne_zero h_last_bound))
          ((hm _).1 linear_le_tower) ?_).ge
        rw [← map_inv₀, inv_inv]
        exact (hm _).1 l_ne_one
  obtain ⟨N', h_prime_bound_2, nat_between_bounds, o, ho⟩ :=
    mem_v (alg_indep_from_pair P T hind) g₁ _ _ a c ⟨hτ, hα, hsa⟩ ⟨hτ, hβ, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ complex_sign_to_zmod2 F z w.1 hz imaginary_part_inequality
  rw [finite_place_unit_ball_eq_one, one_mul] at ho
  have h1 : 1 ≤ w (z.val (c o)) := (hN N' nat_between_bounds h_prime_bound_2).symm.le.trans ho
  rcases o with _ | l
  ·
    have hc : f i * (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m / f i) =
        P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m := by
      field_simp
    have hxA := hA _ (log_height_upper_bound_height_bounds_and_monotonicity.coord b).1
    have comap_eq_p := hA _ (log_height_upper_bound_height_bounds_and_monotonicity.jac I I).1
    have boolean_component_weight := congrArg (fun y => w (z.val y)) hc
    rw [valuation_multiplicative_valuation_approximation_bounds_3 z (hA _ (log_height_upper_bound_height_bounds_and_monotonicity.sec i).1) (hA _ (log_height_upper_bound_height_bounds_and_monotonicity.quot I b i)),
      valuation_multiplicative_valuation_approximation_bounds_3 z (z.A.pow_mem hxA k) (z.A.pow_mem comap_eq_p m), valuation_of_power_valuation_approximation_bounds_3 z hxA, valuation_of_power_valuation_approximation_bounds_3 z comap_eq_p,
      map_mul, map_mul, map_pow, map_pow] at boolean_component_weight
    rw [← boolean_component_weight]
    exact le_mul_of_one_le_right (by positivity) h1
  · exfalso
    have hl : w (z.val (u l.1)) ≠ 1 := l.2
    change 1 ≤ w (z.val (if w (z.val (u l.1)) < 1 then u l.1 else (u l.1)⁻¹)) at h1
    split_ifs at h1 with hlt
    · linarith
    · have hgt : 1 < w (z.val (u l.1)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hl)
      have h_last_bound : u l.1 ≠ 0 := by
        intro h0
        rw [h0, valuation_of_zero_is_zero_valuation_approximation_bounds_3, map_zero] at hgt
        linarith
      rw [(val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.unit l.1).1 (log_height_upper_bound_height_bounds_and_monotonicity.unit l.1).2 h_last_bound).1, map_inv₀] at h1
      linarith [inv_lt_one_of_one_lt₀ hgt]

end bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
