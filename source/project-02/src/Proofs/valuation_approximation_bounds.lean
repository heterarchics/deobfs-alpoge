module
public import Proofs.valuation_subring_eval
public import Proofs.valuation_ring_homomorphism

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.adelic_transcendence_setup

section Values
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

private theorem val_agrees_with_phi_height_bound_roth_theorem_2 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [pointed_stalk_hom.val, h]

private theorem valuation_is_multiplicative_approximation_valuation_monotonicity {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem ha hc), val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hc, ← map_mul]
  rfl

private theorem valuation_preserves_powers_valuation_preservation_and_aeval_scaling {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.pow_mem ha n), val_agrees_with_phi_height_bound_roth_theorem_2 z ha, ← map_pow]
  rfl

private theorem valuation_preserves_zero_valuation_preservation_and_aeval_scaling : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z z.A.zero_mem]
  exact map_zero z.φ

end Values

private theorem abs_val_nonneg {F : Type} [Field F] (w : AbsoluteValue F ℝ) (S : ℕ) :
    0 ≤ defect_quantity w S := by
  unfold defect_quantity
  split_ifs <;> positivity

variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem main_inequality_valuation_approximation_bounds_3 (hG : good_function_structure_probabilistic_independence_bounds G) (mem_v : transcendence_height_bounds.valuation_lower_bound_approximation_derivation_extension G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : bounded_orthonormal_frame P m k u f) (log_height_upper_bound_height_bounds_and_monotonicity : field_extension_data P T g₁ m k u f)
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (hz : exponent_bound_membership (G g₁) (P.x ∘ T) z)
    (w : AbsoluteValue F ℝ) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.determinant_ratio (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, ∃ N' : ℕ, 0 < N' ∧ N' ≤ G g₁ ∧
        w (N' : F) * w (z.val (f i)) ≤
          defect_quantity w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.determinant_ratio (u ∘ I))) ^ m) := by
  classical
  have hgen : ∀ {c : P.K}, bounded_dependence_with_constant g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    valuation_domain_membership z hG hz hc
  obtain ⟨b, hb⟩ := Finite.exists_max (fun b' : Fin (P.M + 1) => w (z.val (P.x b')))
  have hxb := val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.coord b).1 (log_height_upper_bound_height_bounds_and_monotonicity.coord b).2 (P.x_ne b)
  have w_pos_2 : 0 < w (z.val (P.x b)) := w.pos hxb.2
  let S := {I : Fin P.n → Fin t // P.determinant_ratio (u ∘ I) ≠ 0}
  have : Nonempty S := by
    obtain ⟨I, hI⟩ := exists_nonvanishing_composition_valuation_approximation_bounds_3 hF
    exact ⟨⟨I, hI⟩⟩
  obtain ⟨⟨I, hI0⟩, hI⟩ := Finite.exists_max (fun I' : S => w (z.val (P.determinant_ratio (u ∘ I'.1))))
  have left_kernel_of_one_minus_eps := val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.jac I I).1 (log_height_upper_bound_height_bounds_and_monotonicity.jac I I).2.1 hI0
  have h_pos_2 : 0 < w (z.val (P.determinant_ratio (u ∘ I))) := w.pos left_kernel_of_one_minus_eps.2
  refine ⟨b, I, hI0, hb, fun i => ?_⟩
  by_cases hfi : f i = 0
  · refine ⟨1, one_pos, le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g₁), ?_⟩
    rw [hfi, valuation_preserves_zero_valuation_preservation_and_aeval_scaling, map_zero, mul_zero]
    exact mul_nonneg (abs_val_nonneg w _) (by positivity)
  have hf := val_inv_of_coefficients z hG hz (log_height_upper_bound_height_bounds_and_monotonicity.sec i).1 (log_height_upper_bound_height_bounds_and_monotonicity.sec i).2 hfi
  have h_finrank_nonneg : 0 < w (z.val (f i)) := w.pos hf.2
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_from_pair P T hind
  let a : Fin (P.M + 1) ⊕ S → E.K :=
    Sum.elim (fun i' => P.x i' / P.x b) (fun I' => P.determinant_ratio (u ∘ I'.1) / P.determinant_ratio (u ∘ I))
  let c : Unit → E.K := fun _ => P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m / f i
  let : Fintype S := Fintype.ofFinite S
  have h_card_sum_4 : Fintype.card S ≤ t ^ P.n := by
    refine (Fintype.card_le_of_injective (Subtype.val : S → (Fin P.n → Fin t))
      Subtype.val_injective).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcard := log_height_upper_bound_height_bounds_and_monotonicity.card
  have hτ : Fintype.card E.τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have bilinear_form_add_left_pointwise_product_bilinear_shift : E.good_tuple_structure_truncated_gauge_approximation g₁ a := by
    refine ⟨hτ, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (i' | I')
      exacts [log_height_upper_bound_height_bounds_and_monotonicity.ratio i' b, (log_height_upper_bound_height_bounds_and_monotonicity.jac I I'.1).2.2]
  have hfc : E.good_tuple_structure_truncated_gauge_approximation g₁ c := by
    refine ⟨hτ, ?_, fun _ => log_height_upper_bound_height_bounds_and_monotonicity.quot I b i⟩
    rw [Fintype.card_unit]
    omega
  have complex_sign_to_zmod2 : ∀ O : ValuationSubring (AlgebraicClosure E.K),
      (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → (∀ l, algebraMap E.K _ (a l) ∈ O) →
      ∃ l, 1 ≤ O.valuation (algebraMap E.K _ (c l)) := by
    intro O hQ ha
    let h_valuation_subring_7 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have prod_monic : ∀ q : ℚ, (q : P.K) ∈ h_valuation_subring_7 := fun q =>
      ValuationSubring.mem_comap.2 (by convert hQ q using 1; exact map_ratCast _ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ h_valuation_subring_7 := fun i' => ValuationSubring.mem_comap.2 (ha (Sum.inl i'))
    have hI₀ : ∀ I' : Fin P.n → Fin t, P.determinant_ratio (u ∘ I') ≠ 0 →
        P.determinant_ratio (u ∘ I') / P.determinant_ratio (u ∘ I) ∈ h_valuation_subring_7 := fun I' h =>
      ValuationSubring.mem_comap.2 (ha (Sum.inr ⟨I', h⟩))
    have hmem := ValuationSubring.mem_comap.1 (ratio_in_valuation_subring_valuation_approximation_bounds_3 hF h_valuation_subring_7 prod_monic b hb₀ I hI0 hI₀ i)
    refine ⟨(), valuation_of_unit_is_one_height_bound_roth_theorem O ?_ ?_⟩
    · refine (map_ne_zero_iff _ (algebraMap P.K (AlgebraicClosure P.K)).injective).2 ?_
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi
    · change (algebraMap P.K (AlgebraicClosure P.K)
        (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact hmem
  have pos_log_bound : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | ⟨I', hI'⟩)
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, valuation_is_multiplicative_approximation_valuation_monotonicity z (hgen (log_height_upper_bound_height_bounds_and_monotonicity.coord i').1) (hgen (log_height_upper_bound_height_bounds_and_monotonicity.coord b).2), hxb.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one w_pos_2).2 (hb i')
    · change w (z.val (P.determinant_ratio (u ∘ I') / P.determinant_ratio (u ∘ I))) ≤ 1
      rw [div_eq_mul_inv, valuation_is_multiplicative_approximation_valuation_monotonicity z (hgen (log_height_upper_bound_height_bounds_and_monotonicity.jac I' I').1) (hgen (log_height_upper_bound_height_bounds_and_monotonicity.jac I I).2.1), left_kernel_of_one_minus_eps.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one h_pos_2).2 (hI ⟨I', hI'⟩)
  obtain ⟨N', hN'le, third_component_10, l, hN'⟩ := mem_v E g₁ _ Unit a c bilinear_form_add_left_pointwise_product_bilinear_shift hfc complex_sign_to_zmod2 F z w hz pos_log_bound
  refine ⟨N', third_component_10, hN'le, ?_⟩
  have hxA := hgen (log_height_upper_bound_height_bounds_and_monotonicity.coord b).1
  have comap_eq_p := hgen (log_height_upper_bound_height_bounds_and_monotonicity.jac I I).1
  have hN2 :
      w (N' : F) ≤ defect_quantity w (G g₁) * w (z.val (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m / f i)) := hN'
  have hc : z.val (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m / f i) =
      z.val (P.x b) ^ k * z.val (P.determinant_ratio (u ∘ I)) ^ m * (z.val (f i))⁻¹ := by
    rw [div_eq_mul_inv, valuation_is_multiplicative_approximation_valuation_monotonicity z (z.A.mul_mem (z.A.pow_mem hxA k) (z.A.pow_mem comap_eq_p m))
      (hgen (log_height_upper_bound_height_bounds_and_monotonicity.sec i).2), valuation_is_multiplicative_approximation_valuation_monotonicity z (z.A.pow_mem hxA k) (z.A.pow_mem comap_eq_p m),
      valuation_preserves_powers_valuation_preservation_and_aeval_scaling z hxA, valuation_preserves_powers_valuation_preservation_and_aeval_scaling z comap_eq_p, hf.1]
  rw [hc, map_mul, map_mul, map_pow, map_pow, map_inv₀] at hN2
  calc w (N' : F) * w (z.val (f i))
      ≤ defect_quantity w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.determinant_ratio (u ∘ I))) ^ m *
          (w (z.val (f i)))⁻¹) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hN2 h_finrank_nonneg.le
    _ = defect_quantity w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.determinant_ratio (u ∘ I))) ^ m) := by
      field_simp

end bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
