import Proofs.monotone_valuation_implication
import Proofs.galois_valuation_descent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.bounded_integral_element_bounds
open almost_complex_lattice_automorphic.cell_lifting_data.T

theorem integral_implies_mem_R (O : ValuationSubring ℂ) {a : ℂ} (h : IsIntegral ℤ a) : a ∈ O := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (h.tower_top (A := O))
  exact y.2
theorem valuation_nat_abs_int (O : ValuationSubring ℂ) (z : ℤ) : O.valuation (z.natAbs : ℂ) = O.valuation z := by
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp
theorem val_phi_finset_prod (O : ValuationSubring ℂ) {ι : Type} (s : Finset ι) (f : ι → ℂ) (i : ∀ j, IsIntegral ℤ (f j))
    (h : O.valuation (∏ j ∈ s, f j) = 1) : ∀ j ∈ s, O.valuation (f j) = 1 :=
  (Finset.prod_eq_one_iff_of_le_one fun j _ => (O.valuation_le_one_iff _).2 (integral_implies_mem_R O (i j))).1 ((map_prod _ _ _).symm.trans h)

theorem p_adic_norm_formula (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (b : k) (index_three : b ≠ 0) (i : IsIntegral ℤ (b : ℂ)) {B : ℝ}
    (h : ∀ σ : ℂ ≃+* ℂ, ‖σ b‖ ≤ B) : ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ B ^ Module.finrank ℚ k ∧
      ∀ O : ValuationSubring ℂ, O.valuation r = 1 → O.valuation b = 1 := by
  have ib : IsIntegral ℤ b := (isIntegral_algHom_iff (k.val.restrictScalars ℤ) Subtype.val_injective).1 i
  obtain ⟨z, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ ib)
  have f : (z : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, σ b := by rw [← Algebra.norm_eq_prod_embeddings, ← e]; simp
  refine ⟨z.natAbs, Int.natAbs_pos.2 fun z0 => Algebra.norm_ne_zero_iff.2 index_three (by rw [← e, z0, map_zero]), ?_, fun O u => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, f, norm_prod, ← AlgHom.card ℚ k ℂ, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun φ _ => ?_
    obtain ⟨σ, s⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main k.toSubfield (Module.finBasis ℚ k).equivFun.injective.countable).1 φ.toRingHom
    exact (congrArg norm (s b)).ge.trans (h σ)
  · rw [valuation_nat_abs_int, f] at u
    exact val_phi_finset_prod O _ (fun σ : k →ₐ[ℚ] ℂ => σ b) (fun σ => ib.map (σ.restrictScalars ℤ)) u k.val (Finset.mem_univ _)

theorem property_C_monotone (a r d : ℕ) {η : ℝ} (h : 0 ≤ η) : a + d * (r * η) ≤ (d + η + 2) ^ (a + r + 3) := by
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have x : (2 : ℝ) ≤ d + η + 2 := by linarith
  have o : ∀ m : ℕ, (1 : ℝ) ≤ (d + η + 2) ^ m := fun m => one_le_pow₀ (by linarith)
  have k : ∀ m : ℕ, (m : ℝ) ≤ (d + η + 2) ^ m := fun m =>
    (by exact_mod_cast m.lt_two_pow_self.le : (m : ℝ) ≤ 2 ^ m).trans (pow_le_pow_left₀ zero_le_two x m)
  have b : d * (r * η) ≤ (d + η + 2) ^ (r + 2) := by
    rw [pow_add, mul_left_comm]
    exact mul_le_mul (k r) (by nlinarith [mul_nonneg d0 h]) (mul_nonneg d0 h) (by positivity)
  rw [show a + r + 3 = a + (r + 2) + 1 by ring, pow_succ, pow_add]
  have := le_mul_of_one_le_right (zero_le_one.trans (o a)) (o (r + 2))
  have := le_mul_of_one_le_left (zero_le_one.trans (o (r + 2))) (o a)
  have := mul_le_mul_of_nonneg_left x (mul_nonneg (zero_le_one.trans (o a)) (zero_le_one.trans (o (r + 2))))
  linarith [k a]

theorem sc_implies : opaque_secondary_implication := by
  classical
  intro tower_one_lower_bound h_main_result_15 S al D ite_choice
  obtain ⟨𝔱, b⟩ := tower_one_lower_bound D ite_choice
  obtain ⟨N₀, triangular_action_conditions, h⟩ := (h_main_result_15 S al D _ 𝔱 b).1
  generalize S.C D = C at h ⊢
  refine ⟨N₀ + C.r 3 + 3, D.n, fun y k η hi ⟨eta_pos, s, s0, hs⟩ => ?_⟩
  have := hi.2.1
  let a : Fin (C.r 3) → k := fun i => ⟨s * C.θ 3 y i, (hs i).1⟩
  let F := Finset.univ.filter fun i => C.θ 3 y i ≠ 0
  have tuple_x : ((∏ i ∈ F, a i : k) : ℂ) = ∏ i ∈ F, s * C.θ 3 y i := map_prod k.val a F
  obtain ⟨r, height_zero_real, bool_flag_fin4, uniform_exponent_for_power_equality_in_number_fields⟩ := p_adic_norm_formula k (∏ i ∈ F, a i) (Finset.prod_ne_zero_iff.2 fun i m z =>
    mul_ne_zero s0 (Finset.mem_filter.1 m).2 (congrArg Subtype.val z)) (by rw [tuple_x]; exact IsIntegral.prod _ fun i _ => (hs i).2.1)
    (B := Real.exp η ^ C.r 3) fun σ => by
      rw [tuple_x, map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hs i).2.2 σ).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (Real.one_le_exp eta_pos) (F.card_le_univ.trans (Fintype.card_fin _).le)
  refine ⟨N₀ * r, mul_pos triangular_action_conditions height_zero_real, ?_, fun N q O σ u N' q' nd al lt iterated_f_final_property _ mk => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 triangular_action_conditions.ne') (Nat.cast_ne_zero.2 height_zero_real.ne')]
    refine (add_le_add (Real.log_le_self N₀.cast_nonneg) ((Real.log_le_log (Nat.cast_pos.2 height_zero_real) bool_flag_fin4).trans_eq ?_)).trans (property_C_monotone _ _ _ eta_pos)
    rw [Real.log_pow, Real.log_pow, Real.log_exp]
  have product_height := (C.base 3 three_pos dvd_rfl).1.model
  have u1 : ∀ i, C.θ 3 y i ≠ 0 → O.valuation (s * C.θ 3 y i) = 1 := fun i z => val_phi_finset_prod O F _ (fun i => (hs i).2.1)
    (by rw [← tuple_x]; exact uniform_exponent_for_power_equality_in_number_fields O (valuation_of_coprime_natural_number_valuation_galois_descent O q' lt fun d => nd (d.mul_left _))) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
  obtain ⟨i, z⟩ := Function.ne_iff.1 (product_height.ne y hi.1)
  obtain ⟨T, t, poly_size_bound⟩ := product_height.Z_F_family y hi.1
  have w : ∀ j, O.valuation (C.θ 3 y j / C.θ 3 y i) = O.valuation (s * C.θ 3 y j) := fun j => by
    rw [← mul_div_mul_left _ _ s0, map_div₀, u1 i z, div_one]
  exact (h q q' (fun d => nd (d.mul_right _)) O lt lt N ⟨N', al⟩ k σ y u hi.2.2.2 (fun x m c => iterated_f_final_property x m (c.restrictScalars ℚ))
    ⟨i, hi.1, z, fun j => (O.valuation_le_one_iff _).1 ((w j).trans_le ((O.valuation_le_one_iff _).2 (integral_implies_mem_R O (hs j).2.1))), T, t,
      fun j m => (w j).trans (u1 j (Finset.prod_ne_zero_iff.1 poly_size_bound j m))⟩ mk).1

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.bounded_integral_element_bounds
