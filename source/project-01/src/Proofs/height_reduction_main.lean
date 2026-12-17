import Proofs.diophantine_axiom_framework
import Proofs.polynomial_growth_valuation

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems
open MvPolynomial NumberField Module
open derivation_frame_existence (bounded_growth_embeddings size_bound_class)
open derivation_frame_existence.approximation_valuation_bounds (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds comap_valuation_eq_one valuation_mul_eq_one_iff_polynomial_growth_valuation)

namespace height_bounds_reduction
variable {L : Type} [Field L] {H H' : ℝ} {x : L}

theorem mono (h : bounded_growth_embeddings H x) (l : H ≤ H') : bounded_growth_embeddings H' x := ⟨h.1, fun ι => (h.2 ι).trans l⟩
theorem conj (h : bounded_growth_embeddings H x) (f : L →+* L) : bounded_growth_embeddings H (f x) := ⟨h.1.map f.toIntAlgHom, fun ι => h.2 (ι.comp f)⟩
theorem size (h : bounded_growth_embeddings H x) (l : 1 ≤ H) : size_bound_class H x := ⟨⟨1, one_pos, by simpa using l, by simpa using h.1⟩, h.2⟩

theorem den {ι : Type} [Fintype ι] {y : ι → L} {n : ℕ} (c : Fintype.card ι ≤ n) (h0 : 0 ≤ H) (h : ∀ i, size_bound_class H (y i)) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ ((1 : ℕ) + H) ^ n ∧ ∀ i, IsIntegral ℤ ((b : L) * y i) := by
  choose b index_three box_power box_scalar_multiple using fun i => (h i).1
  refine ⟨∏ i, b i, Finset.prod_pos fun i _ => index_three i, ?_, fun i => ?_⟩
  · rw [Nat.cast_prod, Nat.cast_one]
    calc ∏ i, (b i : ℝ) ≤ ∏ _i : ι, (1 + H) := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => by linarith [box_power i]
      _ = (1 + H) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) c
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    have q := (box_scalar_multiple i).nsmul e
    rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm e, ← he] at q

theorem form_invariance_under_GL_change (lower_half_digit : polynomial_action_properties) {s N : ℕ} (h : GL (Fin N) L) (w : Matrix (Fin N) (Fin N) L) (F : approximate_eigen_valuation s N L) :
    matrix_substitution_polynomial ((h⁻¹).val * w) (matrix_substitution_polynomial h.val F) = matrix_substitution_polynomial w F := by
  rw [(lower_half_digit s N L F).2.1, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem index_type_constructor (lower_half_digit : polynomial_action_properties) (sh : derivation_frame_existence.height_bound_properties_derivation_frame_existence) (de : derivation_frame_existence.dual_extension_main_theorem) (gl_integral_lift : invariance_properties) (fl : stable_form_properties) (sf : stable_form_unit_gl_preservation) (coefficient_bound_via_inverses : gl_entry_height_bound)
    (ta : chain_and_tails_property) (sl : coefficient_height_control) {a : ℕ} (ha : 0 < a) (b s N n d r : ℕ) : ∃ c₂ c₃ c₄ h_witness_38 : ℕ, ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L] (M : ℕ) (H : ℝ) (F : approximate_eigen_valuation s N K) (h : GL (Fin N) L), finrank ℚ L ≤ r →
      0 < M → 1 ≤ H → good_polynomial_structure_ideal_saturation_main_theorems n d a b F → (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → normalized_and_determined n d a b O F) →
      (∀ α, bounded_growth_embeddings H ((matrix_substitution_polynomial h.val (map (algebraMap K L) F)).coeff α)) → ∃ g : GL (Fin N) K, ∀ α, bounded_growth_embeddings (c₂ * (H + h_witness_38 *
        ((1 : ℕ) + c₃ * H ^ c₃) ^ (r * (N * N)) * (c₄ * H ^ c₄) * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃)) ^ c₂)
          ((matrix_substitution_polynomial g.val F).coeff α) := by
  obtain ⟨c₂, h2⟩ := sl.2 s N d
  obtain ⟨c₃, h3⟩ := coefficient_bound_via_inverses s N d r
  obtain ⟨c₄, h4⟩ := ta s N n d a b r
  obtain ⟨h_witness_38, h5⟩ := de N r
  refine ⟨c₂, c₃, c₄, h_witness_38, ?_⟩
  intro K L _ _ _ _ _ _ M H F h hr hM hH hF hG hT
  have h_alg_indep_apply : (0 : ℝ) ≤ H := by linarith
  have hF' : good_polynomial_structure_ideal_saturation_main_theorems n d a b (map (algebraMap K L) F) := ((gl_integral_lift s N n d a b K F).2 L _).2 hF
  have hF0 : good_polynomial_structure_ideal_saturation_main_theorems n d a b (matrix_substitution_polynomial h.val (map (algebraMap K L) F)) := (((gl_integral_lift s N n d a b L _).1 hF').1 h).1
  have z : ∀ p : (L ≃ₐ[K] L) × Fin N × Fin N, size_bound_class (c₃ * H ^ c₃) (((h⁻¹).val * h.val.map p.1) p.2.1 p.2.2) := by
    rintro ⟨σ, i, j⟩
    let f : L →+* L := (σ : L →+* L)
    have e0 : map f (map (algebraMap K L) F) = map (algebraMap K L) F := by
      rw [map_map]
      congr 2
      ext x
      exact σ.commutes x
    let u : GL (Fin N) L := h⁻¹ * Matrix.GeneralLinearGroup.map f h
    have exists_derivative_operator : u.val = (h⁻¹).val * h.val.map f := rfl
    have e1 : matrix_substitution_polynomial u.val (matrix_substitution_polynomial h.val (map (algebraMap K L) F)) = map f (matrix_substitution_polynomial h.val (map (algebraMap K L) F)) := by
      rw [exists_derivative_operator, form_invariance_under_GL_change lower_half_digit, ((lower_half_digit s N L _).2.2.2.2.2.1 L f).1, e0]
    exact h3 L _ u H hr hH hF0.additive_map_vanishes_on_closure hF0.trans (fun α => ⟨size (hT α) hH, by
      rw [e1, coeff_map]
      exact size (conj (hT α) f) hH⟩) i j
  have : Module.Finite K L := Module.Finite.right ℚ K L
  obtain ⟨t, t0, t1, t2⟩ := den (n := r * (N * N)) (by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul_right _ (AlgEquiv.card_le.trans (le_trans ?_ hr))
    rw [← finrank_mul_finrank ℚ K L]
    exact Nat.le_mul_of_pos_left _ finrank_pos) (by positivity) z
  obtain ⟨D, hD, h_divisor_exists_2, hW⟩ := h4 L _ H hr hH hF0 hT
  obtain ⟨γ, hγ⟩ := h5 K L h t (M * D) (c₃ * H ^ c₃) hr t0 (Nat.mul_pos hM hD) (fun σ i j => ⟨t2 (σ, i, j), (z (σ, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_mul_eq_one_iff_polynomial_growth_valuation O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := sl.1 L O
    exact (sf s N n d a b L O _ 1 h ha hF.pos hF'.additive_map_vanishes_on_closure (((fl s N n d a b K _ F hF.additive_map_vanishes_on_closure).2.2
      (hG _ (comap_valuation_eq_one O _ _ (by rw [map_natCast]; exact v1)))).2.2 L O rfl)
      (by rw [Units.val_one, C_1, one_mul]; exact hW O v2)).2 rfl)
  refine ⟨γ, fun α => ((sh K _).2.2 L _).2.1 ?_⟩
  rw [← coeff_map, ((lower_half_digit s N K F).2.2.2.2.2.1 L (algebraMap K L)).1, ← form_invariance_under_GL_change lower_half_digit h]
  refine (h2 L _ _ hF0.additive_map_vanishes_on_closure (hH.trans (le_add_of_nonneg_right (by positivity)))).1 _
    (fun α => mono (hT α) (le_add_of_nonneg_right (by positivity))) (fun i j => mono (hγ i j) ?_) α
  have h7 := mul_le_mul t1 h_divisor_exists_2 (Nat.cast_nonneg D) (by positivity)
  have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ h_witness_38 * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃) by positivity)
  rw [Nat.cast_mul]
  generalize (((1 : ℕ) : ℝ) + c₃ * H ^ c₃) ^ (r * (N * N)) = A at z_sub_x_ne_zero ⊢
  linarith

end height_bounds_reduction

theorem main_theorem_implication_ideal_saturation_main_theorems_2 : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.valuation_theoretic_facts → derivation_frame_existence.height_bound_properties_derivation_frame_existence → derivation_frame_existence.dual_extension_main_theorem → derivation_frame_existence.bounded_degree_galois_closure → invariance_properties → stable_form_properties → stable_form_unit_gl_preservation → stable_form_bound →
    gl_entry_height_bound → chain_and_tails_property → coefficient_height_control → ∀ a b, 0 < a → valuation_stability_transfer a b → filtered_submodule_main_theorem a b := by
  intro k _ sh de transformed_cubic gl_integral_lift fl sf fg coefficient_bound_via_inverses ta sl a b ha ge s N n d r
  have lower_half_digit := k.matrix_substitution_polynomial
  obtain ⟨q, q0, hq⟩ := fg s N d
  obtain ⟨c₀, h0⟩ := ge s N n d r
  obtain ⟨c₁, h1⟩ := transformed_cubic c₀
  obtain ⟨c₆, reduction_coordinate_height_dichotomy⟩ := sl.2 s N d
  obtain ⟨c₂, c₃, c₄, h_witness_38, h3⟩ := height_bounds_reduction.index_type_constructor lower_half_digit sh de gl_integral_lift fl sf coefficient_bound_via_inverses ta sl ha b s N n d c₁
  have power_membership : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds fun X => (c₆ : ℝ) * ((c₀ : ℝ) * ((q : ℝ) * X) ^ c₀) ^ c₆ :=
    (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₆).mul (((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₀).mul (((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const q).mul polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth).pow c₀)).pow c₆)
  have main_composite_result_height_bounds := (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₃).mul (power_membership.pow c₃)
  obtain ⟨c, hc⟩ := (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₂).mul ((power_membership.add (((((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const h_witness_38).mul (((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const 1).add main_composite_result_height_bounds).pow (c₁ * (N * N)))).mul
    ((polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const c₄).mul (power_membership.pow c₄))).mul polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.identity_is_polynomial_growth).mul main_composite_result_height_bounds)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ hr M F hM hF hG
  obtain ⟨L, _, _, _, g, hL, hS⟩ := h0 K hr (q * M) F (Nat.mul_pos q0 hM) hF fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_mul_eq_one_iff_polynomial_growth_valuation O _ _ (natCast_mem O q) (natCast_mem O M) hO
    exact hq n a b K O F ha v1 hF (hG O v2)
  rw [Nat.cast_mul, mul_assoc] at hS
  obtain ⟨L', _, _, _, l_prime_exists, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have hX : (1 : ℝ) ≤ (M : ℝ) * |(discr K : ℝ)| := by
    have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have hc0 : (1 : ℝ) ≤ c₀ := by
    have := (finrank_pos (R := ℚ) (M := L)).trans_le hL
    exact_mod_cast this
  have hH : (1 : ℝ) ≤ c₀ * ((q : ℝ) * ((M : ℝ) * |(discr K : ℝ)|)) ^ c₀ :=
    one_le_mul_of_one_le_of_one_le hc0 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q0) hX))
  have hF' : support_bounded_by_degree_ideal_saturation_main_theorems d (map (algebraMap K L') F) := ((lower_half_digit s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.additive_map_vanishes_on_closure
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : matrix_substitution_polynomial g'.val (map (algebraMap K L') F) = map (algebraMap L L') (matrix_substitution_polynomial g.val (map (algebraMap K L) F)) := by
    rw [((lower_half_digit s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, w_height_bound, hT⟩ := (reduction_coordinate_height_dichotomy L' (matrix_substitution_polynomial g'.val (map (algebraMap K L') F)) _ (((lower_half_digit s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((lower_half_digit s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) w_height_bound) hF hG hT
  exact ⟨γ, fun α => height_bounds_reduction.mono (hγ α) (hc _ hX).2⟩

end ideal_saturation_main_theorems
