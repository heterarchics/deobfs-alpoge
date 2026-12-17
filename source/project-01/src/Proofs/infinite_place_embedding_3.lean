module
public import Proofs.height_discriminant_bounds_3
public import Proofs.mixed_embedding_span
public import Mathlib.Computability.Primrec.Basic

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField NumberField.InfinitePlace Height Module ComplexConjugate
open bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions (two_d_times_d_plus_one approximation_degree_bound_2d_d_plus_1)

variable {L : Type} [Field L] [NumberField L]

private def infinite_place_index (w : InfinitePlace L) : ℕ :=
  (Fintype.equivFin (InfinitePlace L) w : ℕ)

open Classical in
private def place_to_complex_point (R : ℝ) (w : InfinitePlace L) : ℂ :=
  (R : ℂ) * ((infinite_place_index w : ℂ) + if w.IsReal then 0 else Complex.I)

open Classical in
private def ring_hom_to_complex_point (R : ℝ) (φ : L →+* ℂ) : ℂ :=
  if (mk φ).embedding = φ then place_to_complex_point R (mk φ) else conj (place_to_complex_point R (mk φ))

private lemma place_index_bounded_by_degree (w : InfinitePlace L) :
    (infinite_place_index w : ℝ) + 1 ≤ finrank ℚ L := by
  have h1 : infinite_place_index w < Fintype.card (InfinitePlace L) := (Fintype.equivFin _ w).isLt
  have h2 : Fintype.card (InfinitePlace L) ≤ Fintype.card (L →+* ℂ) :=
    Fintype.card_le_of_surjective _ fun w => ⟨w.embedding, mk_embedding w⟩
  rw [Embeddings.card L ℂ] at h2
  exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le h1 h2))

private lemma place_point_real_part (R : ℝ) (w : InfinitePlace L) :
    (place_to_complex_point R w).re = R * infinite_place_index w := by
  unfold place_to_complex_point
  split_ifs <;> simp

private lemma real_place_point_imag_zero (R : ℝ) {w : InfinitePlace L} (hw : w.IsReal) :
    (place_to_complex_point R w).im = 0 := by
  unfold place_to_complex_point
  simp [hw]

private lemma complex_place_imag_equals_R (R : ℝ) {w : InfinitePlace L} (hw : ¬ w.IsReal) :
    (place_to_complex_point R w).im = R := by
  unfold place_to_complex_point
  simp [hw]

open Classical in
private lemma place_point_norm_bound {R : ℝ} (hR : 0 ≤ R) (w : InfinitePlace L) :
    ‖place_to_complex_point R w‖ ≤ R * finrank ℚ L := by
  have h1 : ‖(infinite_place_index w : ℂ) + (if w.IsReal then 0 else Complex.I)‖ ≤
      (infinite_place_index w : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp
  unfold place_to_complex_point
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (h1.trans (place_index_bounded_by_degree w)) hR

private lemma ring_hom_point_real_part (R : ℝ) (φ : L →+* ℂ) :
    (ring_hom_to_complex_point R φ).re = R * infinite_place_index (mk φ) := by
  unfold ring_hom_to_complex_point
  split_ifs <;> simp [place_point_real_part]

private lemma ring_hom_point_norm_bound {R : ℝ} (hR : 0 ≤ R) (φ : L →+* ℂ) :
    ‖ring_hom_to_complex_point R φ‖ ≤ R * finrank ℚ L := by
  unfold ring_hom_to_complex_point
  split_ifs
  · exact place_point_norm_bound hR _
  · rw [Complex.norm_conj]
    exact place_point_norm_bound hR _

private lemma norm_bound_via_infinite_places {R ρ : ℝ} {a : L}
    (hap : ∀ w : InfinitePlace L, ‖place_to_complex_point R w - w.embedding a‖ ≤ ρ) (φ : L →+* ℂ) :
    ‖ring_hom_to_complex_point R φ - φ a‖ ≤ ρ := by
  unfold ring_hom_to_complex_point
  split_ifs with he
  · have h := hap (mk φ)
    rwa [he] at h
  · have coroot_commutes_with_other_e : (mk φ).embedding = ComplexEmbedding.conjugate φ :=
      (embedding_mk_eq φ).resolve_left he
    have h := hap (mk φ)
    rw [coroot_commutes_with_other_e, ComplexEmbedding.conjugate_coe_eq] at h
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact h

private lemma imaginary_part_lower_bound_norm {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z.im = R) :
    R ≤ ‖z - conj z‖ := by
  have e : (z - conj z).im = 2 * R := by
    simp [hz]
    ring
  calc R ≤ |2 * R| := by rw [abs_of_nonneg (by linarith)]; linarith
    _ = |(z - conj z).im| := by rw [e]
    _ ≤ ‖z - conj z‖ := Complex.abs_im_le_norm _

private lemma distinct_naturals_abs_diff_at_least_one {m m' : ℕ} (h : m ≠ m') : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma distinct_embeddings_separated_by_norm {R : ℝ} (hR : 0 ≤ R) {φ ψ : L →+* ℂ} (hφψ : φ ≠ ψ) :
    R ≤ ‖ring_hom_to_complex_point R φ - ring_hom_to_complex_point R ψ‖ := by
  by_cases h : mk φ = mk ψ
  · have hc : ComplexEmbedding.conjugate φ = ψ := (mk_eq_iff.mp h).resolve_left hφψ
    have hnr : ¬ (mk φ).IsReal := by
      intro hr
      have := ComplexEmbedding.isReal_iff.mp (isReal_mk_iff.mp hr)
      exact hφψ (this.symm.trans hc)
    have hasFDeriv_im_of_hasDerivAt := complex_place_imag_equals_R R hnr
    unfold ring_hom_to_complex_point
    rw [← h]
    rcases embedding_mk_eq φ with he | he
    · have kernel_nonzero : (mk φ).embedding ≠ ψ := by rw [he]; exact hφψ
      simp only [he, hφψ, ↓reduceIte]
      exact imaginary_part_lower_bound_norm hR hasFDeriv_im_of_hasDerivAt
    · have hψ : (mk φ).embedding = ψ := he.trans hc
      have kernel_nonzero : (mk φ).embedding ≠ φ := by rw [hψ]; exact fun e => hφψ e.symm
      simp only [hψ, Ne.symm hφψ, ↓reduceIte]
      rw [norm_sub_rev]
      exact imaginary_part_lower_bound_norm hR hasFDeriv_im_of_hasDerivAt
  · have hk : infinite_place_index (mk φ) ≠ infinite_place_index (mk ψ) := fun e =>
      h ((Fintype.equivFin _).injective (Fin.ext e))
    have hasFDeriv_re_of_hasDerivAt : (ring_hom_to_complex_point R φ - ring_hom_to_complex_point R ψ).re =
        R * ((infinite_place_index (mk φ) : ℝ) - infinite_place_index (mk ψ)) := by
      rw [Complex.sub_re, ring_hom_point_real_part, ring_hom_point_real_part]
      ring
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * |(infinite_place_index (mk φ) : ℝ) - infinite_place_index (mk ψ)| :=
        mul_le_mul_of_nonneg_left (distinct_naturals_abs_diff_at_least_one hk) hR
      _ = |(ring_hom_to_complex_point R φ - ring_hom_to_complex_point R ψ).re| := by
        rw [hasFDeriv_re_of_hasDerivAt, abs_mul, abs_of_nonneg hR]
      _ ≤ _ := Complex.abs_re_le_norm _

public theorem exists_computable_growth_instance : exists_computable_growth_gaussian_theta_transformations_7 := by
  refine ⟨fun N => two_d_times_d_plus_one N + N + 3, ?_, ?_⟩
  · change Computable fun N : ℕ => 2 * N * (N + 1) + N + 3
    exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) Primrec.id)
      (Primrec.const 3)).to_comp
  intro N d₀ term_cwfaqo L _ _ l_nonneg H hH
  have hL : finrank ℚ L ≤ N := l_nonneg.trans term_cwfaqo
  have hF : (((two_d_times_d_plus_one N + N + 3 : ℕ)) : ℝ) = (two_d_times_d_plus_one N : ℝ) + N + 3 := by push_cast; ring
  beta_reduce at hH ⊢
  rw [hF] at hH ⊢
  set C : ℝ := (two_d_times_d_plus_one N : ℝ) + N + 3 with h_c_def_3
  set n := finrank ℚ L
  set x := Real.log |(discr L : ℝ)|
  have hD : 0 ≤ x := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hnd : (n : ℝ) ≤ N := by exact_mod_cast hL
  have hcov : (two_d_times_d_plus_one n : ℝ) ≤ two_d_times_d_plus_one N := by
    unfold two_d_times_d_plus_one
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) (Nat.succ_le_succ hL)
  have h_cast_nonneg : (0 : ℝ) ≤ two_d_times_d_plus_one N := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have valuation_compat_3 : 3 ≤ C := by rw [h_c_def_3]; linarith
  have hsplit : C * (x + 1) = (two_d_times_d_plus_one N : ℝ) * (x + 1) + (N + 3) * (x + 1) := by
    rw [h_c_def_3]; ring
  have h3 : (3 : ℝ) ≤ (N + 3) * (x + 1) := by nlinarith
  have hcx : (two_d_times_d_plus_one n : ℝ) * (1 + x) ≤
      (two_d_times_d_plus_one N : ℝ) * (x + 1) := by
    rw [add_comm 1 x]; exact mul_le_mul_of_nonneg_right hcov (by linarith)
  have h_ge_three : 3 ≤ H := by
    have := mul_nonneg h_cast_nonneg (show (0 : ℝ) ≤ x + 1 by linarith)
    linarith
  set R := Real.exp H
  have r_nonneg : 0 ≤ R := (Real.exp_pos H).le
  have h_r_nonneg : 0 < R / 2 := by positivity
  obtain ⟨a, ha, hap⟩ := approximation_degree_bound_2d_d_plus_1 n L rfl
    (place_to_complex_point R) (fun w hw => real_place_point_imag_zero R hw)
  set ρ := Real.exp ((two_d_times_d_plus_one n : ℝ) * (1 + x))
  have hρ : 4 * ρ ≤ R := by
    have h_log_four : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have exp_nilpotent_intertiner : 4 * ρ = Real.exp (Real.log 4 + (two_d_times_d_plus_one n : ℝ) * (1 + x)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [exp_nilpotent_intertiner]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_approx_bound_6 := norm_bound_via_infinite_places hap
  have hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → R / 2 ≤ ‖φ a - ψ a‖ := by
    intro φ ψ h
    have h1 := distinct_embeddings_separated_by_norm r_nonneg h
    have h2 := h_approx_bound_6 φ
    have h3 := h_approx_bound_6 ψ
    have e : ring_hom_to_complex_point R φ - ring_hom_to_complex_point R ψ =
        (ring_hom_to_complex_point R φ - φ a) - (ring_hom_to_complex_point R ψ - ψ a) + (φ a - ψ a) := by ring
    have h4 := norm_add_le ((ring_hom_to_complex_point R φ - φ a) - (ring_hom_to_complex_point R ψ - ψ a)) (φ a - ψ a)
    have h5 := norm_sub_le (ring_hom_to_complex_point R φ - φ a) (ring_hom_to_complex_point R ψ - ψ a)
    rw [← e] at h4
    linarith
  have hsize : ∀ φ : L →+* ℂ, ‖φ a‖ ≤ Real.exp (H + C) := by
    intro φ
    have h1 := ring_hom_point_norm_bound r_nonneg φ
    have h2 := h_approx_bound_6 φ
    have h3 : ‖φ a‖ ≤ ‖ring_hom_to_complex_point R φ‖ + ‖ring_hom_to_complex_point R φ - φ a‖ := by
      have := norm_sub_le (ring_hom_to_complex_point R φ) (ring_hom_to_complex_point R φ - φ a)
      rwa [sub_sub_cancel] at this
    have h4 : (N : ℝ) + 1 ≤ Real.exp C := by have := Real.add_one_le_exp C; linarith
    have h5 : R * n ≤ R * N := mul_le_mul_of_nonneg_left hnd r_nonneg
    have reduction_coordinate_height_dichotomy : R * (N + 1) ≤ R * Real.exp C := mul_le_mul_of_nonneg_left h4 r_nonneg
    rw [Real.exp_add]
    linarith
  have log_norm_bound_4 : ∀ φ : L →+* ℂ, Real.log ‖φ a‖ ≤ H + C := by
    intro φ
    rcases (norm_nonneg (φ a)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp hpos).mpr (hsize φ)
  have weighted_sum_bound : logHeight ![(1 : L), a] ≤ n * (H + C) := by
    rw [logHeight_swap, logHeight_eq_log_mulHeight, ← mulHeight₁_eq_mulHeight,
      ← logHeight₁_eq_log_mulHeight₁, NumberField.logHeight₁_eq]
    have hfin : ∑ᶠ v : FinitePlace L, (v a).posLog = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
      have cons_le_sum_pairs : 0 ≤ v a := by rw [FinitePlace.coe_apply]; exact v.1.nonneg a
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg cons_le_sum_pairs]
      have h := FinitePlace.norm_le_one (K := L) (FinitePlace.maximalIdeal v) (⟨a, ha⟩ : 𝓞 L)
      rwa [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
    rw [hfin, add_zero]
    calc ∑ w : InfinitePlace L, (w.mult : ℝ) * (w a).posLog
        ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * (H + C) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          change max 0 (Real.log (w a)) ≤ H + C
          refine max_le (by linarith) ?_
          rw [← norm_embedding_eq w a]
          exact log_norm_bound_4 _
      _ = n * (H + C) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast sum_mult_eq
  have hprim : IntermediateField.adjoin ℚ {a} = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun y => IsAlgClosed.splits _) a).mpr ?_
    intro f g hfg
    by_contra kernel_nonzero
    have hne' : (f : L →+* ℂ) ≠ (g : L →+* ℂ) := fun e => kernel_nonzero (AlgHom.coe_ringHom_injective e)
    have h := hsep _ _ hne'
    have hfg' : (f : L →+* ℂ) a = (g : L →+* ℂ) a := hfg
    rw [hfg', sub_self, norm_zero] at h
    linarith
  refine ⟨⟨a, ha⟩, hprim, fun φ => log_norm_bound_4 φ, fun φ ψ h => ?_, weighted_sum_bound⟩
  have h := hsep φ ψ h
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc H - C ≤ H - Real.log 2 := by linarith
    _ = Real.log (R / 2) := by rw [Real.log_div (by positivity) (by norm_num), Real.log_exp]
    _ ≤ Real.log ‖φ a - ψ a‖ := Real.log_le_log h_r_nonneg h

end bounded_height_framework_2.gaussian_theta_transformations
