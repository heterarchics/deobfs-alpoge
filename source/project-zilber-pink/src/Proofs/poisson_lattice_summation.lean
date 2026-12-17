import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.mixed_fourier_transform
import Proofs.quotient_decomposition_sum
import Proofs.fractional_ideal_norm
import Proofs.gaussian_schwarz_decay
import Proofs.gaussian_place_factor_integral
import Proofs.mixed_embedding_trace
import Proofs.fractional_ideal_gaussian_decay

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma gaussian_bound_relaxation {E : Type*} [Norm E] (f : E → ℂ) (C c C' c' : ℝ) (hC : C ≤ C')
    (hc : c' ≤ c) (h0 : ∀ z, ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∀ z, ‖f z‖ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := by
  intro z
  have valuation_compat_2 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (h0 z))
  calc ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := h0 z
    _ ≤ C * Real.exp (-c' * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖z‖)])) valuation_compat_2
    _ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma summable_product_bounded {ι : Type*} (f u : ι → ℂ) (B : ℝ) (hf : Summable f)
    (hu : ∀ i, ‖u i‖ ≤ B) : Summable fun i ↦ f i * u i := by
  refine Summable.of_norm_bounded ((summable_norm_iff.2 hf).mul_right B) (fun i ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

open scoped Classical in
private lemma lattice_covolume_norm_identity (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hnorm : FractionalIdeal.absNorm M = (n : ℚ) * FractionalIdeal.absNorm Λ)
    (X F : ℂ) :
    ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * X * F) =
      X / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * F * (n : ℂ)⁻¹ := by
  have valuation_bound_submodule_2 : ((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (mt FractionalIdeal.absNorm_eq_zero_iff.1 hΛ)
  have hc0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have moller_character_formula : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 ?_))
    exact_mod_cast discr_ne_zero K
  have h_pow_le_pow_30 : (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by norm_num))
  have hcov := mixedEmbedding.covolume_idealLattice (K := K) (Units.mk0 M hM)
  rw [Units.val_mk0, hnorm] at hcov
  rw [hcov]
  push_cast at h_pow_le_pow_30 ⊢
  field_simp

theorem poisson_summation_ideal_lattice (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (m_le_lambda : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    scaled_length (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        scaled_length (dual_set_trace_integer (M : Set K))
          (poisson_sum_transform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  classical
  have h_sum_bound_21 : ∀ (S : Set K) (u : K → ℂ) (y' : InfinitePlace K → ℝ),
      scaled_length S u A y' = ∑' a : S, u a * mf_from_embedding_finsupp.exists_valuation K A y' (mixedEmbedding K a) := by
    intro S u y'
    unfold scaled_length
    refine tsum_congr fun a ↦ ?_
    rw [mf_from_embedding_finsupp.mixed_embedding_product_formula, mul_assoc]
  rw [h_sum_bound_21, h_sum_bound_21]
  set subgroup_set : AddSubgroup K := (Λ : Submodule (𝓞 K) K).toAddSubgroup with term_ewgtxn
  set matrix_structured_properties : AddSubgroup K := (M : Submodule (𝓞 K) K).toAddSubgroup with m_le_g
  obtain ⟨hfin, hnorm⟩ := mf_from_embedding_finsupp.abs_norm_quotient_formula Λ M hΛ hM m_le_lambda
  set F : ℝ := (∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ with h_theta_zero_linear
  set κ : ℂ := (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card * (F : ℂ) with hκ
  set g := mf_from_embedding_finsupp.exists_valuation K A y with hg
  set g' := mf_from_embedding_finsupp.exists_valuation K A (fun v ↦ (y v)⁻¹) with hg'
  have hy' : ∀ v, 0 < (y v)⁻¹ := fun v ↦ inv_pos.2 (hy v)
  have hF : ∀ b, mf_from_embedding_finsupp.mixed_space_fourier_transform K g b = κ * g' b := fun b ↦ mf_from_embedding_finsupp.gaussian_product_evaluation A y hy b
  obtain ⟨C1, c1, hc1, h1⟩ := mf_from_embedding_finsupp.gaussian_decay_schwarz_function A y hy
  obtain ⟨main_rank_bound, c2, norm_inv_two_complex_le_one, h2⟩ := mf_from_embedding_finsupp.gaussian_decay_schwarz_function A (fun v ↦ (y v)⁻¹) hy'
  have h2' : ∀ z, ‖mf_from_embedding_finsupp.mixed_space_fourier_transform K g z‖ ≤ (‖κ‖ * main_rank_bound) * Real.exp (-c2 * ‖z‖ ^ 2) := by
    intro z
    rw [hF, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)
  have hc : 0 < min c1 c2 := lt_min hc1 norm_inv_two_complex_le_one
  have hgd := gaussian_bound_relaxation g C1 c1 (max C1 (‖κ‖ * main_rank_bound)) (min c1 c2) (le_max_left _ _)
    (min_le_left _ _) h1
  have fourier_transform_bound := gaussian_bound_relaxation (mf_from_embedding_finsupp.mixed_space_fourier_transform K g) (‖κ‖ * main_rank_bound) c2 (max C1 (‖κ‖ * main_rank_bound)) (min c1 c2)
    (le_max_right _ _) (min_le_right _ _) h2'
  have P := fun (N : FractionalIdeal (𝓞 K)⁰ K) (hN : N ≠ 0) (r : K) ↦
    mf_from_embedding_finsupp.poisson_summation_formula_gaussian_poisson_summation N hN g (mf_from_embedding_finsupp.continuous_schwarz_function A y) _ _ hc hgd fourier_transform_bound r
  let generator_Lambda_formula : subgroup_set ≃ (Λ : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  let derivation_mul_valuation_bound_valuation_quadratic_form_bounds : matrix_structured_properties ≃ (M : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  have h_exists_mem : Summable fun m : (Λ : Set K) ↦ g (mixedEmbedding K m) * w m :=
    summable_product_bounded _ _ B (by simpa using (P Λ hΛ 0).1) (fun i ↦ hw _)
  have hs : Summable fun a : subgroup_set ↦ w a * g (mixedEmbedding K a) := by
    have := (generator_Lambda_formula.summable_iff).2 h_exists_mem
    refine this.congr fun a ↦ ?_
    simp only [Function.comp_apply]
    rw [mul_comm]
    rfl
  have hL : ∑' a : (Λ : Set K), w a * g (mixedEmbedding K a) =
      ∑' a : subgroup_set, w a * g (mixedEmbedding K a) :=
    (generator_Lambda_formula.tsum_eq (fun a : (Λ : Set K) ↦ w a * g (mixedEmbedding K a))).symm
  have matrix_struct_le : matrix_structured_properties ≤ subgroup_set := fun x hx ↦ m_le_lambda hx
  have hC := mf_from_embedding_finsupp.summable_sum_decomposition_over_quotient subgroup_set matrix_structured_properties matrix_struct_le hfin (fun a ↦ w a * g (mixedEmbedding K a)) hs
  rw [hL, hC]
  set block_to_move_alt : ℂ := ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)
    with h_case_2
  have hinner : ∀ r : subgroup_set ⧸ matrix_structured_properties.addSubgroupOf subgroup_set,
      ∑' m : matrix_structured_properties, w (((Quotient.out r : subgroup_set) : K) + m) *
          g (mixedEmbedding K (((Quotient.out r : subgroup_set) : K) + m)) =
        ∑' b : dual_set_trace_integer (M : Set K), w ((Quotient.out r : subgroup_set) : K) * block_to_move_alt⁻¹ *
          (mf_from_embedding_finsupp.mixed_space_fourier_transform K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : subgroup_set) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r
    have hr : ((Quotient.out r : subgroup_set) : K) ∈ Λ := (Quotient.out r).2
    calc _ = ∑' m : matrix_structured_properties, w ((Quotient.out r : subgroup_set) : K) *
            g (mixedEmbedding K (((Quotient.out r : subgroup_set) : K) + m)) :=
          tsum_congr fun m ↦ by rw [hper _ hr _ m.2]
      _ = w ((Quotient.out r : subgroup_set) : K) *
            ∑' m : (M : Set K), g (mixedEmbedding K (((Quotient.out r : subgroup_set) : K) + m)) := by
          rw [tsum_mul_left]
          congr 1
      _ = _ := by
          rw [(P M hM _).2.2, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun b ↦ by ring
  refine (finsum_congr hinner).trans ?_
  let _ : Fintype (subgroup_set ⧸ matrix_structured_properties.addSubgroupOf subgroup_set) := Fintype.ofFinite _
  have quadratic_form_bound_by_rank : ∀ r ∈ (Finset.univ : Finset (subgroup_set ⧸ matrix_structured_properties.addSubgroupOf subgroup_set)),
      Summable fun b : dual_set_trace_integer (M : Set K) ↦ w ((Quotient.out r : subgroup_set) : K) * block_to_move_alt⁻¹ *
          (mf_from_embedding_finsupp.mixed_space_fourier_transform K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : subgroup_set) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r _
    refine (summable_product_bounded (fun b : dual_set_trace_integer (M : Set K) ↦ mf_from_embedding_finsupp.mixed_space_fourier_transform K g (mixedEmbedding K b))
      (fun b : dual_set_trace_integer (M : Set K) ↦ exp (((2 * Real.pi *
        ((Algebra.trace ℚ K (((Quotient.out r : subgroup_set) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) 1
      (P M hM 0).2.1 (fun b ↦ (Complex.norm_exp_ofReal_mul_I _).le)).mul_left _
  rw [finsum_eq_sum_of_fintype, ← Summable.tsum_finsetSum quadratic_form_bound_by_rank]
  have key : block_to_move_alt⁻¹ * κ = (-I) ^ A.card /
      (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (F : ℂ) *
      ((Nat.card (subgroup_set ⧸ matrix_structured_properties.addSubgroupOf subgroup_set) : ℕ) : ℂ)⁻¹ := by
    rw [h_case_2, hκ]
    exact lattice_covolume_norm_identity Λ M hΛ hM _ Nat.card_pos.ne' hnorm _ _
  have hE : ∀ t : ℚ, exp (2 * Real.pi * I * (t : ℂ)) = exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
    intro t
    congr 1
    push_cast
    ring
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  unfold poisson_sum_transform
  rw [finsum_eq_sum_of_fintype]
  simp only [hF, hE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  linear_combination (w ((Quotient.out r : subgroup_set) : K) * g' (mixedEmbedding K b) *
    exp (((2 * Real.pi * ((Algebra.trace ℚ K (((Quotient.out r : subgroup_set) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) *
      I)) * key

end mellin_transform_zeta

end invariant_function_structure
