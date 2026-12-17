import Mathlib
import Proofs.quadratic_form_bounds_8
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
variable {g : ℕ}

private lemma pos_def_from_quadratic_lower_bound {y : Matrix (Fin g) (Fin g) ℝ} {ε : ℝ} (hy : y.IsSymm)
    (hε : 0 < ε) (h : ∀ m : Fin g → ℝ, ε * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m) : y.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hy
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hs : 0 < ∑ j, x j ^ 2 :=
      lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
        (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos hε hs) (h x)

private lemma normalize_vector_quadratic_form (y : Matrix (Fin g) (Fin g) ℝ) {m : Fin g → ℝ}
    (hm : 0 < ∑ i, m i ^ 2) :
    ∑ i, ((Real.sqrt (∑ j, m j ^ 2))⁻¹ • m) i ^ 2 = 1 ∧
      m ⬝ᵥ y *ᵥ m = (∑ i, m i ^ 2) *
        (((Real.sqrt (∑ j, m j ^ 2))⁻¹ • m) ⬝ᵥ y *ᵥ ((Real.sqrt (∑ j, m j ^ 2))⁻¹ • m)) := by
  have hsq : (Real.sqrt (∑ j, m j ^ 2))⁻¹ ^ 2 = (∑ j, m j ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hm.le]
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsq]
    exact inv_mul_cancel₀ hm.ne'
  · have key : (Real.sqrt (∑ j, m j ^ 2))⁻¹ * (Real.sqrt (∑ j, m j ^ 2))⁻¹ = (∑ j, m j ^ 2)⁻¹ := by
      rw [← sq, hsq]
    have hinv : (∑ j, m j ^ 2) * (∑ j, m j ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linear_combination (-((∑ j, m j ^ 2) * (m ⬝ᵥ y *ᵥ m))) * key - (m ⬝ᵥ y *ᵥ m) * hinv

private lemma uniform_pos_def_bound_on_compact {K : Set (valuation_ring_structure g)} (hK : IsCompact K)
    (hpos : ∀ τ ∈ K, (τ.map im).PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ ∈ K, ∀ m : Fin g → ℝ, ε * ∑ i, m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m := by
  set S : Set (Fin g → ℝ) := {m | ∑ i, m i ^ 2 = 1}
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin g → ℝ)) (r := 1)).subset fun m hm => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      calc m i ^ 2 ≤ ∑ j, m j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (m j)) (Finset.mem_univ i)
        _ = 1 := hm
  set F : valuation_ring_structure g × (Fin g → ℝ) → ℝ := fun p => p.2 ⬝ᵥ p.1.map im *ᵥ p.2
  have hF : Continuous F := by
    simp only [F, dotProduct, mulVec, Matrix.map_apply]
    fun_prop
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ m : Fin g → ℝ, ¬ 0 < ∑ i, m i ^ 2 → m = 0 := by
    intro m hm
    have h0 : ∑ i, m i ^ 2 = 0 :=
      le_antisymm (not_lt.mp hm) (Finset.sum_nonneg fun i _ => sq_nonneg (m i))
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (m j)).mp h0 i (Finset.mem_univ i))
  by_cases kernel_nonzero : (K ×ˢ S).Nonempty
  · obtain ⟨p, hp, exists_orthogonal_nilpotent_element⟩ := (hK.prod hS).exists_isMinOn kernel_nonzero hF.continuousOn
    refine ⟨F p, ?_, fun τ hτ m => ?_⟩
    · have hp2 : p.2 ≠ 0 := by
        intro h
        have := hp.2
        simp [S, h] at this
      have := (posDef_iff_dotProduct_mulVec.mp (hpos p.1 hp.1)).2 hp2
      simpa [F, star_trivial] using this
    · by_cases hm : 0 < ∑ i, m i ^ 2
      · obtain ⟨hu, he⟩ := normalize_vector_quadratic_form (τ.map im) hm
        have hle : F p ≤ F (τ, _) := exists_orthogonal_nilpotent_element (Set.mk_mem_prod hτ hu)
        rw [he, mul_comm]
        exact mul_le_mul_of_nonneg_left hle hm.le
      · simp [house_zero_eq_zero_house_function_and_theta_polynomials m hm]
  · refine ⟨1, one_pos, fun τ hτ m => ?_⟩
    by_cases hm : 0 < ∑ i, m i ^ 2
    · exact absurd ⟨(τ, _), Set.mk_mem_prod hτ (normalize_vector_quadratic_form (τ.map im) hm).1⟩ kernel_nonzero
    · simp [house_zero_eq_zero_house_function_and_theta_polynomials m hm]

private lemma perturbation_preserves_lower_bound {y y' : Matrix (Fin g) (Fin g) ℝ} {ε : ℝ} (hε : 0 < ε)
    (hy : ∀ m : Fin g → ℝ, ε * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (box_extension_bound : ∀ i j, |y' i j - y i j| ≤ ε / (2 * (g + 1))) :
    ∀ m : Fin g → ℝ, ε / 2 * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y' *ᵥ m := by
  intro m
  set δ := ε / (2 * (g + 1))
  have hδ : 0 ≤ δ := by positivity
  have h1 : |m ⬝ᵥ (y' - y) *ᵥ m| ≤ ∑ i, ∑ j, δ * ((m i ^ 2 + m j ^ 2) / 2) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, Matrix.sub_apply]
    have h2 : |m i| * |m j| ≤ (m i ^ 2 + m j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    calc |m i| * (|y' i j - y i j| * |m j|) = |y' i j - y i j| * (|m i| * |m j|) := by ring
      _ ≤ δ * ((m i ^ 2 + m j ^ 2) / 2) :=
        mul_le_mul (box_extension_bound i j) h2 (by positivity) hδ
  have h2 : ∑ i : Fin g, ∑ j : Fin g, δ * ((m i ^ 2 + m j ^ 2) / 2) =
      δ * g * ∑ i, m i ^ 2 := by
    simp only [← Finset.mul_sum, add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
    ring
  have h3 : δ * g ≤ ε / 2 := by
    simp only [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hs : 0 ≤ ∑ i, m i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (m i)
  have e : m ⬝ᵥ y' *ᵥ m = m ⬝ᵥ y *ᵥ m + m ⬝ᵥ (y' - y) *ᵥ m := by
    rw [sub_mulVec, dotProduct_sub]
    ring
  nlinarith [hy m, neg_abs_le (m ⬝ᵥ (y' - y) *ᵥ m), mul_le_mul_of_nonneg_right h3 hs]

private def symplectic_block_matrix_matrix_quadratic_form_bounds (B : Matrix (Fin g) (Fin g) ℤ) : real_matrix g ℤ := fromBlocks 1 B 0 1

private lemma symplectic_block_matrix_is_symplectic {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) :
    symplectic_block_matrix_matrix_quadratic_form_bounds B ∈ symplecticGroup (Fin g) ℤ := by
  rw [symplectic_block_matrix_matrix_quadratic_form_bounds, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simpa using hB.eq

private lemma symplectic_block_matrix_action (B : Matrix (Fin g) (Fin g) ℤ) (τ : valuation_ring_structure g) :
    H_det_one (symplectic_block_matrix_matrix_quadratic_form_bounds B) τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den (symplectic_block_matrix_matrix_quadratic_form_bounds B) τ = 1 := by
  have hd : den (symplectic_block_matrix_matrix_quadratic_form_bounds B) τ = 1 := by
    simp [den, symplectic_block_matrix_matrix_quadratic_form_bounds, fromBlocks_map, Matrix.map_one]
  refine ⟨?_, hd⟩
  rw [H_det_one, hd]
  simp [symplectic_block_matrix_matrix_quadratic_form_bounds, fromBlocks_map, Matrix.map_one]

private lemma boundedness_decreases {c c' : ℝ} {τ : valuation_ring_structure g} (hc' : 0 < c') (hle : c' ≤ c)
    (h : hermite_reduction_conditions c τ) : hermite_reduction_conditions c' τ := by
  obtain ⟨hs, hd, ho, hq, hr⟩ := h
  refine ⟨hs, fun i => hle.trans (hd i), fun i j => ?_, fun m => ?_, hr⟩
  · exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans (ho i j)
  · refine le_trans (mul_le_mul_of_nonneg_right hle ?_) (hq m)
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((hc'.le.trans hle).trans (hd i)) (sq_nonneg _)

private lemma symm_matrix_set_isCompact (c R : ℝ) (hc : 0 < c) :
    IsCompact {τ : valuation_ring_structure g | hermite_reduction_conditions c τ ∧ sum_of_diagonal_imaginary_parts τ ≤ R} := by
  set T : Set (valuation_ring_structure g) := {τ | (∀ i j, τ j i = τ i j) ∧ (∀ i, c ≤ (τ i i).im) ∧
      (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
      (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧
      (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧ sum_of_diagonal_imaginary_parts τ ≤ R} with hT
  have hST : {τ : valuation_ring_structure g | hermite_reduction_conditions c τ ∧ sum_of_diagonal_imaginary_parts τ ≤ R} = T := by
    ext τ
    constructor
    · rintro ⟨⟨hs, h1, h2, h3, h4⟩, hR⟩
      exact ⟨hs.1.apply, h1, h2, h3, h4, hR⟩
    · rintro ⟨hs, h1, h2, h3, h4, hR⟩
      have hsymm : τ.IsSymm := IsSymm.ext hs
      refine ⟨⟨⟨hsymm, pos_def_from_quadratic_lower_bound (hsymm.map _) (mul_pos hc hc) fun m => ?_⟩,
        h1, h2, h3, h4⟩, hR⟩
      refine le_trans ?_ (h3 m)
      rw [mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc.le
      exact mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)
  have he : ∀ i j, Continuous fun τ : valuation_ring_structure g => τ i j := continuous_id.matrix_elem
  have hclosed : IsClosed T := by
    simp only [hT, Set.ofPred_and, Set.ofPred_forall]
    refine ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (he j i) (he i j)).inter
      ((isClosed_iInter fun i => isClosed_le continuous_const (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (he i j)).abs)
        (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun m => isClosed_le ?_ ?_).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (he i j)).abs continuous_const).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (he i i))
        continuous_const))))))
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_im.comp (he i i)).mul continuous_const)
    · simp only [dotProduct, mulVec, Matrix.map_apply]
      exact continuous_finsetSum _ fun i _ => continuous_const.mul
        (continuous_finsetSum _ fun j _ => (Complex.continuous_im.comp (he i j)).mul continuous_const)
  have height_product_bound_height_invariance_and_dependence : T ⊆ Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
      Metric.closedBall (0 : ℂ) (1 / 2 + R / c) := by
    rintro τ ⟨-, h1, h2, -, h4, hR⟩
    refine Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => mem_closedBall_zero_iff.2 ?_
    have hii : (τ i i).im ≤ R :=
      le_trans (Finset.single_le_sum (fun k _ => hc.le.trans (h1 k)) (Finset.mem_univ i)) hR
    have hasFDeriv_im_of_hasDerivAt : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact (h2 i j).trans hii
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) hasFDeriv_im_of_hasDerivAt)
  rw [hST]
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : ℂ) _).of_isClosed_subset hclosed height_product_bound_height_invariance_and_dependence

private def symplectic_group_element_of_matrix (B : Fin g → Fin g → ℤ) : multiplicative_submultiplicative g :=
  if h : (Matrix.of B).IsSymm then ⟨symplectic_block_matrix_matrix_quadratic_form_bounds (Matrix.of B), symplectic_block_matrix_is_symplectic h⟩ else 1

private lemma uniform_bound_sym_entries {K : Set (valuation_ring_structure g)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ K, ∀ i j, ‖τ i j‖ ≤ M := by
  have h : ∀ i j, ∃ C : ℝ, ∀ τ ∈ K, ‖τ i j‖ ≤ C := fun i j =>
    hK.exists_bound_of_continuousOn (by fun_prop : Continuous fun τ : valuation_ring_structure g => τ i j).continuousOn
  choose C hC using h
  refine ⟨∑ i, ∑ j, |C i j|, by positivity, fun τ hτ i j => ?_⟩
  calc ‖τ i j‖ ≤ |C i j| := (hC i j τ hτ).trans (le_abs_self _)
    _ ≤ ∑ j', |C i j'| :=
      Finset.single_le_sum (f := fun j' => |C i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', |C i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |C i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private lemma finite_cover_of_compact_set (K : Set (valuation_ring_structure g)) (hKs : K ⊆ symm_implies g) (hK : IsCompact K) :
    ∃ (c : ℝ) (G : Finset (multiplicative_submultiplicative g)), 0 < c ∧ ∀ τ ∈ K, ∃ γ ∈ G, hermite_reduction_conditions c (H_det_one γ.1 τ) := by
  obtain ⟨ε, hε, ideal_restriction_norm_bound⟩ := uniform_pos_def_bound_on_compact hK fun τ hτ => (hKs hτ).2
  obtain ⟨M, hM, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := uniform_bound_sym_entries hK
  set N : ℤ := (⌈M⌉₊ : ℤ) + 1
  set c : ℝ := ε / (M + 1)
  have hM1 : 0 < M + 1 := by linarith
  have hc : 0 < c := div_pos hε hM1
  have h_coeff_eq_11 : c ≤ ε := div_le_self hε.le (by linarith)
  have hcM : c * M ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM1]
    nlinarith
  refine ⟨c, (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-N) N).image
    symplectic_group_element_of_matrix, hc, fun τ hτ => ?_⟩
  have hsymm : τ.IsSymm := (hKs hτ).1
  set B : Fin g → Fin g → ℤ := fun i j => -round (τ i j).re
  have hB : (Matrix.of B).IsSymm := by
    ext i j
    have := congrFun (congrFun hsymm i) j
    simp only [Matrix.transpose_apply] at this
    simp [B, Matrix.transpose_apply, this]
  have hγ : (symplectic_group_element_of_matrix B).1 = symplectic_block_matrix_matrix_quadratic_form_bounds (Matrix.of B) := by
    simp [symplectic_group_element_of_matrix, hB]
  refine ⟨symplectic_group_element_of_matrix B, Finset.mem_image.2 ⟨B, ?_, rfl⟩, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro i j
    have h1 := abs_sub_round (τ i j).re
    have h2 : |(τ i j).re| ≤ M := (abs_re_le_norm _).trans (homogeneous_poly_eval_bound_galois_valuation_analytic_structure τ hτ i j)
    have h3 : |((round (τ i j).re : ℤ) : ℝ)| ≤ M + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub ((round (τ i j).re : ℤ) : ℝ) (τ i j).re
      rw [abs_sub_comm] at this
      linarith
    have h4 : M + 1 / 2 ≤ (N : ℝ) := by
      have := Nat.le_ceil M
      simp only [N, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
    have h5 : |round (τ i j).re| ≤ N := by
      exact_mod_cast h3.trans h4
    rw [abs_le] at h5
    simp only [B]
    constructor <;> linarith
  · rw [hγ, (symplectic_block_matrix_action _ τ).1]
    have hasFDeriv_im_of_hasDerivAt : (τ + (Matrix.of B).map (Int.cast : ℤ → ℂ)).map im = τ.map im := by
      ext i j
      simp
    have hy : ∀ i, ε ≤ (τ i i).im := by
      intro i
      have := ideal_restriction_norm_bound τ hτ (Pi.single i 1)
      simpa [Pi.single_apply, Matrix.mulVec, dotProduct] using this
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact hsymm.add (hB.map _)
    · rw [hasFDeriv_im_of_hasDerivAt]
      exact (hKs hτ).2
    · intro i
      simpa using h_coeff_eq_11.trans (hy i)
    · intro i j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, add_im, intCast_im,
        add_zero]
      have : |(τ i j).im| ≤ M := (abs_im_le_norm _).trans (homogeneous_poly_eval_bound_galois_valuation_analytic_structure τ hτ i j)
      calc c * |(τ i j).im| ≤ c * M := mul_le_mul_of_nonneg_left this hc.le
        _ ≤ ε := hcM
        _ ≤ (τ i i).im := hy i
    · intro m
      rw [hasFDeriv_im_of_hasDerivAt]
      have hd : ∀ i, (τ i i).im ≤ M := fun i =>
        (le_abs_self _).trans ((abs_im_le_norm _).trans (homogeneous_poly_eval_bound_galois_valuation_analytic_structure τ hτ i i))
      calc c * ∑ i, ((τ + (Matrix.of B).map (Int.cast : ℤ → ℂ)) i i).im * m i ^ 2
          = c * ∑ i, (τ i i).im * m i ^ 2 := by simp
        _ ≤ c * ∑ i, M * m i ^ 2 := by
          gcongr with i
          exact hd i
        _ = c * M * ∑ i, m i ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
        _ ≤ ε * ∑ i, m i ^ 2 := by gcongr
        _ ≤ m ⬝ᵥ τ.map im *ᵥ m := ideal_restriction_norm_bound τ hτ m
    · intro i j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, add_re, B, Int.cast_neg,
        neg_re, intCast_re]
      rw [← sub_eq_add_neg]
      exact abs_sub_round _

private lemma local_compact_containment (τ : valuation_ring_structure g) (hτ : τ ∈ symm_implies g) :
    ∃ O K : Set (valuation_ring_structure g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ symm_implies g ∧ O ∩ symm_implies g ⊆ K := by
  obtain ⟨ε, hε, ideal_restriction_norm_bound⟩ := uniform_pos_def_bound_on_compact (K := {τ}) isCompact_singleton
    (fun σ hσ => by rw [Set.mem_singleton_iff.mp hσ]; exact hτ.2)
  set δ : ℝ := ε / (2 * (g + 1))
  have h_delta : 0 < δ := by positivity
  have hypothesis_name : ∀ i j, Continuous fun σ : valuation_ring_structure g => σ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  refine ⟨{σ | ∀ i j, σ i j ∈ Metric.ball (τ i j) δ},
    {σ | ∀ i j, σ i j ∈ Metric.closedBall (τ i j) δ} ∩ {σ | σ.IsSymm}, ?_, ?_, ?_, ?_, ?_⟩
  · have : {σ : valuation_ring_structure g | ∀ i j, σ i j ∈ Metric.ball (τ i j) δ} =
        ⋂ i, ⋂ j, (fun σ : valuation_ring_structure g => σ i j) ⁻¹' Metric.ball (τ i j) δ := by
      ext σ; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      Metric.isOpen_ball.preimage (hypothesis_name i j)
  · intro i j
    simpa using h_delta
  · refine IsCompact.inter_right ?_ ?_
    · have height_product_bound_height_invariance_and_dependence : IsCompact (Set.pi Set.univ fun i : Fin g =>
          Set.pi Set.univ fun j : Fin g => Metric.closedBall (τ i j) δ) :=
        isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _
      have heq : {σ : valuation_ring_structure g | ∀ i j, σ i j ∈ Metric.closedBall (τ i j) δ} =
          (Set.pi Set.univ fun i : Fin g =>
            Set.pi Set.univ fun j : Fin g => Metric.closedBall (τ i j) δ) := by
        ext σ
        exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
      rw [heq]
      exact height_product_bound_height_invariance_and_dependence
    · exact isClosed_eq (continuous_id.matrix_transpose) continuous_id
  · rintro σ ⟨hball, hsymm⟩
    refine ⟨hsymm, pos_def_from_quadratic_lower_bound (hsymm.map im) (half_pos hε)
      (perturbation_preserves_lower_bound hε (ideal_restriction_norm_bound τ rfl) fun i j => ?_)⟩
    have h := hball i j
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    simp only [Matrix.map_apply, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h
  · rintro σ ⟨hball, hσ⟩
    exact ⟨fun i j => Metric.ball_subset_closedBall (hball i j), hσ.1⟩

theorem main_finiteness_implies_coordinate_dependence_bound : pair_data_approximation_germ_main := fun _ =>
  ⟨fun B hB => ⟨⟨symplectic_block_matrix_matrix_quadratic_form_bounds B, symplectic_block_matrix_is_symplectic hB⟩, symplectic_block_matrix_action B⟩,
    fun _ _ _ hc' hle h => boundedness_decreases hc' hle h,
    fun c R hc => symm_matrix_set_isCompact c R hc,
    fun K hKs hK => finite_cover_of_compact_set K hKs hK,
    fun τ hτ => local_compact_containment τ hτ⟩

end matrix_quadratic_form_bounds
