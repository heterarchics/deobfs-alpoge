module
public import Proofs.derivation_span_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open Fintype (card)

private lemma monotone_in_Y_bound {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (hP : choice_admissibility X b P) : choice_admissibility X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma binom_mono (a : ℕ) {k k' : ℕ} (h : k ≤ k') : threshold_power a k ≤ threshold_power a k' :=
  Nat.pow_le_pow_right (by omega) h

private lemma subadditive_3_2_5 (a : ℕ) : threshold_power a 3 + threshold_power a 2 ≤ threshold_power a 5 := by
  unfold threshold_power
  have h2 : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h2 ⊢
  have h1 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : c ^ 3 + c ^ 3 ≤ c ^ 4 := by
    have e : c ^ 4 = c * c ^ 3 := by ring
    rw [e]; nlinarith
  have h4 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma germ_monotone {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (ha : a ≤ L') (hle : L' + threshold_power a k' ≤ L + threshold_power a k) : 𝒢.valuation_compatibility_state_machine_expansion a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hS => h.2.2.2 H hH
    (monotone_in_Y_bound (by have := h.2.2.1; omega) (size_monotone_inductive_step_arithmetic hle) hS)⟩

private lemma val_zero_eq_zero_cost_monotonicity_and_valuation_properties {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 0 = 0 := by
  rw [bounded_height_framework_2.V.pointed_stalk_hom.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.zero_mem)]
  exact map_zero 𝒢.z.φ

private lemma val_phi_one {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 1 = 1 := by
  rw [bounded_height_framework_2.V.pointed_stalk_hom.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.one_mem)]
  exact map_one 𝒢.z.φ

private lemma dot_product_orthogonal_to_span {R ι ν : Type} [CommRing R] [Fintype ν]
    {u : ι → ν → R} {x : ν → R} (hx : ∀ i, u i ⬝ᵥ x = 0) {w : ν → R}
    (hw : w ∈ Submodule.span R (Set.range u)) : w ⬝ᵥ x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hx i
  | zero => simp
  | add w w' _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
  | smul c w _ h1 => rw [smul_dotProduct, h1, smul_zero]

private def scatter_by_column {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] (col : τ → ν)
    (x : τ → R) : ν → R :=
  fun l => ∑ t, if col t = l then x t else 0

private lemma dot_product_scatter_formula {R τ ν : Type} [CommSemiring R] [Fintype τ] [Fintype ν]
    [DecidableEq ν] (col : τ → ν) (x : τ → R) (w : ν → R) :
    w ⬝ᵥ scatter_by_column col x = ∑ t, w (col t) * x t := by
  simp only [dotProduct, scatter_by_column, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_ite]

private lemma reindex_apply_at_col {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (x : τ → R) (t : τ) : scatter_by_column col x (col t) = x t := by
  unfold scatter_by_column
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [show col t' ≠ col t from fun e => h (hcol e)])
    (by simp)]
  simp

private lemma reindex_apply_outside_range {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν]
    (col : τ → ν) (x : τ → R) {l : ν} (hl : l ∉ Set.range col) : scatter_by_column col x l = 0 :=
  Finset.sum_eq_zero fun t _ => by
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨t, h⟩ hl

private lemma reindex_extend_zero {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (z : ν → R) (hz : ∀ l ∉ Set.range col, z l = 0) :
    scatter_by_column col (z ∘ col) = z := by
  funext l
  by_cases hl : l ∈ Set.range col
  · obtain ⟨t, rfl⟩ := hl
    exact reindex_apply_at_col hcol _ t
  · rw [reindex_apply_outside_range col _ hl, hz l hl]

private lemma elim_2 {k ν : Type} [Field k] [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν k)
    (hB : LinearIndependent k B.row) :
    ∃ I : Fin m → ν, Function.Injective I ∧ (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hrank : B.rank = m := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hB, Fintype.card_fin]
  have htop : Submodule.span k (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨κ, f, hf, h_deformation, hli⟩ := exists_linearIndependent' (K := k) B.col
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : card κ = m := by
    rw [← finrank_span_eq_card hli, h_deformation, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have h_ring_extension : LinearIndependent k (B.submatrix id (f ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp h_ring_extension)).ne_zero

private lemma solve_via_cramer_submatrix {k ν : Type} [Field k] {m : ℕ} (B : Matrix (Fin m) ν k)
    (I : Fin m → ν) (l₀ : ν) (nat_seq_to_real_seq : Fin m → k)
    (hc : B.submatrix id I *ᵥ nat_seq_to_real_seq = -fun r => B r l₀) (det_bound_divisibility : (B.submatrix id I).det ≠ 0)
    (i : Fin m) :
    nat_seq_to_real_seq i = -(B.submatrix id (Function.update I i l₀)).det / (B.submatrix id I).det := by
  have h1 : cramer (B.submatrix id I) (B.submatrix id I *ᵥ nat_seq_to_real_seq) = (B.submatrix id I).det • nat_seq_to_real_seq := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : (B.submatrix id I).updateCol i (fun r => B r l₀) =
      B.submatrix id (Function.update I i l₀) := by
    ext r t
    by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  have h3 := congr_fun h1 i
  rw [hc, map_neg, Pi.neg_apply, cramer_apply, h2, Pi.smul_apply, smul_eq_mul] at h3
  field_simp
  linear_combination -h3

private lemma log_height_ratio_bounded_height_bound_roth_theorem {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (J J' : Fin m → ν) :
    logHeight₁ (-(B.submatrix id J').det / (B.submatrix id J).det) ≤ matrix_log_height B := by
  rw [neg_div, logHeight₁_neg, logHeight₁_div_eq_logHeight]
  have e : ![(B.submatrix id J').det, (B.submatrix id J).det] =
      (fun I : Fin m → ν => (B.submatrix id I).det) ∘ ![J', J] := by
    ext t; fin_cases t <;> rfl
  rw [e]
  exact logHeight_comp_le _ _

theorem stable_submodule_annihilated_by_derivations_height_bound_roth_theorem_3 : implication_chain_stable_submodule := by
  intro field_ext_intro h_jacobian_comp hIB 𝒢 a X L j h κ ν _ _ v Ψ hR hν hj0 h_val_lt_one_2 hF hΨ hH heq kernel_nonzero
  classical
  have hX : 2 ≤ X := hR.2.2.1
  have h_a_le_l : a ≤ L := hR.2.1
  have hc : L + threshold_power a 3 + threshold_power a 2 ≤ L + threshold_power a 5 := by have := subadditive_3_2_5 a; omega
  have r_ge_four : 𝒢.valuation_compatibility_state_machine_expansion a X L 4 :=
    germ_monotone hR h_a_le_l (by have := binom_mono a (show 4 ≤ 5 by norm_num); omega)
  have hR₁ : 𝒢.valuation_compatibility_state_machine_expansion a X (L + threshold_power a 3) 2 := germ_monotone hR (by omega) hc
  obtain ⟨h_index_3, m, ℓ, hlen, inductive_bound, hind, h_ib_result⟩ := hIB 𝒢 a X L j κ ν v Ψ r_ge_four hν h_val_lt_one_2.le hF hΨ
  obtain ⟨h_witness_84, h_cost_bound, -⟩ := h_jacobian_comp ℚ 𝒢 a X (L + threshold_power a 3) hR₁
  have hmono : ∀ {L' L''} f, L' ≤ L'' → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L' f → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L'' f :=
    fun {L' L''} f h1 h2 => (field_ext_intro ℚ 𝒢 a X L').1 X L'' f (by omega) le_rfl h1 h2
  have coefficients_realizable_as_mvpolynomials := (field_ext_intro ℚ 𝒢 a X L).2.2.2.1 (Fin 0) (Fin.elim0 : Fin 0 → 𝒢.K)
  have house_zero_eq_zero_house_function_and_theta_polynomials : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) 0 := by
    simpa using coefficients_realizable_as_mvpolynomials 0 hR.1 h_a_le_l hX (by simp) (fun l => l.elim0) ⟨by simp, by simp [mv_polynomial_coefficient_sum_abs]⟩
  have house_one_le_one_house_function_and_theta_polynomials : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) 1 := by
    simpa using coefficients_realizable_as_mvpolynomials 1 hR.1 h_a_le_l hX (by simp) (fun l => l.elim0)
      ⟨by simp, by simpa [mv_polynomial_coefficient_sum_abs] using Nat.one_le_pow _ _ (show 0 < X by omega)⟩
  have h13 : L + threshold_power a 1 ≤ L + threshold_power a 3 := by have := binom_mono a (show 1 ≤ 3 by norm_num); omega
  have h_pow_le_3 : L + threshold_power a 1 ≤ L + threshold_power a 5 := by have := binom_mono a (show 1 ≤ 5 by norm_num); omega
  let R : Matrix (Fin m) ν 𝒢.K := Matrix.of fun i l => fold_derivations v (ℓ i) (Ψ l)
  have h_valuation_subring_2 : ∀ i l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3) (R i l) := fun i l => h_index_3 (ℓ i) (hlen i).le l
  let weakly_in_subalgebra : Matrix (Fin m) ν ℚ := R.map 𝒢.z.val
  have h_span_germ_eq : Submodule.span ℚ (Set.range weakly_in_subalgebra.row) = 𝒢.germ_rational_submodule v Ψ j := h_ib_result
  have h_lin_indep_12 : LinearIndependent ℚ weakly_in_subalgebra.row := hind
  have finrank_eq_m : Module.finrank ℚ (𝒢.germ_rational_submodule v Ψ j) = m := by
    rw [← h_span_germ_eq, finrank_span_eq_card h_lin_indep_12, Fintype.card_fin]
  have span_eq_2 : Submodule.span 𝒢.K (Set.range R.row) = derivation_span_submodule v Ψ j := inductive_bound
  obtain ⟨m', B, h_basis_2, h_bound_19, h_m_bound⟩ := hH
  obtain rfl : m = m' := by rw [← finrank_eq_m, ← h_bound_19, finrank_span_eq_card h_basis_2, Fintype.card_fin]
  obtain ⟨I, gaussian_embedding_2, h_choose_17⟩ := elim_2 B h_basis_2
  have h_m_lt_card : m < card ν := by
    have := Submodule.finrank_lt kernel_nonzero
    rwa [finrank_eq_m, Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ Set.range I := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective I hcon
    simp at this
    omega
  let col : Option (Fin m) → ν := fun t => t.elim l₀ I
  have hcol : Function.Injective col := by
    rintro (_ | i) (_ | i') e
    · rfl
    · exact absurd ⟨i', e.symm⟩ hl₀
    · exact absurd ⟨i, e⟩ hl₀
    · exact congrArg some (gaussian_embedding_2 e)
  have hrange : ∀ l ∉ Set.range col, l ∉ Set.range I ∧ l ≠ l₀ := fun l hl =>
    ⟨fun ⟨i, e⟩ => hl ⟨some i, e⟩, fun e => hl ⟨none, e.symm⟩⟩
  let M : Matrix (Option (Fin m)) (Option (Fin m)) 𝒢.K :=
    Matrix.of fun r t => r.elim (if t = none then 1 else 0) fun k => R k (col t)
  have h_m_eq_r : ∀ k t, M (some k) t = R k (col t) := fun _ _ => rfl
  have h_m_def_2 : ∀ t, M none t = if t = none then 1 else 0 := fun _ => rfl
  have h_valuation_subring_closure : ∀ r t, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3) (M r t) := by
    rintro (_ | k) t
    · rw [h_m_def_2]
      split_ifs
      · exact hmono _ h13 house_one_le_one_house_function_and_theta_polynomials
      · exact hmono _ h13 house_zero_eq_zero_house_function_and_theta_polynomials
    · exact h_valuation_subring_2 k (col t)
  have card_option_le : card (Option (Fin m)) ≤ a := by simp; omega
  obtain ⟨-, h_option_fin, h_third_6⟩ := h_cost_bound (Option (Fin m)) M card_option_le h_valuation_subring_closure
  let N : Matrix (Option (Fin m)) (Option (Fin m)) ℚ := M.map 𝒢.z.val
  have n_eq_weakly_in : ∀ k t, N (some k) t = weakly_in_subalgebra k (col t) := fun _ _ => rfl
  have h_n_eq_ite : ∀ t, N none t = if t = none then 1 else 0 := by
    intro t
    change 𝒢.z.val (M none t) = _
    rw [h_m_def_2]
    split_ifs
    · exact val_phi_one 𝒢
    · exact val_zero_eq_zero_cost_monotonicity_and_valuation_properties 𝒢
  have h_vanishing_ext : ∀ x : ν → ℚ, (∀ k, weakly_in_subalgebra k ⬝ᵥ x = 0) → ∀ r, B r ⬝ᵥ x = 0 := by
    intro x hx r
    refine dot_product_orthogonal_to_span (u := weakly_in_subalgebra.row) hx ?_
    rw [h_span_germ_eq, ← h_bound_19]
    exact Submodule.subset_span ⟨r, rfl⟩
  have hBI : Function.Injective (B.submatrix id I).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h_choose_17))
  have hN : IsUnit N := by
    rw [← mulVec_injective_iff_isUnit]
    have key : ∀ x, N *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hnone : x none = 0 := by
        have := congr_fun hx none
        simpa [mulVec, dotProduct, h_n_eq_ite] using this
      have hsome : ∀ k, ∑ i, weakly_in_subalgebra k (I i) * x (some i) = 0 := by
        intro k
        have := congr_fun hx (some k)
        simpa [mulVec, dotProduct, n_eq_weakly_in, Fintype.sum_option, hnone, col] using this
      have hz : ∀ r, B r ⬝ᵥ scatter_by_column I (fun i => x (some i)) = 0 :=
        h_vanishing_ext _ fun k => by rw [dot_product_scatter_formula]; exact hsome k
      have hx' : (fun i => x (some i)) = 0 := hBI (by
        rw [mulVec_zero]
        funext r
        have := hz r
        rw [dot_product_scatter_formula] at this
        simpa [mulVec, dotProduct] using this)
      funext t
      rcases t with _ | i
      · exact hnone
      · exact congr_fun hx' i
    intro x x' e
    exact sub_eq_zero.mp (key (x - x') (by rw [mulVec_sub, e, sub_self]))
  have hNN : N * N⁻¹ = 1 := mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN)
  have h_det_is_unit_3 : IsUnit M.det := by
    by_contra det_bound_divisibility
    have h0 : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M det_bound_divisibility
    have h1 : N⁻¹ = 0 := by
      rw [← h_third_6, h0]
      ext r t
      simp [val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
    have h2 := congr_fun (congr_fun hNN none) none
    rw [h1, mul_zero] at h2
    simp at h2
  have m_le_m_sq : M * M⁻¹ = 1 := mul_nonsing_inv M h_det_is_unit_3
  let y : ν → 𝒢.K := scatter_by_column col fun t => M⁻¹ t none
  let c : ν → ℚ := scatter_by_column col fun t => N⁻¹ t none
  have hyc : ∀ l, 𝒢.z.val (y l) = c l := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      simp only [y, c, reindex_apply_at_col hcol]
      rw [← h_third_6]
      rfl
    · simp only [y, c, reindex_apply_outside_range col _ hl, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
  have r_eq_aeval_ratio : ∀ k, R k ⬝ᵥ y = 0 := by
    intro k
    rw [dot_product_scatter_formula]
    have := congr_fun (congr_fun m_le_m_sq (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hy₀ : y l₀ = 1 := by
    have := congr_fun (congr_fun m_le_m_sq none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [h_m_def_2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (reindex_apply_at_col hcol _ none).trans this
  have h_weakly_in : ∀ k, weakly_in_subalgebra k ⬝ᵥ c = 0 := by
    intro k
    rw [dot_product_scatter_formula]
    have := congr_fun (congr_fun hNN (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hc₀ : c l₀ = 1 := by
    have := congr_fun (congr_fun hNN none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [h_n_eq_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (reindex_apply_at_col hcol _ none).trans this
  have h_ker_lift_mem : Ψ ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    rw [span_eq_2]
    exact Submodule.subset_span ⟨[], hj0, rfl⟩
  have hrel : ∑ l, y l * Ψ l = 0 := by
    have := dot_product_orthogonal_to_span (u := R.row) r_eq_aeval_ratio h_ker_lift_mem
    rw [dotProduct_comm] at this
    exact this
  have hstab : ∀ (i : κ) k, (fun l => v i (R k l)) ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    intro i k
    let S : Matrix (Option (Fin m)) ν 𝒢.K :=
      Matrix.of fun r l => r.elim (v i (R k l)) fun k' => R k' l
    have h_val_subring_closure : ∀ r l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3) (S r l) := by
      rintro (_ | k') l
      · exact h_index_3 (i :: ℓ k) (by simp only [List.length_cons]; have := hlen k; omega) l
      · exact h_valuation_subring_2 k' l
    have h_span_eq_germ_submodule : Submodule.span ℚ (Set.range (S.map 𝒢.z.val).row) = 𝒢.germ_rational_submodule v Ψ j := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(_ | k'), rfl⟩
        · rw [heq]
          exact Submodule.subset_span
            ⟨i :: ℓ k, by simp only [List.length_cons]; have := hlen k; omega, rfl⟩
        · rw [← h_span_germ_eq]
          exact Submodule.subset_span ⟨k', rfl⟩
      · rw [← h_span_germ_eq]
        exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    have hrS : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range S.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← h_witness_84 _ _ S hν h_val_subring_closure, rank_eq_finrank_span_row, h_span_eq_germ_submodule, finrank_eq_m]
    have hrR : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range R.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← h_witness_84 _ _ R hν h_valuation_subring_2, rank_eq_finrank_span_row]
      exact (finrank_span_eq_card h_lin_indep_12).trans (Fintype.card_fin m)
    have hle : Submodule.span 𝒢.K (Set.range R.row) ≤ Submodule.span 𝒢.K (Set.range S.row) :=
      Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    rw [Submodule.eq_of_le_of_finrank_eq hle (hrR.trans hrS.symm)]
    exact Submodule.subset_span ⟨none, rfl⟩
  have fderiv_of_smooth_map_differentiable : ∀ (i : κ) l, v i (y l) = 0 := by
    intro i
    let z : ν → 𝒢.K := fun l => v i (y l)
    have norm_nonneg_z : ∀ l ∉ Set.range col, z l = 0 := by
      intro l hl
      simp only [z, y, reindex_apply_outside_range col _ hl, map_zero]
    have h_z_l0_zero : z l₀ = 0 := by
      simp only [z]
      rw [hy₀]
      exact (v i).map_one_eq_zero
    have h_witness_26 : ∀ k, R k ⬝ᵥ z = 0 := by
      intro k
      have h1 : (fun l => v i (R k l)) ⬝ᵥ y = 0 := dot_product_orthogonal_to_span r_eq_aeval_ratio (hstab i k)
      have h2 : v i (R k ⬝ᵥ y) = 0 := by rw [r_eq_aeval_ratio k, map_zero]
      have h_coeff_eq_13 : ∑ l, y l * v i (R k l) = 0 := by
        rw [← h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h2
      simp only [dotProduct, z]
      linear_combination h2 - h_coeff_eq_13
    have h_col_kernel : z ∘ col = 0 := by
      apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr h_det_is_unit_3)
      rw [mulVec_zero]
      funext r
      rcases r with _ | k
      · simp only [mulVec, dotProduct, h_m_def_2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Function.comp_apply, Pi.zero_apply]
        exact h_z_l0_zero
      · have := h_witness_26 k
        rw [← reindex_extend_zero hcol z norm_nonneg_z, dot_product_scatter_formula] at this
        exact this
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      exact congr_fun h_col_kernel t
    · exact norm_nonneg_z l hl
  have valuation_cond_all : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 5) (y l) := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      rw [show y (col t) = M⁻¹ t none from reindex_apply_at_col hcol _ t]
      exact hmono _ hc (h_option_fin t none)
    · rw [show y l = 0 from reindex_apply_outside_range col _ hl]
      exact hmono _ h_pow_le_3 house_zero_eq_zero_house_function_and_theta_polynomials
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := (logHeight_nonneg _).trans h_m_bound
  have h_is_integral_29 : B.submatrix id I *ᵥ (fun i => c (I i)) = -fun r => B r l₀ := by
    funext r
    have := h_vanishing_ext c h_weakly_in r
    rw [← reindex_extend_zero hcol c (fun l hl => reindex_apply_outside_range col _ hl), dot_product_scatter_formula,
      Fintype.sum_option] at this
    change B r l₀ * c l₀ + ∑ i, B r (I i) * c (I i) = 0 at this
    rw [hc₀, mul_one] at this
    simp only [mulVec, dotProduct, submatrix_apply, id, Pi.neg_apply]
    linear_combination this
  have h_approx_bound_13 : ∀ l, logHeight₁ (𝒢.z.val (y l)) ≤ h := by
    intro l
    rw [hyc]
    by_cases hl : l ∈ Set.range col
    · obtain ⟨(_ | i), rfl⟩ := hl
      · change logHeight₁ (c l₀) ≤ h
        rw [hc₀, logHeight₁_one]
        exact height_bound_with_discriminant_height_and_lattice_definitions
      · change logHeight₁ (c (I i)) ≤ h
        rw [solve_via_cramer_submatrix B I l₀ _ h_is_integral_29 h_choose_17 i]
        exact (log_height_ratio_bounded_height_bound_roth_theorem B I _).trans h_m_bound
    · rw [show c l = 0 from reindex_apply_outside_range col _ hl, logHeight₁_zero]
      exact height_bound_with_discriminant_height_and_lattice_definitions
  refine ⟨y, fun h0 => ?_, hrel, fun l => ⟨valuation_cond_all l, h_approx_bound_13 l, fun i => fderiv_of_smooth_map_differentiable i l⟩⟩
  have := congr_fun h0 l₀
  rw [hy₀] at this
  exact one_ne_zero this

end bounded_height_framework_2.V.height_bound_roth_theorem
