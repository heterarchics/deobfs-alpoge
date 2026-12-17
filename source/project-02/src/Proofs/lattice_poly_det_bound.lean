import Proofs.eigenvalue_decomposition
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

namespace lattice_polynomial_properties

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem d_matrix_product_exchange (hN : valuation_lattice_structure Ω V V b) (μ : V → ℝ≥0) {m : ℕ} (φ y : Fin m → V) (hφ : orthogonal_basis b μ φ)
    (hy : ∀ i, y i ∈ Submodule.span Ω (Set.range φ)) (M : Matrix (Fin m) (Fin m) Ω) :
    atom_2 Ω μ (fun i => ∑ j, M i j • y j) = b M.det * atom_2 Ω μ y := by
  choose Y hY using fun i => orthogonal_basis.basis_image_in_span (e := φ) (y i) (hy i)
  have h1 : y = fun i => ∑ k, Matrix.of Y i k • φ k := funext fun i => by rw [hY i]; rfl
  have h2 : (fun i => ∑ j, M i j • y j) = fun i => ∑ k, (M * Matrix.of Y) i k • φ k := by
    funext i
    rw [h1]
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h2, hN.det_divided_formula μ m φ (M * Matrix.of Y) hφ, h1, hN.det_divided_formula μ m φ (Matrix.of Y) hφ, Matrix.det_mul, map_mul]

theorem measure_monotone_on_subtrees (μ μ' : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (W : Submodule Ω V) (hy : ∀ i, y i ∈ W)
    (h : ∀ v ∈ W, μ v ≤ μ' v) : atom_2 Ω μ y ≤ atom_2 Ω μ' y := by
  unfold atom_2
  refine ciInf_mono (OrderBot.bddBelow _) fun g => Finset.prod_le_prod' fun i _ => ?_
  exact h _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j))

theorem lattice_poly_bounded_by_one (μ : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (h : ∀ i, μ (y i) ≤ 1) : atom_2 Ω μ y ≤ 1 := by
  unfold atom_2
  refine (ciInf_le (OrderBot.bddBelow _) 1).trans ?_
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.prod_le_one' fun i _ => h i

end lattice_polynomial_properties

theorem prop_implication_chain_12_holds : prop_implication_chain_12_lattice_reduction_main := by
  intro hA hB L Ω F _ _ _ _ _ _ t hb hg C b r q c block_sign_matrix
  obtain ⟨-, h_witness_2_4, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨hu, ⟨w, h_eval_eq_one, h_log_height_10⟩, -⟩ := (hA.mean L Ω t hb).pair_AD_satisfies C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, valuation_zero_eq_zero_reduced_basis_valuation] at h_log_height_10; linarith
  have hN := hA.norm Ω F F b.1
  have hon : orthogonal_basis b.1 (C.ν 2 b) fun i => c i • q i := block_sign_matrix.on
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 : C.ν 2 b (c i • q i) = 1 := hon.apply i
    rw [h, zero_smul, hon.witt_map_zero] at h1
    exact zero_ne_one h1
  have q_ne_zero_x : ∀ i, q i ∈ C.X.R 2 0 := fun i => block_sign_matrix.span ▸ Submodule.subset_span ⟨i, rfl⟩
  have orthogonal_bracket_yields_scalar : Submodule.span Ω (Set.range fun i => c i • q i) = C.X.R 2 0 := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (q_ne_zero_x i)
    · rw [← block_sign_matrix.span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have h1 : q i = (c i)⁻¹ • (c i • q i) := by rw [smul_smul, inv_mul_cancel₀ (hc0 i), one_smul]
      rw [SetLike.mem_coe, h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hr : finrank Ω (C.X.R 2 0) = r := by
    rw [← orthogonal_bracket_yields_scalar, finrank_span_eq_card hon.linear_independent_preserved, Fintype.card_fin]
  subst hr
  obtain ⟨r'', f, bilinear_form_sub_left, h_bilinear_sub⟩ := h_witness_2_4.1 b
  have phi_sum_le_r : r'' = finrank Ω (C.X.R 2 0) := by
    rw [← bilinear_form_sub_left, finrank_span_eq_card h_bilinear_sub.linear_independent_preserved, Fintype.card_fin]
  subst phi_sum_le_r
  set e := fun i => c i • q i with he
  set k := fun i => if neg_log (b.1 (c i)) = 0 then (1 : Ω) else w with hk
  have transition_matrix_existence : ∀ i, k i ≠ 0 := fun i => by
    simp only [hk]; split_ifs; exacts [one_ne_zero, hw0]
  have transition_bound : ∀ i, k i ∈ C.N.1 := fun i => by
    simp only [hk]; split_ifs; exacts [C.N.1.one_mem, h_eval_eq_one]
  set d := fun i => k i * (c i)⁻¹ with hd
  have moller_character_formula : ∀ i, d i ≠ 0 := fun i => mul_ne_zero (transition_matrix_existence i) (inv_ne_zero (hc0 i))
  set q' := fun i => d i • e i with hq'
  have approximation_bound_3 : ∀ i, q' i = k i • q i := fun i => by
    show (k i * (c i)⁻¹) • (c i • q i) = k i • q i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one]
  have indicator_ratio_in_p : ∀ i, e i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have q_prime_in_span : ∀ i, q' i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.smul_mem _ _ (indicator_ratio_in_p i)
  have q_in_span_r : ∀ i, q' i ∈ C.X.R 2 0 := fun i => orthogonal_bracket_yields_scalar ▸ q_prime_in_span i
  have h_q_prime_exists : ∀ i, q' i ∈ Submodule.span Ω (Set.range f) := fun i => by rw [bilinear_form_sub_left]; exact q_in_span_r i
  have hbc : ∀ i, b.1 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hc0 i)
  have h_boundary_3 : ∀ i, b.1 (d i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (moller_character_formula i)
  have log_cubed_identity : ∀ i, neg_log (b.1 (d i)) = (if neg_log (b.1 (c i)) = 0 then 0 else b.stdBasis_x C.N) - neg_log (b.1 (c i)) := by
    intro i
    have h_dim_bound : b.1 (k i) ≠ 0 := (Valuation.ne_zero_iff _).2 (transition_matrix_existence i)
    show neg_log (b.1 (k i * (c i)⁻¹)) = _
    rw [map_mul, map_inv₀, log_mul_nonneg h_dim_bound (inv_ne_zero (hbc i)), valuation_inv_reduced_basis_valuation]
    simp only [hk]
    split_ifs
    · rw [map_one, valuation_one_eq_zero_reduced_basis_valuation]; ring
    · rw [h_log_height_10]; ring
  have h_log_cubed_nonneg : ∀ i, 0 ≤ neg_log (b.1 (d i)) := fun i => by
    rw [log_cubed_identity]; have h1 := block_sign_matrix.size i
    split_ifs with h
    · rw [h]; simp
    · linarith [h1.2]
  have h_pullback_5 : ∀ i, b.1 (d i) ≤ 1 := fun i => by
    have h := h_log_cubed_nonneg i
    simp only [neg_log, neg_nonneg] at h
    exact_mod_cast (Real.log_nonpos_iff (by positivity)).1 h
  have apply_extension : ∀ i, C.hat 2 b (q' i) ≤ 1 := by
    intro i
    have hA' : q' i ∈ {q | q ∈ C.X.R 2 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν 2 b q ≤ 1} := by
      refine ⟨q_in_span_r i, fun γ => ?_, ?_⟩
      · have hfix : γ (k i) = k i := γ.commutes ⟨k i, transition_bound i⟩
        rw [approximation_bound_3, Algebra.smul_def, map_mul, C.aeval_intertwining, hfix, block_sign_matrix.inv γ i]
      · rw [show q' i = d i • e i from rfl, hon.smul (d i) (indicator_ratio_in_p i), hon.apply i, mul_one]
        exact h_pullback_5 i
    unfold derivation_interpolation_data.hat norm_closure
    exact csInf_le (OrderBot.bddBelow _) ⟨1, fun _ => 1, fun _ => q' i, fun _ => hA', fun _ => by simp,
      by simp⟩
  choose A hA2 using fun i =>
    orthogonal_basis.basis_image_in_span (e := e) (lift_to_extended_index (C.X.R 2 0) i) (by rw [orthogonal_bracket_yields_scalar]; exact basis_element_in_submodule _ i)
  set M : Matrix (Fin (finrank Ω (C.X.R 2 0))) (Fin (finrank Ω (C.X.R 2 0))) Ω :=
    fun i j => A i j * (d j)⁻¹ with matrix_def_proof
  have hbase : lift_to_extended_index (C.X.R 2 0) = fun i => ∑ j, M i j • q' j := by
    funext i
    rw [hA2 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    show A i j • e j = (A i j * (d j)⁻¹) • (d j • e j)
    rw [smul_smul (A i j * (d j)⁻¹), mul_assoc, inv_mul_cancel₀ (moller_character_formula j), mul_one]
  have h_val_pos : atom_2 Ω (C.ν 2 b) q' = ∏ i, b.1 (d i) := by
    have h1 : q' = fun i => ∑ j, Matrix.diagonal d i j • e j := by
      funext i
      show d i • e i = _
      simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, hN.det_divided_formula _ _ e _ hon, Matrix.det_diagonal, map_prod]
  have hpos : 0 < atom_2 Ω (C.ν 2 b) q' := by
    rw [h_val_pos]; exact Finset.prod_pos fun i _ => pos_iff_ne_zero.2 (h_boundary_3 i)
  have hmono := lattice_polynomial_properties.measure_monotone_on_subtrees (C.ν 2 b) (C.hat 2 b) q' (C.X.R 2 0) q_in_span_r fun v frame_derivative_formula => (hle b v frame_derivative_formula).1
  have h_diag_im_lower_bound : 0 < atom_2 Ω (C.hat 2 b) q' := lt_of_lt_of_le hpos hmono
  have padic_val_bound : atom_2 Ω (C.hat 2 b) q' ≤ 1 := lattice_polynomial_properties.lattice_poly_bounded_by_one _ q' apply_extension
  have hcard : (0 : ℝ) ≤ ((univ.filter fun j => neg_log (b.1 (c j)) ≠ 0).card : ℝ) * b.stdBasis_x C.N :=
    mul_nonneg (Nat.cast_nonneg _) hu.le
  unfold drop
  rw [hbase, lattice_polynomial_properties.d_matrix_product_exchange hN (C.ν 2 b) e q' hon q_prime_in_span M, lattice_polynomial_properties.d_matrix_product_exchange hN (C.hat 2 b) f q' h_bilinear_sub h_q_prime_exists M]
  by_cases hM : b.1 M.det = 0
  · rw [hM, zero_mul, zero_mul, sub_self]; exact hcard
  rw [log_mul_nonneg hM hpos.ne', log_mul_nonneg hM h_diag_im_lower_bound.ne']
  have h1 : 0 ≤ neg_log (atom_2 Ω (C.hat 2 b) q') := by
    have := valuation_antitone_reduced_basis_valuation_2 h_diag_im_lower_bound padic_val_bound; rwa [valuation_one_eq_zero_reduced_basis_valuation] at this
  have h2 : neg_log (atom_2 Ω (C.ν 2 b) q') ≤ ((univ.filter fun j => neg_log (b.1 (c j)) ≠ 0).card : ℝ) * b.stdBasis_x C.N := by
    rw [h_val_pos, valuation_finset_prod_reduced_basis_valuation _ _ fun i _ => h_boundary_3 i]
    calc ∑ i, neg_log (b.1 (d i)) ≤ ∑ i, (if neg_log (b.1 (c i)) = 0 then 0 else b.stdBasis_x C.N) :=
          Finset.sum_le_sum fun i _ => by rw [log_cubed_identity]; linarith [(block_sign_matrix.size i).1]
      _ = ∑ i ∈ univ.filter fun j => neg_log (b.1 (c j)) ≠ 0, b.stdBasis_x C.N := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : neg_log (b.1 (c i)) = 0 <;> simp [h]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
