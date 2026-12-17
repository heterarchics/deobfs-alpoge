module
public import Proofs.iterated_derivation_integrality
public import Proofs.polynomial_bound_iteration
import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data
open valuation_height_bounds_4.heights_valuations_kahler.polynomial_height_bounds_5

section Dual
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def matrix_def_from_polynomials (P : F[X][X]) {m : ℕ} (A : Fin (m + 1) → F[X][X])
    (B : Fin (m + 1) → F[X]) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
  Matrix.of fun l b => (∏ k ∈ Finset.univ.erase l, B k) * (∏ k ∈ Finset.univ.erase b, B k) *
    trace_coeff_sum P (A l * A b)

private theorem aeval_adjoin_simple_coeval (t : K) (p : F[X]) :
    ((aeval (AdjoinSimple.gen F t) p : F⟮t⟯) : K) = aeval t p := by
  simp

private theorem aeval_adjoin_simple_smul (t : K) (p : F[X]) (x : K) :
    aeval t p * x = (aeval (AdjoinSimple.gen F t) p : F⟮t⟯) • x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, aeval_adjoin_simple_coeval]

private theorem trace_omega_dual_equals_table (𝓑 : witt_polynomial_data F K) (l l' a : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) =
      aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' a) := by
  rw [𝓑.mul_eq l l', Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, aeval_adjoin_simple_smul, map_smul, 𝓑.dual_basis_trace_identity, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp

private theorem matrix_det_nonzero_and_dual_formula (𝓑 : witt_polynomial_data F K) {P : F[X][X]} {y : K}
    (hM : entropy_axioms_full P 𝓑.t y) (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X])
    (B : Fin (𝓑.m + 1) → F[X]) (hB : ∀ l, B l ≠ 0)
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) :
    (matrix_def_from_polynomials P A B).det ≠ 0 ∧ ∀ a, aeval 𝓑.t (matrix_def_from_polynomials P A B).det * 𝓑.dual a =
      (∑ b, C ((matrix_def_from_polynomials P A B).adjugate b a * (∏ k, B k) *
        ∏ k ∈ Finset.univ.erase b, B k) *
        A b).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  have hinj := transcendental_iff_injective.1 hM.transcendental
  have hB0 : ∀ l, aeval 𝓑.t (B l) ≠ 0 := fun l h => hB l (hinj (by rw [h, map_zero]))
  set β : K := aeval 𝓑.t (∏ k, B k) with hβ
  have beta_ne_zero : β ≠ 0 := by
    rw [hβ, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hB0 k
  have hcol : ∀ b,
      aeval 𝓑.t (∏ k ∈ Finset.univ.erase b, B k) * aeval 𝓑.t (B b) = β := by
    intro b; rw [hβ, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  have pred_trace : ∀ l b, aeval 𝓑.t (trace_coeff_sum P (A l * A b)) = aeval 𝓑.t (B l * B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    rw [← trace_eval_formula hM hm, eval₂_mul, ← hAB, ← hAB]
    have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B b) * 𝓑.ω b) =
        aeval 𝓑.t (B l * B b) * (𝓑.ω l * 𝓑.ω b) := by
      simp only [map_mul]; ring
    rw [h, aeval_adjoin_simple_smul, map_smul, smul_eq_mul, IntermediateField.coe_mul, aeval_adjoin_simple_coeval]
  set M : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom.mapMatrix (matrix_def_from_polynomials P A B) with matrix_def_proof
  have norm_sum_eq_m : ∀ l b,
      M l b = β ^ 2 * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) := by
    intro l b
    simp only [matrix_def_proof, RingHom.mapMatrix_apply, Matrix.map_apply, matrix_def_from_polynomials, Matrix.of_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [map_mul, map_mul, pred_trace, map_mul]
    linear_combination ((aeval 𝓑.t) (∏ k ∈ Finset.univ.erase b, B k) * (aeval 𝓑.t) (B b) *
      ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol l +
      (β * ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K)) * hcol b
  set c : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K :=
    Matrix.of fun b a => ((𝓑.ω.repr (𝓑.dual a) b : F⟮𝓑.t⟯) : K) with hc
  have h_matrix_identity_2 : ∀ a, 𝓑.dual a = ∑ b, c b a * 𝓑.ω b := by
    intro a
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual a)]
    simp [hc, Algebra.smul_def]
  have combined_geometry_hyp : M * c = β ^ 2 • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) K) := by
    ext l a
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [norm_sum_eq_m, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a) : F⟮𝓑.t⟯) : K) =
        ∑ b, ((Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω b) : F⟮𝓑.t⟯) : K) * c b a := by
      rw [h_matrix_identity_2 a, Finset.mul_sum, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs : (((𝓑.ω.repr (𝓑.dual a)) b : F⟮𝓑.t⟯) : K) * 𝓑.ω b =
          (𝓑.ω.repr (𝓑.dual a)) b • 𝓑.ω b := by
        rw [Algebra.smul_def]; rfl
      simp only [hc, Matrix.of_apply]
      rw [hs, mul_smul_comm, map_smul, smul_eq_mul]
      rw [IntermediateField.coe_mul, mul_comm]
    rw [← h1, 𝓑.dual_basis_trace_identity]
    split_ifs <;> simp
  have det_bound_divisibility : M.det * c.det = β ^ (2 * (𝓑.m + 1)) := by
    rw [← Matrix.det_mul, combined_geometry_hyp, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      pow_mul]
  have hMdet : M.det ≠ 0 := fun h => by
    rw [h, zero_mul] at det_bound_divisibility; exact pow_ne_zero _ beta_ne_zero det_bound_divisibility.symm
  have h_nu_det_bounded : aeval 𝓑.t (matrix_def_from_polynomials P A B).det = M.det := by
    rw [matrix_def_proof, ← RingHom.map_det]; rfl
  refine ⟨fun h => hMdet (by rw [← h_nu_det_bounded, h, map_zero]), fun a => ?_⟩
  have hadj : M.det • c = β ^ 2 • M.adjugate := by
    calc M.det • c = (M.adjugate * M) * c := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = M.adjugate * (M * c) := Matrix.mul_assoc _ _ _
      _ = β ^ 2 • M.adjugate := by rw [combined_geometry_hyp, Matrix.mul_smul, Matrix.mul_one]
  have obtain_second_component : ∀ b, M.det * c b a = β ^ 2 * M.adjugate b a := fun b => by
    have h := congrFun (congrFun hadj b) a
    simpa using h
  have adjugate_aeval_eq : ∀ b, aeval 𝓑.t ((matrix_def_from_polynomials P A B).adjugate b a) = M.adjugate b a := by
    intro b; rw [matrix_def_proof, ← RingHom.map_adjugate]; rfl
  rw [h_nu_det_bounded, h_matrix_identity_2 a, Finset.mul_sum, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval₂_mul, eval₂_C, ← hAB b]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
  rw [← mul_assoc, obtain_second_component b, adjugate_aeval_eq, ← hβ]
  linear_combination (-(M.adjugate b a * β * 𝓑.ω b)) * hcol b

private theorem expand_reduced_power (𝓑 : witt_polynomial_data F K) {P : F[X][X]} {y : K} (hM : entropy_axioms_full P 𝓑.t y)
    (hm : P.Monic) (A : Fin (𝓑.m + 1) → F[X][X]) (B : Fin (𝓑.m + 1) → F[X])
    (A' : Fin (𝓑.m + 1) → F[X][X]) (B' : Fin (𝓑.m + 1) → F[X])
    (hAB : ∀ l, aeval 𝓑.t (B l) * 𝓑.ω l = (A l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y)
    (hAB' : ∀ l, aeval 𝓑.t (B' l) * 𝓑.dual l =
      (A' l).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y) (l l' a : Fin (𝓑.m + 1)) :
    B l * B l' * B' a * 𝓑.table l l' a = trace_coeff_sum P (A l * A l' * A' a) := by
  apply (transcendental_iff_injective.1 hM.transcendental)
  rw [← trace_eval_formula hM hm, eval₂_mul, eval₂_mul, ← hAB, ← hAB, ← hAB']
  have h : aeval 𝓑.t (B l) * 𝓑.ω l * (aeval 𝓑.t (B l') * 𝓑.ω l') *
      (aeval 𝓑.t (B' a) * 𝓑.dual a) =
      aeval 𝓑.t (B l * B l' * B' a) * (𝓑.ω l * 𝓑.ω l' * 𝓑.dual a) := by
    simp only [map_mul]; ring
  rw [h, aeval_adjoin_simple_smul, map_smul, trace_omega_dual_equals_table, smul_eq_mul, IntermediateField.coe_mul,
    aeval_adjoin_simple_coeval, aeval_adjoin_simple_coeval, map_mul]

end Dual

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
variable {G : ℕ → ℕ} {g : ℕ} {H : ℝ}

private theorem existence_of_polynomial_pair_k_step (hG : good_function_structure_probabilistic_independence_bounds G) (hH : 0 ≤ H) {t y f : K} (h : homogeneous_eval_membership_relation F t y g H f) :
    ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ poly_poly_bounded_by_iterate G g 1 H A ∧ poly_bounded_by_iterate G g 1 H B ∧
      aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, hAB⟩ := h
  have hg : g ≤ G^[1] g := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g
  have h1 : 1 ≤ G^[1] g := by
    rw [Function.iterate_one]; exact Nat.one_le_of_lt (hG.lower_tail_sup g)
  have h_coeff_eq_5 : (1 : ℝ) ≤ ((G^[1] g : ℕ) : ℝ) := by exact_mod_cast h1
  have h_log_bound_2 : H ≤ ((G^[1] g : ℕ) : ℝ) * (1 + H) := by nlinarith
  exact ⟨A, B, hB,
    ⟨hA.1.trans hg, fun i => ⟨(hA.2 i).trans hg, fun j => (h_remaining_5 i j).trans h_log_bound_2⟩⟩,
    ⟨h_l1_norm_height.trans hg, fun j => (h_m_bound j).trans h_log_bound_2⟩, hAB⟩

private theorem inductive_step_relation (hH : 0 ≤ H) {G' : ℕ → ℕ} {k : ℕ} (hk : G^[k] g ≤ G' g)
    {t y f : K}
    {A : F[X][X]} {B : F[X]} (hB : B ≠ 0) (hA : poly_poly_bounded_by_iterate G g k H A) (h_degree_bound_9 : poly_bounded_by_iterate G g k H B)
    (hAB : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) :
    homogeneous_eval_membership_relation F t y (G' g) (G' g * (1 + H)) f := by
  have hc : ((G^[k] g : ℕ) : ℝ) * (1 + H) ≤ (G' g : ℝ) * (1 + H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)
  exact ⟨A, B, hB, ⟨hA.1.trans hk, fun i => (hA.2 i).1.trans hk⟩, h_degree_bound_9.1.trans hk,
    fun i j => ((hA.2 i).2 j).trans hc, fun j => (h_degree_bound_9.2 j).trans hc, hAB⟩

end Main

theorem lift_preserves_dual_height_heights_valuations_kahler_2 : lift_preserves_dual_height_heights_valuations_kahler_3 := by
  intro G G' hGG' F K _ _ _ _ 𝓑 P y g H hC hM h_nat_degree_bound total_coeff_degree h_approx_bound_10 hd
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  have hG' : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.up le_rfl hk).trans (hGG'.2 g)
  have h_scaled_bound_8 : 0 ≤ max_coeff_nat_abs P :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => height_nonneg_height_reduction_main_theorem _
  have h_alg_indep_apply : 0 ≤ H := h_scaled_bound_8.trans h_approx_bound_10
  have hPc : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := by
    intro i j
    refine le_trans ?_ h_approx_bound_10
    by_cases hi : P.coeff i = 0
    · rw [hi, coeff_zero, ht_zero_valuation_height_bounds_5]; exact h_scaled_bound_8
    by_cases hj : (P.coeff i).coeff j = 0
    · rw [hj, ht_zero_valuation_height_bounds_5]; exact h_scaled_bound_8
    exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
      (fun j _ => height_nonneg_height_reduction_main_theorem _) (mem_support_iff.mpr hj))
      (Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
        (fun i _ => Finset.sum_nonneg fun j _ => height_nonneg_height_reduction_main_theorem _) (mem_support_iff.mpr hi))
  have quadratic_form_real_part_nonnegativity : 0 < P.natDegree := hM.natDegree_pos
  have hnm : P.natDegree = 𝓑.m + 1 := by
    rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hg1 : ∀ k, g ≤ G^[k] g := fun k => hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k g
  have hm1 : 𝓑.m + 1 ≤ G^[1] g := by rw [← hnm]; exact total_coeff_degree.1.trans (hg1 1)
  refine ⟨fun b hb => ?_, fun hω => ?_⟩
  · obtain ⟨A, B, hB, hA, h_degree_bound_9, hAB⟩ := existence_of_polynomial_pair_k_step hG h_alg_indep_apply hb
    have pred_trace := trace_eval_formula hM h_nat_degree_bound A
    have krull_dim_bound : ((Algebra.trace F⟮𝓑.t⟯ K (aeval 𝓑.t B * b) : F⟮𝓑.t⟯) : K) =
        aeval 𝓑.t B * ((Algebra.trace F⟮𝓑.t⟯ K b : F⟮𝓑.t⟯) : K) := by
      rw [aeval_adjoin_simple_smul, map_smul, smul_eq_mul, IntermediateField.coe_mul, aeval_adjoin_simple_coeval]
    have n_cast_ne_zero : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr quadratic_form_real_part_nonnegativity.ne'
    have hB' : poly_bounded_by_iterate G g 2 H ((P.natDegree : F[X]) * B) :=
      poly_bound_nat_scalar_mul hG h_alg_indep_apply (total_coeff_degree.1.trans (hg1 1)) h_degree_bound_9
    have main_result_with_hypotheses_padic_matrix_lie_algebra : poly_bounded_by_iterate G g 8 H (trace_coeff_sum P A) := pseudo_division_bound hG h_alg_indep_apply h_nat_degree_bound quadratic_form_real_part_nonnegativity total_coeff_degree hPc hA
    have hA' : poly_poly_bounded_by_iterate G g 10 H (C (P.natDegree : F[X]) * A - C (trace_coeff_sum P A)) := by
      refine ⟨?_, fun i => ?_⟩
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (hG.up le_rfl (by norm_num)))
        · rw [natDegree_C]; exact Nat.zero_le _
      · rw [coeff_sub, coeff_C_mul, coeff_C]
        have h1 : poly_bounded_by_iterate G g 9 H ((P.natDegree : F[X]) * A.coeff i) :=
          poly_bound_monotone_in_k hG h_alg_indep_apply (poly_bound_nat_scalar_mul hG h_alg_indep_apply (total_coeff_degree.1.trans (hg1 1)) (hA.2 i))
            (by norm_num)
        have h2 : poly_bounded_by_iterate G g 9 H (if i = 0 then trace_coeff_sum P A else 0) := by
          split_ifs
          · exact poly_bound_monotone_in_k hG h_alg_indep_apply main_result_with_hypotheses_padic_matrix_lie_algebra (by norm_num)
          · exact poly_bounded_zero (by positivity)
        exact poly_bound_sub_polynomial_height_bounds_2 hG h_alg_indep_apply h1 h2
    refine inductive_step_relation h_alg_indep_apply (hG' 10 (by norm_num)) (mul_ne_zero (Nat.cast_ne_zero.mpr quadratic_form_real_part_nonnegativity.ne') hB)
      hA' (poly_bound_monotone_in_k hG h_alg_indep_apply hB' (by norm_num)) ?_
    rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at pred_trace hAB ⊢
    rw [← pred_trace, ← hAB, krull_dim_bound, map_mul, map_natCast]
    field_simp
  · choose A B hB hA h_degree_bound_9 hAB using fun l => existence_of_polynomial_pair_k_step (G := G) hG h_alg_indep_apply (hω l)
    obtain ⟨det_bound_divisibility, h_matrix_identity_2⟩ := matrix_det_nonzero_and_dual_formula 𝓑 hM h_nat_degree_bound A B hB hAB
    have hcard : ∀ s : Finset (Fin (𝓑.m + 1)), s.card ≤ G^[1] g := fun s =>
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hm1)
    have hPe : ∀ l, poly_bounded_by_iterate G g 4 H (∏ k ∈ Finset.univ.erase l, B k) :=
      fun l => poly_bound_finset_prod_polynomial_height_bounds_2 hG h_alg_indep_apply _ _ (hcard _) fun k _ => h_degree_bound_9 k
    have surj_witness : poly_bounded_by_iterate G g 4 H (∏ k, B k) := poly_bound_finset_prod_polynomial_height_bounds_2 hG h_alg_indep_apply _ _ (hcard _) fun k _ => h_degree_bound_9 k
    have hT : ∀ l b, poly_bounded_by_iterate G g 14 H (matrix_def_from_polynomials P A B l b) := by
      intro l b
      have h1 : poly_bounded_by_iterate G g 6 H
          ((∏ k ∈ Finset.univ.erase l, B k) * ∏ k ∈ Finset.univ.erase b, B k) :=
        poly_bound_mul_polynomial_height_bounds_2 hG h_alg_indep_apply (hPe l) (hPe b)
      have h2 : poly_bounded_by_iterate G g 12 H (trace_coeff_sum P (A l * A b)) :=
        pseudo_division_bound hG h_alg_indep_apply h_nat_degree_bound quadratic_form_real_part_nonnegativity total_coeff_degree hPc (product_bivariate_bound hG h_alg_indep_apply (hA l) (hA b))
      simp only [matrix_def_from_polynomials, Matrix.of_apply]
      exact poly_bound_mul_polynomial_height_bounds_2 hG h_alg_indep_apply (poly_bound_monotone_in_k hG h_alg_indep_apply h1 (by norm_num)) h2
    have m_plus_one_le_iter : 𝓑.m + 1 ≤ G^[14] g := hG.up hm1 (by norm_num)
    have hdl : poly_bounded_by_iterate G g 19 H (matrix_def_from_polynomials P A B).det := matrix_det_bound hG h_alg_indep_apply _ m_plus_one_le_iter hT
    have hadj : ∀ b a, poly_bounded_by_iterate G g 19 H ((matrix_def_from_polynomials P A B).adjugate b a) :=
      adjugate_entry_bound_polynomial_height_bounds_2 hG h_alg_indep_apply _ m_plus_one_le_iter hT
    set A' : Fin (𝓑.m + 1) → F[X][X] := fun a => ∑ b, C ((matrix_def_from_polynomials P A B).adjugate b a *
      (∏ k, B k) * ∏ k ∈ Finset.univ.erase b, B k) * A b with def_a_prime
    have hA' : ∀ a, poly_poly_bounded_by_iterate G g 27 H (A' a) := by
      intro a
      refine poly_poly_bound_finset_sum hG h_alg_indep_apply _ _ (hG.up (hcard _) (by norm_num)) fun b _ => ?_
      have h1 : poly_bounded_by_iterate G g 21 H ((matrix_def_from_polynomials P A B).adjugate b a * ∏ k, B k) :=
        poly_bound_mul_polynomial_height_bounds_2 hG h_alg_indep_apply (hadj b a) (poly_bound_monotone_in_k hG h_alg_indep_apply surj_witness (by norm_num))
      have h2 : poly_bounded_by_iterate G g 23 H ((matrix_def_from_polynomials P A B).adjugate b a * (∏ k, B k) *
          ∏ k ∈ Finset.univ.erase b, B k) :=
        poly_bound_mul_polynomial_height_bounds_2 hG h_alg_indep_apply h1 (poly_bound_monotone_in_k hG h_alg_indep_apply (hPe b) (by norm_num))
      exact scalar_times_bivariate_bound hG h_alg_indep_apply h2 (poly_poly_bound_monotone_in_k hG h_alg_indep_apply (hA b) (by norm_num))
    have hAB' : ∀ a, aeval 𝓑.t (matrix_def_from_polynomials P A B).det * 𝓑.dual a =
        (A' a).eval₂ (aeval 𝓑.t : F[X] →ₐ[F] K).toRingHom y := h_matrix_identity_2
    refine ⟨fun a => inductive_step_relation h_alg_indep_apply (hG' 27 (by norm_num)) det_bound_divisibility (hA' a)
      (poly_bound_monotone_in_k hG h_alg_indep_apply hdl (by norm_num)) (hAB' a), fun l l' a j => ?_⟩
    have heq := expand_reduced_power 𝓑 hM h_nat_degree_bound A B A' (fun _ => (matrix_def_from_polynomials P A B).det) hAB hAB' l l' a
    have h_lin_form_bound : poly_bounded_by_iterate G g 21 H (B l * B l') :=
      poly_bound_mul_polynomial_height_bounds_2 hG h_alg_indep_apply (poly_bound_monotone_in_k hG h_alg_indep_apply (h_degree_bound_9 l) (k' := 19) (by norm_num))
        (poly_bound_monotone_in_k hG h_alg_indep_apply (h_degree_bound_9 l') (k' := 19) (by norm_num))
    have hD : poly_bounded_by_iterate G g 38 H (B l * B l' * (matrix_def_from_polynomials P A B).det) :=
      poly_bound_monotone_in_k hG h_alg_indep_apply (poly_bound_mul_polynomial_height_bounds_2 hG h_alg_indep_apply h_lin_form_bound (poly_bound_monotone_in_k hG h_alg_indep_apply hdl (k' := 21) (by norm_num)))
        (by norm_num)
    have h_root_intro : poly_bounded_by_iterate G g 38 H (trace_coeff_sum P (A l * A l' * A' a)) :=
      pseudo_division_bound hG h_alg_indep_apply h_nat_degree_bound quadratic_form_real_part_nonnegativity total_coeff_degree hPc (product_bivariate_bound hG h_alg_indep_apply
        (poly_poly_bound_monotone_in_k hG h_alg_indep_apply (product_bivariate_bound hG h_alg_indep_apply (hA l) (hA l')) (by norm_num)) (hA' a))
    have hQ : (𝓑.table l l' a).natDegree ≤ G^[38] g := by
      by_cases h0 : 𝓑.table l l' a = 0
      · rw [h0, natDegree_zero]; exact Nat.zero_le _
      · have h1 := 𝓑.hermite_degree_bound l l' a h0
        have h2 : g + g ≤ G^[1] g := hG.c_plus_8_le_C le_rfl le_rfl
        exact hG.up (by linarith [hd l, hd l']) (by norm_num : 1 ≤ 38)
    have hq := quotient_degree_height_bound hG h_alg_indep_apply (mul_ne_zero (mul_ne_zero (hB l) (hB l')) det_bound_divisibility) hD h_root_intro.2 hQ heq
    exact (hq.2 j).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG' 43 (by norm_num))
      (by linarith))

end valuation_height_bounds_4.heights_valuations_kahler
