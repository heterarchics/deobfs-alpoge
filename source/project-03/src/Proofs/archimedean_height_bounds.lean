module
public import Proofs.integral_span_tail_zero
public import Proofs.degree_bound_functions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Matrix integral_span_approximation

namespace integral_span_approximation

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem place_bound_componentwise (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ archimedean_height A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) (Finite.bddAbove_range _) i)

theorem global_bound_nonneg (A : zeta_function_structure K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ archimedean_height A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)

theorem lambda_monotone {A : zeta_function_structure K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : successive_minima_condition A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ bool_injection x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl

theorem approximation_with_permutation_bound (A : zeta_function_structure K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hx : successive_minima_condition A a b x lam) (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, dyadic_decay_condition (scaled_inf_matrix A b w) (fun l => embed_vector w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K, ∀ l, g l ∈ energy_vector A a ∧ g l - x l ∈ integral_span_tail_zero x l.val ∧
      ∀ w i, ‖(scaled_inf_matrix A b w *ᵥ embed_vector w (g l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have h_lam_nonneg : ∀ l, 0 ≤ lam l := fun l => by rw [(hx.2 l).2.1]; exact global_bound_nonneg A b _
  have height_bound_bilinear : ∀ w r l, ‖(scaled_inf_matrix A b w *ᵥ embed_vector w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [scaled_matrix_vec_norm, (hx.2 l).2.1]; exact place_bound_componentwise A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ energy_vector A a ∧ G l - x l ∈ integral_span_tail_zero x l.val ∧
      ∀ w i, ‖(scaled_inf_matrix A b w *ᵥ embed_vector w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have h_solution_exists : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (scaled_inf_matrix A b w *ᵥ
            (embed_vector w (x J) + ∑ l, τ l • embed_vector w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(scaled_inf_matrix A b w *ᵥ (embed_vector w (x J) + ∑ l, τ l • embed_vector w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, ideal_restriction_norm_bound, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := exists_weight_homomorphism_bound (scaled_matrix_isUnit A b w (hA w))
          (embed_preserves_linear_independence hx.1 w) (hπ w) J (h_lam_nonneg J) (fun r => height_bound_bilinear w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then embed_vector w (G l) else embed_vector w (x l) := ⟨_, fun _ => rfl⟩
        have distance_triangle_ineq : ∀ l : Fin n,
            Y l - embed_vector w (x l) ∈ complex_span_first_k_cols (fun l => embed_vector w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l, if_pos hl]
            obtain ⟨t, -, height_of_finite_family_nonneg, ht⟩ := (hG l hl).2.1
            rw [← embed_vector_subtractive, ht, embed_vector_linear_combination]
            exact mem_tail_span_of_vanishing_coeffs _ _ fun i hi => by rw [height_of_finite_family_nonneg i hi, map_zero]
          · rw [hY l, if_neg hl, sub_self]; exact Submodule.zero_mem _
        obtain ⟨τ, g_nonzero_tau, hτ⟩ :=
          tail_span_coefficient_representation (tail_span_monotone_in_columns _ Y distance_triangle_ineq j hu)
        have h_extra_7 : ∑ l, τ l • Y l = ∑ l, τ l • embed_vector w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l, if_pos hl]
            · rw [g_nonzero_tau l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, g_nonzero_tau, ?_, ?_⟩
        · rw [← h_extra_7, ← hτ]; exact ideal_restriction_norm_bound
        · rw [← h_extra_7, ← hτ]; exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      choose τ g_nonzero_tau h_choose_16 h_choose_result using h_solution_exists
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have h_im_eq_zero : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ, if_pos hw, Complex.ofReal_im]
      choose s hsint w_cover using fun l => hcov (ξ l) (h_im_eq_zero l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have h_is_integral_19 : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have place_pos : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l, if_neg (not_lt.mpr hl)]
      have h_approx_bound_6 : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l, if_pos hl, norm_sub_rev]; exact w_cover l w
        · have xi_ne_zero : ξ l w = 0 := by
            rw [hξ, g_nonzero_tau w l (not_lt.mp hl)]; simp
          rw [place_pos l (not_lt.mp hl), xi_ne_zero, map_zero, sub_zero, norm_zero]; exact hE
      have h_eval_split_2 : ∀ l : Fin n, l.val < j → G l ∈ integral_span_tail_zero x j := fun l hl => by
        have h1 := integral_span_tail_zero_mono (show l.val + 1 ≤ j by omega) (column_in_integral_span_tail_zero x l)
        have h2 := integral_span_tail_zero_mono (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using integral_span_tail_zero_add h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have orthogonal_nilpotent : g ∈ energy_vector A a := by
        refine valuation_span_add (hx.2 J).1 (valuation_span_finset_sum _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact valuation_span_smul (h_is_integral_19 l) (hG l hl).1
        · rw [place_pos l (not_lt.mp hl), zero_smul]; exact zero_vector_in_valuation_span A a
      have in_span_tail : g - x J ∈ integral_span_tail_zero x j := by
        rw [hg, add_sub_cancel_left]
        refine integral_span_tail_zero_finset_sum _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact integral_span_tail_zero_smul (h_is_integral_19 l) (h_eval_split_2 l hl)
        · rw [place_pos l (not_lt.mp hl), zero_smul]; exact zero_in_integral_span_tail_zero x j
      have h_analytic_cont_result : ∀ w i, ‖(scaled_inf_matrix A b w *ᵥ embed_vector w g) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := scaled_inf_matrix A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (h_lam_nonneg i) (h_lam_nonneg J)
        obtain ⟨B, b_def⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [b_def]; positivity
        have hy : ‖(M *ᵥ (embed_vector w (x J) + ∑ l, ξ l w • embed_vector w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle : ‖(M *ᵥ (embed_vector w (x J) + ∑ l, ξ l w • embed_vector w (G l))) (π w i)‖ ≤
              ‖(M *ᵥ (embed_vector w (x J) + ∑ l, τ w l • embed_vector w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, if_pos hw]
              have hasFDeriv_re_of_hasDerivAt := real_matrix_vector_product_real_part (M := M) (Y := embed_vector w (x J))
                (V := fun l => embed_vector w (G l)) (τ w) (scaled_matrix_real_is_real A b hw)
                (fun k => real_place_embedding_is_real_approximation_and_span_lemmas hw _) (fun l k => real_place_embedding_is_real_approximation_and_span_lemmas hw _) (π w i)
              beta_reduce at hasFDeriv_re_of_hasDerivAt
              rw [hasFDeriv_re_of_hasDerivAt, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, if_neg hw, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [h_choose_16 w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              lambda_monotone hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact h_choose_result w i
        have hsplit : embed_vector w g = (embed_vector w (x J) + ∑ l, ξ l w • embed_vector w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • embed_vector w (G l) := by
          rw [hg, embed_vector_additive, embed_vector_linear_combination]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have h_sum_bound_4 : ∀ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embed_vector w (G l)) (π w i)‖ ≤
            E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (h_approx_bound_6 l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← b_def]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (lambda_monotone hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [place_pos l (not_lt.mp hl), map_zero, zero_sub, hξ, g_nonzero_tau w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (embed_vector w (x J) + ∑ l, ξ l w • embed_vector w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embed_vector w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            add_le_add hy (Finset.sum_le_sum fun l _ => h_sum_bound_4 l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [b_def]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ integral_valued_implies_bounded_denominator)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [b_def, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases h_compat_2 : l = J
      · subst h_compat_2
        rw [Function.update_self]
        exact ⟨orthogonal_nilpotent, in_span_tail, h_analytic_cont_result⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => h_compat_2 (Fin.ext h)
          omega
        rw [Function.update_of_ne h_compat_2]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (h_lam_nonneg i) (h_lam_nonneg l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩

end integral_span_approximation

namespace integral_span_approximation

theorem discriminant_abs_ge_one (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

theorem exp_growth_bound_approximation_and_span_lemmas (C : ℕ → ℕ) (n R d : ℕ) (K : Type) [Field K] [NumberField K]
    (h₁ : ℝ) (hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (exp_poly_linear_combo C n R d * minkowski_bound_constant K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (discriminant_abs_ge_one K)
  have hs1 : 1 ≤ minkowski_bound_constant K h₁ := by unfold minkowski_bound_constant; linarith
  have pfaffian_as_determinant_of_submatrix : 1 + Real.log |(discr K : ℝ)| ≤ minkowski_bound_constant K h₁ := by unfold minkowski_bound_constant; linarith
  obtain ⟨D, hd_def⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← hd_def] at hD pfaffian_as_determinant_of_submatrix ⊢
  obtain ⟨E, h_e_def_2⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← h_e_def_2]
  have fourier_parity : 1 ≤ E := by rw [h_e_def_2]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← h_e_def_2]
    have hn : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
    calc (n * E + 1 : ℝ) ≤ (n + 1) * E := by nlinarith
      _ ≤ Real.exp n * E := mul_le_mul_of_nonneg_right hn (by linarith)
  have h3 : (n * E + 1 : ℝ) ^ n ≤ Real.exp (n * (n + C d * (1 + D))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 n
  calc _ ≤ Real.exp (2 ^ n * n) * Real.exp (n * (n + C d * (1 + D))) :=
        mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 ^ n * n + n * (n + C d * (1 + D))) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [exp_poly_linear_combo]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * minkowski_bound_constant K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * minkowski_bound_constant K h₁ :=
        mul_le_mul_of_nonneg_left pfaffian_as_determinant_of_submatrix (by positivity)
      nlinarith [a1, a2]

end integral_span_approximation

theorem sequence_property_preservation_height_and_lattice_definitions {C : ℕ → ℕ} (hP : matrix_permutation_norm_bound_height_and_lattice_definitions_3) (hC : approximation_theorem_type C) :
    schwarz_lemma_type_II (exp_poly_linear_combo C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T h_infinite_place main_upper_bound_expression hF a b x lam hx
  have hA : ∀ w, IsUnit ((zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression).inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (scaled_inf_matrix (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) b w) (fun l => embed_vector w (x l))
  obtain ⟨g, hg⟩ := approximation_with_permutation_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam hx π hπ hA _
    (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, height_of_finite_family_nonneg, h_intro_16⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => height_of_finite_family_nonneg i (Fin.le_def.mp hi), by rw [← h_intro_16]; abel⟩
  · rw [← scaled_matrix_vec_norm]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact exp_growth_bound_approximation_and_span_lemmas C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact global_bound_nonneg _ _ _
    · rw [(hx.2 j).2.1]; exact global_bound_nonneg _ _ _

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
