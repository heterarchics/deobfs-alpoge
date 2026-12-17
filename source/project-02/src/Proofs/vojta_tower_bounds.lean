import Proofs.submodule_rank_pair_property
import Proofs.valuation_ring_hom_props_3
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module IntermediateField
open scoped NNReal

theorem pair_bound_g_le_k {g k n s h m scaled_la_minus_delta : ℝ} (hg : 10 ^ 20 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h) (hm : h + 2 ≤ k * m)
    (hm0 : 0 ≤ m) (hka : scaled_la_minus_delta ≤ 20 * h) (hn : 400 * g ≤ n) (hs : s ≤ 399 * g) (hn' : n ≤ 2 * s)
    (H : -(100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n) + (n - s) * m ≤ n * (200 * scaled_la_minus_delta / (2 * g - 2))) :
    g ≤ 10 ^ 30 * k := by
  have g_at_base : 0 < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  have g2 : 2 ≤ g := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have e1 : 200 * scaled_la_minus_delta / (2 * g - 2) ≤ 4000 * h / g := div_le_div₀ (by positivity) (by linarith) g_at_base (by linarith)
  have e2 : n / g ≤ 800 := by rw [div_le_iff₀ g_at_base]; linarith
  have eval_one_neg_three_sum_twelve : g * m ≤ n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) := by
    have a1 : g * m ≤ (n - s) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have a2 : n * (200 * scaled_la_minus_delta / (2 * g - 2)) ≤ n * (4000 * h / g) := mul_le_mul_of_nonneg_left e1 (by linarith)
    have a3 : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) =
        100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n + n * (4000 * h / g) := by field_simp; ring
    linarith
  have eval_one_plus_three_sum_twelve : g * m ≤ 10 ^ 30 * (h + 2) := by
    have : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) ≤ 800 * (4 * 10 ^ 22 * h + 20100 + 4000 * h) :=
      mul_le_mul_of_nonneg_right e2 (by positivity)
    linarith
  have eval_zero_neg_poly_eq_t_minus_three_sq : g * (h + 2) ≤ 10 ^ 30 * k * (h + 2) := by
    have := mul_le_mul_of_nonneg_left hm g_at_base.le
    have := mul_le_mul_of_nonneg_left eval_one_plus_three_sum_twelve hk
    nlinarith
  exact le_of_mul_le_mul_right eval_zero_neg_poly_eq_t_minus_three_sq (by linarith)

theorem valuation_positive_on_submodule {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : has_orthogonal_basis b ν W) {v : V} (frame_derivative_formula : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, rfl, he⟩ := h
  obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span v frame_derivative_formula
  rw [he a, pos_iff_ne_zero]
  refine fun hz => h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := hz ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(Valuation.zero_iff b).1 (le_zero_iff.1 this), zero_smul]

theorem main_result_230 : implies_core := by
  intro cl al bu proj_omega_action co two twist choose cut conj poly_grade diag dual h_remaining_16 L Ω F _ _ _ _ _ _ t hb h2 C hg r d₀ d a₀ a hS hσ
  obtain ⟨h0, hka, hV, hint⟩ := co L Ω F t hb h2 C hg r d₀ d a₀ a hS
  obtain ⟨-, -, -, h_val_lt_one_12⟩ := proj_omega_action L Ω F t hb h2 C
  obtain ⟨im_eq_neg_c_sq, h1, kernel_nonzero⟩ := choose L Ω t hb C.N
  obtain ⟨σ, alg_hom_result, hm⟩ := kernel_nonzero fun h => by linarith [h1 h]
  obtain ⟨F', _, _, _, X', j, hj, hg', hR⟩ := twist Ω F C.X σ.toRingEquiv
  obtain ⟨ν', h_const_apply, house_pow_le_pow_house⟩ := h_remaining_16 L Ω F t hb h2 C σ F' j alg_hom_result hj
  obtain ⟨e, explicit_5x5_matrix, transcendence_linear_dependence_from_unique_derivation, hef, valued_unique_under_divisibility⟩ := dual L Ω F t hb h2 C r d₀ d a₀ a hS
  have hb2 := bu L Ω F t hb h2 C
  have convolution_shift_identity_witt_vector_measure := al.mean L Ω t hb
  have heR : ∀ i, e i ∈ C.X.R 2 0 := fun i => by simpa [Pi.single_apply] using (valued_unique_under_divisibility (Pi.single i 1)).1
  have T := (h_const_apply 2 le_rfl r e explicit_5x5_matrix heR hef).1
  obtain ⟨hD, hD0⟩ := diag L Ω t hb C.N σ F F' r _ _ _ e T fun b c i => by
    obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := valued_unique_under_divisibility c
    exact (ev_negation_identity i ▸ hint b i _ q_bracket_bound pm_identity).trans ((hb2 2 le_rfl).2.2.2.1 b _ q_bracket_bound).1
  set D := Submodule.span Ω (Set.range fun i => (e i, j.toAddEquiv (e i))) with hd_def
  have poly_subst_rename := (conj L Ω t hb C.N σ F F' r _ _ _ e T).1
  have h_obtain_mid : D ≤ both Ω j.toAddEquiv e := by
    rw [hd_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
  have algebra_map_prod := (al.degree L Ω t hb (F × F') F F).sub _ _ _ (poly_grade L Ω t hb C.N σ F F' r _ _ _ e T).1 h_obtain_mid
  have norm_quotient_ge_one : finrank Ω D = r := by
    have : LinearIndependent Ω fun i => (e i, j.toAddEquiv (e i)) := .of_comp (LinearMap.fst Ω F F') explicit_5x5_matrix
    rw [hd_def, finrank_span_eq_card this, Fintype.card_fin]
  set g := genus_2 Ω F with g_def_2
  have h_g_le_n_2 : (10 : ℝ) ^ 20 ≤ g := by exact_mod_cast hg
  have g_at_base : (0 : ℝ) < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  obtain ⟨U, hU, hc, h_decomp_12⟩ := (cut L Ω t hb _ _ D algebra_map_prod).1 (200 * (2 * 10 ^ 18 * C.N.defect_value + 1) / g) (1 / g)
    (by positivity) (by positivity) hD0
  have h_bound_109 : 200 * r ≤ 200 * finrank Ω U + g := by
    have e1 : 1 / (g : ℝ) ≤ 1 := by rw [div_le_one g_at_base]; linarith [show (1 : ℝ) < 10 ^ 20 by norm_num]
    rw [norm_quotient_ge_one, div_mul_eq_mul_div, div_le_iff₀ g_at_base] at hc
    rw [← transcendence_linear_dependence_from_unique_derivation] at hV
    have e2 : (2 * 10 ^ 18 * C.N.defect_value + 1) * (200 * ((r : ℝ) - finrank Ω U)) ≤ (2 * 10 ^ 18 * C.N.defect_value + 1) * g := by
      refine le_trans (le_of_eq (by ring)) (hc.trans (mul_le_mul_of_nonneg_right (by linarith) g_at_base.le))
    have eval_one_neg_three_sum_twelve := le_of_mul_le_mul_left e2 (by positivity)
    have : (200 : ℝ) * r ≤ 200 * finrank Ω U + g := by linarith
    exact_mod_cast this
  have left_kernel_of_one_minus_eps : frame_pair_structure C.X X' g U := by
    refine ⟨⟨rfl, hg'⟩, ⟨fun ψ => ?_⟩, hU.trans ?_, fun u hu h => ?_⟩
    · obtain ⟨c, pow_le_house_pow, hc'⟩ := alg_hom_result
      refine hc' (hσ σ (j.trans ψ.symm.toRingEquiv) (fun c => ?_) c pow_le_house_pow)
      simp [hj]
    · rw [hd_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨heR i, (hR 2 _).1 (heR i)⟩
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hU hu)
      have : ∀ i, c i = 0 := by
        rcases h with h | h
        · exact Fintype.linearIndependent_iff.1 explicit_5x5_matrix c (by simpa [Prod.fst_sum] using h)
        · exact Fintype.linearIndependent_iff.1 poly_subst_rename c (by simpa [Prod.snd_sum] using h)
      simp [this]
  have hcard := hS.card
  have hrank := two Ω F F' C.X X' g U left_kernel_of_one_minus_eps (g / 100) (by omega) (by omega) (by omega)
  obtain ⟨s, f, hfi, bilinear_form_sub_left, hff, hle, hN⟩ := house_pow_le_pow_house r e U _ explicit_5x5_matrix heR hef (hU.trans h_obtain_mid) h_decomp_12 99
  rw [show (2 : ℤ) * (((99 : ℕ) : ℤ) + 1) = 200 by norm_num] at bilinear_form_sub_left hN
  rw [show 99 + 1 = 100 from rfl] at hle hN
  generalize (U ^ 100 : Submodule Ω (F × F')) = J at hle hN hrank
  have T' := (h_const_apply 200 (by norm_num) s f hfi (fun i => bilinear_form_sub_left ▸ Submodule.subset_span ⟨i, rfl⟩) hff).1
  obtain ⟨hPa, -, hP⟩ := poly_grade L Ω t hb C.N σ F F' s _ _ _ f T'
  obtain ⟨hν, apply_extension, -, hcmp, -⟩ := hb2 200 (by norm_num)
  have g1 : (0 : ℝ) < 2 * g - 2 := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have key := hP _ hle (200 * C.scaled_la_minus_delta / (2 * g - 2)) fun v frame_derivative_formula cons_le_sum_pairs => by
    rw [bilinear_form_sub_left] at frame_derivative_formula
    have dl := al.degree L Ω t hb F F F
    have m1 : norm_of_vector (C.hat 200) v ≤ norm_of_vector (C.ν 200) v := convolution_shift_identity_witt_vector_measure.integral_axioms_2.mono convolution_shift_identity_witt_vector_measure.both (dl.line _ _ v apply_extension frame_derivative_formula cons_le_sum_pairs).1
      (dl.line _ _ v hν frame_derivative_formula cons_le_sum_pairs).1 fun b => valuation_antitone_reduced_basis_valuation_2 (valuation_positive_on_submodule (hν.1 b) frame_derivative_formula cons_le_sum_pairs) (hcmp b v frame_derivative_formula).1
    have double_poly_map := h_val_lt_one_12 200 (by norm_num) v frame_derivative_formula cons_le_sum_pairs
    rw [le_div_iff₀ g1]
    push_cast at double_poly_map
    nlinarith
  have hbot := hN ⊥ bot_le
  rw [(cut L Ω t hb _ _ _ hPa).2.2.2, finrank_bot] at hbot
  have hs : (s : ℤ) ≤ 399 * g := by
    have e1 : ((200 : ℤ) • C.X.K + 0).degree_2 = 200 * (2 * g - 2) := by rw [add_zero, divisor_data.divisor_smul_coeff, cl.rank_formula_3]
    have e2 := cl.finrank_degree Ω F ((200 : ℤ) • C.X.K + 0) (by rw [e1]; omega)
    have eval_one_neg_three_sum_twelve : finrank Ω (C.X.R 200 0) = s := by rw [← bilinear_form_sub_left, finrank_span_eq_card hfi, Fintype.card_fin]
    rw [e1, show finrank Ω (bounded_element_submodule Ω ((200 : ℤ) • C.X.K + 0)) = s from eval_one_neg_three_sum_twelve] at e2
    omega
  have hn' : finrank Ω J ≤ 2 * s := by
    have e1 : both Ω j.toAddEquiv f ≤ .span Ω (Set.range (Sum.elim (fun i => (f i, 0)) fun i => (0, j (f i)))) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx
      obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
      exact (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨Sum.elim c c', by
        simp [Fintype.sum_sum_type, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]⟩
    have := Module.Finite.span_of_finite Ω
      (Set.finite_range (Sum.elim (fun i => ((f i, 0) : F × F')) fun i => (0, j (f i))))
    refine (Submodule.finrank_mono (hle.trans e1)).trans ((finrank_range_le_card _).trans ?_)
    simp [two_mul]
  have hm0 : 0 ≤ step_mean (galois_invariant_weight C.N σ) := convolution_shift_identity_witt_vector_measure.integral_axioms_2.nonneg _ (im_eq_neg_c_sq σ alg_hom_result) fun b => by
    unfold galois_invariant_weight
    split_ifs
    exacts [(convolution_shift_identity_witt_vector_measure.pair_AD_satisfies C.N b).1.le, le_rfl]
  have fin := pair_bound_g_le_k (n := finrank Ω J) (s := s) h_g_le_n_2 (Nat.cast_nonneg _) h0 hm hm0 hka
    (by exact_mod_cast hrank) (by exact_mod_cast hs) (by exact_mod_cast hn') (by
      push_cast at hbot key
      linarith)
  exact_mod_cast fin

end bounded_height_framework.reduced_basis_valuation.Pair
