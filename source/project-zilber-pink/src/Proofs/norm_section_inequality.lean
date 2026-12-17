module

public import Proofs.integral_approximation_height
import Proofs.integral_order_volume_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)]
  [∀ v, Fintype (Wo v)]

private theorem compact_sublevel_set_indexed_norm_entropy_fiber (C : minimal_flat_with_liouville_property) (L : List (valuation_data_entropy_decomposition_determinant_3 grid_pair)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  show IsCompact (C.K ∩ {G | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
  refine (C.closed.inter ?_).isCompact
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_le (Flat.flat_val_continuous_flat_convexity_interpolation_3 l) continuous_const

private theorem normalized_section_norm_bound (y : V → grid_pair) (m : ℕ) (s : independent_pair_structure V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • special_element_approximation_bounds.eval_section y m s‖ ≤ 1 := by
  have h : 0 < ((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖) := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact (norm_bound_weighted_sum y s.1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem parameter_inequality_under_hypotheses {M B φ D n₁ ν C σ a κ : ℝ} (hM : 0 < M) (ps_val_galois : M ≤ B)
    (hφ : φ * M ≤ D * B) (phi_bound : 0 ≤ φ) (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ)
    (hm : |C| * D * n₁ + σ ≤ ((1 - κ) * σ - a) * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hB : 0 ≤ B := hM.le.trans ps_val_galois
  have h_nonneg_5 : 0 ≤ ν := by linarith
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) hφ (mul_nonneg phi_bound hM.le)
    (abs_nonneg C)) (mul_nonneg h_nonneg_5 hn), mul_le_mul_of_nonneg_left hm (mul_nonneg h_nonneg_5 hB),
    mul_le_mul_of_nonneg_left ps_val_galois hσ, mul_le_mul_of_nonneg_left hν (mul_nonneg hσ hB)]

private theorem negative_expression_below_max {t ν B D ϱ n φ M f w k ε V l : ℝ} (ht : t = (M * ϱ)⁻¹) (hM : 1 ≤ M)
    (h_kernel_cond : 0 < ϱ) (hn : 0 < n) (hD : 0 < D) (hν : 1 ≤ ν) (hB : 1 ≤ B) (hε : 0 < ε)
    (hg : 8 * ε ≤ k - w) (hf : k - w ≤ f) (hφ : φ * M ≤ D ^ 2 * B) (hL : V * l ≤ ε * ν) :
    ¬t * (ν * B * (f - 2 * ε)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) ≤
      max (t * (ν * B * (f + w - k + ε) + V * l)) 0 := by
  intro h
  have height_of_finite_family_nonneg : 0 < t := ht ▸ inv_pos.2 (mul_pos (by linarith) h_kernel_cond)
  have hA : 0 < t * (ν * B) := mul_pos height_of_finite_family_nonneg (by nlinarith)
  have he : ε * (t * (ν * B)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) =
      ε * ν * t / D ^ 2 * (D ^ 2 * B - φ * M) := by
    subst ht
    field_simp
  have := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ ν)) height_of_finite_family_nonneg.le)
    (sq_nonneg D)) (sub_nonneg.2 hφ)
  have := mul_le_mul_of_nonneg_left (hL.trans (le_mul_of_one_le_right (by nlinarith) hB)) height_of_finite_family_nonneg.le
  rcases le_max_iff.1 h with h | h <;>
    nlinarith [mul_pos hA hε, mul_le_mul_of_nonneg_left hg hA.le,
      mul_le_mul_of_nonneg_left hf hA.le]

theorem sum_of_prime_exponents_bounded (C : minimal_flat_with_liouville_property) [Nonempty V] {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (y : V → grid_pair) {ord : V → ℕ} {h : ℝ} (hh : has_bounded_moments T ord h)
    {h_complexity_nn c : ℝ} (h_nonneg_22 : 0 < h_complexity_nn) (h_log_height_bound_2 : section_data T y (C.F.val (approx_of_leq_R T y) - h_complexity_nn) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (approx_of_leq_R (U ℓ) y) ≤ C.F.val (approx_of_leq_R T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.eval_subst_valuation y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  by_cases h_bound_57 : ∀ ℓ ∈ S, U ℓ = 0
  · linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R,
      special_element_approximation_bounds.log_sum_bound_by_order hT h0 hh hS (b := b) fun ℓ hℓ x => by
        simpa [h_bound_57 ℓ hℓ] using (hU ℓ hℓ).2.1 x]
  push_neg at h_bound_57
  obtain ⟨h_prime, ell_i0_ne_zero, hU₀⟩ := h_bound_57
  by_contra hlt
  push_neg at hlt
  have hV := mul_nonneg (nonneg_indexed_norm_entropy_fiber_4 y) (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le
  have h_cc_nonzero : 0 < η := pos_of_mul_pos_right (by linarith) hκ.1.le
  have hf : κ * η - Flat.eval_subst_valuation y * Real.log 4 ≤ C.F.val (approx_of_leq_R T y) := by
    linarith [(hU h_prime ell_i0_ne_zero).2.2 hU₀, C.F.tovaluation_class_entropy_decomposition_determinant_3.s_nonneg (approx_of_leq_R (U h_prime) y),
      mul_le_mul_of_nonneg_right hκ.2.le h_cc_nonzero.le]
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min h_nonneg_22 (div_pos (sub_pos.2 hη) (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨h_separation_7, h_eps_lt⟩ := lt_min_iff.1 hε'
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.approximation_by_finite_functionals (approx_of_leq_R T y) hε
  have hn₁ : 1 ≤ special_element_approximation_bounds.volume_bound_term is_integer_matrix_integer_matrix_properties Wo := special_element_approximation_bounds.lower_bound_special_element_approximation_bounds
  obtain ⟨K₀, hK⟩ := C.liouville L δ
    (ε / ((Fintype.card V : ℝ) ^ 2 * (1 + ∑ u, ‖y u‖) * special_element_approximation_bounds.volume_bound_term is_integer_matrix_integer_matrix_properties Wo)) hL hδ
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((|K₀| * (Fintype.card V : ℝ) ^ 2 * special_element_approximation_bounds.volume_bound_term is_integer_matrix_integer_matrix_properties Wo +
    ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ) /
      ((1 - κ) * ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀ (by linarith)] at hm
  obtain ⟨r, w_measure, error_nonzero, hcov⟩ := special_element_approximation_bounds.sub_surjective_between_bounds h0 y hR hc (compact_sublevel_set_indexed_norm_entropy_fiber C L δ)
    (fun G hG => h_log_height_bound_2 G (by linarith [hiso G hG.1 hG.2])) (s := C.F.val (approx_of_leq_R T y) - 2 * ε)
    (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, h_nonneg_sum_2, rpow_nonneg_2, h_hypothesis_7, nonvanishing_log_representation⟩ :=
    special_element_approximation_bounds.exists_k_with_log_bound (Flat.eval_subst_valuation (special_element_approximation_bounds.eval_section y m)) hε error_nonzero r
  obtain ⟨a, ha, h_cov_result_2⟩ := hcov ν h_nonneg_sum_2
  obtain ⟨i₀, -⟩ := h_cov_result_2 C.F ⟨C.mem, fun l _ => by linarith⟩
  haveI : Nonempty (independent_pair_structure V m) := let v := Classical.arbitrary V
    ⟨⟨(fun _ => Fin.last m, v), fun ⟨q, hq⟩ =>
      Fin.castSucc_ne_last (q v) (by simpa [extend_coloring_at_vertex] using congrFun hq v)⟩⟩
  obtain ⟨t, ht, t_def⟩ : ∃ t : ℝ, 0 < t ∧ t = (((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  have h_one_le_nu : (1 : ℝ) ≤ ν := by exact_mod_cast rpow_nonneg_2
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left m.cast_nonneg
  have hφ : (Fintype.card (independent_pair_structure V m) : ℝ) * ((m : ℝ) + 1) ≤
      (Fintype.card V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ Fintype.card V := by
    exact_mod_cast cardinality_bound_colorings m
  obtain ⟨H, hH⟩ := special_element_approximation_bounds.flat_existence_special_element_approximation_bounds (C.of_constant_weight _ C.mem) hT h0 y hh hR hS hU h_cc_nonzero.le
    (Set.Ioo_subset_Icc_self hκ) (fun i => (ha i).1) ht.le nonvanishing_log_representation
    (parameter_inequality_under_hypotheses (C := K₀) (n₁ := special_element_approximation_bounds.volume_bound_term is_integer_matrix_integer_matrix_properties Wo) (a := h + Real.log R) (by positivity)
      (le_self_pow₀ hM Fintype.card_pos.ne') hφ (by positivity) (by linarith) h_one_le_nu hσ (by linarith))
  have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
    rw [Fintype.card_fin]
    exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast h_hypothesis_7.trans ν.le_succ)
  refine negative_expression_below_max t_def hM (by positivity) (by linarith) (by positivity) h_one_le_nu (one_le_pow₀ hM)
    hε (by linarith) hf hφ ((mul_le_mul_of_nonneg_left h1 (nonneg_indexed_norm_entropy_fiber_4 _)).trans (nonvanishing_log_representation ν le_rfl))
    (hK _ _ _ _ H S (by exact Integral.singletons_iInf fun i =>
                let ⟨_, _, hθ, e⟩ := (ha i).1; e ▸ integral_preserved_under_construction_indexed_norm_entropy_fiber_3 hT hθ)
      (by exact (integer_factorizable.le_of_component_le a i₀).lift_zmod_equidistribution_approximation.equiv_nonzero_T (ha i₀).2)
      (fun u => by rw [t_def]; exact normalized_section_norm_bound y m u)
      (by exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Fintype.card_pos)
            (one_le_mul_of_one_le_of_one_le h_one_le_nu hn₁))
      (special_element_approximation_bounds.cardinality_bound_special_element_approximation_bounds a h_hypothesis_7 fun s => t • special_element_approximation_bounds.eval_section y m s) hS
      (fun G hG bound_result => ?_) hH)
  obtain ⟨i, hi⟩ := h_cov_result_2 G ⟨hG, bound_result⟩
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans
    ((C.of_constant_weight G hG _ t ht.le).symm.trans_le (G.tovaluation_class_entropy_decomposition_determinant_3.individual_le_combined_valuation a _ i))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
