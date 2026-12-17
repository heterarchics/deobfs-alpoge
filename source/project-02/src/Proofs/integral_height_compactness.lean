module

public import Proofs.bounded_moments_approximation
import Proofs.taylor_coefficient_volume_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)] [∀ v, Fintype (Wo v)]

private theorem constrained_set_is_compact (C : minimal_flat_with_liouville_property) (L : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  refine (C.closed.inter ?_).isCompact
  change IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.evaluation_map_continuous_on_complex_points l) continuous_const

omit [DecidableEq V] in
private theorem one_plus_sum_norms_positive (y : V → euclidean_plane) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem normalized_element_norm_le_one_indexed_norm_entropy_fiber (y : V → euclidean_plane) (m : ℕ) (s : independent_pair_structure V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • special_element_approximation_bounds.eval_section y m s‖ ≤ 1 := by
  have hρ := one_plus_sum_norms_positive y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (norm_weighted_sum_bound y s.1).trans (by gcongr; linarith)

private theorem weighted_inequality_bound_indexed_norm_entropy_fiber {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (ps_val_galois : M ≤ B) (hφ : φ * M ≤ D * B) (phi_bound : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have h_nonneg_7 : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans ps_val_galois
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (ps_val_galois.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg h_nonneg_7 hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem negated_max_bound {A f distance_p1X_2L ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (sieve_nonzero_cond : 8 * ε ≤ distance_p1X_2L) (hf : distance_p1X_2L ≤ f)
    (he : e ≤ ε * A) (coroot_commutes_with_other_e : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - distance_p1X_2L + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left sieve_nonzero_cond hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem integral_height_bound_indexed_norm_entropy_fiber (C : minimal_flat_with_liouville_property) [Nonempty V] {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → euclidean_plane) {ord : V → ℕ} {h : ℝ} (hh : has_bounded_moments T ord h) {h_complexity_nn c : ℝ} (h_nonneg_16 : 0 < h_complexity_nn)
    (h_log_height_bound_3 : section_data T y (C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - h_complexity_nn) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (mk_valuation_data_entropy_decomposition_determinant (U ℓ) y) ≤ C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.eval_subst_valuation y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ ℓ ∈ S, U ℓ = 0
  · have := special_element_approximation_bounds.log_sum_bound_taylor hT h0 hh hS fun ℓ hℓ x => by simpa [cubic_diophantine_bound_for_helper_fn ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.eval_subst_valuation y * Real.log 4 := mul_nonneg (nonneg_indexed_norm_entropy_fiber_2 y) (Real.log_nonneg (by norm_num))
  have h_cc_nonzero : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.eval_subst_valuation y * Real.log 4 ≤ C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) := by
    obtain ⟨ℓ, hℓ, kernel_nonzero⟩ := by simpa only [not_forall] using cubic_diophantine_bound_for_helper_fn
    linarith [(hU ℓ hℓ).2.2 kernel_nonzero, C.F.nonneg_order_subring (mk_valuation_data_entropy_decomposition_determinant (U ℓ) y), mul_le_of_le_one_left h_cc_nonzero.le hκ.2.le]
  obtain ⟨ε, hε, h_separation_6, sieve_nonzero_cond⟩ : ∃ ε > 0, ε ≤ h_complexity_nn ∧ 8 * ε ≤ κ * η - Flat.eval_subst_valuation y * Real.log 4 :=
    ⟨min h_complexity_nn ((κ * η - Flat.eval_subst_valuation y * Real.log 4) / 8), lt_min h_nonneg_16 (by linarith), min_le_left _ _,
      by linarith [min_le_right h_complexity_nn ((κ * η - Flat.eval_subst_valuation y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.flat_approximation_lemma (mk_valuation_data_entropy_decomposition_determinant T y) hε
  have hρ := one_plus_sum_norms_positive y
  have hn₁ := special_element_approximation_bounds.product_of_quantities_at_least_one (is_integer_matrix_integer_matrix_properties := is_integer_matrix_integer_matrix_properties) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * special_element_approximation_bounds.volume_bound_term is_integer_matrix_integer_matrix_properties Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * special_element_approximation_bounds.volume_bound_term is_integer_matrix_integer_matrix_properties Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, w_measure, error_nonzero, hcov⟩ := special_element_approximation_bounds.surjective_onto_interval h0 y hR hc (constrained_set_is_compact C L δ) (s := C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - 2 * ε)
    (fun G hG => h_log_height_bound_3 G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, nonvanishing_log_representation⟩ := special_element_approximation_bounds.exists_divisible_large_index_log_bound (Flat.eval_subst_valuation (special_element_approximation_bounds.eval_section y m)) hε error_nonzero r
  obtain ⟨a, ha, complex_sign_to_zmod2⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := complex_sign_to_zmod2 C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have ps_val_galois : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have h_one_le_nu : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (independent_pair_structure V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast phi_card_sum_le_g (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (independent_pair_structure V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  obtain ⟨H, happ⟩ := special_element_approximation_bounds.flat_function_auxiliary_estimate (C.double_variable_polynomial_map _ C.mem) hT h0 y hh hR hS hU h_cc_nonzero.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) height_of_finite_family_nonneg.le nonvanishing_log_representation (weighted_inequality_bound_indexed_norm_entropy_fiber (C := C₀) hM ps_val_galois hφ (by positivity) (by positivity) h_one_le_nu hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - 2 * ε)) _ _ S
    (Integral.singletons_iInf fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ integral_preserved_under_construction_indexed_norm_entropy_fiber_2 hT hθ)
    ((integer_representable.le_of_component_le a i₀).residue_map_abbrev.map_ne_zero_2 (ha i₀).2) (normalized_element_norm_le_one_indexed_norm_entropy_fiber y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le h_one_le_nu hn₁)) (special_element_approximation_bounds.cardinality_bound_for_constructed_tuple a hr _) hS
    (fun G hG bound_result_2 => by
      obtain ⟨i, hi⟩ := complex_sign_to_zmod2 G ⟨hG, bound_result_2⟩
      refine le_trans ?_ (C.double_variable_polynomial_map G hG (mk_valuation_data_entropy_decomposition_determinant (singletons_iInf a) (special_element_approximation_bounds.eval_section y m)) t height_of_finite_family_nonneg.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.val_le_val_product_component a _ i)) height_of_finite_family_nonneg.le) happ
  refine negated_max_bound (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε sieve_nonzero_cond hf ?_
    (e' := t * (Flat.eval_subst_valuation (special_element_approximation_bounds.eval_section y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * special_element_approximation_bounds.volume_bound_term is_integer_matrix_integer_matrix_properties Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (nonneg_indexed_norm_entropy_fiber_2 _)).trans (nonvanishing_log_representation ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) ps_val_galois)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) height_of_finite_family_nonneg.le).trans_eq (by ring)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
