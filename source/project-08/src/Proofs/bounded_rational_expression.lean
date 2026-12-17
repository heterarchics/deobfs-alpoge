module
public import Proofs.height_valuation_lift_bounds
public import Proofs.schwarz_lemma_heights
import Proofs.pairing_cross_ratio

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.iteration_height_bounds
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler Finset

def shifted_power_threshold (I : ℕ) : ℕ := (I + 10) ^ 10

theorem basic_properties (hB : polynomial_l1_norm_height) {σ τ : Type} :
    (∀ {g g' : ℕ} {p : MvPolynomial σ ℤ}, g ≤ g' → main_estimates_and_descent g p → main_estimates_and_descent g' p) ∧
    (∀ {g : ℕ}, main_estimates_and_descent g (0 : MvPolynomial σ ℤ)) ∧ (∀ i : σ, main_estimates_and_descent 1 (MvPolynomial.X i : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ}, 1 ≤ g → main_estimates_and_descent g (1 : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, main_estimates_and_descent g p → main_estimates_and_descent g (-p)) ∧
    (∀ {g : ℕ} {p q : MvPolynomial σ ℤ}, main_estimates_and_descent g p → main_estimates_and_descent g q → main_estimates_and_descent (g + 1) (p + q)) ∧
    (∀ {g g' : ℕ} {p q : MvPolynomial σ ℤ}, main_estimates_and_descent g p → main_estimates_and_descent g' q → main_estimates_and_descent (g + g') (p * q)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, main_estimates_and_descent g p → ∀ f : σ → τ, main_estimates_and_descent g (MvPolynomial.rename f p)) := by
  refine ⟨fun hg h => (hB σ τ _ _ _ 0).1 hg h, (hB σ τ _ 0 0 0).2.1, (hB σ τ 0 0 0 0).2.2.1,
    fun hg => ?_, fun h => (hB σ τ _ 0 _ 0).2.2.2.2.1 h, fun hp hq => (hB σ τ _ 0 _ _).2.2.2.2.2.1 hp hq,
    fun hp hq => (hB σ τ _ _ _ _).2.2.2.2.2.2.1 hp hq, fun h f => (hB σ τ _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 h f⟩
  rw [← MvPolynomial.C_1]
  exact (hB σ τ _ 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow.trans (Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _)))

theorem from_aeval_division {τ L : Type} [CommRing L] {g : ℕ} (w : τ → L) {u : L}
    (a b : MvPolynomial τ ℤ) (ha : main_estimates_and_descent g a) (hb : main_estimates_and_descent g b) (corollary_Q : MvPolynomial.aeval w b ≠ 0)
    (hab : MvPolynomial.aeval w b * u = MvPolynomial.aeval w a) : bounded_rational_expression g w u :=
  ⟨a, b, ha, hb, corollary_Q, hab⟩

theorem rename_iteration_height_bounds (hB : polynomial_l1_norm_height) {τ τ' L : Type} [CommRing L] {g : ℕ} (w : τ → L)
    (w' : τ' → L) (f : τ' → τ) (hf : ∀ p, w' p = w (f p)) {u : L} (h : bounded_rational_expression g w' u) : bounded_rational_expression g w u := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := h
  have hw : w ∘ f = w' := funext fun p => (hf p).symm
  refine ⟨MvPolynomial.rename f a, MvPolynomial.rename f b, (basic_properties hB (τ := τ)).2.2.2.2.2.2.2 ha f,
    (basic_properties hB (τ := τ)).2.2.2.2.2.2.2 hb f, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename, hw]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, hw]

theorem approx_degree_monotone (hB : polynomial_l1_norm_height) {τ L : Type} [CommRing L] {g g' : ℕ} (hg : g ≤ g') (w : τ → L)
    {u : L} (h : bounded_rational_expression g w u) : bounded_rational_expression g' w u := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := h
  exact ⟨a, b, (basic_properties hB (τ := τ)).1 hg ha, (basic_properties hB (τ := τ)).1 hg hb, corollary_Q, hab⟩

theorem basic_elements (hB : polynomial_l1_norm_height) {τ L : Type} [CommRing L] [Nontrivial L] (w : τ → L)
    (p p' : τ) : bounded_rational_expression 2 w (w p) ∧ bounded_rational_expression 2 w (w p - w p') ∧ bounded_rational_expression 2 w 1 := by
  obtain ⟨hmono, -, hX, h1, hneg, bound_add_diophantine_approximation_bounds_7, -, -⟩ := basic_properties hB (σ := τ) (τ := τ)
  have h12 : main_estimates_and_descent 2 (1 : MvPolynomial τ ℤ) := h1 (by norm_num)
  have corollary_Q : MvPolynomial.aeval w (1 : MvPolynomial τ ℤ) ≠ 0 := by simp
  refine ⟨⟨MvPolynomial.X p, 1, hmono (by norm_num) (hX p), h12, corollary_Q, by simp⟩,
    ⟨MvPolynomial.X p + -MvPolynomial.X p', 1, bound_add_diophantine_approximation_bounds_7 (hX p) (hneg (hX p')), h12, corollary_Q, ?_⟩,
    ⟨1, 1, h12, h12, corollary_Q, by simp⟩⟩
  simp [sub_eq_add_neg]

theorem matrix_determinant_bound_iteration_height_bounds (hB : polynomial_l1_norm_height) {k K : Type} [Field k] [Field K] [Algebra k K]
    {𝓑 : witt_polynomial_data k K} {M : Type} [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M)
    (a₀ a₁ : 𝓑.witt_polynomial_data_index_type) {n : ℕ} (Φ : Fin n → K) (embedding_ring_hom embedding_hom : 𝓑.witt_polynomial_data_index_type → Fin n) (hs : ∀ b, Φ (embedding_ring_hom b) = 𝓑.s b)
    (hd : ∀ b, Φ (embedding_hom b) = 𝓑.D (𝓑.s b)) (ho : o ∉ Set.range j)
    (det_bound_divisibility : (Matrix.of fun b c => one_point_coords P (.inr (j c)) b).det ≠ 0)
    (h_forall_k_j : ∀ a, ∀ i ∉ Set.range j, matrix_vector_product_heights_valuations_kahler P j a i ≠ 0) :
    bounded_rational_expression (shifted_power_threshold (Fintype.card 𝓑.witt_polynomial_data_index_type)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
        (Matrix.of fun b c => one_point_coords P (.inr (j c)) b).det ∧
      (∀ a, ∀ i ∉ Set.range j, bounded_rational_expression (shifted_power_threshold (Fintype.card 𝓑.witt_polynomial_data_index_type))
        (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) (matrix_vector_product_heights_valuations_kahler P j a i)) ∧
      ∀ i ∉ insert o (Set.range j),
        bounded_rational_expression (shifted_power_threshold (Fintype.card 𝓑.witt_polynomial_data_index_type)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (ratio_def P j o a₀ a₁ i) ∧
        bounded_rational_expression (shifted_power_threshold (Fintype.card 𝓑.witt_polynomial_data_index_type)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (P.pd (.inr i) (ratio_def P j o a₀ a₁ i)) ∧
        bounded_rational_expression (shifted_power_threshold (Fintype.card 𝓑.witt_polynomial_data_index_type)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (ratio_mod_p P j o a₀ a₁ i) := by
  classical
  set w : M × Fin n → P.L := fun p => P.x (.inr p.1) (Φ p.2) with hw
  obtain ⟨hmono, house_zero_eq_zero_house_function_and_theta_polynomials, hX, h1, hneg, bound_add_diophantine_approximation_bounds_7, hmul, -⟩ := basic_properties hB (σ := M × Fin n) (τ := M × Fin n)
  set I := Fintype.card 𝓑.witt_polynomial_data_index_type with hI
  let MX : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type (MvPolynomial (M × Fin n) ℤ) :=
    Matrix.of fun b c => MvPolynomial.X (j c, embedding_ring_hom b)
  set inductive_step_bounded_approximation_arrays : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type P.L := Matrix.of fun b c => one_point_coords P (.inr (j c)) b with h_eval_property
  let f : MvPolynomial (M × Fin n) ℤ →+* P.L := (MvPolynomial.aeval w).toRingHom
  have hfe : ∀ q, MvPolynomial.aeval w q = f q := fun q => rfl
  have hfX : ∀ p, f (MvPolynomial.X p) = w p := fun p => by simp [f]
  have hf : f.mapMatrix MX = inductive_step_bounded_approximation_arrays := by
    ext b c
    simp [MX, inductive_step_bounded_approximation_arrays, hfX, hw, hs, one_point_coords]
  have f_det_eq_proj_det : f MX.det = inductive_step_bounded_approximation_arrays.det := by rw [RingHom.map_det, hf]
  have adjugate_eq : ∀ a b, f (MX.adjugate a b) = inductive_step_bounded_approximation_arrays.adjugate a b := fun a b => by
    rw [← hf, ← RingHom.map_adjugate]
    rfl
  set D := inductive_step_bounded_approximation_arrays.det with hD
  have h_dual_deriv_2 : IsUnit D := isUnit_iff_ne_zero.2 det_bound_divisibility
  have hdc : ∀ a b, D * matrix_entry_inverse P j a b = inductive_step_bounded_approximation_arrays.adjugate a b := by
    intro a b
    change D * inductive_step_bounded_approximation_arrays⁻¹ a b = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ h_dual_deriv_2, one_mul]
  let num : 𝓑.witt_polynomial_data_index_type → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, embedding_ring_hom b)
  let witt_eval2_map : 𝓑.witt_polynomial_data_index_type → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, embedding_hom b)
  have hnum : ∀ a i, f (num a i) = D * matrix_vector_product_heights_valuations_kahler P j a i := by
    intro a i
    simp only [num, map_sum, map_mul, adjugate_eq, hfX, matrix_vector_product_heights_valuations_kahler, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hs, one_point_coords]
  have f_eq_d_times_p : ∀ a, ∀ i ∉ Set.range j, f (witt_eval2_map a i) = D * P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a i) := by
    intro a i hi
    rw [bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.pairing_determinant_cross_ratio.pd_inr_diagonal_expansion P j hi]
    simp only [witt_eval2_map, map_sum, map_mul, adjugate_eq, hfX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hd]
  set A := I * (1 + I) with hA
  have hentry : ∀ b c, main_estimates_and_descent 1 (MX b c) := fun b c => hX _
  have matrix_bound : main_estimates_and_descent A MX.det := by
    have := (hB (M × Fin n) 𝓑.witt_polynomial_data_index_type 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 MX hentry
    simpa [hA, hI, add_comm] using this
  have h_adjugate_bound_2 : ∀ a b, main_estimates_and_descent A (MX.adjugate a b) := by
    intro a b
    rw [Matrix.adjugate_apply]
    have h_p_divides : ∀ r c, main_estimates_and_descent 1 ((MX.updateRow b (Pi.single a 1)) r c) := by
      intro r c
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact h1 le_rfl
        · exact house_zero_eq_zero_house_function_and_theta_polynomials
      · exact hentry r c
    have := (hB (M × Fin n) 𝓑.witt_polynomial_data_index_type 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h_p_divides
    simpa [hA, hI, add_comm] using this
  set B := A + 1 + I with b_def
  have h_sum_mult_log : ∀ (t : 𝓑.witt_polynomial_data_index_type → MvPolynomial (M × Fin n) ℤ), (∀ b, main_estimates_and_descent (A + 1) (t b)) →
      main_estimates_and_descent B (∑ b, t b) := by
    intro t ht
    have := ((hB (M × Fin n) 𝓑.witt_polynomial_data_index_type (A + 1) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ t
      fun b _ => ht b).1
    simpa [b_def, hI] using this
  have term_ldmdvh : ∀ a i, main_estimates_and_descent B (num a i) := fun a i => h_sum_mult_log _ fun b => hmul (h_adjugate_bound_2 a b) (hX _)
  have h_bounded_height : ∀ a i, main_estimates_and_descent B (witt_eval2_map a i) := fun a i => h_sum_mult_log _ fun b => hmul (h_adjugate_bound_2 a b) (hX _)
  have bounded_height : main_estimates_and_descent B MX.det := hmono (by omega) matrix_bound
  have hQ : 4 * B + 1 ≤ shifted_power_threshold I := by
    have h3 : 4 * B + 1 ≤ (I + 10) ^ 3 := by
      simp only [b_def, hA]
      ring_nf
      nlinarith [Nat.zero_le I]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have bound_monotone_exponent : ∀ {g : ℕ} {q : MvPolynomial (M × Fin n) ℤ}, g ≤ 4 * B + 1 → main_estimates_and_descent g q →
      main_estimates_and_descent (shifted_power_threshold I) q := fun hg hq => hmono (hg.trans hQ) hq
  have residue_map_dvd : ∀ a, ∀ i ∉ Set.range j, f (num a i) ≠ 0 := fun a i hi => by
    rw [hnum]; exact mul_ne_zero det_bound_divisibility (h_forall_k_j a i hi)
  refine ⟨from_aeval_division w MX.det 1 (bound_monotone_exponent (by omega) bounded_height) (bound_monotone_exponent (g := 1) (by omega) (h1 le_rfl))
      (by simp) (by simp only [hfe]; rw [f_det_eq_proj_det, map_one, one_mul]), fun a i hi => ?_, fun i hi => ?_⟩
  · exact from_aeval_division w (num a i) MX.det (bound_monotone_exponent (by omega) (term_ldmdvh a i)) (bound_monotone_exponent (by omega) bounded_height)
      (by rw [hfe, f_det_eq_proj_det]; exact det_bound_divisibility) (by simp only [hfe]; rw [f_det_eq_proj_det, hnum])
  have hij : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
  have fiber_card_bound_2 : o ≠ i := fun h => hi (h ▸ Set.mem_insert _ _)
  have h_applied_6 := h_forall_k_j a₀ i hij
  have h_applied_2 := h_forall_k_j a₁ i hij
  have applied_result_3 := h_forall_k_j a₀ o ho
  have h_apply_8 := h_forall_k_j a₁ o ho
  have group_action_jet_smoothness := bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.pairing_determinant_cross_ratio.ratio_formula_two_index P j a₀ a₁ hij fiber_card_bound_2 h_applied_6 applied_result_3 h_apply_8
  have h_pd_eq : P.pd (.inr i) (ratio_def P j o a₀ a₁ i) = ratio_mod_p P j o a₀ a₁ i * matrix_vector_product_heights_valuations_kahler P j a₀ i := by
    unfold valuation_height_bounds_4.heights_valuations_kahler.ratio_mod_p
    rw [div_mul_cancel₀ _ h_applied_6]
  set W := num a₀ i * witt_eval2_map a₁ i + -(num a₁ i * witt_eval2_map a₀ i) with hW
  have coeff_sum_bounded : main_estimates_and_descent (B + B + 1) W := bound_add_diophantine_approximation_bounds_7 (hmul (term_ldmdvh _ _) (h_bounded_height _ _)) (hneg (hmul (term_ldmdvh _ _) (h_bounded_height _ _)))
  have h_sign_zmod2 : f W = D ^ 2 * (matrix_vector_product_heights_valuations_kahler P j a₀ i * P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₁ i) -
      matrix_vector_product_heights_valuations_kahler P j a₁ i * P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₀ i)) := by
    rw [hW, map_add, map_neg, map_mul, map_mul, hnum, hnum, f_eq_d_times_p _ _ hij, f_eq_d_times_p _ _ hij]
    ring
  have h_distinct := residue_map_dvd a₀ i hij
  have h_aux_result_3 := residue_map_dvd a₁ o ho
  have eval_result := residue_map_dvd a₁ i hij
  refine ⟨?_, ?_, ?_⟩
  · refine from_aeval_division w (num a₁ i * num a₀ o) (num a₁ o * num a₀ i)
      (bound_monotone_exponent (by omega) (hmul (term_ldmdvh _ _) (term_ldmdvh _ _))) (bound_monotone_exponent (by omega) (hmul (term_ldmdvh _ _) (term_ldmdvh _ _)))
      (by rw [hfe, map_mul]; exact mul_ne_zero h_aux_result_3 h_distinct) ?_
    simp only [hfe, map_mul, hnum]
    unfold ratio_def
    field_simp
  · refine from_aeval_division w (num a₀ o * W) (num a₁ o * (num a₀ i * num a₀ i))
      (bound_monotone_exponent (by omega) (hmul (term_ldmdvh _ _) coeff_sum_bounded))
      (bound_monotone_exponent (by omega) (hmul (term_ldmdvh _ _) (hmul (term_ldmdvh _ _) (term_ldmdvh _ _))))
      (by rw [hfe, map_mul, map_mul]; exact mul_ne_zero h_aux_result_3 (mul_ne_zero h_distinct h_distinct)) ?_
    simp only [hfe, map_mul, hnum, h_sign_zmod2]
    rw [h_pd_eq, group_action_jet_smoothness]
    field_simp
  · refine from_aeval_division w (num a₀ o * W * MX.det) (num a₁ o * (num a₀ i * num a₀ i * num a₀ i))
      (bound_monotone_exponent (by omega) (hmul (hmul (term_ldmdvh _ _) coeff_sum_bounded) bounded_height))
      (bound_monotone_exponent (by omega) (hmul (term_ldmdvh _ _) (hmul (hmul (term_ldmdvh _ _) (term_ldmdvh _ _)) (term_ldmdvh _ _))))
      (by rw [hfe, map_mul, map_mul, map_mul]; exact mul_ne_zero h_aux_result_3 (mul_ne_zero (mul_ne_zero h_distinct h_distinct) h_distinct)) ?_
    simp only [hfe, map_mul, hnum, h_sign_zmod2, f_det_eq_proj_det]
    rw [group_action_jet_smoothness]
    field_simp


theorem ht_nonneg_iteration_height_bounds {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_zero_heights_valuations_kahler_3 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  change Height.logHeight₁ (0 : F) / _ = 0
  rw [Height.logHeight₁_zero, zero_div]

theorem ht_one_iteration_height_bounds {F : Type} [Field F] [NumberField F] : ht (1 : F) = 0 := by
  change Height.logHeight₁ (1 : F) / _ = 0
  rw [Height.logHeight₁_one, zero_div]

theorem nonneg_iteration_height_bounds {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ bounded_level_bound P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_iteration_height_bounds _

theorem zero_iteration_height_bounds {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : upper_range_set F K) : valuation_apply_x O (0 : K) = 0 := by
  have h0 : (0 : K) ∈ O.1 := O.1.zero_mem
  unfold valuation_apply_x
  split_ifs
  have hspec := (O.2.2 0 h0).choose_spec
  set c := (O.2.2 0 h0).choose
  by_contra kernel_nonzero
  rw [zero_sub, Valuation.map_neg] at hspec
  have h1 : O.1.valuation (algebraMap F K c⁻¹) ≤ 1 := (O.1.valuation_le_one_iff _).2 (O.2.1 c⁻¹)
  have H_product_rule : O.1.valuation (algebraMap F K c) * O.1.valuation (algebraMap F K c⁻¹) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ kernel_nonzero, map_one, Valuation.map_one]
  have := mul_le_of_le_one_right' (a := O.1.valuation (algebraMap F K c)) h1
  rw [H_product_rule] at this
  exact absurd (lt_of_le_of_lt this hspec) (lt_irrefl _)

theorem iterate_growth_bounds_iteration_height_bounds (hbl : growth_hierarchy_axioms_algebraic_independence_bounding) {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g k : ℕ) :
    (∀ i ≤ 105, ∀ b ≤ g + k, G^[i] b ≤ G^[110] (g + k)) ∧ (∀ i ≤ 105, ∀ b ≤ g, G^[i] b ≤ G^[110] g) ∧
      G^[110] g ≤ G^[110] (g + k) ∧ g + k + 1 ≤ G^[110] g + k ∧ g + k + 1 ≤ G^[110] (g + k) ∧
      10 ^ 6 * 2 ^ g ≤ G^[110] g ∧ 1000 * G^[110] (g + k) ^ 10 ≤ G' (g + k) ∧ 1000 * G^[110] g ^ 10 ≤ G' g := by
  obtain ⟨cone_satisfaction, hJ'⟩ := left_kernel_of_one_minus_eps
  obtain ⟨hlt, -, -, hmono, h_growth_3, h_sub_ne_zero, -, -, h_level_relation_3, -, -⟩ := hbl G cone_satisfaction
  have house_one_le_one_house_function_and_theta_polynomials : ∀ b, G b ≤ G^[110] b := fun b => by
    simpa using hmono 1 110 b b (by norm_num) le_rfl
  have key : ∀ b, 1000 * G^[110] b ^ 10 ≤ G' b := fun b => by
    set T := G^[110] b with hT
    have h2 : T * T ≤ G^[111] b := (h_growth_3 110 b _ _ le_rfl le_rfl).2.1
    have h4 : T * T * (T * T) ≤ G^[112] b := (h_growth_3 111 b _ _ h2 h2).2.1
    have h2' : T * T ≤ G^[112] b := h2.trans (hmono 111 112 b b (by norm_num) le_rfl)
    have z_sub_x_ne_zero : T * T * (T * T) * (T * T * (T * T)) ≤ G^[113] b := (h_growth_3 112 b _ _ h4 h4).2.1
    have t_sq_le_iterate_113 : T * T ≤ G^[113] b := h2'.trans (hmono 112 113 b b (by norm_num) le_rfl)
    have eval_sum_result : T * T * (T * T) * (T * T * (T * T)) * (T * T) ≤ G^[114] b :=
      (h_growth_3 113 b _ _ z_sub_x_ne_zero t_sq_le_iterate_113).2.1
    have hk : 1000 ≤ G^[114] b :=
      le_trans (by norm_num) ((h_sub_ne_zero b).trans (hmono 3 114 b b (by norm_num) le_rfl))
    have h5 : 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) ≤ G^[115] b :=
      (h_growth_3 114 b _ _ hk eval_sum_result).2.1
    have reduction_coordinate_height_dichotomy : G^[115] b ≤ G^[99 ^ 2] b := hmono 115 (99 ^ 2) b b (by norm_num) le_rfl
    have h7 : iterated_99_composition G b ≤ G' b := by simpa using hJ' b
    calc 1000 * T ^ 10 = 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) := by ring
      _ ≤ G' b := h5.trans (reduction_coordinate_height_dichotomy.trans ((h_level_relation_3 2 (by norm_num) b).trans h7))
  refine ⟨fun i hi b hb => hmono i 110 b (g + k) (by omega) hb,
    fun i hi b hb => hmono i 110 b g (by omega) hb,
    hmono 110 110 g (g + k) le_rfl (by omega), ?_, ?_, ?_, key _, key _⟩
  · have := (hlt g).trans_le (house_one_le_one_house_function_and_theta_polynomials g)
    omega
  · have := (hlt (g + k)).trans_le (house_one_le_one_house_function_and_theta_polynomials (g + k))
    omega
  · have h2g : 2 ^ g ≤ G^[1] g := (h_growth_3 0 g g g le_rfl le_rfl).2.2.2.1
    have h_deriv_ge_two : 2 ^ g ≤ G^[3] g := h2g.trans (hmono 1 3 g g (by norm_num) le_rfl)
    have reduction_coordinate_height_dichotomy : 10 ^ 6 ≤ G^[3] g := le_trans (by norm_num) (h_sub_ne_zero g)
    exact ((h_growth_3 3 g _ _ reduction_coordinate_height_dichotomy h_deriv_ge_two).2.1).trans (hmono 4 110 g g (by norm_num) le_rfl)

theorem condition_monotone_in_parameters {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_chart_def, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_chart_def i j).trans hH,
    fun j => (hBc j).trans hH, he⟩

theorem growth_iteration {G : ℕ → ℕ} (hrep : main_theorem_statement_heights_valuations_kahler G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {g g' : ℕ} {H₀ H' : ℝ} (log_height_upper_bound_height_bounds_and_monotonicity : basis_structure 𝓑 P₀ y g H₀)
    (hg : g ≤ g') (hH : H₀ ≤ H') {f : K} (hf : homogeneous_eval_membership_relation F 𝓑.t y g' H' f) :
    homogeneous_eval_membership_relation F 𝓑.t y (G g') (G g' * (1 + H')) (𝓑.D f) ∧ ∃ B : Set (upper_range_set F K), B.encard ≤ G g' ∧
      ∀ O ∉ B, ht (valuation_apply_x O f) ≤ G g' * (1 + H' + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) := by
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g' H' log_height_upper_bound_height_bounds_and_monotonicity.model 𝓑.det_t_eq_one
    ⟨log_height_upper_bound_height_bounds_and_monotonicity.degree.1.trans hg, fun i => (log_height_upper_bound_height_bounds_and_monotonicity.degree.2 i).trans hg⟩ (log_height_upper_bound_height_bounds_and_monotonicity.height_le.trans hH)
  obtain ⟨h_growth_3, house_zero_eq_zero_house_function_and_theta_polynomials, -⟩ := hab f f hf hf
  refine ⟨h_growth_3 _ (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · refine ⟨∅, by simp, fun O _ => ?_⟩
    rw [rational_in_zmultiples_implies_zero, zero_iteration_height_bounds O, ht_zero_heights_valuations_kahler_3]
    have h_apply_9 : 0 ≤ H' := (nonneg_iteration_height_bounds P₀).trans (log_height_upper_bound_height_bounds_and_monotonicity.height_le.trans hH)
    have := ht_nonneg_iteration_height_bounds (valuation_apply_x O 𝓑.t)
    have := ht_nonneg_iteration_height_bounds (valuation_apply_x O y)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · refine ⟨_, house_zero_eq_zero_house_function_and_theta_polynomials rational_in_zmultiples_implies_zero, fun O hO => ?_⟩
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hO
    exact hO.2

theorem power_iteration_height_bounds {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g : ℕ}
    {H₀ : ℝ} (h_mem_ideal : 0 ≤ H₀) {j : ℕ} (hj : j ≤ g) : homogeneous_eval_membership_relation F t y g H₀ (t ^ j) := by
  refine ⟨Polynomial.C (Polynomial.X ^ j), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp,
    fun i l => ?_,
    fun l => ?_, by rw [Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    · simpa using hj
    · simp
  · rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]
      split_ifs
      · rw [ht_one_iteration_height_bounds]; exact h_mem_ideal
      · rw [ht_zero_heights_valuations_kahler_3]; exact h_mem_ideal
    · rw [Polynomial.coeff_zero, ht_zero_heights_valuations_kahler_3]; exact h_mem_ideal
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [ht_one_iteration_height_bounds]; exact h_mem_ideal
    · rw [ht_zero_heights_valuations_kahler_3]; exact h_mem_ideal

theorem basis_elements {G : ℕ → ℕ} (hrep : main_theorem_statement_heights_valuations_kahler G) (hG : ∀ b, b < G b) {F K : Type} [Field F]
    [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ : ℝ}
    (log_height_upper_bound_height_bounds_and_monotonicity : basis_structure 𝓑 P₀ y g H₀) (hg : 2 ≤ g) :
    homogeneous_eval_membership_relation F 𝓑.t y g H₀ 𝓑.t ∧ ∀ a, homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) ∧
      homogeneous_eval_membership_relation F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s a)) := by
  have h_mem_ideal : 0 ≤ H₀ := (nonneg_iteration_height_bounds P₀).trans log_height_upper_bound_height_bounds_and_monotonicity.height_le
  have h_thousand_le : g ≤ G g := (hG g).le
  refine ⟨by simpa using power_iteration_height_bounds (t := 𝓑.t) (y := y) (F := F) h_mem_ideal (j := 1) (by omega),
    fun a => ?_⟩
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g H₀ log_height_upper_bound_height_bounds_and_monotonicity.model 𝓑.det_t_eq_one log_height_upper_bound_height_bounds_and_monotonicity.degree log_height_upper_bound_height_bounds_and_monotonicity.height_le
  have hj : (a.2 : ℕ) ≤ g := by
    have h1 := a.2.isLt
    have h2 := log_height_upper_bound_height_bounds_and_monotonicity.degree_index_bound a.1
    omega
  have hs : homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) :=
    (hab _ _ (power_iteration_height_bounds h_mem_ideal hj) (log_height_upper_bound_height_bounds_and_monotonicity.basis a.1).2).1 _ (Or.inr (Or.inl rfl))
  refine ⟨hs, ?_⟩
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hG g; omega)
  have height_bound : H₀ ≤ G g * (1 + H₀) := by nlinarith
  obtain ⟨-, hab'⟩ := hrep F K P₀ 𝓑.t y 𝓑.D (G g) (G g * (1 + H₀)) log_height_upper_bound_height_bounds_and_monotonicity.model 𝓑.det_t_eq_one
    ⟨log_height_upper_bound_height_bounds_and_monotonicity.degree.1.trans h_thousand_le, fun i => (log_height_upper_bound_height_bounds_and_monotonicity.degree.2 i).trans h_thousand_le⟩ (log_height_upper_bound_height_bounds_and_monotonicity.height_le.trans height_bound)
  exact (hab' _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))

open Height in
theorem ht_add_le_heights_valuations_kahler {E : Type} [Field E] [NumberField E] (x y : E) :
    ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have level_weight : ((totalWeight E : ℕ) : ℝ) = finrank ℚ E := by
    exact_mod_cast totalWeight_eq_finrank E
  have h := logHeight₁_add_le x y
  rw [level_weight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

theorem height_nat_cast_le_iteration_height_bounds {E : Type} [Field E] [NumberField E] (c : ℕ) : ht (c : E) ≤ c := by
  induction c with
  | zero => rw [Nat.cast_zero, ht_zero_heights_valuations_kahler_3, Nat.cast_zero]
  | succ c ih =>
    have h := ht_add_le_heights_valuations_kahler (c : E) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [ht_one_iteration_height_bounds] at h
    push_cast
    linarith

theorem mul_one_add_mul_le_bound {X Y T H₀ H : ℝ} (hX : 0 ≤ X) (h_norm_le_t : X ≤ T) (hY : 0 ≤ Y) (h_covering : Y ≤ T)
    (h_mem_ideal : 0 ≤ H₀) (h_height_def_2 : H₀ ≤ H) : X * (1 + Y * (1 + H₀)) ≤ T * (1 + T * (1 + H)) := by
  have h1 : Y * (1 + H₀) ≤ T * (1 + H) := mul_le_mul h_covering (by linarith) (by linarith) (hY.trans h_covering)
  have h2 : 0 ≤ Y * (1 + H₀) := mul_nonneg hY (by linarith)
  exact mul_le_mul h_norm_le_t (by linarith) (by linarith) (hX.trans h_norm_le_t)

theorem mul_one_add_le_bound {X T H₀ H : ℝ} (hX : 0 ≤ X) (h_norm_le_t : X ≤ T) (hT : 1 ≤ T) (h_mem_ideal : 0 ≤ H₀)
    (h_height_def_2 : H₀ ≤ H) : X * (1 + H₀) ≤ T * (1 + T * (1 + H)) := by
  refine le_trans ?_ (mul_one_add_mul_le_bound hX h_norm_le_t zero_le_one hT h_mem_ideal h_height_def_2)
  nlinarith

theorem bound_upgrade {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {a T G' : ℕ} {b H : ℝ} (h : homogeneous_eval_membership_relation F t y a b f) (ha : a ≤ T) (hb : b ≤ T * (1 + T * (1 + H)))
    (hT : 2 * T ^ 2 ≤ G') (hH : 0 ≤ H) : homogeneous_eval_membership_relation F t y G' (G' * (1 + H)) f := by
  have h_indep_family : T ≤ T ^ 2 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0]
    · exact Nat.le_self_pow (by norm_num) T
  refine condition_monotone_in_parameters h (by omega) (hb.trans ?_)
  have h1 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast h_indep_family
  have h2 : 2 * (T : ℝ) ^ 2 ≤ G' := by exact_mod_cast hT
  have h3 : 0 ≤ (T : ℝ) ^ 2 * H := by positivity
  have h4 : 2 * (T : ℝ) ^ 2 * (1 + H) ≤ G' * (1 + H) := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

end valuation_height_bounds_4.heights_valuations_kahler.iteration_height_bounds
