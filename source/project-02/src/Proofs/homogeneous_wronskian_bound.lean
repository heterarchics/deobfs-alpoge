module
public import Proofs.tensor_vanishing_evaluation
public import Proofs.polynomial_log_height_bound
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
namespace bigraded_wronskian_height
open MvPolynomial NumberField Module

variable {k : Type} [Field k] {r : ℕ}

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem homogeneous_power_times_monomial {q : MvPolynomial (Fin (r + 1)) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (c N : ℕ) (b : Fin (r + 1)) (hc : 0 < c) (hN : c * q.totalDegree ≤ N) :
    (q ^ c * X b ^ (N - c * q.totalDegree)).IsHomogeneous N := by
  by_cases h0 : q = 0
  · subst h0
    rw [zero_pow hc.ne', zero_mul]
    exact isHomogeneous_zero _ _ _
  · have ht := hq.totalDegree h0
    have := (hq.pow c).mul (isHomogeneous_X_pow b (N - c * q.totalDegree))
    convert this using 1
    rw [ht] at hN ⊢
    rw [mul_comm n c]
    exact (Nat.add_sub_cancel' hN).symm

private theorem constructed_polynomial_is_homogeneous {ι₁ : Type} {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    (analyticity_hyp : ∀ j, ∃ n, (const_map_witt_vector_valuation_filtration_2 (law j o)).IsHomogeneous n) (h_congruence_law : ∀ j, (const_map_witt_vector_valuation_filtration_2 (law j o)).totalDegree ≤ g)
    (hσ : abelian_function_data σ) (h_degree_bound_55 : ∀ i, (σ i).totalDegree ≤ g) (κ) :
    (test_polynomial_construction g o law σ κ).IsHomogeneous (2 * g) := by
  rcases κ with ⟨j, b⟩ | ⟨i, l⟩
  · obtain ⟨n, hn⟩ := analyticity_hyp j
    exact homogeneous_power_times_monomial hn 2 (2 * g) b (by norm_num) (by have := h_congruence_law j; omega)
  · obtain ⟨n, hn⟩ := hσ i
    have := homogeneous_power_times_monomial hn 1 (2 * g) l one_pos (by have := h_degree_bound_55 i; omega)
    simpa [test_polynomial_construction] using this

private theorem nonvanishing_evaluation_bigraded_wronskian_height (S : number_field_setup) {m : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    {ι₁ : Type} {law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hσ : abelian_function_data σ) (morphism_evaluation_at_points : nonvanishing_condition_bigraded_wronskian_height S σ) (hL : separation_condition_bigraded_wronskian_height S σ law) {e : Fin (S.r + 1) → S.E}
    {orthogonal_pair_l : Fin (S.r + 1)} (he : (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e) (he₀ : e orthogonal_pair_l = 1) (g : ℕ) {x : Fin (S.r + 1) → S.E}
    (hx : x ≠ 0) : ∃ κ, aeval x (test_polynomial_construction g orthogonal_pair_l law σ κ) ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  by_cases h_val_ge_one : ∀ i, aeval x (σ i) = 0
  · obtain ⟨P, hP⟩ := morphism_evaluation_at_points x hx h_val_ge_one
    have h_stabilizer_comap : P.is_pull_family σ := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset hσ hP).2 h_val_ge_one
    obtain ⟨⟨j, l', hjl⟩, hs⟩ := hL P P x x h_stabilizer_comap h_stabilizer_comap hP hP
    have h0 := hs j l' hjl
    rw [sub_self] at h0
    obtain ⟨u, hu, h_u_fourth_bound⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul he h0
    have hg : aeval x (const_map_witt_vector_valuation_filtration_2 (law j orthogonal_pair_l)) = u := by
      rw [diagonal_substitution_aeval_compat]
      have := congrFun h_u_fourth_bound orthogonal_pair_l
      simpa [he₀] using this
    refine ⟨.inl (j, l), ?_⟩
    simp [test_polynomial_construction, hg, hu, hl]
  · push Not at h_val_ge_one
    obtain ⟨i, hi⟩ := h_val_ge_one
    exact ⟨.inr (i, l), by simp [test_polynomial_construction, hi, hl]⟩

private theorem sum_of_squares_equals_one {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o b : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k} {N : ℕ}
    (ha : ∑ κ, a κ * test_polynomial_construction g o law σ κ = X b ^ N) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hxb : x b = 1) (hx : ∀ i, aeval x (σ i) = 0) :
    ∑ j, aeval x (masked_perturbed_ratio_flat_main_constructions g o law a j) * aeval x (const_map_witt_vector_valuation_filtration_2 (law j o)) ^ 2 = 1 := by
  have h := congrArg (aeval x) ha
  rw [map_pow, aeval_X, hxb, one_pow, map_sum, Fintype.sum_sum_type] at h
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [test_polynomial_construction, map_mul, map_pow, aeval_X, hx, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    masked_perturbed_ratio_flat_main_constructions, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => by ring

private theorem derivative_exchange_formula {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) :
    ∑ l, aeval x (wronskian_sum_expression g o law a i l) * D (x l) =
      ∑ j, aeval x (masked_perturbed_ratio_flat_main_constructions g o law a j) * wronskian_evaluation (law j) o i x D := by
  simp only [wronskian_sum_expression, wronskian_evaluation, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end bigraded_wronskian_height

open MvPolynomial NumberField Module bigraded_wronskian_height in
theorem coefficient_bound_from_domination_statement : coefficient_bound_from_domination := by
  intro G G' left_kernel_of_one_minus_eps h_conditional_b S g m n σ law hΛ hσ morphism_evaluation_at_points hL hg h_degree_bound_55 h_congruence_law
  classical
  let ι₁ := Fin n × Fin (g + 1) × Fin (g + 1)
  let eq := Fintype.equivFin ι₁
  let existence_of_lattice_with_height_bound : Fin (Fintype.card ι₁) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    fun J l => bi_weighted_component (eq.symm J).2.1 (eq.symm J).2.2 (law (eq.symm J).1 l)
  have hL' : separation_condition_bigraded_wronskian_height S σ existence_of_lattice_with_height_bound := by
    have h := bidegree_decomposition_preserves_law S hσ hL h_congruence_law
    intro P Q x y hP hQ hx hy
    obtain ⟨⟨J, l, left_kernel_of_one_minus_eps⟩, hs⟩ := h P Q x y hP hQ hx hy
    refine ⟨⟨eq J, l, by simpa [existence_of_lattice_with_height_bound] using left_kernel_of_one_minus_eps⟩, fun J l left_kernel_of_one_minus_eps => ?_⟩
    exact hs (eq.symm J) l left_kernel_of_one_minus_eps
  have main_hypothesis_chain_two_unconditional : ∀ J l, bi_weighted_homogeneous (existence_of_lattice_with_height_bound J l) (eq.symm J).2.1 (eq.symm J).2.2 :=
    fun J l => bigraded_component_property _ _ _
  obtain ⟨orthogonal_pair_l, e, heC, he⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (0 : S.G.pointed_stalk_hom S.E)
  have he₀ : e orthogonal_pair_l = 1 := heC.2.1
  have h_deriv_degree_le : ∀ J l, (existence_of_lattice_with_height_bound J l).totalDegree ≤ g := fun J l => by
    refine le_trans ?_ (h_congruence_law (eq.symm J).1 l)
    unfold totalDegree
    exact Finset.sup_mono (support_subset_of_bidegree_component _ _ _)
  have h_total_degree_3 : ∀ J, (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)).totalDegree ≤ g := fun J => (diagonal_substitution_degree_bound _).trans (h_deriv_degree_le J orthogonal_pair_l)
  let f := test_polynomial_construction g orthogonal_pair_l existence_of_lattice_with_height_bound σ
  have hhom : ∀ κ, (f κ).IsHomogeneous (2 * g) :=
    constructed_polynomial_is_homogeneous (fun J => ⟨_, (main_hypothesis_chain_two_unconditional J orthogonal_pair_l).diagonal_substitution_preserves_homogeneity⟩) h_total_degree_3 hσ h_degree_bound_55
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y : Fin (S.r + 1) → AlgebraicClosure S.k, (∀ κ, aeval y (f κ) = 0) → y = 0 := by
    intro y hy
    let φ : AlgebraicClosure S.k →ₐ[S.k] S.E := (IsAlgClosure.equiv S.k (AlgebraicClosure S.k) S.E).toAlgHom
    by_contra hy0
    have hx : (fun l => φ (y l)) ≠ 0 := fun h =>
      hy0 (funext fun l => φ.injective (by simpa using congrFun h l))
    obtain ⟨κ, hκ⟩ := nonvanishing_evaluation_bigraded_wronskian_height S hσ morphism_evaluation_at_points hL' he he₀ g hx
    apply hκ
    have h := congrArg φ (hy κ)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
    exact h
  have hcard : Fintype.card (Fin (S.r + 1)) +
      Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) + 2 * g ≤ (g + 2) ^ 4 := by
    simp only [ι₁, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : n * (g + 1) * (g + 1) * (S.r + 1) ≤ (g + 1) * (g + 1) * (g + 1) * (g + 1) := by
      gcongr <;> omega
    have h2 : m * (S.r + 1) ≤ (g + 1) * (g + 1) := by gcongr <;> omega
    nlinarith [h1, h2]
  have hC := fun b => h_conditional_b ((g + 2) ^ 4) (2 * g) S.k (Fin (S.r + 1)) _ f hcard hhom house_zero_eq_zero_house_function_and_theta_polynomials b
  choose N a ha using hC
  refine ⟨fun i b l => wronskian_sum_expression g orthogonal_pair_l existence_of_lattice_with_height_bound (a b) i l, ⟨fun a' i => aeval e (S.ω.c a' orthogonal_pair_l i), ?_⟩, ?_⟩
  · intro L _ _ _ _ o x h_nonvanishing_2 hxo h_val_ge_one
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
    have hW : ∀ b (y : Fin (S.r + 1) → L), y b = 1 → (∀ i, aeval y (σ i) = 0) →
        ∑ J, aeval y (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a b) J) * aeval y (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)) ^ 2 = 1 :=
      fun b y hyb h_map_ne_zero => sum_of_squares_equals_one (ha b).1 hyb h_map_ne_zero
    refine ⟨⟨h_nonvanishing_2, hxo, rho_vanishes_on_common_zeros S hσ morphism_evaluation_at_points hx0 h_val_ge_one⟩, fun D => ⟨fun a' => ?_, fun i b hxb => ?_⟩⟩
    · rw [← mul_one (S.ω.gen_element_of_index_schanuel_main_existence a' o x D), ← hW o x hxo h_val_ge_one, Finset.mul_sum]
      simp only [Algebra.smul_def, derivative_exchange_formula]
      calc ∑ J, S.ω.gen_element_of_index_schanuel_main_existence a' o x D * (aeval x (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a o) J) * aeval x (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)) ^ 2)
          = ∑ J, aeval x (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a o) J) * (aeval x (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)) ^ 2 * S.ω.gen_element_of_index_schanuel_main_existence a' o x D) :=
            Finset.sum_congr rfl fun J _ => by ring
        _ = ∑ J, aeval x (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a o) J) *
              ∑ i, algebraMap S.E L (aeval e (S.ω.c a' orthogonal_pair_l i)) * wronskian_evaluation (existence_of_lattice_with_height_bound J) orthogonal_pair_l i x D := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [omega_coefficient_identity S hΛ hσ morphism_evaluation_at_points hL' he he₀ hxo h_val_ge_one D J a']
        _ = _ := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring
    · set y : Fin (S.r + 1) → L := fun j => x j / x b with hy
      have hyb : y b = 1 := div_self hxb
      have specialization_transfer_preservation_polynomial_evaluation_and_n : y = (x b)⁻¹ • x := funext fun j => by
        show x j / x b = (x b)⁻¹ * x j
        rw [div_eq_inv_mul]
      have h_map_ne_zero : ∀ i, aeval y (σ i) = 0 := fun i => by
        obtain ⟨d, hd⟩ := hσ i
        rw [specialization_transfer_preservation_polynomial_evaluation_and_n, bigraded_wronskian_height.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hd, h_val_ge_one i, mul_zero]
      rw [hΛ b]
      simp only [witt_derivation_formula, Finset.notMem_empty, if_false]
      change _ = ∑ l, aeval y (wronskian_sum_expression g orthogonal_pair_l existence_of_lattice_with_height_bound (a b) i l) * D (y l)
      rw [derivative_exchange_formula, derivative_exchange_formula]
      set t := (x b)⁻¹
      let corrected_q_module_map : Fin (Fintype.card ι₁) → ℕ := fun J => ((eq.symm J).2.1 : ℕ) + (eq.symm J).2.2
      have hgy : ∀ J, aeval y (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)) = t ^ corrected_q_module_map J * aeval x (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)) := fun J => by
        rw [specialization_transfer_preservation_polynomial_evaluation_and_n]
        exact aeval_scaled_diagonal_bidegree (main_hypothesis_chain_two_unconditional J orthogonal_pair_l) t x
      have hq_mem : ∀ J, wronskian_evaluation (existence_of_lattice_with_height_bound J) orthogonal_pair_l i y D = t ^ (2 * corrected_q_module_map J) * wronskian_evaluation (existence_of_lattice_with_height_bound J) orthogonal_pair_l i x D := fun J => by
        rw [specialization_transfer_preservation_polynomial_evaluation_and_n]
        exact scaling_bigraded_wronskian_height (main_hypothesis_chain_two_unconditional J) D orthogonal_pair_l i t x
      have hK := fun J J' => law_symmetry S hσ morphism_evaluation_at_points hL' he he₀ hx0 h_val_ge_one D J J' i
      have hWx := hW o x hxo h_val_ge_one
      have cont_diff_at := hW b y hyb h_map_ne_zero
      calc ∑ J, aeval x (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a o) J) * wronskian_evaluation (existence_of_lattice_with_height_bound J) orthogonal_pair_l i x D
          = (∑ J, aeval x (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a o) J) * wronskian_evaluation (existence_of_lattice_with_height_bound J) orthogonal_pair_l i x D) *
              ∑ J', aeval y (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a b) J') * aeval y (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J' orthogonal_pair_l)) ^ 2 := by
            rw [cont_diff_at, mul_one]
        _ = (∑ J, aeval x (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a o) J) * aeval x (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)) ^ 2) *
              ∑ J', aeval y (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a b) J') * wronskian_evaluation (existence_of_lattice_with_height_bound J') orthogonal_pair_l i y D := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
            rw [hgy J', hq_mem J']
            linear_combination (aeval x (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a o) J) * aeval y (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a b) J') *
              t ^ (2 * corrected_q_module_map J')) * hK J J'
        _ = _ := by rw [hWx, one_mul]
  · intro i b l
    have h_sigma_exists_2 : 0 ≤ ∑ i, polynomial_log_height (σ i) := Finset.sum_nonneg fun i _ => multivariate_polynomial_nonneg _
    have h_last_bound : 0 ≤ ∑ j, ∑ l, polynomial_log_height (law j l) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => multivariate_polynomial_nonneg _
    have hw0 : (0 : ℝ) ≤ finrank ℚ S.k := Nat.cast_nonneg _
    obtain ⟨s, h_s_def⟩ : ∃ s : ℝ, s = ∑ i, polynomial_log_height (σ i) + ∑ j, ∑ l, polynomial_log_height (law j l) + finrank ℚ S.k :=
      ⟨_, rfl⟩
    rw [← h_s_def]
    have hs : (finrank ℚ S.k : ℝ) ≤ s := by linarith
    have hs0 : 0 ≤ s := hw0.trans hs
    have frame_height_bound_4 : ∀ j l, polynomial_log_height (law j l) ≤ (1 : ℕ) * s := fun j l => by
      have h1 : polynomial_log_height (law j l) ≤ ∑ l, polynomial_log_height (law j l) :=
        Finset.single_le_sum (fun l _ => multivariate_polynomial_nonneg _) (Finset.mem_univ l)
      have h2 : ∑ l, polynomial_log_height (law j l) ≤ ∑ j, ∑ l, polynomial_log_height (law j l) :=
        Finset.single_le_sum (f := fun j => ∑ l, polynomial_log_height (law j l))
          (fun j _ => Finset.sum_nonneg fun l _ => multivariate_polynomial_nonneg _) (Finset.mem_univ j)
      push_cast
      linarith
    have h_total_coeff_4 : ∀ i, polynomial_log_height (σ i) ≤ (1 : ℕ) * s := fun i => by
      have h1 : polynomial_log_height (σ i) ≤ ∑ i, polynomial_log_height (σ i) :=
        Finset.single_le_sum (fun i _ => multivariate_polynomial_nonneg _) (Finset.mem_univ i)
      push_cast
      linarith
    obtain ⟨C0, valuation_compat_4⟩ : ∃ C0, C0 = g + 1 + (g + 1) ^ (S.r + 1 + (S.r + 1)) := ⟨_, rfl⟩
    have aeval_law_eq : ∀ j l, bounded_complexity_bigraded_wronskian_height C0 s (law j l) := fun j l => by
      have := degree_height_bound (h_congruence_law j l) (frame_height_bound_4 j l) hs0
      simpa [valuation_compat_4, Fintype.card_sum, Fintype.card_fin] using this
    have h_sigma_in_s : ∀ i, bounded_complexity_bigraded_wronskian_height C0 s (σ i) := fun i => by
      refine (degree_height_bound (h_degree_bound_55 i) (h_total_coeff_4 i) hs0).mono ?_ hs0
      simp only [valuation_compat_4, Fintype.card_fin]
      have : (g + 1) ^ (S.r + 1) ≤ (g + 1) ^ (S.r + 1 + (S.r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have lattice_height_bound : ∀ J l, bounded_complexity_bigraded_wronskian_height C0 s (existence_of_lattice_with_height_bound J l) := fun J l => (aeval_law_eq _ _).bi_weighted_component _ _
    obtain ⟨C1, spectrum_map_comp⟩ : ∃ C1, C1 = ((C0 + 1) ^ 2 + 1) ^ 2 := ⟨_, rfl⟩
    have sq_le_c1 : (C0 + 1) ^ 2 ≤ C1 := by rw [spectrum_map_comp]; nlinarith
    have c0_le_c1 : C0 ≤ C1 := le_trans (by nlinarith) sq_le_c1
    have h_sum_in_span : ∀ J, bounded_complexity_bigraded_wronskian_height C1 s (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)) := fun J => ((lattice_height_bound J orthogonal_pair_l).const_map_witt_vector_valuation_filtration_2 hs).mono sq_le_c1 hs0
    have hpS : ∀ J i l, bounded_complexity_bigraded_wronskian_height C1 s (const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl l) (existence_of_lattice_with_height_bound J i))) := fun J i l => by
      have := (((lattice_height_bound J i).bounded_pderiv hs (Sum.inl l)).const_map_witt_vector_valuation_filtration_2 hs)
      rw [spectrum_map_comp]
      exact this.mono (by nlinarith) hs0
    have h_substitute_boundary_2 : ∀ J i, bounded_complexity_bigraded_wronskian_height C1 s (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J i)) := fun J i => ((lattice_height_bound J i).const_map_witt_vector_valuation_filtration_2 hs).mono sq_le_c1 hs0
    obtain ⟨galois_ring_of_integers, implication_chain_2⟩ : ∃ galois_ring_of_integers, galois_ring_of_integers = (C1 + C1 + 1) ^ 4 := ⟨_, rfl⟩
    have h_mono : C1 ≤ galois_ring_of_integers := by
      rw [implication_chain_2]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    obtain ⟨ring_hom_commutes, valuation_bound_7⟩ : ∃ ring_hom_commutes, ring_hom_commutes = 2 * (galois_ring_of_integers + galois_ring_of_integers) := ⟨_, rfl⟩
    have q_in_set : ∀ J i l, bounded_complexity_bigraded_wronskian_height ring_hom_commutes s (wronskian_pair_term (existence_of_lattice_with_height_bound J) orthogonal_pair_l i l) := fun J i l => by
      have := ((hpS J i l).mul hs (h_sum_in_span J)).sub_2 hs ((h_substitute_boundary_2 J i).mul hs (hpS J orthogonal_pair_l l))
      rw [valuation_bound_7, implication_chain_2]
      exact this
    obtain ⟨distance_squared_bound_property, nonarch_absval_prop⟩ : ∃ distance_squared_bound_property, distance_squared_bound_property = galois_ring_of_integers + 2 * g := ⟨_, rfl⟩
    have bilinear_form_action_on_f_i : ∀ κ, bounded_complexity_bigraded_wronskian_height distance_squared_bound_property s (f κ) := by
      rintro (⟨J, b'⟩ | ⟨i', l'⟩)
      · have h := ((h_sum_in_span J).mul hs (h_sum_in_span J)).bounded_X_pow_mul b' (2 * g - 2 * (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)).totalDegree) hs0
        rw [← pow_two, mul_comm (X b' ^ _) _, ← implication_chain_2] at h
        exact h.mono (C' := distance_squared_bound_property) (by rw [nonarch_absval_prop]; omega) hs0
      · have h := (h_sigma_in_s i').bounded_X_pow_mul l' (2 * g - (σ i').totalDegree) hs0
        rw [mul_comm (X l' ^ _) _] at h
        exact h.mono (C' := distance_squared_bound_property) (by rw [nonarch_absval_prop]; have := c0_le_c1.trans h_mono; omega) hs0
    obtain ⟨K, hK⟩ : ∃ K,
        K = Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) := ⟨_, rfl⟩
    have summable_bound : ∑ κ, polynomial_log_height (f κ) + finrank ℚ S.k ≤ ((K * distance_squared_bound_property + 1 : ℕ) : ℝ) * s := by
      have h1 : ∑ κ, polynomial_log_height (f κ) ≤
          ∑ _κ : (Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1)), (distance_squared_bound_property : ℝ) * s :=
        Finset.sum_le_sum fun κ _ => (bilinear_form_action_on_f_i κ).2.2
      rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul] at h1
      have h2 : ((K * distance_squared_bound_property + 1 : ℕ) : ℝ) * s = (K : ℝ) * ((distance_squared_bound_property : ℝ) * s) + s := by push_cast; ring
      rw [h2]
      linarith
    obtain ⟨norm_quotient_bound, hD0⟩ : ∃ norm_quotient_bound, norm_quotient_bound = G ((g + 2) ^ 4) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = norm_quotient_bound * (K * distance_squared_bound_property + 1) := ⟨_, rfl⟩
    obtain ⟨denominator_clearing, denom_clearing⟩ : ∃ denominator_clearing, denominator_clearing = norm_quotient_bound + H + (norm_quotient_bound + 1) ^ (S.r + 1) := ⟨_, rfl⟩
    have haS : ∀ b κ, bounded_complexity_bigraded_wronskian_height denominator_clearing s (a b κ) := fun b κ => by
      obtain ⟨hd, hh⟩ := (ha b).2 κ
      have hh' : polynomial_log_height (a b κ) ≤ (H : ℝ) * s := by
        calc polynomial_log_height (a b κ) ≤ G ((g + 2) ^ 4) * (∑ κ, polynomial_log_height (f κ) + finrank ℚ S.k) := hh
          _ ≤ G ((g + 2) ^ 4) * (((K * distance_squared_bound_property + 1 : ℕ) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left summable_bound (Nat.cast_nonneg _)
          _ = (H : ℝ) * s := by rw [hH, hD0]; push_cast; ring
      have := degree_height_bound (hd.trans hD0.symm.le) hh' hs0
      rw [denom_clearing]
      simpa [Fintype.card_fin] using this
    obtain ⟨existence_of_good_step, zeta_derivation⟩ : ∃ existence_of_good_step, existence_of_good_step = 2 * (S.r + 1 + 1) ^ 2 * (denominator_clearing + 2 * g) := ⟨_, rfl⟩
    have w_in_s : ∀ b J, bounded_complexity_bigraded_wronskian_height existence_of_good_step s (masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a b) J) := fun b J => by
      have := bounded_complexity_bigraded_wronskian_height.growth_bound_finset_sum hs Finset.univ
        (f := fun b' => a b (.inl (J, b')) * X b' ^ (2 * g - 2 * (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)).totalDegree)) (C := denominator_clearing + 2 * g)
        fun b' _ => by
          have h := (haS b (.inl (J, b'))).bounded_X_pow_mul b' (2 * g - 2 * (const_map_witt_vector_valuation_filtration_2 (existence_of_lattice_with_height_bound J orthogonal_pair_l)).totalDegree) hs0
          rw [mul_comm (X b' ^ _) _] at h
          exact h.mono (C' := denominator_clearing + 2 * g) (by omega) hs0
      rw [Finset.card_univ, Fintype.card_fin, ← zeta_derivation] at this
      exact this
    obtain ⟨monomial_decomposition, h_monomial_decomp⟩ : ∃ monomial_decomposition, monomial_decomposition = (existence_of_good_step + ring_hom_commutes + 1) ^ 4 := ⟨_, rfl⟩
    obtain ⟨mv_poly_subst_adjoin, h_mv_poly_subst_adjoin⟩ : ∃ mv_poly_subst_adjoin, mv_poly_subst_adjoin = 2 * (Fintype.card ι₁ + 1) ^ 2 * monomial_decomposition := ⟨_, rfl⟩
    have bilinear_form_action_on_e_j : bounded_complexity_bigraded_wronskian_height mv_poly_subst_adjoin s (wronskian_sum_expression g orthogonal_pair_l existence_of_lattice_with_height_bound (a b) i l) := by
      have := bounded_complexity_bigraded_wronskian_height.growth_bound_finset_sum hs Finset.univ
        (f := fun J => masked_perturbed_ratio_flat_main_constructions g orthogonal_pair_l existence_of_lattice_with_height_bound (a b) J * wronskian_pair_term (existence_of_lattice_with_height_bound J) orthogonal_pair_l i l) (C := monomial_decomposition) fun J _ => by
          rw [h_monomial_decomp]
          exact (w_in_s b J).mul hs (q_in_set J i l)
      rw [Finset.card_univ, Fintype.card_fin, ← h_mv_poly_subst_adjoin] at this
      exact this
    have hbound : mv_poly_subst_adjoin ≤ G' g := by
      have hG := left_kernel_of_one_minus_eps.1
      have q_times_H1_times_exp_le_H1_pi : ∀ {x}, x ≤ g → x ≤ G^[2] g := fun hx => hx.trans (hG.le_iterate_self 2 g)
      have c2 : ∀ {x}, x ≤ 1000 → x ≤ G^[2] g := fun hx => hx.trans (hG.thousand_le_double_iterate g)
      have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
      have c : ∀ {x} j, x ≤ 1000 → 2 ≤ j → x ≤ G^[j] g := fun j hx hj => up (c2 hx) hj
      have e1 : g + 1 ≤ G^[3] g := hG.c_plus_8_le_C (q_times_H1_times_exp_le_H1_pi le_rfl) (c2 (by norm_num))
      have scaled_lambda : S.r + 1 ≤ G^[3] g := hG.c_plus_8_le_C (q_times_H1_times_exp_le_H1_pi (by omega)) (c2 (by norm_num))
      have e2 : S.r + 1 + (S.r + 1) ≤ G^[4] g := hG.c_plus_8_le_C scaled_lambda scaled_lambda
      have eval_one_neg_three_sum_twelve : (g + 1) ^ (S.r + 1 + (S.r + 1)) ≤ G^[5] g := hG.two_pow_q_le_C (up e1 (by norm_num)) e2
      have eval_one_plus_three_sum_twelve : C0 ≤ G^[6] g := by
        rw [valuation_compat_4]
        exact hG.c_plus_8_le_C (up e1 (by norm_num)) eval_one_neg_three_sum_twelve
      have eval_zero_neg_poly_eq_t_minus_three_sq : C1 ≤ G^[10] g := by
        rw [spectrum_map_comp]
        have a1 : C0 + 1 ≤ G^[7] g := hG.c_plus_8_le_C eval_one_plus_three_sum_twelve (c 6 (by norm_num) (by norm_num))
        have a2 : (C0 + 1) ^ 2 ≤ G^[8] g := hG.two_pow_q_le_C a1 (c 7 (by norm_num) (by norm_num))
        have a3 : (C0 + 1) ^ 2 + 1 ≤ G^[9] g := hG.c_plus_8_le_C a2 (c 8 (by norm_num) (by norm_num))
        exact hG.two_pow_q_le_C a3 (c 9 (by norm_num) (by norm_num))
      have eval_zero_neg_poly_eq_three_t_minus_one_sq : galois_ring_of_integers ≤ G^[13] g := by
        rw [implication_chain_2]
        have a1 : C1 + C1 ≤ G^[11] g := hG.c_plus_8_le_C eval_zero_neg_poly_eq_t_minus_three_sq eval_zero_neg_poly_eq_t_minus_three_sq
        have a2 : C1 + C1 + 1 ≤ G^[12] g := hG.c_plus_8_le_C a1 (c 11 (by norm_num) (by norm_num))
        exact hG.two_pow_q_le_C a2 (c 12 (by norm_num) (by norm_num))
      have h_weight_4 : ring_hom_commutes ≤ G^[15] g := by
        rw [valuation_bound_7]
        exact hG.entropy_subadditive (c 14 (by norm_num) (by norm_num)) (hG.c_plus_8_le_C eval_zero_neg_poly_eq_three_t_minus_one_sq eval_zero_neg_poly_eq_three_t_minus_one_sq)
      have eg : 2 * g ≤ G^[3] g := hG.entropy_subadditive (c2 (by norm_num)) (q_times_H1_times_exp_le_H1_pi le_rfl)
      have opaque_ten_hypothesis_implication_chain : distance_squared_bound_property ≤ G^[14] g := by
        rw [nonarch_absval_prop]
        exact hG.c_plus_8_le_C eval_zero_neg_poly_eq_three_t_minus_one_sq (up eg (by norm_num))
      have nonvanishing_product_lambda_action_and_filtration : (g + 2) ^ 4 ≤ G^[4] g :=
        hG.two_pow_q_le_C (hG.c_plus_8_le_C (q_times_H1_times_exp_le_H1_pi le_rfl) (c2 (by norm_num))) (c 3 (by norm_num) (by norm_num))
      have hKP : K ≤ (g + 2) ^ 4 := by
        have h := hcard
        rw [← hK] at h
        exact le_trans (Nat.le_add_left K _) (le_trans (Nat.le_add_right _ (2 * g)) h)
      have bilinear_vanishing_main_implication : K ≤ G^[4] g := hKP.trans nonvanishing_product_lambda_action_and_filtration
      have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : norm_quotient_bound ≤ G^[5] g := by
        rw [hD0]
        exact hG.iterate_bound_apply_g nonvanishing_product_lambda_action_and_filtration
      have h_block_one : H ≤ G^[17] g := by
        rw [hH]
        have a1 : K * distance_squared_bound_property ≤ G^[15] g := hG.entropy_subadditive (up bilinear_vanishing_main_implication (by norm_num)) opaque_ten_hypothesis_implication_chain
        have a2 : K * distance_squared_bound_property + 1 ≤ G^[16] g := hG.c_plus_8_le_C a1 (c 15 (by norm_num) (by norm_num))
        exact hG.entropy_subadditive (up frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant (by norm_num)) a2
      have h_off_diag_zero_2 : denominator_clearing ≤ G^[19] g := by
        rw [denom_clearing]
        have a1 : norm_quotient_bound + H ≤ G^[18] g := hG.c_plus_8_le_C (up frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant (by norm_num)) h_block_one
        have a2 : norm_quotient_bound + 1 ≤ G^[6] g := hG.c_plus_8_le_C frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant (c 5 (by norm_num) (by norm_num))
        have a3 : (norm_quotient_bound + 1) ^ (S.r + 1) ≤ G^[7] g := hG.two_pow_q_le_C a2 (up scaled_lambda (by norm_num))
        exact hG.c_plus_8_le_C a1 (up a3 (by norm_num))
      have dot_product_expand : existence_of_good_step ≤ G^[21] g := by
        rw [zeta_derivation]
        have a1 : denominator_clearing + 2 * g ≤ G^[20] g := hG.c_plus_8_le_C h_off_diag_zero_2 (up eg (by norm_num))
        have a2 : S.r + 1 + 1 ≤ G^[4] g := hG.c_plus_8_le_C scaled_lambda (c 3 (by norm_num) (by norm_num))
        have a3 : (S.r + 1 + 1) ^ 2 ≤ G^[5] g := hG.two_pow_q_le_C a2 (c 4 (by norm_num) (by norm_num))
        have a_le_t_minus_invR_times_J_with_Q : 2 * (S.r + 1 + 1) ^ 2 ≤ G^[6] g := hG.entropy_subadditive (c 5 (by norm_num) (by norm_num)) a3
        exact hG.entropy_subadditive (up a_le_t_minus_invR_times_J_with_Q (by norm_num)) a1
      have monomial_le_g : monomial_decomposition ≤ G^[24] g := by
        rw [h_monomial_decomp]
        have a1 : existence_of_good_step + ring_hom_commutes ≤ G^[22] g := hG.c_plus_8_le_C dot_product_expand (up h_weight_4 (by norm_num))
        have a2 : existence_of_good_step + ring_hom_commutes + 1 ≤ G^[23] g := hG.c_plus_8_le_C a1 (c 22 (by norm_num) (by norm_num))
        exact hG.two_pow_q_le_C a2 (c 23 (by norm_num) (by norm_num))
      have noetherian_factorization : Fintype.card ι₁ ≤ K := by
        rw [hK]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
      have h_exp_identity : mv_poly_subst_adjoin ≤ G^[25] g := by
        rw [h_mv_poly_subst_adjoin]
        have a1 : Fintype.card ι₁ + 1 ≤ G^[5] g := hG.c_plus_8_le_C (noetherian_factorization.trans bilinear_vanishing_main_implication) (c 4 (by norm_num) (by norm_num))
        have a2 : (Fintype.card ι₁ + 1) ^ 2 ≤ G^[6] g := hG.two_pow_q_le_C a1 (c 5 (by norm_num) (by norm_num))
        have a3 : 2 * (Fintype.card ι₁ + 1) ^ 2 ≤ G^[7] g := hG.entropy_subadditive (c 6 (by norm_num) (by norm_num)) a2
        exact hG.entropy_subadditive (up a3 (by norm_num)) monomial_le_g
      exact left_kernel_of_one_minus_eps.lift.le h_exp_identity (by norm_num)
    exact ⟨bilinear_form_action_on_e_j.1.trans hbound, bilinear_form_action_on_e_j.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) hs0)⟩

end valuation_height_bounds_3.derivation_height_main
