import Proofs.witt_vector_filtration_6
import Proofs.number_field_height_bounds
import Proofs.canonical_height_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.height_bound_implications.ratio_in_submodule number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize cone_lift_structure independent_pair_structure coordinate_dependence)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions height_bound_from_witness)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

private theorem height_nonneg_witt_vector_valuation_filtration_3_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_bound_by_max_witt_vector_valuation_filtration_3_2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : mean_log_abs_norm x ≤ log_house x := by
  have h := ((bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold mean_log_abs_norm
  rw [div_le_iff₀ hd]
  linarith

private theorem mv_poly_eval_rename_commutes {γ ι φ μ S : Type} [CommRing S] (c : Option γ → S)
    (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → S) (j : μ) (P : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) :
    ring_hom_from_pq c x (rename (sum_map_id_inl j) P) = ring_hom_from_pq c (Sum.elim (fun o => x (.inl o)) fun v => x (.inr (j, v))) P := by
  simp only [ring_hom_from_pq, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  rcases v with o | o | v <;> rfl


theorem schmidt_subspace_main_theorem (lift_scale_factor : degree_function_properties) (denominator : height_discriminant_bounds) (f_is_additive : primcodable_structure.polynomial_l1_norm_height)
    {index_type_b_index_type_construction quasi_regular_sequence type_g : ℕ → ℕ} (input : multi_family_witt_condition index_type_b_index_type_construction) (formula : number_field_reduction quasi_regular_sequence) (merge : uniform_filtration_lift_structure.existence_of_numerator_denominator_decomposition type_g)
    {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ] [Fintype κ]
    [Nonempty μ] (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ) (n k len h_nat_sum_eq g₀ block_assembly_clm half_deriv_weierstrass_p_weierstrass_curve_parametrization B B' H : ℕ) (P : ℝ) (fg_implies_finite_span : ℕ → μ)
    (den cof : μ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (num : μ → coordinate_dependence ζ φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ) (hn : 0 < n)
    (hchain : ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, 𝒜.witt_vector_condition_witt_vector_construction p n k len fg_implies_finite_span c)
    (hpres : ∀ j, cone_lift_structure (𝒜.exp_linear_map j) (n * k) 0 (den j) (cof j) (num j))
    (h_one_le_rho : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → R) (c : γ → R)
      (t : ι → R), (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      ∀ i, ring_hom_from_pq c' x (ρ' i) = (c' none * x (.inl none)) ^ h_nat_sum_eq * ring_hom_from_pq c t (𝒜.ρ i))
    (h_sum_bound_10 : n + k + card φ + card μ ≤ h_nat_sum_eq) (h_size_parameter : 𝒜.size_bound_class h_nat_sum_eq)
    (h_bounded_height_3 : ∀ j, bounded_height_number_field_conditions h_nat_sum_eq (den j) ∧ bounded_height_number_field_conditions h_nat_sum_eq (cof j) ∧ ∀ l, bounded_height_number_field_conditions h_nat_sum_eq (num j l)) (coeff_zero_ne : index_type_b_index_type_construction h_nat_sum_eq ≤ block_assembly_clm)
    (hyL : n + len + card (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) + card (μ × coordinate_dependence ζ φ) + card κ ≤ half_deriv_weierstrass_p_weierstrass_curve_parametrization)
    (hyg : half_deriv_weierstrass_p_weierstrass_curve_parametrization ≤ block_assembly_clm) (hden : bounded_height_number_field_conditions block_assembly_clm (∏ j, rename (sum_map_id_inl j) (den j)))
    (hnum : ∀ l : μ × coordinate_dependence ζ φ, bounded_height_number_field_conditions block_assembly_clm
      (rename (sum_map_id_inl l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (sum_map_id_inl j) (den j)))
    (num_den_bound : ∀ i, bounded_height_number_field_conditions block_assembly_clm (ρ' i)) (hB : quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization = B) (hB1 : 1 ≤ B)
    (hg₀ : card ζ + card φ + n * k ≤ g₀) (hH : H ≤ g₀) (hN : 4 * type_g g₀ + 4 ≤ block_assembly_clm)
    (algebra_map_mem_2 : k < block_assembly_clm) (h_gamma_in_lattice : card γ + 2 ≤ block_assembly_clm) (h_intro_46 : card ι * k + 2 ≤ block_assembly_clm) (hBB' : B ≤ B')
    (hP : 3 * ((block_assembly_clm : ℝ) + 2) ^ B ≤ P)
    (h_log_height_sum : ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F), 1 ≤ J →
      (∀ a, ht (c a) ≤ J) → (∀ l, ht (t l) ≤ k * J) → ring_hom_from_pq c t 𝒜.D ≠ 0 →
      (∀ j f i, ht (ring_hom_from_pq c t (𝒜.z j f i) / ring_hom_from_pq c t 𝒜.D) ≤ H * J) ∧
        ∀ j f, ht (ring_hom_from_pq c t (𝒜.β j f) / ring_hom_from_pq c t 𝒜.D) ≤ H * J) :
    ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
      (b : μ → FinitePlace F → φ), P * (field_jacobian_criterion_main.conductor_sum c + height_bound_threshold B' F) ≤ J → (∀ l, ht (t l) ≤ k * J) →
      ring_hom_from_pq c t 𝒜.D ≠ 0 → (∀ j f, ring_hom_from_pq c t (𝒜.β j f) ≠ 0) → (∀ i, ring_hom_from_pq c t (𝒜.ρ i) = 0) →
      (∀ j (w : InfinitePlace F) i, w (ring_hom_from_pq c t (𝒜.z j (a j w) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
      (∀ j (w : FinitePlace F) i, w (ring_hom_from_pq c t (𝒜.z j (b j w) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
      ¬ ∀ i < len, finrank ℚ F * J ≤
        logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => ring_hom_from_pq c t (𝒜.β (fg_implies_finite_span i) f) / ring_hom_from_pq c t 𝒜.D) (a (fg_implies_finite_span i)) (b (fg_implies_finite_span i)) := by
  classical
  subst hB
  obtain ⟨N, three_n_le_gn, h_sum_pow_bound⟩ := merge ζ φ (n * k) g₀ (H : ℝ) hg₀ (by exact_mod_cast hH)
  intro F _ _ J c t a b left_kernel_of_one_minus_eps h_norm_sq_nonneg hD hβ hρ hinf hfin horder
  have house := bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3
  have log_house_nonneg_2 : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((house F).2 x 0).2.2.2.1
  have inj := IsFractionRing.injective (𝓞 F) F
  have kernel_nonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs1 : 1 ≤ height_bound_threshold B' F := ((lift_scale_factor F).2 B').1
  have hfE : height_bound_constant_def F ≤ height_bound_threshold B' F := by
    rw [← (lift_scale_factor F).1]; exact ((lift_scale_factor F).2 1).2.2 _ (hB1.trans hBB')
  have h_height_bound_19 : 1 ≤ height_bound_constant_def F := by rw [← (lift_scale_factor F).1]; exact ((lift_scale_factor F).2 1).1
  have hsB : height_bound_threshold (quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) F ≤ height_bound_threshold B' F := ((lift_scale_factor F).2 _).2.2 _ hBB'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((block_assembly_clm : ℝ) + 2) ^ quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization := ⟨_, rfl⟩
  have h_comp_ne_zero : (0 : ℝ) ≤ block_assembly_clm := Nat.cast_nonneg block_assembly_clm
  have term_oibpae : (block_assembly_clm : ℝ) + 2 ≤ Q := by
    rw [hQ]; exact le_self_pow₀ (by linarith) (by omega)
  have h_log_height_nonneg_2 : 0 < Q := by linarith
  have hN' : 4 * (N : ℝ) + 4 ≤ block_assembly_clm := by
    have : 4 * N + 4 ≤ block_assembly_clm := by omega
    exact_mod_cast this
  have sum_abs_nonneg : 0 ≤ ∑ x, ht (c x) := Finset.sum_nonneg fun x _ => height_nonneg_witt_vector_valuation_filtration_3_3 _
  have term_ckstkk : field_jacobian_criterion_main.conductor_sum c = 1 + ∑ x, ht (c x) := rfl
  have hPQ : 3 * Q * (field_jacobian_criterion_main.conductor_sum c + height_bound_threshold B' F) ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right (hQ ▸ hP) (by linarith)) left_kernel_of_one_minus_eps
  have hQs : 2 * height_bound_threshold B' F ≤ Q * height_bound_threshold B' F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have log_height_bound_5 : 2 * field_jacobian_criterion_main.conductor_sum c ≤ Q * field_jacobian_criterion_main.conductor_sum c :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ1 : 1 ≤ J := by linarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have height_bound_le_j : height_bound_constant_def F ≤ J := by linarith
  have h_sum_ne_zero : Q * (∑ x, ht (c x) + 2 * height_bound_constant_def F) ≤ J := by
    have h1 : Q * ∑ x, ht (c x) ≤ Q * field_jacobian_criterion_main.conductor_sum c :=
      mul_le_mul_of_nonneg_left (by linarith) h_log_height_nonneg_2.le
    have h2 : Q * height_bound_constant_def F ≤ Q * height_bound_threshold B' F := mul_le_mul_of_nonneg_left hfE h_log_height_nonneg_2.le
    linarith
  have h_height_bound_le_2 : Q * height_bound_threshold (quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) F ≤ J := by
    have h1 : Q * height_bound_threshold (quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) F ≤ Q * height_bound_threshold B' F := mul_le_mul_of_nonneg_left hsB h_log_height_nonneg_2.le
    linarith
  have log_height_division_bound : ∀ x : ℝ, Q * x ≤ J → x ≤ 1 / Q * J := fun x h => by
    rw [one_div_mul_eq_div, le_div_iff₀' h_log_height_nonneg_2]; exact h
  have h_rho_lower_bound : ∑ x, ht (c x) + 2 * height_bound_constant_def F ≤ 1 / Q * J := log_height_division_bound _ h_sum_ne_zero
  have h_extra_16 : ∀ x, ht (c x) ≤ J := fun x => by
    have h1 : ht (c x) ≤ ∑ x, ht (c x) :=
      Finset.single_le_sum (fun y _ => height_nonneg_witt_vector_valuation_filtration_3_3 (c y)) (Finset.mem_univ x)
    linarith
  have hcg : ∑ x, ht (c x) + 2 * height_bound_constant_def F ≤ block_assembly_clm * J := by
    have h1 : 1 / Q * J ≤ J := by
      rw [one_div_mul_eq_div, div_le_iff₀ h_log_height_nonneg_2]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Q by linarith) j_squared_eq_neg_one.le
      linarith
    have h2 : 1 * J ≤ block_assembly_clm * J := mul_le_mul_of_nonneg_right (by linarith) j_squared_eq_neg_one.le
    linarith
  have h12 : 12 * (N * height_bound_constant_def F) ≤ J := by
    have h1 : 4 * (N : ℝ) * height_bound_constant_def F ≤ Q * height_bound_constant_def F :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Q * height_bound_constant_def F ≤ Q * height_bound_threshold B' F := mul_le_mul_of_nonneg_left hfE h_log_height_nonneg_2.le
    linarith
  have abs_norm_pos_2 : (N : ℝ) * J ≤ block_assembly_clm * J := mul_le_mul_of_nonneg_right (by linarith) j_squared_eq_neg_one.le
  have gj_nonneg : 1 / (block_assembly_clm : ℝ) * J ≤ J / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) j_squared_eq_neg_one.le
  obtain ⟨relation_compose, point_y_coordinate, h_witness_113, denominator_property, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, opaque_satisfies_relation_at_tau, h_degree_bound_7, denom_transfer, specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz⟩ := denominator F ι Finset.univ t
  have h_teichmuller_zero : ∑ l ∈ Finset.univ, ht (t l) + 2 * height_bound_constant_def F ≤ block_assembly_clm * J := by
    have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card ι * (k * J) :=
      calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : ι, (k : ℝ) * J := Finset.sum_le_sum fun l _ => h_norm_sq_nonneg l
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_card_bound_28 : (card ι : ℝ) * k + 2 ≤ block_assembly_clm := by exact_mod_cast h_intro_46
    have h1 := mul_le_mul_of_nonneg_right h_card_bound_28 j_squared_eq_neg_one.le
    linarith
  obtain ⟨hz, quot_bound⟩ := h_log_height_sum F J c t hJ1 h_extra_16 h_norm_sq_nonneg hD
  have hm := fun j : μ => h_sum_pow_bound F J (fun f i => ring_hom_from_pq c t (𝒜.z j f i) / ring_hom_from_pq c t 𝒜.D)
    (fun f => ring_hom_from_pq c t (𝒜.β j f) / ring_hom_from_pq c t 𝒜.D) (a j) (b j) height_bound_le_j (hz j)
    (fun f => ⟨div_ne_zero (hβ j f) hD, quot_bound j f⟩) (hfin j) (hinf j)
  choose nn ww tail_2 gg lie_ideal_dimension_bounds universal_condition symplectic_cond choose_symplectic lie_ideal_dim_bound h_m_le_j using hm
  have h_nonneg_5 : ∀ j, 0 ≤ choose_symplectic j ∧ 0 ≤ lie_ideal_dim_bound j := fun j => by
    obtain ⟨norm_sq_bound_2, hyg, -, -, -, -, -, -, -, hS0, -, -⟩ := h_m_le_j j
    obtain ⟨pair_zero_eq_eq, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    exact ⟨(log_house_nonneg_2 _).trans (norm_sq_bound_2 pair_zero_eq_eq true).2.1, (log_house_nonneg_2 _).trans (hyg pair_zero_eq_eq).1⟩
  let cs : Option γ → 𝓞 F := fun o => o.elim relation_compose point_y_coordinate
  let off_diagonal_block : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × coordinate_dependence ζ φ → 𝓞 F := Sum.elim
    (Sum.elim (fun o => o.elim mt opaque_satisfies_relation_at_tau)
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then tail_2 q.1 r.1 else if r.2 = 3 then gg q.1 r.1 else nn q.1 r.1 (decide (r.2 = 1)))
        (fun r => if r = 0 then lie_ideal_dimension_bounds q.1 else universal_condition q.1) q.2))
    (fun l => l.2.elim (symplectic_cond l.1) fun r => ww l.1 r.1 r.2.1 r.2.2)
  let τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × coordinate_dependence ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (block_assembly_clm : ℝ))
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then lie_ideal_dim_bound q.1 / J else if r.2 = 3 then (block_assembly_clm : ℝ) else choose_symplectic q.1 / J)
        (fun r => if r = 0 then (block_assembly_clm : ℝ) else log_house (universal_condition q.1) / J) q.2))
    (fun l => l.2.elim (block_assembly_clm : ℝ) fun _ => choose_symplectic l.1 / J)
  let xj : μ → independent_pair_structure ι φ → 𝓞 F := fun j =>
    Sum.elim (fun o => off_diagonal_block (.inl (.inl o))) fun v => off_diagonal_block (.inl (.inr (j, v)))
  have v_le_bound_expr : ∀ j P, ring_hom_from_pq cs (off_diagonal_block ∘ Sum.inl) (rename (sum_map_id_inl j) P) = ring_hom_from_pq cs (xj j) P :=
    fun j P => mv_poly_eval_rename_commutes cs _ j P
  have weighted_monomial_function : ∀ j, ring_hom_from_pq cs (xj j) (den j) ≠ 0 ∧
      ∀ o, ring_hom_from_pq cs (xj j) (den j) * off_diagonal_block (.inr (j, o)) = ring_hom_from_pq cs (xj j) (num j o) := by
    intro j
    obtain ⟨norm_sq_bound_2, hyg, h_17, fiber_product, h_bound_54, obtain_witness_2, omega1_relation, h_last_16, obtain_component_2, hS0, fiber_product_construction, hnorm⟩ := h_m_le_j j
    have hxd : ∀ f s, xj j (independent_pair_structure.mk_n_pair f s) = nn j f s := by intro f s; cases s <;> rfl
    have hx2 : ∀ f, xj j (.inr (.inl (f, 2))) = tail_2 j f := fun f => rfl
    have hx3 : ∀ f, xj j (.inr (.inl (f, 3))) = gg j f := fun f => rfl
    have hP := (hpres j F (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v))).2 c t 0
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz l (Finset.mem_univ _)).1)
      (by simp [poly_eval_via_split_hom, multivariate_polynomial_data_witt_vector_valuation_filtration_3.exp_linear_map])
    simp only [multivariate_polynomial_data_witt_vector_valuation_filtration_3.exp_linear_map, poly_eval_via_split_hom, Polynomial.eval₂_C] at hP
    obtain ⟨h_first_component_4, -, h_p_witness⟩ := hP
    have h_tau_3 := fun r s => bounded_height_framework_2.V.number_field_p_adic_transfer.gl_final_implication.bilinear_form_expansion_height_multivariate_poly_evaluation_bounds (n * k)
      (fun v => algebraMap (𝓞 F) F (xj j v)) (ring_hom_from_pq c t 𝒜.D) (fun f => ring_hom_from_pq c t (𝒜.β j f)) hD (hβ j) r s
    have hS : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 2)))) *
        algebraMap (𝓞 F) F (xj j (independent_pair_structure.mk_n_pair f true)) ^ (n * k) /
          (ring_hom_from_pq c t (𝒜.β j f) / ring_hom_from_pq c t 𝒜.D) =
        ∑ f, (tail_2 j f : F) * nn j f true ^ (n * k) / (ring_hom_from_pq c t (𝒜.β j f) / ring_hom_from_pq c t 𝒜.D) := by
      simp only [hx2, hxd]
      try rfl
    have det_diophantine : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 3)))) *
        algebraMap (𝓞 F) F (xj j (independent_pair_structure.mk_n_pair f false)) ^ (n * k) /
          (ring_hom_from_pq c t (𝒜.β j f) / ring_hom_from_pq c t 𝒜.D) =
        ∑ f, (gg j f : F) * nn j f false ^ (n * k) / (ring_hom_from_pq c t (𝒜.β j f) / ring_hom_from_pq c t 𝒜.D) := by
      simp only [hx3, hxd]
      try rfl
    have H_product_rule : ∏ f, ring_hom_from_pq c t (𝒜.β j f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ j f
    have hunit : IsUnit (ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v)) (den j)) := by
      refine h_first_component_4.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ j f),
        ?_, ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_witness_113)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_degree_bound_7)
      · intro f s
        rw [hxd]
        exact isUnit_iff_ne_zero.mpr (kernel_nonzero (norm_sq_bound_2 f s).1)
      · intro r
        fin_cases r
        · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_bound_54)
        · exact isUnit_iff_ne_zero.mpr (kernel_nonzero omega1_relation)
      · rw [h_tau_3, hS]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
    have hden : algebraMap (𝓞 F) F (ring_hom_from_pq cs (xj j) (den j)) =
        ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v)) (den j) :=
      bounded_height_framework_2.V.number_field_p_adic_transfer.gl_final_implication.split_eval_commutes_algebra_map _ _ _
    have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (off_diagonal_block (.inr (j, l))))).mpr ⟨fun f s i => by
        change ring_hom_from_pq c t 𝒜.D * algebraMap (𝓞 F) F (ww j f s i) = _
        have hw : algebraMap (𝓞 F) F (ww j f s i) = algebraMap (𝓞 F) F (nn j f s) *
            (ring_hom_from_pq c t (𝒜.z j f i) / ring_hom_from_pq c t 𝒜.D) := ((norm_sq_bound_2 f s).2.2 i).1
        rw [hxd, hw]
        field_simp, by
        rw [h_tau_3, h_tau_3, hS, det_diophantine]
        change algebraMap (𝓞 F) F (universal_condition j) * _ =
          algebraMap (𝓞 F) F (lie_ideal_dimension_bounds j) * (_ + algebraMap (𝓞 F) F (symplectic_cond j) * _)
        linear_combination (∏ f, ring_hom_from_pq c t (𝒜.β j f)) * fiber_product_construction⟩
    refine ⟨fun h0 => hunit.ne_zero (by rw [← hden, h0, map_zero]), fun o => inj ?_⟩
    rw [map_mul, hden, bounded_height_framework_2.V.number_field_p_adic_transfer.gl_final_implication.split_eval_commutes_algebra_map]
    exact hrel o
  have existence_special_eigenvector : solution_size_constraints (∏ j, rename (sum_map_id_inl j) (den j))
      (fun l : μ × coordinate_dependence ζ φ => rename (sum_map_id_inl l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
        rename (sum_map_id_inl j) (den j)) block_assembly_clm (quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) (1 / ((block_assembly_clm : ℝ) + 2) ^ quasi_regular_sequence half_deriv_weierstrass_p_weierstrass_curve_parametrization) J cs off_diagonal_block τ relation_compose := by
    rw [← hQ]
    refine ⟨log_height_division_bound _ h_height_bound_le_2, ?_, ?_, ?_, ?_, ⟨h_witness_113, (height_bound_by_max_witt_vector_valuation_filtration_3_2 relation_compose).trans (denominator_property.trans hcg)⟩⟩
    · intro o
      cases o with
      | none => exact denominator_property.trans h_rho_lower_bound
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_rho_lower_bound
    · rintro ((o | ⟨j, ⟨f, r⟩ | r⟩) | ⟨j, o⟩)
      · cases o with
        | none => exact ⟨denom_transfer.trans h_teichmuller_zero, le_rfl⟩
        | some l => exact ⟨(specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz l (Finset.mem_univ _)).2.trans h_teichmuller_zero, le_rfl⟩
      · obtain ⟨norm_sq_bound_2, hyg, h_17, fiber_product, -⟩ := h_m_le_j j
        fin_cases r
        · refine ⟨?_, ?_⟩
          · change log_house (nn j f false) ≤ choose_symplectic j / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound_2 f false).2.1
          · change choose_symplectic j / J ≤ block_assembly_clm
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_17.trans abs_norm_pos_2
        · refine ⟨?_, ?_⟩
          · change log_house (nn j f true) ≤ choose_symplectic j / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound_2 f true).2.1
          · change choose_symplectic j / J ≤ block_assembly_clm
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_17.trans abs_norm_pos_2
        · refine ⟨?_, ?_⟩
          · change log_house (tail_2 j f) ≤ lie_ideal_dim_bound j / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · change lie_ideal_dim_bound j / J ≤ block_assembly_clm
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact fiber_product.trans abs_norm_pos_2
        · refine ⟨?_, le_rfl⟩
          change log_house (gg j f) ≤ block_assembly_clm * J
          exact (hyg f).2.trans abs_norm_pos_2
      · obtain ⟨-, -, -, -, -, obtain_witness_2, -, h_last_16, -⟩ := h_m_le_j j
        fin_cases r
        · refine ⟨?_, le_rfl⟩
          change log_house (lie_ideal_dimension_bounds j) ≤ block_assembly_clm * J
          exact obtain_witness_2.trans abs_norm_pos_2
        · refine ⟨?_, ?_⟩
          · change log_house (universal_condition j) ≤ log_house (universal_condition j) / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
          · change log_house (universal_condition j) / J ≤ block_assembly_clm
            rw [div_le_iff₀ j_squared_eq_neg_one]
            exact (h_last_16.trans (mul_le_mul_of_nonneg_left height_bound_le_j (Nat.cast_nonneg N))).trans abs_norm_pos_2
      · obtain ⟨norm_sq_bound_2, -, h_17, -, -, -, -, -, obtain_component_2, -⟩ := h_m_le_j j
        cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house (symplectic_cond j) ≤ block_assembly_clm * J
          exact obtain_component_2.trans abs_norm_pos_2
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change log_house (ww j f s i) ≤ choose_symplectic j / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound_2 f s).2.2 i).2
          · change choose_symplectic j / J ≤ block_assembly_clm
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_17.trans abs_norm_pos_2
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [v_le_bound_expr]; exact (weighted_monomial_function j).1
    · rintro ⟨j, o⟩
      change ring_hom_from_pq cs (off_diagonal_block ∘ Sum.inl) (∏ j, rename (sum_map_id_inl j) (den j)) * off_diagonal_block (.inr (j, o)) =
        ring_hom_from_pq cs (off_diagonal_block ∘ Sum.inl) (rename (sum_map_id_inl j) (num j o) * ∏ j' ∈ Finset.univ.erase j,
          rename (sum_map_id_inl j') (den j'))
      rw [map_prod, map_mul, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [v_le_bound_expr]
      rw [mul_right_comm, (weighted_monomial_function j).2 o]
  have h_degree_bound_14 : ∀ i, ring_hom_from_pq cs (off_diagonal_block ∘ Sum.inl) (ρ' i) = 0 := by
    intro i
    apply inj
    have h := h_one_le_rho F (fun g => algebraMap (𝓞 F) F (cs g)) (fun l => algebraMap (𝓞 F) F ((off_diagonal_block ∘ Sum.inl) l)) c t
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz l (Finset.mem_univ _)).1) i
    rw [bounded_height_framework_2.V.number_field_p_adic_transfer.gl_final_implication.split_eval_commutes_algebra_map, h, hρ i, mul_zero, map_zero]
  have hγ : ∀ i < len, 0 ≤ log_house (universal_condition (fg_implies_finite_span i)) / J + lie_ideal_dim_bound (fg_implies_finite_span i) / J + ((n * k : ℕ) : ℝ) * (choose_symplectic (fg_implies_finite_span i) / J) ∧
      (log_house (universal_condition (fg_implies_finite_span i)) / J + lie_ideal_dim_bound (fg_implies_finite_span i) / J + ((n * k : ℕ) : ℝ) * (choose_symplectic (fg_implies_finite_span i) / J) + 1 / block_assembly_clm) * J ≤
        mean_log_abs_norm (off_diagonal_block (.inl (.inr (fg_implies_finite_span i, .inr 0)))) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, h_last_16, -, -, -, hnorm⟩ := h_m_le_j (fg_implies_finite_span i)
    refine ⟨add_nonneg (add_nonneg (div_nonneg (log_house_nonneg_2 _) j_squared_eq_neg_one.le) (div_nonneg (h_nonneg_5 _).2 j_squared_eq_neg_one.le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (h_nonneg_5 _).1 j_squared_eq_neg_one.le)), ?_⟩
    change _ ≤ mean_log_abs_norm (lie_ideal_dimension_bounds (fg_implies_finite_span i))
    have specialized_chart_implication : J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => ring_hom_from_pq c t (𝒜.β (fg_implies_finite_span i) f) / ring_hom_from_pq c t 𝒜.D) (a (fg_implies_finite_span i)) (b (fg_implies_finite_span i)) /
        finrank ℚ F := by
      rw [le_div_iff₀ moller_character_formula]; linarith only [horder i hi]
    have expand : (log_house (universal_condition (fg_implies_finite_span i)) / J + lie_ideal_dim_bound (fg_implies_finite_span i) / J + ((n * k : ℕ) : ℝ) * (choose_symplectic (fg_implies_finite_span i) / J) + 1 / block_assembly_clm) * J =
        log_house (universal_condition (fg_implies_finite_span i)) + lie_ideal_dim_bound (fg_implies_finite_span i) + ((n * k : ℕ) : ℝ) * choose_symplectic (fg_implies_finite_span i) + 1 / block_assembly_clm * J := by
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ j_squared_eq_neg_one.ne', div_mul_cancel₀ _ j_squared_eq_neg_one.ne', mul_assoc,
        div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
    refine expand.trans_le ?_
    have h1 : lie_ideal_dim_bound (fg_implies_finite_span i) + ((n * k : ℕ) : ℝ) * choose_symplectic (fg_implies_finite_span i) + J - N * height_bound_constant_def F ≤ mean_log_abs_norm (lie_ideal_dimension_bounds (fg_implies_finite_span i)) := by
      linarith only [hnorm, specialized_chart_implication]
    linarith only [h1, h_last_16, h12, gj_nonneg, j_squared_eq_neg_one]
  refine formula (Option γ) (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) (μ × coordinate_dependence ζ φ) κ _ _ ρ'
    (fun a => .inr (fg_implies_finite_span a, .inr 0)) n len half_deriv_weierstrass_p_weierstrass_curve_parametrization block_assembly_clm hn hyL hyg hden hnum num_den_bound F J
    (fun a => log_house (universal_condition (fg_implies_finite_span a)) / J + lie_ideal_dim_bound (fg_implies_finite_span a) / J + ((n * k : ℕ) : ℝ) * (choose_symplectic (fg_implies_finite_span a) / J)) cs off_diagonal_block τ relation_compose existence_special_eigenvector
    h_degree_bound_14 hγ ?_
  intro p _ s hp hsN
  have hu : s relation_compose * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
  have s_comp_c_eq : ∀ g, (s ∘ cs) (some g) = (s ∘ cs) none * (↑hsN.unit⁻¹ * s (point_y_coordinate g)) := fun g => by
    change s (point_y_coordinate g) = s relation_compose * (↑hsN.unit⁻¹ * s (point_y_coordinate g))
    rw [← mul_assoc, hu, one_mul]
  exact input γ ι ζ φ μ κ 𝒜 n k len h_nat_sum_eq fg_implies_finite_span den cof num ρ' hn hpres h_sum_bound_10 h_size_parameter h_bounded_height_3 h_one_le_rho p (s ∘ cs) _ s_comp_c_eq
    (hchain p (algebra_map_mem_2.trans hp) _) τ (fun j => choose_symplectic j / J) (fun j => lie_ideal_dim_bound j / J)
    (fun j => ⟨div_nonneg (h_nonneg_5 j).1 j_squared_eq_neg_one.le, fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩⟩)
    block_assembly_clm coeff_zero_ne

end bounded_height_framework_2.witt_vector_valuation_filtration
