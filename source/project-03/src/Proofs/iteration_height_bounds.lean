module
public import Proofs.bounded_rational_expression

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler.iteration_height_bounds
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_3.matrix_filtration_data valuation_height_bounds_3.heights_valuations_kahler Finset

set_option maxHeartbeats 2000000 in
open Classical in
theorem main_iteration_step_iteration_height_bounds (hbl : growth_hierarchy_axioms_algebraic_independence_bounding) (h_poly_l1_norm : polynomial_l1_norm_height) (coeff_eval_eq : nondegeneracy_conditions_heights_valuations_kahler) {G G' : ℕ → ℕ}
    (left_kernel_of_one_minus_eps : level_relation 1 G G') (hrep : main_theorem_statement_heights_valuations_kahler G) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : witt_polynomial_data F K} {P₀ : F[X][X]} {y : K} {g k : ℕ} {H₀ H : ℝ} {M : Type} [Fintype M] [DecidableEq M]
    (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type) (log_height_upper_bound_height_bounds_and_monotonicity : conditions 𝓑 P₀ y g H₀)
    (h_height_def_3 : H₀ ≤ H) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) (hg2 : 2 ≤ g)
    (h_mem_ideal : 0 ≤ H₀) (hH : 0 ≤ H) (h_g_dominates : g ≤ G^[99] g)
    {n₁ : ℕ} {Φ₁ : Fin n₁ → K} {h_finset_bound : Finset P.L} {B₁ : Set (morphism_group F K)} (hn₁ : n₁ + h_finset_bound.card ≤ G^[99] g)
    (hΦ₁ : ∀ f, homogeneous_eval_membership_relation F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) (Φ₁ f))
    (h_nonzero_bounded : ∀ u ∈ h_finset_bound, u ≠ 0 ∧ bounded_rational_expression (G^[99] g) (fun p : M × Fin n₁ => P.x (.inr p.1) (Φ₁ p.2)) u)
    (hB₁ : B₁.encard ≤ G^[99] g)
    {n₂ : ℕ} {Φ₂ : Fin n₂ → K} {Λ : Finset K} {set_2 : Finset P.L} {Sc : Finset F} {N : ℕ}
    {B₂ : Set (morphism_group F K)} (hn₂ : n₂ + set_2.card ≤ G^[99] (g + k))
    (hΦ₂ : ∀ f, homogeneous_eval_membership_relation F 𝓑.t y (G^[99] (g + k)) (G^[99] (g + k) * (1 + H)) (Φ₂ f)) (h_mapped_matrix : Λ.card ≤ G^[99] g)
    (h_bounded_rational_expr : ∀ u ∈ set_2, u ≠ 0 ∧ bounded_rational_expression (G^[99] (g + k)) (fun p : M × Fin n₂ => P.x (.inr p.1) (Φ₂ p.2)) u)
    (h_card_bound_23 : Sc.card ≤ G^[99] g) (h_height_bound_14 : ∀ s ∈ Sc, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H)) (valuation_bound_submodule_2 : 0 < N)
    (hN : N ≤ 2 ^ G^[99] (g + k)) (hB₂ : B₂.encard ≤ G^[99] g)
    {finite_subset_k0 : Finset K} {S₀ : Finset F} {B₃ : Set (morphism_group F K)} (h_card_bound_49 : finite_subset_k0.card + S₀.card ≤ G^[99] g)
    (h_all_in_k0_2 : ∀ u ∈ finite_subset_k0, 𝓑.D u ≠ 0 ∧ homogeneous_eval_membership_relation F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) u)
    (h_regulator_bound : ∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H₀)) (h_b3_exists : B₃.encard ≤ G^[99] g)
    {finset_k : Finset K} {vector_weight_support : Finset F} (card_sum_bound_2 : finset_k.card + vector_weight_support.card ≤ G g)
    (h_nonempty : ∀ u ∈ finset_k, 𝓑.D u ≠ 0 ∧ homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H₀)) u)
    (h_span_eq_germ_submodule : ∀ c ∈ vector_weight_support, c ≠ 0 ∧ ht c ≤ G g * (1 + H₀))
    {h_encard_bound_2 : K → Set (morphism_group F K)} (h_encard_bound_4 : ∀ f ∈ Λ, (h_encard_bound_2 f).encard ≤ G (G^[99] g))
    {Ξ h_dense_subspace : M → Finset P.L} (hT : block_matrix_determinant_condition_matrix_quadratic_forms (P.pd ∘ Sum.inr) Ξ) (hT' : block_matrix_determinant_condition_matrix_quadratic_forms (P.pd ∘ Sum.inr) h_dense_subspace)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_dense_subspace i)
    (ker_cod_restrict Ψ : Finset K) (injectivity_proof : ker_cod_restrict = (finite_subset_k0 ∪ insert 𝓑.t finset_k) ∪ (finite_subset_k0 ∪ insert 𝓑.t finset_k).image 𝓑.D)
    (hΨ : Ψ = (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ ker_cod_restrict)
    (Φ : Fin (n₁ + n₂ + Ψ.card) → K) (prop_2 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f)
    (field_element_property : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f)
    (equiv_fin_prop : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f)
    (h_phi_equiv_fin : ∀ f, Φ (Fin.natAdd (n₁ + n₂) f) = (Ψ.equivFin.symm f : K))
    (U 𝒰 : Finset P.L) (S : Finset F) (B : Set (morphism_group F K))
    (hU : U = ((Finset.univ ×ˢ ker_cod_restrict).image fun p : M × K => P.x (.inr p.1) p.2) ∪
      ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
        P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, (Matrix.of fun b c => one_point_coords P (.inr (j c)) b).det} ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => boltzmann_factor P j o a₀ a₁ i) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
        P.pd (.inr i) (boltzmann_factor P j o a₀ a₁ i)) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => ratio_mod_p P j o a₀ a₁ i) ∪
      ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.witt_polynomial_data_index_type × M =>
        dual_number_ring_hom P j p.1 p.2))
    (h𝒰 : 𝒰 = h_finset_bound ∪ set_2 ∪ U) (hS : S = Sc ∪ vector_weight_support ∪ S₀ ∪ {(N : F)})
    (hB : B = B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, h_encard_bound_2 f) :
    n₁ + n₂ + Ψ.card + 𝒰.card + S.card ≤ G' (g + k) ∧
      (∀ f, homogeneous_eval_membership_relation F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ bounded_rational_expression (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' (g + k) * (1 + H)) ∧ B.encard ≤ G' g := by
  set orthogonal_pair_2 : Finset K := insert 𝓑.t finset_k with h_witness_16
  set dt : P.L := (Matrix.of fun b c => one_point_coords P (.inr (j c)) b).det with hdt
  have h_basis_nonzero : ∀ u ∈ orthogonal_pair_2, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.det_t_eq_one]; exact one_ne_zero
    · exact (h_nonempty u hu).1
  obtain ⟨hTi, h_growth_bound_10, h_growth_bound_6, aeval_in_ideal_2, growth_bound, h2g, t_plus_s1_ne, h_iteration_height⟩ := iterate_growth_bounds_iteration_height_bounds hbl left_kernel_of_one_minus_eps g k
  obtain ⟨hlt, -, -, -, h_growth_4, -⟩ := hbl G left_kernel_of_one_minus_eps.1
  have h_g_le_iterate : G g ≤ G^[110] g := h_growth_bound_10 1 (by norm_num) g le_rfl
  have iterate_bound_3 : G (G g) ≤ G^[110] g := h_growth_bound_10 2 (by norm_num) g le_rfl
  have h_iter_mono : G^[99] g ≤ G^[110] g := h_growth_bound_10 99 (by norm_num) g le_rfl
  have h_iterate_le_9 : G (G^[99] g) ≤ G^[110] g := by
    have := h_growth_bound_10 100 (by norm_num) g le_rfl
    rwa [Function.iterate_succ_apply'] at this
  have h_iterate_monotone : G^[99] (g + k) ≤ G^[110] (g + k) := hTi 99 (by norm_num) (g + k) le_rfl
  have h_iterate_bound_26 : g + 1 ≤ G^[110] g := by omega
  have analytic_approx : 1 ≤ G^[110] (g + k) := by omega
  have h_iterate_lower_bound_4 : 1 ≤ G^[110] g := by omega
  have h_meet_step : N ≤ G^[110] (g + k) := by
    have h2 : 2 ^ G^[99] (g + k) ≤ G^[99 + 1] (g + k) := (h_growth_4 99 (g + k) _ _ le_rfl le_rfl).2.2.2.1
    exact hN.trans (h2.trans (hTi 100 (by norm_num) (g + k) le_rfl))
  have h_i_max : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g := log_height_upper_bound_height_bounds_and_monotonicity.card_le
  have hMg : Fintype.card M ≤ g := hM
  have h_lt_two_pow : g < 2 ^ g := by
    exact Nat.lt_two_pow_self
  have h_card_iterated_bound : Fintype.card 𝓑.witt_polynomial_data_index_type + 10 ≤ G^[110] (g + k) := by
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega
  have iterated_tower_bounds_2 : G^[110] (g + k) ^ 2 ≤ G^[110] (g + k) ^ 10 := Nat.pow_le_pow_right analytic_approx (by norm_num)
  have pow_le_self_2 : G^[110] (g + k) ≤ G^[110] (g + k) ^ 2 := Nat.le_self_pow (by norm_num) _
  have pow_le_pow_bound : G^[110] g ^ 2 ≤ G^[110] g ^ 10 := Nat.pow_le_pow_right h_iterate_lower_bound_4 (by norm_num)
  have h_g_bound_3 : 2 * G^[110] (g + k) ^ 2 ≤ G' (g + k) := by linarith
  have h_iterate_le : G^[110] (g + k) ≤ G' (g + k) := by linarith
  have h_threshold_le : shifted_power_threshold (Fintype.card 𝓑.witt_polynomial_data_index_type) ≤ G' (g + k) := by
    have := Nat.pow_le_pow_left h_card_iterated_bound 10
    unfold shifted_power_threshold
    linarith
  have h_symplectic_invariance : (1 : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast analytic_approx
  have g_iterate_bound : ((G g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_g_le_iterate.trans h_growth_bound_6
  have iterated_growth_bound_2 : ((G (G g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast iterate_bound_3.trans h_growth_bound_6
  have iterate_le : ((G^[99] g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_iter_mono.trans h_growth_bound_6
  have h_iterate_bound_23 : ((G (G^[99] g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_iterate_le_9.trans h_growth_bound_6
  have iterate_growth_bound_2 : ((G^[99] (g + k) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_iterate_monotone
  have h_le_g : g ≤ G g := (hlt g).le
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have h_g_iter_ge_one : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have h_bound_h0 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  have h_h0_le_iterated : H₀ ≤ G^[99] g * (1 + H₀) := by nlinarith
  have h_bound_90 := basis_elements hrep hlt log_height_upper_bound_height_bounds_and_monotonicity hg2
  have h_eval_membership : ∀ f ∈ Ψ, homogeneous_eval_membership_relation F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f := by
    intro f hf
    have up : ∀ {a : ℕ} {b : ℝ}, homogeneous_eval_membership_relation F 𝓑.t y a b f → a ≤ G^[110] (g + k) →
        b ≤ G^[110] (g + k) * (1 + G^[110] (g + k) * (1 + H)) →
          homogeneous_eval_membership_relation F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f :=
      fun h ha hb => bound_upgrade h ha hb h_g_bound_3 hH
    simp only [hΨ, injectivity_proof, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ((hu | hu) | ⟨u, hu, rfl⟩)
    · exact up (h_bound_90.2 a).1 (h_g_le_iterate.trans h_growth_bound_6)
        (mul_one_add_le_bound (by positivity) g_iterate_bound h_symplectic_invariance h_mem_ideal h_height_def_3)
    · exact up (h_bound_90.2 a).2 (iterate_bound_3.trans h_growth_bound_6)
        (mul_one_add_mul_le_bound (by positivity) iterated_growth_bound_2 (by positivity) g_iterate_bound h_mem_ideal h_height_def_3)
    · exact up (h_all_in_k0_2 f hu).2 (h_iter_mono.trans h_growth_bound_6)
        (mul_one_add_le_bound (by positivity) iterate_le h_symplectic_invariance h_mem_ideal h_height_def_3)
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact up h_bound_90.1 (by omega)
          (le_trans (by linarith) (mul_one_add_le_bound zero_le_one h_symplectic_invariance h_symplectic_invariance h_mem_ideal h_height_def_3))
      · exact up (h_nonempty f hu).2 (h_g_le_iterate.trans h_growth_bound_6)
          (mul_one_add_le_bound (by positivity) g_iterate_bound h_symplectic_invariance h_mem_ideal h_height_def_3)
    · rcases hu with hu | hu
      · exact up (growth_iteration hrep log_height_upper_bound_height_bounds_and_monotonicity h_g_dominates h_h0_le_iterated (h_all_in_k0_2 u hu).2).1 (h_iterate_le_9.trans h_growth_bound_6)
          (mul_one_add_mul_le_bound (by positivity) h_iterate_bound_23 (by positivity) iterate_le h_mem_ideal h_height_def_3)
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact up (growth_iteration hrep log_height_upper_bound_height_bounds_and_monotonicity le_rfl le_rfl h_bound_90.1).1 (h_g_le_iterate.trans h_growth_bound_6)
            (mul_one_add_le_bound (by positivity) g_iterate_bound h_symplectic_invariance h_mem_ideal h_height_def_3)
        · exact up (growth_iteration hrep log_height_upper_bound_height_bounds_and_monotonicity h_le_g h_bound_h0 (h_nonempty u hu).2).1 (iterate_bound_3.trans h_growth_bound_6)
            (mul_one_add_mul_le_bound (by positivity) iterated_growth_bound_2 (by positivity) g_iterate_bound h_mem_ideal h_height_def_3)
  have b_set_in_psi : ∀ b, 𝓑.s b ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have d_s_in_psi : ∀ b, 𝓑.D (𝓑.s b) ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a => 𝓑.D (𝓑.s a)) (Finset.mem_univ b)))
  have h_f_in_psi : ∀ f ∈ ker_cod_restrict, f ∈ Ψ := fun f hf => by
    rw [hΨ]
    exact Finset.mem_union_right _ hf
  have h_mem_psi : 𝓑.t ∈ Ψ := h_f_in_psi _ (by
    rw [injectivity_proof]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have h_ne_zero_10 : ∀ f ∈ ker_cod_restrict, f ≠ 0 := by
    intro f hf
    rw [injectivity_proof] at hf
    rcases Finset.mem_union.1 hf with hf | hf
    · intro h0
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (h_all_in_k0_2 f hf).1 (by rw [h0, map_zero])
      · exact h_basis_nonzero f hf (by rw [h0, map_zero])
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      rcases Finset.mem_union.1 hu with hu | hu
      · exact (h_all_in_k0_2 u hu).1
      · exact h_basis_nonzero u hu
  have hq : ∀ {u : P.L}, bounded_rational_expression 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u →
      bounded_rational_expression (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u :=
    fun h => monotone_in_g_iteration_height_bounds h_poly_l1_norm (by omega) _ h
  have forall_index_f : ∀ i f (hf : f ∈ Ψ),
      bounded_rational_expression 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) (P.x (.inr i) f) := by
    intro i f hf
    have h := (basic_elements h_poly_l1_norm (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩))).1
    simp only [equiv_fin_prop] at h
    exact h
  have hqt : ∀ i l, bounded_rational_expression 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) := by
    intro i l
    have h := (basic_elements h_poly_l1_norm (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_psi⟩)) (l, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_psi⟩))).2.1
    simp only [equiv_fin_prop] at h
    exact h
  have h_support_le_iter := coeff_eval_eq F K log_height_upper_bound_height_bounds_and_monotonicity.to_multilinear_map 𝓑 M P j
  have h_deriv_coeff_zero : dt ≠ 0 := by
    intro h0
    have hinv : (Matrix.of fun b c => one_point_coords P (.inr (j c)) b)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _
        (by rw [show (Matrix.of fun b c => one_point_coords P (.inr (j c)) b).det = 0 from h0]; exact not_isUnit_zero)
    apply h_support_le_iter.1 a₀ o ho
    simp only [dual_number_ring_hom, matrix_entry_inverse, hinv, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  have h_p_adic_indep := matrix_determinant_bound_iteration_height_bounds h_poly_l1_norm P j o a₀ a₁ Φ
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, b_set_in_psi b⟩))
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, d_s_in_psi b⟩)) (fun b => equiv_fin_prop _ _) (fun b => equiv_fin_prop _ _) ho h_deriv_coeff_zero
    h_support_le_iter.1
  have hnr : ∀ i, i ∉ insert o (Set.range j) → i ∉ Set.range j := fun i hi h => hi (Set.mem_insert_of_mem _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have card_insert_le_2 : orthogonal_pair_2.card ≤ finset_k.card + 1 := Finset.card_insert_le _ _
    have h_card_bound_5 : ker_cod_restrict.card ≤ 2 * (finite_subset_k0.card + orthogonal_pair_2.card) := by
      rw [injectivity_proof]
      have h1 := Finset.card_union_le finite_subset_k0 orthogonal_pair_2
      have h2 : ((finite_subset_k0 ∪ orthogonal_pair_2).image 𝓑.D).card ≤ (finite_subset_k0 ∪ orthogonal_pair_2).card := Finset.card_image_le
      have h3 := Finset.card_union_le (finite_subset_k0 ∪ orthogonal_pair_2) ((finite_subset_k0 ∪ orthogonal_pair_2).image 𝓑.D)
      omega
    have h_psi : Ψ.card ≤ 2 * Fintype.card 𝓑.witt_polynomial_data_index_type + ker_cod_restrict.card := by
      rw [hΨ]
      have h1 : (Finset.univ.image 𝓑.s).card ≤ Fintype.card 𝓑.witt_polynomial_data_index_type :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h2 : (Finset.univ.image fun a => 𝓑.D (𝓑.s a)).card ≤ Fintype.card 𝓑.witt_polynomial_data_index_type :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h3 := Finset.card_union_le (Finset.univ.image 𝓑.s) (Finset.univ.image fun a => 𝓑.D (𝓑.s a))
      have h4 := Finset.card_union_le (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ker_cod_restrict
      omega
    have hUc : U.card ≤ Fintype.card M * ker_cod_restrict.card + Fintype.card M * Fintype.card M + 2 +
        Fintype.card M + Fintype.card M + Fintype.card M + Fintype.card 𝓑.witt_polynomial_data_index_type * Fintype.card M := by
      have c1 : ((Finset.univ ×ˢ ker_cod_restrict).image fun p : M × K => P.x (.inr p.1) p.2).card ≤
          Fintype.card M * ker_cod_restrict.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_univ])
      have c2 : ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
          P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t).card ≤ Fintype.card M * Fintype.card M :=
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, Fintype.card_prod]))
      have matrix_divisibility_implies_subspace_preservation : ({1, dt} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have four_element_fin_vector : ∀ φ : M → P.L,
          ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image φ).card ≤ Fintype.card M :=
        fun φ => Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))
      have main_classification_result : ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image
          fun p : 𝓑.witt_polynomial_data_index_type × M => dual_number_ring_hom P j p.1 p.2).card ≤ Fintype.card 𝓑.witt_polynomial_data_index_type * Fintype.card M :=
        Finset.card_image_le.trans (by
          rw [Finset.card_product, Finset.card_univ]
          exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])))
      rw [hU]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ main_classification_result)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (four_element_fin_vector _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (four_element_fin_vector _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (four_element_fin_vector _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ matrix_divisibility_implies_subspace_preservation)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)
    have h_card_bound_3 : 𝒰.card ≤ h_finset_bound.card + set_2.card + U.card := by
      rw [h𝒰]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hSc : S.card ≤ Sc.card + vector_weight_support.card + S₀.card + 1 := by
      rw [hS]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_singleton _).le)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h_growth_lower : Fintype.card M * ker_cod_restrict.card ≤ G^[110] (g + k) * (6 * G^[110] (g + k)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have m_le_m_sq : Fintype.card M * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hIM : Fintype.card 𝓑.witt_polynomial_data_index_type * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : G^[110] (g + k) * G^[110] (g + k) = G^[110] (g + k) ^ 2 := (sq _).symm
    nlinarith
  ·
    intro f
    induction f using Fin.addCases with
    | left f₁₂ =>
      induction f₁₂ using Fin.addCases with
      | left f₁ =>
        rw [prop_2]
        exact bound_upgrade (hΦ₁ f₁) (h_iter_mono.trans h_growth_bound_6) (mul_one_add_le_bound (by positivity) iterate_le h_symplectic_invariance h_mem_ideal h_height_def_3) h_g_bound_3 hH
      | right f₂ =>
        rw [field_element_property]
        exact bound_upgrade (hΦ₂ f₂) h_iterate_monotone (mul_one_add_le_bound (by positivity) iterate_growth_bound_2 h_symplectic_invariance hH le_rfl) h_g_bound_3 hH
    | right f₃ =>
      have e : Φ (Fin.natAdd (n₁ + n₂) f₃) = (Ψ.equivFin.symm f₃ : K) := h_phi_equiv_fin f₃
      rw [e]
      exact h_eval_membership _ (Ψ.equivFin.symm f₃).2
  ·
    intro u hu
    rw [h𝒰] at hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · refine ⟨(h_nonzero_bounded u hu).1, monotone_in_g_iteration_height_bounds h_poly_l1_norm (show G^[99] g ≤ G' (g + k) by omega) _
          (rename_iteration_height_bounds h_poly_l1_norm _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.castAdd n₂ p.2)))
            (fun p => by simp only [prop_2]) (h_nonzero_bounded u hu).2)⟩
      · refine ⟨(h_bounded_rational_expr u hu).1, monotone_in_g_iteration_height_bounds h_poly_l1_norm (show G^[99] (g + k) ≤ G' (g + k) by omega) _
          (rename_iteration_height_bounds h_poly_l1_norm _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.natAdd n₁ p.2)))
            (fun p => by simp only [field_element_property]) (h_bounded_rational_expr u hu).2)⟩
    · rw [hU] at hu
      have hqf := fun {v : P.L} (h : bounded_rational_expression (shifted_power_threshold (Fintype.card 𝓑.witt_polynomial_data_index_type))
          (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) v) =>
        monotone_in_g_iteration_height_bounds h_poly_l1_norm h_threshold_le _ h
      rcases Finset.mem_union.1 hu with hu | h7
      · rcases Finset.mem_union.1 hu with hu | reduction_coordinate_height_dichotomy
        · rcases Finset.mem_union.1 hu with hu | h5
          · rcases Finset.mem_union.1 hu with hu | h4
            · rcases Finset.mem_union.1 hu with hu | h3
              · rcases Finset.mem_union.1 hu with h1 | h2
                · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 h1
                  have hf := (Finset.mem_product.1 hp).2
                  exact ⟨(map_ne_zero (P.x (.inr i))).2 (h_ne_zero_10 f hf), hq (forall_index_f i f (h_f_in_psi f hf))⟩
                · obtain ⟨⟨i, l⟩, hp, rfl⟩ := Finset.mem_image.1 h2
                  have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l := (Finset.mem_filter.1 hp).2
                  refine ⟨fun h0 => ?_, hq (hqt i l)⟩
                  have hmem := hdiff i l (Ne.symm zero_set_degree_bound_degree_bounds_and_linear_dependence)
                  rcases Finset.mem_union.1 hmem with hm | hm
                  · exact (hT.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
                  · exact (hT'.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
              · rcases Finset.mem_insert.1 h3 with rfl | h3
                · exact ⟨one_ne_zero, hq (basic_elements h_poly_l1_norm _ (o, Fin.natAdd (n₁ + n₂)
                    (Ψ.equivFin ⟨_, h_mem_psi⟩)) (o, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, h_mem_psi⟩))).2.2⟩
                · rw [Finset.mem_singleton.1 h3]
                  exact ⟨h_deriv_coeff_zero, hqf h_p_adic_indep.1⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h4
              have hi' := (Finset.mem_filter.1 hi).2
              refine ⟨?_, hqf (h_p_adic_indep.2.2 i hi').1⟩
              simp only [boltzmann_factor]
              exact div_ne_zero (div_ne_zero (h_support_le_iter.1 _ _ (hnr i hi')) (h_support_le_iter.1 _ _ ho))
                (div_ne_zero (h_support_le_iter.1 _ _ (hnr i hi')) (h_support_le_iter.1 _ _ ho))
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h5
            have hi' := (Finset.mem_filter.1 hi).2
            refine ⟨fun h0 => ?_, hqf (h_p_adic_indep.2.2 i hi').2.1⟩
            apply (h_support_le_iter.2 o ho a₀ a₁ ha i hi').1
            simp only [ratio_mod_p, h0, zero_div]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 reduction_coordinate_height_dichotomy
          have hi' := (Finset.mem_filter.1 hi).2
          exact ⟨(h_support_le_iter.2 o ho a₀ a₁ ha i hi').1, hqf (h_p_adic_indep.2.2 i hi').2.2⟩
      · obtain ⟨⟨a, i⟩, hp, rfl⟩ := Finset.mem_image.1 h7
        have hi' := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
        exact ⟨h_support_le_iter.1 a i hi', hqf (h_p_adic_indep.2.1 a i hi')⟩
  ·
    intro c hc
    rw [hS] at hc
    have h_iterate_le_7 : ((G^[110] (g + k) : ℕ) : ℝ) ≤ G' (g + k) := by exact_mod_cast h_iterate_le
    have identity_in_h : (1 : ℝ) ≤ 1 + H := by linarith
    rcases Finset.mem_union.1 hc with hc | hc
    · rcases Finset.mem_union.1 hc with hc | hc
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact ⟨(h_height_bound_14 c hc).1, (h_height_bound_14 c hc).2.trans
            (mul_le_mul_of_nonneg_right (iterate_le.trans h_iterate_le_7) (by linarith))⟩
        · exact ⟨(h_span_eq_germ_submodule c hc).1, (h_span_eq_germ_submodule c hc).2.trans
            (mul_le_mul (g_iterate_bound.trans h_iterate_le_7) (by linarith) (by linarith) (by positivity))⟩
      · exact ⟨(h_regulator_bound c hc).1, (h_regulator_bound c hc).2.trans
          (mul_le_mul (iterate_le.trans h_iterate_le_7) (by linarith) (by linarith) (by positivity))⟩
    · rw [Finset.mem_singleton.1 hc]
      refine ⟨Nat.cast_ne_zero.2 (by omega), (height_nat_cast_le_iteration_height_bounds N).trans ?_⟩
      have term_effcmk : (N : ℝ) ≤ G' (g + k) := by exact_mod_cast h_meet_step.trans h_iterate_le
      have : (0 : ℝ) ≤ G' (g + k) := by positivity
      nlinarith
  ·
    have logHeight_nat_bound : G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) ≤ G' g := by
      have hm : Λ.card * G (G^[99] g) ≤ G^[110] g * G^[110] g :=
        Nat.mul_le_mul (by omega) h_iterate_le_9
      have hsq : G^[110] g * G^[110] g = G^[110] g ^ 2 := (sq _).symm
      have h_pow_le_sq : G^[110] g ≤ G^[110] g ^ 2 := Nat.le_self_pow (by norm_num) _
      nlinarith
    have hBe : B.encard ≤ ((G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) : ℕ) : ℕ∞) := by
      rw [hB]
      push_cast
      refine (Set.encard_union_le _ _).trans (add_le_add ((Set.encard_union_le _ _).trans
        (add_le_add ((Set.encard_union_le _ _).trans (add_le_add hB₁ hB₂)) h_b3_exists)) ?_)
      refine (Finset.set_encard_biUnion_le Λ h_encard_bound_2).trans ?_
      refine (Finset.sum_le_sum fun f hf => h_encard_bound_4 f hf).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    exact hBe.trans (by exact_mod_cast logHeight_nat_bound)

end valuation_height_bounds_3.heights_valuations_kahler.iteration_height_bounds
