import Proofs.diophantine_approximation_bounds_4
import Proofs.block_matrix_quadratic_form
import Proofs.kronecker_vec_trace_bound
import Proofs.bounded_integer_lifts_2
import Proofs.jacobian_matrix_bounds
import Proofs.matrix_rep_properties
import Proofs.antisymmetric_matrix_adjugate
import Proofs.matrix_pseudo_inverse
set_option autoImplicit false
noncomputable section
section
set_option linter.deprecated false
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem linear_systems_implies_symplectic_idempotent : derivation_eval_structure.linear_systems_statement := by
  intro κ _ R₀ hR hκ
  classical
  obtain ⟨e, modular_e6, he⟩ := ((shifted_polynomial_growth.bound_composed κ).add (shifted_polynomial_growth.bound_composed (Option κ))).bound_witness (approximation_growth_bounds.approximate_function (k := 0) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  refine ⟨e, modular_e6, fun ι N A b h => ?_⟩
  have h0 : (bound_composed κ N : ℤ) + bound_composed (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := unique_solution_bound A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := unique_solution_bound (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [int_to_complex_vec, dotProduct, hx]) none
      simp [int_to_complex_vec, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring
end theta_series_lie_algebra.pade_approximation_main
end
section
set_option linter.deprecated false
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework Ext)
open theta_series_lie_algebra.pade_approximation_main (bounded_rational_matrix_lie_algebra_height_and_submodule conditional_vector_map matrix_linear_equiv_pi bound_composed int_to_complex_vec bezout_coprime_data derivation_frame_existence)
variable {g r : ℕ}
theorem iterate_preserves_property_under_power {c e : ℕ} {f : ℕ → ℕ} (h : shifted_polynomial_growth e f) (k : c + 2 ≤ e) (n : ℕ) : shifted_polynomial_growth (3 ^ n * e) fun N => (F c)^[n] (f N) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have := Nat.le_mul_of_pos_left e (show 0 < 3 ^ n by positivity)
    exact ((shifted_polynomial_growth.const (c + 2)).mul (ih.mul ih)).mono (by rw [pow_succ', mul_assoc]; omega)
theorem secondary_implies_symplectic_equivalence : symplectic_idempotent_statement := fun g R₀ hR hg => by
  have c1 : Fintype.card (fin_g_coproduct g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, shifted_polynomial_growth ((3 ^ 9) ^ S.card * (g + g + 2)) f ∧ ∀ (X : ℕ) (ε : matrix_over g ℚ), theta_function_properties_trace_identities_and_valuation_bounds X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, theta_function_properties_trace_identities_and_valuation_bounds (f X) α ∧ theta_function_properties_trace_identities_and_valuation_bounds (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * core_morphism_map ℚ (fun _ : Fin 1 => j) = t • core_morphism_map ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, shifted_polynomial_growth.identity_is_polynomial_growth.mono (by simp), fun X ε a b c => ⟨1, one_mem _, ε, implies_structure_compatibility_and_submodule_decomposition (pade_approximation_main.bounded_integer_lift_one.mono a.to_nat_primrec) a.to_nat_primrec, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by
        rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
        exact iterate_preserves_property_under_power hf (Nat.le_mul_of_pos_left _ (by positivity)) 9, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := ih X ε a b c
      obtain ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, ⟨t, kappa_injective, K_difference_in_span⟩, bounded_isotropic_set_cardinality⟩ : ∃ β β' : matrix_over g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ theta_function_properties_trace_identities_and_valuation_bounds ((F (g + g))^[7] (f X)) β ∧ theta_function_properties_trace_identities_and_valuation_bounds ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * core_morphism_map ℚ (fun _ : Fin 1 => i) = t • core_morphism_map ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * core_morphism_map ℚ (fun _ : Fin 1 => j) = core_morphism_map ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := idempotent_matrix_factorization_structure_compatibility_and_submodule_decomposition (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((implies_structure_compatibility_and_submodule_decomposition (pade_approximation_main.bounded_integer_lift_one.mono h3.to_nat_primrec) h3.to_nat_primrec).sub_2 (g + g) h3)
          refine ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 matrix_left_inverse, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at K_difference_in_span
            rw [K_difference_in_span, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact bounded_isotropic_set_cardinality j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := idempotent_matrix_factorization_structure_compatibility_and_submodule_decomposition h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, ⟨1, .inr rfl, by rw [K_difference_in_span, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; bounded_isotropic_set_cardinality j t (fun e => hi (e ▸ hj)) ht⟩
      have cost_preserved : ∀ A : matrix_over g ℚ, theta_function_properties_trace_identities_and_valuation_bounds (f X) A → theta_function_properties_trace_identities_and_valuation_bounds ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have ackermann_7_realization : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose matrix_right_inverse
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have ackermann_8_realization : ∀ M : matrix_over g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, matrix_left_inverse, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [matrix_right_inverse, mul_assoc, matrix_left_inverse, mul_one])) h1, β * η * β',
        (unit_shift_lemma.mul c1 (cost_preserved _ h2)).up _, (unit_shift_lemma.mul c1 (cost_preserved _ h3)).mul c1 (pair_four_eq_neg_2.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, ackermann_8_realization]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, matrix_right_inverse, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, ackermann_7_realization]
        simp only [mul_assoc]
      · simp only [mul_assoc, ackermann_8_realization, reduction_coordinate_height_dichotomy]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, kappa_injective, K_difference_in_span⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, bounded_isotropic_set_cardinality j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← bounded_isotropic_set_cardinality j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 matrix_left_inverse, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  rw [Finset.card_univ] at hf
  obtain ⟨c, nat_matrix_to_real, hc⟩ := ((shifted_polynomial_growth.const (g + g + 2)).mul (hf.mul hf)).bound_witness (approximation_growth_bounds.approximate_function (k := 0) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  replace hc : ∀ N, F (g + g) (f N) ≤ (N + 2) ^ c := hc
  refine ⟨c, nat_matrix_to_real, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, reduction_coordinate_height_dichotomy, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((vandermonde_mul_submatrix _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [core_morphism_map, Matrix.one_apply, h] using this
    · have := congrFun₂ ((vandermonde_mul_submatrix _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [core_morphism_map, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (core_morphism_map ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((implies_structure_compatibility_and_submodule_decomposition ((embedding_isometry _).mono h2.to_nat_primrec) h2.to_nat_primrec).transpose_2.mul c1 h2).mono (hc X), ?_⟩
  · rw [vandermonde_transpose_commutes_with_J, transpose_transpose, mul_assoc, vandermonde_transpose_mul_self_eq_one (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (vandermonde_commutes_with_diagonal (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, reduction_coordinate_height_dichotomy, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x
end theta_series_lie_algebra.derivation_eval_structure
end
section
set_option linter.deprecated false
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework Ext)
open theta_series_lie_algebra.pade_approximation_main (bounded_rational_matrix_lie_algebra_height_and_submodule conditional_vector_map matrix_linear_equiv_pi bound_composed int_to_complex_vec bezout_coprime_data derivation_frame_existence)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem symplectic_group_bounded_representation (fr : gaussian_sum_period_domain.Frame) (gamma_existence_2 : polynomial_set_condition) (g R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀) (hg : g ≤ R₀) : ∃ f, shifted_polynomial_growth (approximation_growth_bounds.E 4 R₀) f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, is_clearable_by_scaling D α →
    ∃ γ : multiplicative_submultiplicative g, shift_le_out (f D) (omega_is_good γ.1 * α) := by
  obtain ⟨c₀, index_three, c0, red⟩ := gamma_existence_2 g R₀ hR hg
  obtain ⟨c, bound_iterated, hc, existence_bound_nat_param⟩ := transform_inverse_bound_unconditional g c₀ c0 _ (hR.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 hg) index_three
  rw [approximation_growth_bounds.E_add_cancel] at bound_iterated
  replace bound_iterated := Nat.ceil_le.2 bound_iterated
  refine ⟨_, ((shifted_polynomial_growth.const (Fintype.card (fin_g_coproduct g))).mul (((shifted_polynomial_growth.const (Fintype.card (fin_g_coproduct g))).mul ((shifted_polynomial_growth.const 1).mul
    (shifted_polynomial_growth.identity_is_polynomial_growth.mul (shifted_polynomial_growth.const ⌈c⁻¹⌉₊)))).mul (.const 1))).mono (approximation_growth_bounds.approximate_function (k := 3) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : triplet_structure g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : triplet_structure g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : triplet_structure g) ∈ symm_implies g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := norm_mul_product hD γ.1 1
  rw [ring_hom_one_matrix_quadratic_form_bounds_2, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize omega_is_good γ.1 * α = A at *
  obtain ⟨zero_pos_def, W, hW⟩ := norm_mul_product s2 (J _ ℤ) (J _ ℤ)
  rw [intEmbed_symplectic_form] at hW
  have tm : ∀ A B : matrix_over g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have g_inverse_lipschitz : neg_j_times_tau (mobius_transform_matrix_quadratic_form_bounds A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [neg_j_times_tau, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show cast_to_complex (I • 1 : triplet_structure g) = J _ ℝ by simp [cast_to_complex, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact height_bounds_and_theta_series_approximation.G.map_one_matrix_lie_subalgebra_constructions_and_rational_maps), symplectic_inverse_bound s1,
      ← show toR (J _ ℚ) = J _ ℝ from height_bounds_and_theta_series_approximation.G.map_all_ones_matrix g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, w_of_EE_identity, w_of_WEx_identity, -⟩, -⟩ := existence_bound_nat_param _ hγ
  have W_cubed_zero := fun x => ((fr.complexification_tensor_lift_2 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [g_inverse_lipschitz] at w_of_WEx_identity W_cubed_zero
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have symplectic_block_from_XZ := scaled_entrywise_bounded (D := 1) one_pos (by simpa using base_case_zero_power (g := g))
  refine (symplectic_block_from_XZ.mul fun x y => ?_).mul symplectic_block_from_XZ
  have D1 : (0 : ℝ) < D := by exact_mod_cast zero_pos_def
  have eventually_property_c_at_top : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have bound_iterated : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have bounded_height_and_index_main_implication : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [eventually_property_c_at_top, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (W_cubed_zero x)
    rw [bounded_height_and_index_main_implication] at this ⊢
    exact_mod_cast this
  have k_leq_R_bound := fun x => (le_mul_of_one_le_right hc.le (bound_iterated x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w_of_WEx_identity x x)) (sq_nonneg _)))
  have card_le_two_pow_T : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w_of_WEx_identity x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (w_of_EE_identity (.inr i))).2 (k_leq_R_bound (.inr i))
    · exact (le_mul_inv_iff₀ (w_of_EE_identity (.inr i))).1 (k_leq_R_bound (.inl i))
  have block_matrix_assembly := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← eventually_property_c_at_top] at block_matrix_assembly
  have le_two_pow_T : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left block_matrix_assembly (sq_nonneg c)]) D1.le).2
  have poly_struct_invariance : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 le_two_pow_T).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast poly_struct_invariance
theorem extension_implies_diophantine_approximation (gamma_existence_2 : polynomial_set_condition) : Ext → symplectic_decomposition_statement := by
  rintro ⟨fr, -, -, ⟨m1, double_poly_map, -⟩, -⟩ g r R₀ hR hg hr
  obtain ⟨f, hf, H⟩ := symplectic_group_bounded_representation fr gamma_existence_2 g R₀ hR hg
  have index_three := le_refl (approximation_growth_bounds.E 4 R₀)
  obtain ⟨e, modular_e6, he⟩ := (shifted_polynomial_growth.identity_is_polynomial_growth.mul ((hf.add (.const 1)).add (((shifted_polynomial_growth.const (Fintype.card (fin_g_coproduct g))).mul
    ((shifted_polynomial_growth.const (Fintype.card (fin_g_coproduct g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * (1 * 1) * 1)))))).bound_witness (approximation_growth_bounds.approximate_function (k := 4) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  refine ⟨e, modular_e6, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((double_poly_map g r).1 ℚ).1 α).1 hα
  obtain ⟨zero_pos_def, X, x1, c0_prime_bound⟩ := bounded_denominator_characterization.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (bounded_denominator_characterization.2 ⟨zero_pos_def, X, x1, ((scaled_boundedness_componentwise x1).1 c0_prime_bound).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : theta_series_lie_algebra.is_product_function g r ℤ, shift_le_out 1 (b'.map Int.cast + omega_is_good γ₀.1 * b) :=
    ⟨of fun i j => -round ((omega_is_good γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (double_poly_map g r).2.2.2 γ₀ b' _ ((hc.add ((pade_approximation_main.bracket_is_symmetric (m1 := m1) (v := b'.map Int.cast)
    (v' := omega_is_good γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, y0_in_domain_X, y⟩ := bounded_denominator_characterization.1 (norm_mul_product hD γ.1 1)
  rw [ring_hom_one_matrix_quadratic_form_bounds_2, mul_one] at y
  rw [h3, (((double_poly_map g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := (scaled_boundedness_componentwise y0_in_domain_X).1 y
  have symplectic_block_from_XZ := shift_le_out.mul (A := _ᵀ) (fun i j => h2 j i) (scaled_entrywise_bounded (D := 1) one_pos (by simpa using base_case_zero_power (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine iff_exists_scaled.2 ⟨D, zero_pos_def, d1, (scaled_boundedness_componentwise d1).2 ⟨(scaled_entrywise_bounded_product one_le_y_x h1).mono (le _ (by omega)), (scaled_entrywise_bounded_product y2 h2).mono (le _ (by omega)),
    (scaled_entrywise_bounded_product h_zero_set_cover fun i j => (abs_neg _).trans_le (symplectic_block_from_XZ.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (scaled_entrywise_bounded_product def_delta_weighted_term fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact rational_shift_bound (h4 i j) (symplectic_block_from_XZ.mul h2 i j)
theorem combined_hypotheses_implies_symplectic_equivalence : Ext → pair_product_compatibility_axioms → symplectic_decomposition_statement → symplectic_equivalence_statement := by
  rintro ⟨fr, -, -, ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, -, galois_analytic_div, -⟩, -⟩ card_bound_2 bounded_integer_matrix_span g r R₀ hR hg hr
  obtain ⟨c, index_three, bounded_integer_matrix_span⟩ := bounded_integer_matrix_span (g + g) (r + r) _ (hR.E 1) (approximation_growth_bounds.approximate_function (k := 0) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))) (approximation_growth_bounds.approximate_function (k := 0) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  rw [approximation_growth_bounds.E_add_cancel] at index_three
  have k := shifted_polynomial_growth.const (Fintype.card (fin_g_coproduct ((g + g) + (r + r))))
  have p := (shifted_polynomial_growth.identity_is_polynomial_growth.add (.const 2)).pow c
  obtain ⟨e, modular_e6, he⟩ := (k.mul ((k.mul (p.mul .identity_is_polynomial_growth)).mul (k.mul ((k.mul ((shifted_polynomial_growth.const 1).mul p)).mul (.const 1))))).bound_witness (approximation_growth_bounds.approximate_function (k := 6) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  refine ⟨e, modular_e6, fun α α' D 𝔲 Y T T' h h' ⟨zero_pos_def, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, shift_two, ⟨δ, hδ, degree_triple⟩, square_cubic_bound⟩ => ?_⟩
  have hμ := block_diag_preserves_denominator_bound h h'
  have h_det_invertible := pade_approximation_main.positive_definite_implies_invertible_det hμ
  have complex_span_of_rational_lattice : ∀ {A : matrix_over (g + r) ℚ}, stabilizes_low_vectors A → theta_series_lie_algebra.toC A * (theta_series_lie_algebra.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (pade_approximation_main.positive_definite_implies_invertible_det h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ extended_siegel_domain g r, ∀ T' ∈ extended_siegel_domain g r, mobius_transform_matrix_quadratic_form_bounds (map_finset_sum_matrix α α') (combine_integrals T T') = combine_integrals (mobius_transform_matrix_quadratic_form_bounds α T) (mobius_transform_matrix_quadratic_form_bounds α' T') :=
    fun T a T' a' => by
      obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (galois_division_valuation g r T a).2.2.2 α h
      obtain ⟨card_le_two_pow_T, block_matrix_assembly, -⟩ := (galois_division_valuation g r T' a').2.2.2 α' h'
      have c1 := ((card_bound_2 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((card_bound_2 g r g r).1 _ _).1.2 ⟨bound_iterated, card_le_two_pow_T⟩
      obtain ⟨le_two_pow_T, poly_struct_invariance, -⟩ := (galois_division_valuation _ _ _ c1).2.2.2 _ hμ
      refine inj_on galois_division_valuation le_two_pow_T c2 ?_
      rw [poly_struct_invariance, ((card_bound_2 g r g r).1 _ _).2.2 c1, ((card_bound_2 g r g r).1 _ _).2.2 c2, k_leq_R_bound, block_matrix_assembly,
        show theta_series_lie_algebra.toC (map_finset_sum_matrix α α') = map_finset_sum_matrix (theta_series_lie_algebra.toC α) (theta_series_lie_algebra.toC α') from block_diag_map_ring_hom_structure_compatibility_and_submodule_decomposition (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := map_finset_sum_matrix (theta_series_lie_algebra.toC α)⁻¹ (theta_series_lie_algebra.toC α')⁻¹) (by rw [block_diag_mul_matrix_block_congruence, complex_span_of_rational_lattice h, complex_span_of_rational_lattice h', block_diag_one_structure_compatibility_and_submodule_decomposition]), block_diag_mul_matrix_block_congruence, block_diag_mul_matrix_block_congruence]
  obtain ⟨hT, hT'⟩ := ((card_bound_2 g r g r).1 _ _).1.1 shift_two.1
  obtain ⟨h_lie_subalgebra, matrix_conjugate⟩ := pade_approximation_main.lie_correspondence_total h_det_invertible 𝔮
  have bounded_of_succ : is_clearable_by_scaling D (map_finset_sum_matrix α α') := ⟨zero_pos_def, map_finset_sum_matrix Z Z', (block_diag_map_ring_hom_structure_compatibility_and_submodule_decomposition (Int.castRingHom ℚ) _ _).trans (by
    erw [one_point_weighted_sum_probabilistic_independence_bounds, hZ']; rw [eq_up_add, eq_up_add, up_smul, up_smul, smul_add])⟩
  have hν := denominator_bound_mul_structure_compatibility_and_submodule_decomposition_2 hμ ((double_poly_map _ _).2.2.1 _ (height_bounds_and_theta_series_approximation.G.units_inv hδ)).1
  obtain ⟨γ, hγ, submatrix_2⟩ := bounded_integer_matrix_span _ D hν (by simpa only [ring_hom_one_matrix_quadratic_form_bounds_2, one_mul] using norm_mul_product bounded_of_succ 1 δ⁻¹.1)
  obtain ⟨E, mu_prime_at_base, -, ib⟩ := iff_exists_scaled.1 (submatrix_2.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨h_lie_subalgebra, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((galois_analytic_div _ _ _ hμ).2.2.2 _ _ matrix_conjugate).2.2 _ shift_two.1).2.1 shift_two,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← pade_approximation_main.conjugation_involutive_bounded_integer_lifts_and_rational_submodules h_det_invertible A] at hA ⊢
    show pade_approximation_main.intersection_of_conjugated_subalgebras (map_finset_sum_matrix α α') ((map_finset_sum_matrix α α')⁻¹ * A * map_finset_sum_matrix α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (degree_triple ((matrix_conjugate _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show map_finset_sum_matrix α α' * A * (map_finset_sum_matrix α α')⁻¹ ∈ Submodule.span ℚ _
    have A_succ2_E1 : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 mu_prime_at_base.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero A_succ2_E1 A_succ2_E1)).1 (Submodule.subset_span ⟨h_lie_subalgebra.smul_mem _ ((matrix_conjugate A).1 a1), ?_⟩)
    obtain ⟨B', bound_iterated, k_leq_R_bound⟩ := ((ib.mul (pade_approximation_main.bounded_rational_matrix_lie_algebra_height_and_submodule.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((base_case_zero_power.mul ib.transpose_2).mul base_case_zero_power).neg_2).mono (he (D + N))
    refine ⟨B', bound_iterated, k_leq_R_bound.trans ?_⟩
    have h_triangular := pade_approximation_main.positive_definite_implies_invertible_det ((double_poly_map _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← symplectic_inverse_bound (denominator_bound_mul_structure_compatibility_and_submodule_decomposition_2 ((double_poly_map _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, pade_approximation_main.norm_inv_unit, pade_approximation_main.norm_inv_unit, inv_inv,
      ← pade_approximation_main.norm_inv_unit δ]
    show _ = _ * ((E * E : ℚ) • (map_finset_sum_matrix α α' * A * (map_finset_sum_matrix α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ h_triangular]
  · rw [← (((galois_analytic_div _ _ _ h).2.2.2 _ _ ((galois_analytic_div _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨bound_iterated, -, k_leq_R_bound⟩ := (galois_division_valuation g r T₁ h1).2.2.2 _ (galois_analytic_div _ _ _ h').1
    have card_le_two_pow_T := k_leq_R_bound _ h'
    rw [mul_nonsing_inv _ (pade_approximation_main.positive_definite_implies_invertible_det h'), ((fr.hL2 _).2.2.1 _).1] at card_le_two_pow_T
    rw [card_le_two_pow_T, ← (((galois_analytic_div _ _ _ h').2.2.2 _ _ ((galois_analytic_div _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, square_cubic_bound T₀ h0 _ bound_iterated ?_, rfl⟩
    have block_matrix_assembly := (((galois_analytic_div _ _ _ (galois_analytic_div _ _ _ hμ).1).2.2.2 _ _ (pade_approximation_main.divisibility_symmetry h_det_invertible matrix_conjugate)).2.2 _ ad.1).2.1 ad
    rwa [card_le_two_pow_T, ← act _ h0.1 _ bound_iterated, ← ((galois_division_valuation _ _ _ (((card_bound_2 g r g r).1 _ _).1.2 ⟨h0.1, bound_iterated⟩)).2.2.2 _ hμ).2.2 _ (galois_analytic_div _ _ _ hμ).1,
      nonsing_inv_mul _ h_det_invertible, ((fr.hL2 _).2.2.1 _).1] at block_matrix_assembly
end theta_series_lie_algebra.derivation_eval_structure
end
section
set_option linter.deprecated false
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework Ext)
open theta_series_lie_algebra.pade_approximation_main (bounded_rational_matrix_lie_algebra_height_and_submodule conditional_vector_map matrix_linear_equiv_pi bound_composed int_to_complex_vec bezout_coprime_data derivation_frame_existence)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem lie_submodule_dimension_bound {𝔰 : Lie g} (h : ∀ A, A ∈ 𝔰 ↔ anti_commutes_with_J A) :
    bezout_coprime_data 𝔰.toSubmodule (Fintype.card (fin_g_coproduct g) * (1 * 1) + Fintype.card (fin_g_coproduct g) * (1 * 1)) := by
  refine ⟨{l | ∃ x y : fin_g_coproduct g, l = entryLinearMap ℚ ℚ x y ∘ₗ (LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ))}, ?_, fun A => (h A).trans ⟨?_, fun k =>
      Matrix.ext fun x y => k _ ⟨x, y, rfl⟩⟩⟩
  · rintro _ ⟨x, y, rfl⟩
    exact pade_approximation_main.bounded_integer_lift_iff_entrywise.2 fun i j => pade_approximation_main.bounded_integer_lift_iff_entrywise.1 (((pade_approximation_main.bounded_integer_lift_single i j).transpose_2.mul base_case_zero_power).add (base_case_zero_power.mul (pade_approximation_main.bounded_integer_lift_single i j))) x y
  · rintro k _ ⟨x, y, rfl⟩
    exact congrFun (congrFun k x) y
theorem matrix_entry_bound_under_group_action (fr : gaussian_sum_period_domain.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) (R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (index_three : c₀⁻¹ ≤ approximation_growth_bounds.E 1 R₀) : ∃ f, shifted_polynomial_growth (approximation_growth_bounds.E 10 R₀) f ∧ ∀ τ : triplet_structure g, hermite_reduction_conditions c₀ τ →
    ∀ D P, trace_equality_condition (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', bound_iterated, hc', existence_bound_nat_param⟩ := transform_inverse_bound_unconditional g c₀ c0 _ (hR.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 hg) index_three
  rw [approximation_growth_bounds.E_add_cancel] at bound_iterated
  have hc := lt_min hc' one_pos
  obtain ⟨C, k_leq_R_bound, iterated_ack_right_bound⟩ := matrix_entry_bound_instance_matrix_quadratic_form_bounds (fin_g_coproduct g × Fin r) _ (pow_pos hc 2) _ (hR.E 4) (approximation_growth_bounds.approximate_function (k := 3) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))) (approximation_growth_bounds.ninety_nine_le_E_succ (k := 3) hR
    ((approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (approximation_growth_bounds.min_inv_leq_R bound_iterated (hR.E 3).one_inv_leq_R) (by positivity)).approx_pow_inv approximation_growth_bounds.Le.rational_num_bound))
  rw [approximation_growth_bounds.E_add_cancel] at k_leq_R_bound
  replace k_leq_R_bound := Nat.ceil_le.2 k_leq_R_bound
  refine ⟨_, ((shifted_polynomial_growth.const ⌈C⌉₊).mul ((shifted_polynomial_growth.identity_is_polynomial_growth.mul (shifted_polynomial_growth.identity_is_polynomial_growth.mul (.const (Fintype.card (fin_g_coproduct g × Fin r))))).add (.const 1))).mono (approximation_growth_bounds.approximate_function (k := 9) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.det_diophantine _ (Fin r) _ _ _ hc ((fr.det_diophantine _ (Fin r) _ _ _ hc' (existence_bound_nat_param τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (neg_j_times_tau τ) (1 : Matrix (Fin r) (Fin r) ℝ) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ) from kronecker_one _] at w
  have u : IsUnit (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ)).det := isUnit_det_of_right_inverse (B := extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ)⁻¹) (by
    rw [← block_mul, mul_nonsing_inv _ (by rw [((fr.complexification_tensor_lift_2 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), to_matrix_one])
  have tm : ∀ A B : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (A * B) = int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg int_matrix_to_real_matrix_quadratic_form_bounds h.2.1
  have h3 := congrArg int_matrix_to_real_matrix_quadratic_form_bounds h.2.2.1
  have h4 : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex τ) * bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat P) = bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat P) * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex τ) := h.2.2.2
  rw [show bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat P) = int_matrix_to_real_matrix_quadratic_form_bounds P by ext; simp [bilinear_form_shift_operator.map_to_real_x, bilinear_form_shift_operator.map_int_to_rat, int_matrix_to_real_matrix_quadratic_form_bounds]] at h4
  rw [tm, show int_matrix_to_real_matrix_quadratic_form_bounds ((D : ℤ) • P) = (D : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show int_matrix_to_real_matrix_quadratic_form_bounds (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℝ) from (eval_matrix_map_simplify _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show int_matrix_to_real_matrix_quadratic_form_bounds Pᵀ = (int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ from rfl] at h3
  have h5 : (int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ) * int_matrix_to_real_matrix_quadratic_form_bounds P := by
    rw [neg_j_times_tau, to_matrix_neg, block_mul, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have zero_pos_def : (0 : ℝ) < D := by exact_mod_cast h.1
  have reduction_coordinate_height_dichotomy := idempotent_real_matrix_trace_bound (e := (D : ℝ)⁻¹ • int_matrix_to_real_matrix_quadratic_form_bounds P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ zero_pos_def.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ zero_pos_def] at reduction_coordinate_height_dichotomy
  have := iterated_ack_right_bound _ _ (D * (D * Fintype.card (fin_g_coproduct g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy zero_pos_def.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
theorem ext_implies_lie_algebra_submodule_approximation (gamma_existence_2 : polynomial_set_condition) : Ext → lie_algebra_submodule_approximation_bound := by
  rintro ⟨fr, -⟩ g r R₀ hR hg hr
  obtain ⟨c₀, index_three, c0, red⟩ := gamma_existence_2 g R₀ hR hg
  obtain ⟨f, hf, H⟩ := matrix_entry_bound_under_group_action fr g r c0 R₀ hR hg hr index_three
  have bound_iterated := le_refl (approximation_growth_bounds.E 10 R₀)
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, choice_cp_log_q_bound, -⟩ := fr.analytic_coord_subalg g
  obtain ⟨f', hf', H'⟩ : ∃ f', shifted_polynomial_growth (approximation_growth_bounds.E 10 R₀) f' ∧ ∀ U N, bezout_coprime_data U N → bounded_rational_submodule (U ⊓ 𝔰.toSubmodule) (f' N) :=
    ⟨_, ((shifted_polynomial_growth.bound_composed (fin_g_coproduct g × fin_g_coproduct g)).comp (shifted_polynomial_growth.identity_is_polynomial_growth.add (.const (Fintype.card (fin_g_coproduct g) * (1 * 1) + Fintype.card (fin_g_coproduct g) * (1 * 1))))).mono
      (approximation_growth_bounds.approximate_function (k := 9) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))), fun _ _ hU => pade_approximation_main.bounded_dual_implies_rational_submodule (hU.good_map_inter (lie_submodule_dimension_bound s1))⟩
  have k := shifted_polynomial_growth.const (Fintype.card (fin_g_coproduct g))
  obtain ⟨e, modular_e6, he⟩ := ((hf'.comp ((k.mul ((shifted_polynomial_growth.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((shifted_polynomial_growth.bound_composed (fin_g_coproduct g × Fin r)).comp (hf.add (shifted_polynomial_growth.identity_is_polynomial_growth.mul (.const 1))))).bound_witness (approximation_growth_bounds.approximate_function (k := 10) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  refine ⟨e, modular_e6, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := diophantine_equiv_under_galois fr.hL2 hτ h γ
  have matrix_int_cast : ∀ A B : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ, bilinear_form_shift_operator.map_int_to_rat (A * B) = bilinear_form_shift_operator.map_int_to_rat A * bilinear_form_shift_operator.map_int_to_rat B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have map_to_V : ∀ A : matrix_over g ℤ, bilinear_form_shift_operator.map_int_to_rat (extract_witness_from_existential_bounded_field_degree_framework (Fin r) A) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good A) := fun A => eval_matrix_map_simplify A (Int.castRingHom ℚ)
  have i_two_ge_one : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good γ⁻¹.1) * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good γ.1) = 1 := by
    rw [← block_mul, ← pade_approximation_main.norm_inv_unit, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), to_matrix_one]
  have inv_gamma_mul_eq_one : ∀ w, symplectic_structure D (extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ.1 * P * extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ⁻¹.1) (omega_is_good γ.1 * w) ↔ symplectic_structure D P w := fun w => by
    rw [symplectic_structure, symplectic_structure, ← matrix_construction_mul_vec_eq_vec_mul, mulVec_mulVec, matrix_int_cast, matrix_int_cast, map_to_V, map_to_V, mul_assoc, i_two_ge_one, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good γ⁻¹.1)), i_two_ge_one, one_mulVec] using this
  generalize extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ.1 * P * extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ⁻¹.1 = P' at h' inv_gamma_mul_eq_one
  have ib : bounded_rational_matrix_lie_algebra_height_and_submodule (f D) (bilinear_form_shift_operator.map_int_to_rat P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, integer_matrix_one, total_scale⟩ := choice_cp_log_q_bound (Set.range fun p : Fin r × Fin r => (bilinear_form_shift_operator.map_int_to_rat P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at integer_matrix_one total_scale
  let ψ : theta_series_lie_algebra.is_product_function g r ℚ →ₗ[ℚ] (fin_g_coproduct g × Fin r → ℚ) := toLin' (bilinear_form_shift_operator.map_int_to_rat P' - (D : ℚ) • 1) ∘ₗ (matrix_linear_equiv_pi ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ symplectic_structure D P' w := fun w => by
    show (bilinear_form_shift_operator.map_int_to_rat P' - (D : ℚ) • 1) *ᵥ orbit_embedding w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, symplectic_structure]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    pade_approximation_main.bound_matrix_monotone (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : fin_g_coproduct g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((bilinear_form_shift_operator.map_int_to_rat P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((bilinear_form_shift_operator.map_int_to_rat P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (integer_matrix_one A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    pade_approximation_main.bound_matrix_monotone (pade_approximation_main.bounded_dual_implies_rational_submodule ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (inv_gamma_mul_eq_one w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(total_scale _).2 ((matrix_construction_commutes_iff_entrywise _ (bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat P'))).1 h'.2.2.2), (s2 _).2 ((fr.complexification_tensor_lift_2 g).1 _ hγ.1).2.1⟩
  · rw [symplectic_structure, ← matrix_construction_mul_vec_eq_vec_mul, mulVec_mulVec, ← (matrix_construction_commutes_iff_entrywise _ _).2 ((integer_matrix_one a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact pade_approximation_main.bounded_integer_lift_iff_entrywise.2 fun i j => pade_approximation_main.bounded_integer_lift_iff_entrywise.1 (((pade_approximation_main.bounded_integer_lift_single i j).mul (ib.sub' (·, p.1) (·, p.2))).sub_2
      ((ib.sub' (·, p.1) (·, p.2)).mul (pade_approximation_main.bounded_integer_lift_single i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine pade_approximation_main.bounded_integer_lift_iff_entrywise.2 fun i j => (pade_approximation_main.bounded_integer_lift_iff_entrywise.1 (ib.sub_2 (pade_approximation_main.bounded_integer_lift_one.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((bilinear_form_shift_operator.map_int_to_rat P' - (D : ℚ) • 1) *ᵥ orbit_embedding (single i j 1)) p
    rw [show orbit_embedding (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [orbit_embedding, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff
end theta_series_lie_algebra.derivation_eval_structure
end
section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]
theorem period_domain_axiom_implies_submodule_diophantine_bound (l1 : inverse_sq_list) : submodule_diophantine_approximation_bound := fun g r R₀ hR hg hr => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (fin_g_coproduct g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, by rw [← hn]; exact (approximation_growth_bounds.approximate_function (k := 0) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))), fun τ hτ B Y hB left_kernel_of_one_minus_eps => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : theta_series_lie_algebra.is_product_function g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := card_le_two_pow_T.setFinite.fintype
  have trace_norm_lt_one_implies_x_small : Fintype.card b ≤ n := card_le_two_pow_T.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z integer_matrix_one total_scale using fun l : b => (bound_iterated l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (fin_g_coproduct g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = orbit_embedding (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, orbit_embedding, hC, ← total_scale, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = orbit_embedding w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, k_leq_R_bound]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg orbit_embedding h)
  have abs_le_one_cases : ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = orbit_embedding y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, orbit_embedding] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => abs_le_one_cases _ (left_kernel_of_one_minus_eps _ (bound_iterated l.2).1)
  have e : (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := antisymmetric_matrix_extension_with_constraints (E := extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) (j := extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, extract_witness_from_existential_bounded_field_degree_framework, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, extract_witness_from_existential_bounded_field_degree_framework, extract_witness_from_existential_bounded_field_degree_framework, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ neg_j_times_tau τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← block_matrix_vector_mul]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 card_le_two_pow_T
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((block_matrix_vector_mul (cast_to_complex τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, orbit_embedding, mul_apply, hC, ← total_scale, map_to_real_x, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (matrix_product_entry_bound_matrix_entry_bounds (matrix_product_entry_bound_matrix_entry_bounds (A := Cᵀ) (B := extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (integer_matrix_one _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (integer_matrix_one _ _ _))
  generalize (Cᵀ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ) * C).det = d at d0 matrix_right_inverse dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at matrix_right_inverse
  have zero_pos_def := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨zero_pos_def, by rw [← Matrix.mul_assoc, matrix_right_inverse, Matrix.smul_mul], matrix_left_inverse, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le trace_norm_lt_one_implies_x_small).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) trace_norm_lt_one_implies_x_small)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * bilinear_form_shift_operator.map_to_real_x _ = bilinear_form_shift_operator.map_to_real_x _ * _
    rwa [show bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [symplectic_structure, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [matrix_right_inverse]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ orbit_embedding w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ orbit_embedding w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 zero_pos_def.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (bound_iterated l.2).1
end theta_series_lie_algebra.derivation_eval_structure
end
section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix matrix_quadratic_form_bounds
theorem symmetric_matrix_trace_ideal_bound_holds : symmetric_matrix_trace_ideal_bound := fun r R₀ hR hr => by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℚ (neighborhood_structure r ℚ) = n := ⟨_, rfl⟩
  have index_three : n ≤ approximation_growth_bounds.E 1 R₀ := by
    rw [← hn, Module.finrank_matrix, Module.finrank_self]; exact (approximation_growth_bounds.approximate_function (k := 0) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  obtain ⟨e, bound_iterated, he⟩ := pade_approximation_main.linear_systems_implies_symplectic_idempotent (Fin n × Fin n) _ (hR.E 2) (approximation_growth_bounds.approximate_function (k := 1) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
  rw [approximation_growth_bounds.E_add_cancel] at bound_iterated
  refine ⟨2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2), (approximation_growth_bounds.approximate_function (k := 3) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card))), fun L Y hL hY => ?_⟩
  obtain ⟨f, h1, h2⟩ := hn ▸ lie_algebra_height_and_submodule.span_by_finitely_many_elements {A ∈ L | ∃ B : neighborhood_structure r ℤ, (∀ i j, |B i j| ≤ Y) ∧ B.map (Int.cast : ℤ → ℚ) = A}
    ⟨L.zero_mem, 0, by simp, by simp⟩
  choose h3 β h4 h5 using h1
  have reduction_coordinate_height_dichotomy : ∀ l, (β l).IsSymm := fun l => Matrix.ext fun i j => Int.cast_injective (α := ℚ) ((h5 l ▸ hL _ (h3 l) :
    ((β l).map (Int.cast : ℤ → ℚ)).IsSymm).apply i j)
  have h7 : ∀ m k, (β m * β k).trace = ∑ p : Fin r × Fin r, β m p.1 p.2 * β k p.1 p.2 := fun m k => by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, (reduction_coordinate_height_dichotomy k).apply]
  have graded_alg_hom_iterated : ∀ {a b x y : ℤ}, |a| ≤ x → |b| ≤ y → |a * b| ≤ x * y := fun ha hb =>
    (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
  have y0_in_domain_X : (0 : ℤ) ≤ Y := Int.natCast_nonneg Y
  obtain ⟨q, z, q0, q_bracket_bound, integer_matrix_one, total_scale⟩ := (he ((Fin r × Fin r) × Fin n) (r * r * (Y * Y) * Y + Y)
    (fun a p => (β p.2 * β a.2).trace * β p.1 a.1.1 a.1.2) (fun a => β a.2 a.1.1 a.1.2) fun a =>
      ⟨(h4 _ _ _).trans (by push_cast; exact le_add_of_nonneg_left (by positivity)), fun p => by
        refine (graded_alg_hom_iterated (x := r * r * (Y * Y)) ?_ (h4 _ _ _)).trans (by push_cast; linarith)
        rw [h7]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          graded_alg_hom_iterated (h4 _ _ _) (h4 _ _ _)).trans_eq (by simp))⟩).2 (by
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := matrix_pseudo_inverse_exists_structure_compatibility_and_submodule_decomposition (of fun (a : Fin r × Fin r) l => (β l a.1 a.2 : ℝ))
      refine ⟨fun p => Z p.1 p.2, fun a => Eq.trans ?_ (congrFun₂ one_point_weighted_sum_probabilistic_independence_bounds a.1 a.2)⟩
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h7, Matrix.mul_apply, transpose_apply, of_apply, Int.cast_mul, Int.cast_sum]
      ring)
  have index_three : ∀ a : ℕ, a ≤ (Y + 2) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  have bound_iterated : (r * r * (Y * Y) * Y + Y + 2) ^ e ≤ (Y + 2) ^ ((r * r + 3 + 3) * e) := by
    rw [pow_mul, pow_add _ (r * r + 3)]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (index_three _))) e
    generalize r * r = R
    nlinarith [Nat.zero_le (R * Y * Y), Nat.zero_le (R * Y), Nat.zero_le (Y * Y * Y), Nat.zero_le (Y * Y)]
  have k_leq_R_bound : (2 + 2 * (n * n)) * ((r * r * (Y * Y) * Y + Y + 2) ^ e * (Y + 2) ^ 2) ≤
      (Y + 2) ^ (2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2)) := by
    rw [pow_add _ (2 + 2 * (n * n)), pow_add _ ((r * r + 3 + 3) * e)]
    exact Nat.mul_le_mul (index_three _) (Nat.mul_le_mul_right _ bound_iterated)
  have integer_matrix_one : ∀ p, |z p| ≤ ((r * r * (Y * Y) * Y + Y + 2) ^ e : ℕ) := fun p => by exact_mod_cast integer_matrix_one p
  generalize (r * r * (Y * Y) * Y + Y + 2) ^ e = W at q_bracket_bound integer_matrix_one k_leq_R_bound
  have card_le_two_pow_T : q ≤ W * (Y + 2) ^ 2 := q_bracket_bound.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨2 * q, fun i j => (q : ℤ) • (single i j 1 + single j i 1) - ∑ p : Fin n × Fin n, (2 * z p * β p.1 i j) • β p.2,
    by omega, (Nat.mul_le_mul (Nat.le_add_right _ _) card_le_two_pow_T).trans k_leq_R_bound, fun i j => ⟨?_, ?_, fun a b => ?_, fun S hS => ?_⟩,
    fun K _ _ s hs => ?_⟩
  · simp only [IsSymm, transpose_sub, transpose_smul, transpose_add, transpose_single, transpose_sum, (reduction_coordinate_height_dichotomy _).eq,
      add_comm (single j i (1 : ℤ))]
  · simp only [add_comm (single j i (1 : ℤ)), fun l => (reduction_coordinate_height_dichotomy l).apply i j]
  · refine le_trans ?_ (by exact_mod_cast k_leq_R_bound : ((2 + 2 * (n * n)) * (W * (Y + 2) ^ 2) : ℤ) ≤ _)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [add_mul, mul_comm (2 : ℤ) (W * _)]
    refine (abs_sub _ _).trans (add_le_add (graded_alg_hom_iterated (by rw [Nat.abs_cast]; exact_mod_cast card_le_two_pow_T) ?_)
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
        graded_alg_hom_iterated (graded_alg_hom_iterated (graded_alg_hom_iterated abs_two.le (integer_matrix_one p)) ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two)))
          ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two))).trans_eq (by simp; ring))))
    rw [Matrix.add_apply, single_apply, single_apply]
    split_ifs <;> simp
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h2 (hY hS))
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, symmetric_matrix_trace_identity β q z i j _ (hL _ (h3 k)), ← h5]
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have := congrArg (fun x : ℤ => 2 * (x : ℚ)) (total_scale ((i, j), k))
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum] at this
    rw [mul_assoc, Matrix.map_apply, ← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((β p.2).map (Int.cast : ℤ → ℚ) * (β k).map (Int.cast : ℤ → ℚ)).trace = ((β p.2 * β k).trace : ℤ) by
      simp [trace, Matrix.mul_apply]]
    ring
  · rw [show ((2 * q : ℕ) : K) • s - _ = ∑ p : Fin n × Fin n, (2 * z p * ((β p.2).map (Int.cast : ℤ → K) * s).trace) •
        (f p.1).map (Rat.cast : ℚ → K) from Matrix.ext fun i j => by
      rw [Matrix.sub_apply, of_apply, symmetric_matrix_trace_identity β q z i j s hs]
      simp [Matrix.sum_apply, ← h5]]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3 _, rfl⟩)
end theta_series_lie_algebra.derivation_eval_structure
end
