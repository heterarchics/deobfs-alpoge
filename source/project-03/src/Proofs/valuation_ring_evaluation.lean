import Proofs.roth_theorem_height_bound
import Proofs.size_tower_growth_bounds
import Proofs.wronskian_degree_bounds

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

namespace valuation_ring_evaluation_and_derivations

theorem map_aeval_poly_commutes {R R' γ ι : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (c : γ → R) (x : ι → R) (Θ : R)
    (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (poly_eval_via_split_hom c x Θ f) = poly_eval_via_split_hom (φ ∘ c) (φ ∘ x) (φ Θ) f := by
  unfold poly_eval_via_split_hom
  rw [Polynomial.hom_eval₂]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [eval_at_derivation]) fun i => ?_
  cases i <;> simp [eval_at_derivation]

section Point
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)

theorem inverse_in_units (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z) {y : K} (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0]; exact valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z)
  have e := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hy hi
  rw [mul_inv_cancel₀ hy0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at e
  exact ⟨hi, (inv_eq_of_mul_eq_one_right e.symm).symm⟩

theorem valuation_map_div (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, boolean_component_weight⟩ := inverse_in_units z hz hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hi, boolean_component_weight]
  exact ⟨z.A.mul_mem hx hi, rfl⟩

theorem valuation_rational_map [CharZero K] [CharZero F] (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z) (q : ℚ) :
    algebraMap ℚ K q ∈ z.A ∧ z.val (algebraMap ℚ K q) = algebraMap ℚ F q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have h_forall_k_j : z.val ((q.den : ℕ) : K) ≠ 0 := by rw [val_nat_cast_valuation_derivation_defect]; exact Nat.cast_ne_zero.2 q.den_nz
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : algebraMap ℚ K q = (q.num : K) / (q.den : K) := by rw [← Rat.cast_def]; exact eq_ratCast _ q
  obtain ⟨h1, h2⟩ := valuation_map_div z hz hn hd h_forall_k_j
  rw [e, h2, val_int_eq_int, val_nat_cast_valuation_derivation_defect, eq_ratCast (algebraMap ℚ F) q, Rat.cast_def]
  exact ⟨h1, rfl⟩

end Point

theorem valuation_poly_eval_commutes {K F γ ι : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) (c : γ → K) (x : ι → K) (Θ : K)
    (hc : ∀ k, c k ∈ z.A) (hx : ∀ i, x i ∈ z.A) (hΘ : Θ ∈ z.A) (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c x Θ f ∈ z.A ∧ z.val (poly_eval_via_split_hom c x Θ f) = poly_eval_via_split_hom (z.val ∘ c) (z.val ∘ x) (z.val Θ) f := by
  have e : ((poly_eval_via_split_hom (fun k => (⟨c k, hc k⟩ : z.A)) (fun i => ⟨x i, hx i⟩) ⟨Θ, hΘ⟩ f : z.A) : K) =
      poly_eval_via_split_hom c x Θ f := map_aeval_poly_commutes z.A.subtype _ _ _ f
  refine ⟨by rw [← e]; exact Subtype.coe_prop _, ?_⟩
  rw [← e, val_equals_phi, map_aeval_poly_commutes]
  congr 1
  · funext k; exact (val_equals_phi z ⟨c k, hc k⟩).symm
  · funext i; exact (val_equals_phi z ⟨x i, hx i⟩).symm
  · exact (val_equals_phi z ⟨Θ, hΘ⟩).symm

def option_sum_swap_valuation_ring_evaluation_and_derivations {γ : Type} {s : ℕ} : Option (γ ⊕ Fin s) → γ ⊕ Option (Fin s) :=
  fun o => o.elim (.inr none) (Sum.map id some)

theorem poly_eval_option_rewrite {γ S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (Θ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : poly_eval_via_split_hom c t Θ f =
      eval_at_derivation c (fun o : Option (Fin s) => o.elim Θ t) (rename option_sum_swap_valuation_ring_evaluation_and_derivations ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) := by
  have boolean_component_weight : Sum.elim c (fun o : Option (Fin s) => o.elim Θ t) ∘ option_sum_swap_valuation_ring_evaluation_and_derivations = fun o => o.elim Θ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | i <;> rfl
  rw [bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_filtration_data.homogeneous_decomposition_height.eval_sum_elim_eq_aeval_homogeneous_scaling_and_degree_bounds_2, aeval_rename, boolean_component_weight,
    bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_filtration_data.homogeneous_decomposition_height.option_equiv_symm_aeval]

theorem size_succ_three_eq_pow_eight (L : ℕ) : size (L + 3) = size L ^ 8 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem size_bound_m_leq {L m : ℕ} (h : m ≤ 64 * size L ^ 2) : m ≤ size (L + 3) := by
  rw [size_succ_three_eq_pow_eight]
  have reduction_coordinate_height_dichotomy : 64 ≤ size L ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ size L ^ 6 := Nat.pow_le_pow_left (floor_exp_lower_bound L) 6
  calc m ≤ 64 * size L ^ 2 := h
    _ ≤ size L ^ 6 * size L ^ 2 := Nat.mul_le_mul_right _ reduction_coordinate_height_dichotomy
    _ = size L ^ 8 := by ring

theorem germ_monotonicity_germ_valuation_monotonicity {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (ha : a ≤ L')
    (hL : L' + threshold_power a k' ≤ L + threshold_power a k) : 𝒢.valuation_compatibility_state_machine_expansion a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hs => h.2.2.2 H hH (property_monotone_in_b (by have := h.2.2.1; omega) le_rfl (size_monotone_inductive_step_arithmetic hL) hs)⟩

theorem valuation_nonvanishing_lift {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (algebra_map_injective : germ_polynomial_height_transfer_height_bound_roth_theorem_2)
    {γ : Type} [Fintype γ] {a X L s N : ℕ} (j : Fin s ≃ Fin 𝒢.s) (c : γ → ℚ) (ϑ : 𝒢.K) (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 3)
    (hγ : card γ ≤ size (L + 3)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (h_threshold_pos : 𝒢.constrained_simplex X L ϑ)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (hf : bounded_univariate_poly_of_mv N f) (hN : 2 * N + 1 ≤ size (L + 3))
    (h0 : poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ≠ 0) :
    𝒢.z.val (poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_a_le_l : a ≤ L := hr.2.1
  have nonvanishing_log_representation : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hsj : s = 𝒢.s := by simpa using Fintype.card_congr j
  have hT := ((hr_applied F 𝒢 a X L).2.1 hX).2
  have hP := algebra_map_injective F γ (Option (Fin s)) 𝒢 a X (L + 3) c (fun o => o.elim ϑ (𝒢.T ∘ j))
    (rename option_sum_swap_valuation_ring_evaluation_and_derivations ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) hr.1 (by omega) hX
    (by rw [Fintype.card_option, Fintype.card_fin]; have := hr.1; omega) hγ
    (fun k => (hc k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size_monotone_inductive_step_arithmetic (by omega)) nonvanishing_log_representation))
    (fun o => by
      rcases o with _ | i
      · exact 𝒢.germ_monotone_in_L hX1 le_rfl (by omega) h_threshold_pos
      · exact 𝒢.germ_monotone_in_L hX1 le_rfl (by omega) (hT (j i)))
    (poly_degree_monotone_algebraic_independence_bounding hN (rename_preserves_bound_admissible_structure_main_existence
      (bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_filtration_data.homogeneous_decomposition_height.option_equiv_growth_bound hf) _))
  rw [← poly_eval_option_rewrite] at hP
  have h_val_compat_3 : 𝒢.valuation_compatibility_state_machine_expansion a X (L + 3 + threshold_power a 2) 0 := by
    refine germ_monotonicity_germ_valuation_monotonicity 𝒢 hr (by omega) ?_
    have h3 : threshold_power a 3 = 1000 * (a + 1) * threshold_power a 2 := tower_succ_step_height_bound_roth_theorem a 2
    have h1 := binomial_coefficient_positivity a 2
    have h2 : threshold_power a 2 ≤ (a + 1) * threshold_power a 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [tower_base_zero, h3, mul_assoc]
    generalize (a + 1) * threshold_power a 2 = Q at h2 ⊢
    omega
  exact ((hr_applied F 𝒢 a X (L + 3 + threshold_power a 2)).2.2.2.2.1 _ h_val_compat_3 hP).1 h0

theorem derivation_log_derivative_rule (h_last_hyp_3 : bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.derivation_evaluation_formulas) {γ σ S : Type} [Fintype γ] [Fintype σ]
    [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S)
    (ϑ : S) (h : 𝒮.place_good_condition c t ϑ) (l : σ ⊕ Fin r) :
    D (𝒮.var_image c t ϑ l) / 𝒮.var_image c t ϑ l = 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : poly_eval_via_split_hom c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [structure_submodule_embedding_data.var_image, h0])
  have hA : poly_eval_via_split_hom c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [structure_submodule_embedding_data.var_image, h0])
  have hxl := hx l
  have key : 𝒮.var_image c t ϑ l * poly_eval_via_split_hom c t ϑ 𝒮.B = poly_eval_via_split_hom c t ϑ (𝒮.A l) := by
    simp [structure_submodule_embedding_data.var_image, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [structure_submodule_embedding_data.mv_polynomial_log_derivative, ← h_last_hyp_3 γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

theorem valuation_structured_expr_commutes {K F γ σ : Type} [Field K] [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (z : bounded_height_framework.V.pointed_stalk_hom K F) (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K)
    (ϑ : K) (hc : ∀ k, c k ∈ z.A) (ht : ∀ i, t i ∈ z.A) (h_threshold_pos : ϑ ∈ z.A) (hK : 𝒮.place_good_condition c t ϑ)
    (hF : 𝒮.place_good_condition (z.val ∘ c) (z.val ∘ t) (z.val ϑ)) (w : γ ⊕ Fin s → K) (hw : ∀ k, w k ∈ z.A) (l : σ ⊕ Fin r) :
    z.val (𝒮.mv_polynomial_log_derivative c t ϑ w l) = 𝒮.mv_polynomial_log_derivative (z.val ∘ c) (z.val ∘ t) (z.val ϑ) (z.val ∘ w) l := by
  have boolean_component_weight := valuation_poly_eval_commutes z c t ϑ hc ht h_threshold_pos
  rw [bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds.solution_formula 𝒮 hK,
    bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds.solution_formula 𝒮 hF]
  have hN := valuation_preserves_finite_sum z Finset.univ
    (fun k => w k * poly_eval_via_split_hom c t ϑ (bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds.num_poly 𝒮 k l))
    fun k _ => z.A.mul_mem (hw k) (boolean_component_weight _).1
  have hm := z.A.mul_mem (boolean_component_weight (𝒮.A l)).1 (boolean_component_weight 𝒮.B).1
  have h_sum_le_height : bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds.wronskian_denominator 𝒮 c t ϑ l ∈ z.A ∧
      z.val (bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds.wronskian_denominator 𝒮 c t ϑ l) =
        bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds.wronskian_denominator 𝒮 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) l := by
    unfold bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds.wronskian_denominator
    refine ⟨z.A.mul_mem hm (boolean_component_weight _).1, ?_⟩
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hm (boolean_component_weight _).1, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (boolean_component_weight _).1 (boolean_component_weight _).1, (boolean_component_weight _).2, (boolean_component_weight _).2, (boolean_component_weight _).2]
  have hD0 : z.val (bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds.wronskian_denominator 𝒮 c t ϑ l) ≠ 0 := by
    rw [h_sum_le_height.2]
    exact bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds.denom_ne_zero_2 𝒮 hF l
  rw [(valuation_map_div z hz hN.1 h_sum_le_height.1 hD0).2, hN.2, h_sum_le_height.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hw k) (boolean_component_weight _).1, (boolean_component_weight _).2]; rfl

section Values
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem valuation_poly_eval_germ (h_threshold_pos : ϑ ∈ 𝒢.z.A) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ∈ 𝒢.z.A ∧
      𝒢.z.val (poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) =
      poly_eval_via_split_hom (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) f := by
  have hq := fun q : ℚ => valuation_rational_map (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h := valuation_poly_eval_commutes 𝒢.z (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1) (fun i => 𝒢.mem (j i)) h_threshold_pos f
  have h_s_c_ne_zero : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  rwa [h_s_c_ne_zero] at h

theorem germ_gen_approximation_val (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (algebra_map_injective : germ_polynomial_height_transfer_height_bound_roth_theorem_2) (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 3) (hu : 𝒢.galois_divisor_group a X L ξ)
    (hS : 𝒮.size_bound_class 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (h_threshold_pos : 𝒢.constrained_simplex X L ϑ)
    (hgen : algebraic_independent_specialization_height_bound_roth_theorem 𝒮 c (𝒢.T ∘ j) ϑ ξ) :
    𝒮.place_good_condition (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) ∧
      𝒮.var_image (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ := by
  obtain ⟨-, -, hreg, hypothesis_name⟩ := hgen
  have boolean_component_weight := valuation_poly_eval_germ 𝒢 j c ϑ h_threshold_pos.1
  have hγ : card γ ≤ size (L + 3) := hS.1.trans (size_monotone_inductive_step_arithmetic (by omega))
  have hg := floor_exp_lower_bound L
  have tensor_lsmul_eq : ∀ l, 𝒮.var_image (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) l = 𝒢.z.val (ξ l) := by
    intro l
    have hx := hreg.2.2 l
    have hB : poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ 𝒮.B ≠ 0 := fun h0 => hx (by simp [structure_submodule_embedding_data.var_image, h0])
    have h_special_eigvec := valuation_nonvanishing_lift 𝒢 hr_applied algebra_map_injective j c ϑ hr hγ hc h_threshold_pos _ hS.2.2.1
      (size_bound_m_leq (by nlinarith)) hB
    rw [← hypothesis_name]
    simp only [structure_submodule_embedding_data.var_image]
    rw [(valuation_map_div 𝒢.z 𝒢.isLocal (boolean_component_weight (𝒮.A l)).1 (boolean_component_weight 𝒮.B).1 h_special_eigvec).2, (boolean_component_weight (𝒮.A l)).2, (boolean_component_weight 𝒮.B).2]
  refine ⟨⟨?_, ?_, fun l => ?_⟩, funext tensor_lsmul_eq⟩
  · rw [← (boolean_component_weight 𝒮.W).2, hreg.1, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  · rw [← (boolean_component_weight _).2]
    exact valuation_nonvanishing_lift 𝒢 hr_applied algebra_map_injective j c ϑ hr hγ hc h_threshold_pos _
      (bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_filtration_data.homogeneous_decomposition_height.derivative_doubles_bound hS.2.1) (size_bound_m_leq (by nlinarith))
      hreg.2.1
  · rw [tensor_lsmul_eq]
    exact (hu.2 l).2

end Values

section partial_derivative_expansion
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem log_derivative_single_var (h_last_hyp_3 : bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.derivation_evaluation_formulas) (hgen : algebraic_independent_specialization_height_bound_roth_theorem 𝒮 c (𝒢.T ∘ j) ϑ ξ)
    (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (Sum.elim 0 (Pi.single i 1)) l = 𝒢.D (j i) (ξ l) / ξ l := by
  obtain ⟨-, -, hreg, hypothesis_name⟩ := hgen
  have h := derivation_log_derivative_rule h_last_hyp_3 𝒮 ((𝒢.D (j i)).restrictScalars ℤ) _ _ _ hreg l
  have hw : Sum.elim (((𝒢.D (j i)).restrictScalars ℤ) ∘ (algebraMap ℚ 𝒢.K ∘ c))
      (((𝒢.D (j i)).restrictScalars ℤ) ∘ (𝒢.T ∘ j)) = (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) := by
    funext k
    rcases k with k | i'
    · exact (𝒢.D (j i)).map_algebraMap (c k)
    · change 𝒢.D (j i) (𝒢.T (j i')) = (Pi.single i 1 : Fin s → 𝒢.K) i'
      rw [𝒢.dual, Pi.single_apply]
      by_cases h' : i' = i
      · subst h'
        simp
      · have kernel_nonzero : j i ≠ j i' := fun e => h' (j.injective e).symm
        simp [h', kernel_nonzero]
  rw [hw, hypothesis_name] at h
  exact h.symm

theorem log_derivative_val_commutes (h_last_hyp_3 : bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.derivation_evaluation_formulas) (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (algebra_map_injective : germ_polynomial_height_transfer_height_bound_roth_theorem_2)
    (hr : 𝒢.valuation_compatibility_state_machine_expansion a X L 3) (hu : 𝒢.galois_divisor_group a X L ξ) (hS : 𝒮.size_bound_class 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X)
    (h_threshold_pos : 𝒢.constrained_simplex X L ϑ) (hgen : algebraic_independent_specialization_height_bound_roth_theorem 𝒮 c (𝒢.T ∘ j) ϑ ξ) (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l =
      𝒢.prodLift_x 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hq := fun q : ℚ => valuation_rational_map (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h_s_c_ne_zero : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  have h_approx_val := (germ_gen_approximation_val 𝒢 j ξ 𝒮 c ϑ hr_applied algebra_map_injective hr hu hS hc h_threshold_pos hgen).1
  have h_w_ne_zero : ∀ k, (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k ∈ 𝒢.z.A ∧
      𝒢.z.val ((Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k) =
        (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) k := by
    intro k
    rcases k with k | i'
    · exact ⟨𝒢.z.A.zero_mem, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations 𝒢.z⟩
    · by_cases h : i' = i
      · subst h
        simp [valuation_maps_one_to_one_valuation_ring_hom_and_derivations 𝒢.z]
      · simp [Pi.single_apply, h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations 𝒢.z]
  have hwv : 𝒢.z.val ∘ (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) =
      (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) := funext fun k => (h_w_ne_zero k).2
  have h_generic := (hr_applied F 𝒢 a X L).2.1 hX
  have hD := (hr_applied F 𝒢 a X L).2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (𝒢.germ_monotone (by norm_num) hr) (hu.2 l).1
    fun i' => h_generic.1.2 (j i) i'
  rw [← hwv, ← h_s_c_ne_zero, ← valuation_structured_expr_commutes 𝒢.z 𝒢.isLocal 𝒮 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1)
    (fun i' => 𝒢.mem (j i')) h_threshold_pos.1 hgen.2.2.1 (by rw [h_s_c_ne_zero]; exact h_approx_val) (Sum.elim 0 (Pi.single i 1))
    (fun k => (h_w_ne_zero k).1) l, log_derivative_single_var 𝒢 j ξ 𝒮 c ϑ h_last_hyp_3 hgen,
    (valuation_map_div 𝒢.z 𝒢.isLocal hD.1 (hu.2 l).1.1 (hu.2 l).2).2]
  rfl

end partial_derivative_expansion

open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.wronskian_degree_bounds in
theorem vanishing_preservation_under_val (hR : germ_closure_properties_height_bound_roth_theorem_2) (hP : germ_polynomial_height_transfer_height_bound_roth_theorem_2) {F γ σ : Type} [Field F] [CharZero F]
    [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s)
    (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K) :
    𝒢.valuation_compatibility_state_machine_expansion a X L 3 → 𝒢.galois_divisor_group a X L ξ → 𝒮.size_bound_class 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) →
      𝒢.constrained_simplex X L ϑ → algebraic_independent_specialization_height_bound_roth_theorem 𝒮 c (𝒢.T ∘ j) ϑ ξ →
        ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
          (𝒮.surjectivity_of_solution_map (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
            𝒮.surjectivity_of_solution_map (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) fun b k => (z b k : F) := by
  intro hr hu hS hc h_threshold_pos hgen z hz h_deformation
  have h_approx_val := (germ_gen_approximation_val 𝒢 j ξ 𝒮 c ϑ hR hP hr hu hS hc h_threshold_pos hgen).1
  set box_theta_transform : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with mat_vec_eq_delta
  have is_unit_preserved_under_ring_map : ∀ (E : Type) [Field E] [CharZero E], algebraMap ℚ E ∘ box_theta_transform =
      Sum.elim (algebraMap ℚ E ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : E) := by
    intro E _ _
    rw [mat_vec_eq_delta, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (surjectivity_iff_matrix 𝒮 hgen.2.2.1 _).1 h_deformation
  have hK : poly_eval_via_split_hom (algebraMap ℚ 𝒢.K ∘ box_theta_transform) (𝒢.T ∘ j) ϑ (determinant_matrix_poly 𝒮 J) ≠ 0 := by
    rw [is_unit_preserved_under_ring_map 𝒢.K]
    exact (jacobian_det_submatrix_identity 𝒮 _ (fun b k => (z b k : 𝒢.K)) _ ϑ J).trans_ne left_kernel_of_one_minus_eps
  have hg := floor_exp_lower_bound L
  have hσ : card σ ≤ size L := by
    have h1 := hu.1
    have h2 := hr.2.1
    have h3 := L_le_size_L L
    rw [Fintype.card_sum] at h1
    omega
  have hγ : card γ ≤ size L := hS.1
  have mul_le_mul_2 := Nat.mul_le_mul hσ hγ
  have hσ2 := Nat.mul_le_mul_left (card σ) hσ
  have h_card_bound_13 : card (γ ⊕ (Fin (card σ) × γ)) ≤ size (L + 3) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact size_bound_m_leq (by nlinarith)
  have hN : 2 * (card σ * (13 * size L + 6 + card σ)) + 1 ≤ size (L + 3) :=
    size_bound_m_leq (by nlinarith)
  have h_theta_transform_bound : ∀ k, ht (box_theta_transform k) ≤ size L * Real.log X := by
    rintro (k | p)
    · exact hc k
    · exact hz p.1 p.2
  have boolean_component_weight := valuation_nonvanishing_lift 𝒢 hR hP j box_theta_transform ϑ hr h_card_bound_13 h_theta_transform_bound h_threshold_pos _
    (jacobian_poly_degree_bound 𝒮 hS J) hN hK
  rw [(valuation_poly_eval_germ 𝒢 j box_theta_transform ϑ h_threshold_pos.1 _).2, is_unit_preserved_under_ring_map F] at boolean_component_weight
  exact (surjectivity_iff_matrix 𝒮 h_approx_val _).2 ⟨J, (jacobian_det_submatrix_identity 𝒮 _ (fun b k => (z b k : F)) _ _ J).symm.trans_ne boolean_component_weight⟩


end valuation_ring_evaluation_and_derivations

theorem auxiliary_implication_chain_conclusion : valuation_ring_evaluation_and_derivations := by
  intro h_last_hyp_3 hr_applied _ algebra_map_injective F γ σ _ _ _ _ _ 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc h_threshold_pos hgen c' t
  obtain ⟨hreg, hypothesis_name⟩ := valuation_ring_evaluation_and_derivations.germ_gen_approximation_val 𝒢 j ξ 𝒮 c ϑ hr_applied algebra_map_injective hr hu hS hc h_threshold_pos hgen
  exact ⟨hreg, hypothesis_name, fun i l => valuation_ring_evaluation_and_derivations.log_derivative_val_commutes 𝒢 j ξ 𝒮 c ϑ h_last_hyp_3 hr_applied algebra_map_injective hr hu hS hc h_threshold_pos hgen i l,
    valuation_ring_evaluation_and_derivations.vanishing_preservation_under_val hr_applied algebra_map_injective 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc h_threshold_pos hgen⟩

end bounded_height_framework.V.height_bound_roth_theorem
