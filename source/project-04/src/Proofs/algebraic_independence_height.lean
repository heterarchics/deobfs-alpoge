import Proofs.valuation_wronskian_implications
import Proofs.log_height_bounds_3
import Proofs.valuation_ring_properties_2

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height

namespace bounded_height_framework.schneider_transcendence_height.valuation_height_transcendence

theorem ratio_field_of_valuation_conditions {k K : Type} [Field k] [Field K] [Algebra k K] {Y : presentation_data_descent_data_frobenius_lifting k K} (Δ : delta_structure Y) {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (hΔ : Δ.delta_solution_property m τ f) :
    f 0 ≠ 0 ∧ AlgebraicIndependent k fun l : Fin p => f l.succ / f 0 := by
  obtain ⟨-, ⟨h0, g, hg, hgf⟩, -⟩ := hΔ
  have hT : (PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k p τ : tensor_exterior_power k K p m) ≠ 0 := by
    intro h
    apply h0
    simp [curried_module, h]
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := by
    intro h
    apply h0
    simp [curried_module, h]
  refine ⟨rational_in_zmultiples_implies_zero, ?_⟩
  convert hg using 1
  funext l
  have h1 := hgf l
  simp only [curried_module, smul_smul] at h1
  rw [div_eq_iff rational_in_zmultiples_implies_zero]
  exact smul_left_injective K hT h1

theorem height_bound_via_specialization {K₀ : Type} [Field K₀] [CharZero K₀] {p M : ℕ} {τ₀ : Fin p → K₀}
    (hτ : IsTranscendenceBasis ℚ τ₀) (f₀ : Fin (p + 1) → K₀) (rational_in_zmultiples_implies_zero : f₀ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin p => f₀ l.succ / f₀ 0) (x : Fin (M + 1) → K₀) :
    ∃ (G : Finset K₀) (C₃ C₄ : ℝ), 0 ≤ C₃ ∧ ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom K₀ F),
      (∀ a ∈ G, a ∈ z.A) → (∀ q : ℚ, (q : K₀) ∈ z.A ∧ z.val q = q) →
        logHeight (fun i => z.val (x i)) ≤ C₃ * logHeight (fun i => z.val (f₀ i)) + C₄ * finrank ℚ F := by
  classical
  set g : Fin p → K₀ := fun l => f₀ l.succ / f₀ 0
  choose N R hlead hrel using fun i => alg_indep_root_poly hτ hind (x i)
  choose A E hE h_le_sup_left using fun (i : Fin (M + 1)) (j : Fin (N i + 2)) => mv_polynomial_aeval_height_bound (R i j)
  refine ⟨Finset.univ.image f₀ ∪ {(f₀ 0)⁻¹} ∪ Finset.univ.image x ∪
      Finset.univ.image (fun i => (aeval g (R i (Fin.last _)))⁻¹),
    ∑ i, ∑ j, E i j * p, ∑ i, (Real.log (N i + 1) + ∑ j, A i j),
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hE i j) (Nat.cast_nonneg p), ?_⟩
  intro F _ _ z hG hq
  have hf : ∀ j, f₀ j ∈ z.A := fun j => hG _ (by simp)
  have inv_in_z : (f₀ 0)⁻¹ ∈ z.A := hG _ (by simp)
  have hx : ∀ i, x i ∈ z.A := fun i => hG _ (by simp)
  have hli : ∀ i, (aeval g (R i (Fin.last _)))⁻¹ ∈ z.A := fun i => hG _ (by simp)
  have independent_on_Z : ∀ l, g l = f₀ l.succ * (f₀ 0)⁻¹ := fun l => div_eq_mul_inv _ _
  have hgA : ∀ l, g l ∈ z.A := fun l => by
    rw [independent_on_Z]
    exact z.A.mul_mem (hf _) inv_in_z
  set H := logHeight fun i => z.val (f₀ i)
  have cons_le_sum_pairs : z.val (f₀ 0) * z.val (f₀ 0)⁻¹ = 1 := by
    rw [← valuation_val_mul z (hf 0) inv_in_z, mul_inv_cancel₀ rational_in_zmultiples_implies_zero, alg_hom_val_one]
  have coeff_eval_eq : ∀ l, z.val (g l) = z.val (f₀ l.succ) / z.val (f₀ 0) := fun l => by
    rw [independent_on_Z, valuation_val_mul z (hf _) inv_in_z, eq_div_iff (left_ne_zero_of_mul_eq_one cons_le_sum_pairs), mul_assoc,
      mul_comm (z.val (f₀ 0)⁻¹), cons_le_sum_pairs, mul_one]
  have hgh : ∀ l, logHeight₁ (z.val (g l)) ≤ H := fun l => by
    rw [coeff_eval_eq, logHeight₁_div_eq_logHeight]
    have : ![z.val (f₀ l.succ), z.val (f₀ 0)] = (fun i => z.val (f₀ i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (z.val (g l)) ≤ p * H := by
    calc _ ≤ ∑ _l : Fin p, H := Finset.sum_le_sum fun l _ => hgh l
      _ = p * H := by simp
  have hi : ∀ i, logHeight₁ (z.val (x i)) ≤
      (∑ j, E i j * p) * H + (Real.log (N i + 1) + ∑ j, A i j) * finrank ℚ F := by
    intro i
    have hc := fun j => val_respects_aeval z hq g hgA (R i j)
    have h_alg_extension_eq := valuation_polynomial_relation_preserved z _ (x i) (fun j => (hc j).1) (hx i) (hrel i)
    have z_val_nonzero := alg_hom_val_inv_ne_zero z (hlead i) (hc _).1 (hli i)
    have h1 := logHeight_one_root_bound _ _ z_val_nonzero h_alg_extension_eq
    have h2 := log_height_le_sum_log_height_one_height_bounds_valuations fun j => z.val (aeval g (R i j))
    have h3 : ∀ j, logHeight₁ (z.val (aeval g (R i j))) ≤ finrank ℚ F * A i j + E i j * p * H := fun j => by
      rw [(hc j).2, ← totalWeight_eq_finrank]
      calc _ ≤ _ := h_le_sup_left i j F fun l => z.val (g l)
        _ ≤ totalWeight F * A i j + E i j * (p * H) := by gcongr; exact hE i j
        _ = _ := by ring
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h4
    rw [totalWeight_eq_finrank] at h1
    linarith
  calc logHeight (fun i => z.val (x i)) ≤ ∑ i, logHeight₁ (z.val (x i)) := log_height_le_sum_log_height_one_height_bounds_valuations _
    _ ≤ ∑ i, ((∑ j, E i j * p) * H + (Real.log (N i + 1) + ∑ j, A i j) * finrank ℚ F) :=
      Finset.sum_le_sum fun i _ => hi i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

end bounded_height_framework.schneider_transcendence_height.valuation_height_transcendence

namespace bounded_height_framework.schneider_transcendence_height

open valuation_height_transcendence

theorem frame_compactness_height_bound_implication : frame_compactness_implication := by
  classical
  intro frames ax_existence_lifted_data_witt_vector_valuation_filtration_2 compactness_implication_2 k K _ _ _ _ Y Δ p m τ f hΔ ε hε
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨P, ι, h, τ₀, f₀, hB⟩ := ax_existence_lifted_data_witt_vector_valuation_filtration_2 k K Y Δ p m τ f hΔ
  obtain ⟨r, u, G₁, C₁, hu, h_le_hi⟩ := compactness_implication_2 k K Y Δ p m τ f P ι h τ₀ f₀ hΔ hB
  obtain ⟨-, -, hf, alg_indep_result_2, -⟩ := hB
  obtain ⟨alg_indep_witness, h_alg_indep_7⟩ := ratio_field_of_valuation_conditions Δ hΔ
  have rational_in_zmultiples_implies_zero : f₀ 0 ≠ 0 := fun h0 => alg_indep_witness (by rw [← hf 0, h0, map_zero])
  have hind : AlgebraicIndependent ℚ fun l : Fin p => f₀ l.succ / f₀ 0 := by
    have h1 : AlgebraicIndependent ℚ fun l : Fin p => f l.succ / f 0 :=
      h_alg_indep_7.restrictScalars (algebraMap ℚ k).injective
    apply AlgebraicIndependent.of_comp ι.toRatAlgHom
    convert h1 using 1
    funext l
    simp [hf, map_div₀]
  subst h
  obtain ⟨G₀, C₃, C₄, nd_coeff_result, hbound⟩ := height_bound_via_specialization alg_indep_result_2 f₀ rational_in_zmultiples_implies_zero hind P.x
  set ε' := ε / ((1 + ε) * (m * C₃ + 1)) with epsilon_def_2
  have h_pos_expr_2 : 0 < (m : ℝ) * C₃ + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) nd_coeff_result
    linarith
  have hε' : 0 < ε' := by positivity
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => hu β (by
    unfold diophantine_approximation_height_bounds.Pair.determinant_ratio
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r) u hu0 hu ε' hε'
  refine ⟨G₁ ∪ (G₀ ∪ G₂).image ι, fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨(1 + ε) * (m * ε' * |C₄| * d + m * |C₂| + |C₁| * d), fun F _ _ _ hd z hG h_k_lt_z => ?_⟩
  have h_mul_le_mul_22 : ∀ a : k, algebraMap k K a ∈ z.A := fun a => by
    by_contra hn
    have h1 := h_k_lt_z a
    rw [valuation_outside_ring_is_zero z hn] at h1
    have ha : a = 0 := (map_eq_zero_iff _ (algebraMap k F).injective).mp h1.symm
    exact hn (by rw [ha, map_zero]; exact z.A.zero_mem)
  have h_q_eval_y_in_k : ∀ q : ℚ, (q : K) ∈ z.A ∧ z.val q = q := fun q => by
    have e : (q : K) = algebraMap k K (q : k) := (map_ratCast _ q).symm
    refine ⟨e ▸ h_mul_le_mul_22 q, ?_⟩
    rw [e, h_k_lt_z, map_ratCast]
  set z' := pull ι z
  have hq' : ∀ q : ℚ, (q : P.K) ∈ z'.A ∧ z'.val q = q := fun q => by
    have e : ι q = q := map_ratCast ι q
    refine ⟨show ι q ∈ z.A from e ▸ (h_q_eval_y_in_k q).1, ?_⟩
    rw [valuation_pullback_eval, e, (h_q_eval_y_in_k q).2]
  have h_mem_z : ∀ a ∈ G₀ ∪ G₂, a ∈ z'.A := fun a ha => show ι a ∈ z.A from
    hG _ (Finset.mem_union_right _ (Finset.mem_image_of_mem ι ha))
  have hG₁ : ∀ a ∈ G₁, a ∈ z.A := fun a ha => hG _ (Finset.mem_union_left _ ha)
  obtain ⟨a, b, hH⟩ := h_le_hi F z hG₁ h_k_lt_z
  have h_extra_hypothesis_5 := hC₂ F hd z' (fun g hg => h_mem_z g (Finset.mem_union_right _ hg)) (fun q => (hq' q).1) a b
  have hX := hbound F z' (fun g hg => h_mem_z g (Finset.mem_union_left _ hg)) hq'
  simp only [z', valuation_pullback_eval, hf] at h_extra_hypothesis_5 hX
  rw [hd] at hH hX
  set H := logHeight fun i => z.val (f i)
  set X := logHeight fun i => z.val (ι (P.x i))
  set B := Δ.restricted_log_sum fun i => z.val (Y.x i)
  set L := Real.log |(discr F : ℝ)|
  have h_alg_indep_apply : 0 ≤ H := logHeight_nonneg _
  have hB0 : 0 ≤ B := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have l_pos : 0 ≤ L := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hδ : (1 + ε) * (m * ε' * C₃) ≤ ε := by
    have e : (1 + ε) * (m * ε' * C₃) = ε * (m * C₃) / (m * C₃ + 1) := by
      rw [epsilon_def_2]
      field_simp
    rw [e, div_le_iff₀ h_pos_expr_2]
    nlinarith
  have e2 := mul_le_mul_of_nonneg_left h_extra_hypothesis_5 hm0
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left hX (mul_nonneg hm0 hε'.le)
  have bounded_rational_projection_with_lifting_main_implication_chains : H ≤ m * ε' * C₃ * H + (m * ε' * C₄ * d + m * C₂ * (1 + L) + C₁ * d) + m * B := by nlinarith
  have main_implication_chain_main_implication_chains_2 := mul_le_mul_of_nonneg_right hδ h_alg_indep_apply
  have nonzero_weight_existence_main_implication_chains_2 := mul_le_mul_of_nonneg_left bounded_rational_projection_with_lifting_main_implication_chains (by linarith : (0 : ℝ) ≤ 1 + ε)
  have hK : m * ε' * C₄ * d + m * C₂ * (1 + L) + C₁ * d ≤
      (m * ε' * |C₄| * d + m * |C₂| + |C₁| * d) * (1 + L) := by
    have large_exponent_constant : m * ε' * C₄ * d ≤ m * ε' * |C₄| * d := by
      have := le_abs_self C₄
      have := mul_nonneg (mul_nonneg hm0 hε'.le) moller_character_formula
      nlinarith
    have degree_formula_local_embedding_approximation : m * C₂ ≤ m * |C₂| := mul_le_mul_of_nonneg_left (le_abs_self C₂) hm0
    have unit_shift_lemma : C₁ * d ≤ |C₁| * d := mul_le_mul_of_nonneg_right (le_abs_self C₁) moller_character_formula
    have pair_four_eq_neg : 0 ≤ m * ε' * |C₄| * d := by positivity
    have pair_five_eq_inv : 0 ≤ |C₁| * d := by positivity
    nlinarith [mul_nonneg pair_four_eq_neg l_pos, mul_nonneg pair_five_eq_inv l_pos, mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation (by linarith : (0 : ℝ) ≤ 1 + L)]
  have h_weight_2 := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end bounded_height_framework.schneider_transcendence_height
