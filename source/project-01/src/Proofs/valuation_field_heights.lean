module
public import Proofs.height_bound_algebraic_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_algebraic_independence
open NumberField Height Module diophantine_approximation_height_bounds MvPolynomial

section Values
variable {K F : Type} [Field K] [Field F]

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 (z : pointed_stalk_hom K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold pointed_stalk_hom.val; simp [h]

private lemma val_zero_eq_zero_cost_monotonicity_and_valuation_properties (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem _)]; exact map_zero z.φ

private lemma val_phi_one (z : pointed_stalk_hom K F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (one_mem _)]; exact map_one z.φ

private lemma nonzero_val_eventually (z : pointed_stalk_hom K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma pair_field_embedding_compatibility (P : Pair) (u : Fin P.n → P.K) : wronskian_determinant_diophantine_approximation_framework_2_2 P.shift_deriv u = P.determinant_ratio u := by
  rw [wronskian_determinant_diophantine_approximation_framework_2_2, Pair.determinant_ratio, ← Matrix.det_transpose]; rfl

private lemma pair_top_intermediate_field_fg (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG := by
  classical
  exact ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.adjoin_eq_top_2]⟩

private lemma trivial_product_vanishes {F B ι : Type} [Field F] [NumberField F] [IsEmpty ι] (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : height_sum_diophantine_approximation_framework_2_2 (fun _ => (1 : F)) u a b = 0 := by
  simp [height_sum_diophantine_approximation_framework_2_2]

private lemma log_discriminant_nonneg_ackermann_rate_bounds (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))

private lemma height_bound_by_weight (coordinate : logheight_one_bound) (P : Pair) {F : Type} [Field F] [NumberField F]
    (z : pointed_stalk_hom P.K F) (i : Fin (P.M + 1)) : ht (z.val (P.x i)) ≤ loc_scale P z := by
  have h0 : z.val (P.x 0) = 1 := by rw [P.x_zero, val_phi_one]
  unfold ht loc_scale
  gcongr
  exact coordinate F P.M (fun i => z.val (P.x i)) h0 i

private abbrev nonvanishing_index_type_height_bound_algebraic_independence (P : Pair) (𝒰 : pair_nonvanishing_indexed_family P) (X : transcendence_data_diophantine_approximation_framework_2) (ι : P.K →+* X.K) : Type :=
  {p : 𝒰.B × (Fin X.s → Fin P.n) // wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}

private lemma main_auxiliary_estimate_height_bound_algebraic_independence (𝒟 : Set ℕ) (gate : matrix_word_data 𝒟) (P : Pair) (𝒰 : pair_nonvanishing_indexed_family P) (X : transcendence_data_diophantine_approximation_framework_2)
    (ι : P.K →+* X.K) [Fintype (nonvanishing_index_type_height_bound_algebraic_independence P 𝒰 X ι)] :
    ∃ symmetric_positive_definite_imaginary Gg : Finset X.K, (∀ y ∈ symmetric_positive_definite_imaginary, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : pointed_stalk_hom X.K F) (J : ℝ),
        0 < J → (∀ g ∈ Gg, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
        (∀ y ∈ symmetric_positive_definite_imaginary, ht (z.val y) ≤ ρ * J) → (∀ g ∈ Gg, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * d * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β : nonvanishing_index_type_height_bound_algebraic_independence P 𝒰 X ι => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
          (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a b →
        ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
          eval (fun i => z.val (X.T i)) H = 0 := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ∅, by simp, fun δ hδ C => ⟨0, fun d _ c _ => ⟨1, one_pos, ?_⟩⟩⟩
    intro F _ _ hd z J left_kernel_of_one_minus_eps _ _ _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β : nonvanishing_index_type_height_bound_algebraic_independence P 𝒰 X ι => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) = fun _ => 1 := by
      funext β; rw [wronskian_determinant_diophantine_approximation_framework_2_2, Matrix.det_isEmpty, val_phi_one]
    rw [h1, trivial_product_vanishes] at hle
    have finrank_pos_5 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    exact absurd hle (not_le.mpr (mul_pos (mul_pos hδ finrank_pos_5) left_kernel_of_one_minus_eps))
  · obtain ⟨symmetric_positive_definite_imaginary, Gg, pure_shimura_hypothesis, -, -, hg⟩ := gate X hs (nonvanishing_index_type_height_bound_algebraic_independence P 𝒰 X ι) (fun β => ι ∘ 𝒰.u β.1.1 ∘ β.1.2)
      (fun β i => (map_ne_zero ι).mpr (𝒰.ne_zero _ _)) (fun β => β.2)
    refine ⟨symmetric_positive_definite_imaginary, Gg, pure_shimura_hypothesis, fun δ hδ C => ?_⟩
    obtain ⟨e, he⟩ := hg δ hδ C
    refine ⟨e, fun d hd c hc => ?_⟩
    obtain ⟨ρ, hρ, h⟩ := he d hd c hc
    exact ⟨ρ, hρ, fun F _ _ hF z J _ hG hD hS hC a b hle => h F hF z J hG hD hS hC a b hle⟩

theorem main_theorem_instance_height_bound_algebraic_independence : first_chain_implication := by
  intro bounded_degree_polynomial_representation_height_integrality_etal coordinate compare contraction 𝒟 gate P 𝒰 ε hε γ _ X c ι T₀ hκ hT hgen
  classical
  obtain ⟨germ_at_zero, C0, valuation_compat_3, r_nonneg⟩ := bounded_degree_polynomial_representation_height_integrality_etal P.K (Fin (P.M + 1)) P.x (Finset.univ.image 𝒰.gen)
    (fun f _ => by rw [P.adjoin_eq_top_2]; exact IntermediateField.mem_top)
  obtain ⟨ψ, Sc, Gc, N, contraction_condition, -, -, hcon⟩ := contraction X P.K (pair_top_intermediate_field_fg P) ι P.n P.shift_deriv T₀ hT 𝒰.B 𝒰.u 𝒰.ne_zero
    (fun a => by rw [pair_field_embedding_compatibility]; exact 𝒰.nonzero_charzero a)
  obtain ⟨symmetric_positive_definite_imaginary, Gg, pure_shimura_hypothesis, hg⟩ := main_auxiliary_estimate_height_bound_algebraic_independence 𝒟 gate P 𝒰 X ι
  obtain ⟨ideal_dimension_formula, C1, spectrum_map_comp_4, hR1⟩ := bounded_degree_polynomial_representation_height_integrality_etal X.K γ c (Sc ∪ symmetric_positive_definite_imaginary) (fun f hf => by
    rw [← hκ]; rcases Finset.mem_union.1 hf with h | h
    exacts [contraction_condition f h, pure_shimura_hypothesis f h])
  obtain ⟨G2, main_rank_bound, implication_chain_17, valuation_compat⟩ := bounded_degree_polynomial_representation_height_integrality_etal X.K (γ ⊕ 𝒰.witt_eval2_map_commute) (Sum.elim c (ι ∘ 𝒰.gen)) Gg
    (fun f _ => by rw [hgen]; exact IntermediateField.mem_top)
  obtain ⟨unipotent_radical_subgroup, h_unipotent_radical_subgroup, h_eval_split_2⟩ : ∃ unipotent_radical_subgroup : Finset P.K, (∀ β i, 𝒰.u β i ∈ unipotent_radical_subgroup) ∧ ∀ β, P.determinant_ratio (𝒰.u β) ∈ unipotent_radical_subgroup :=
    ⟨Finset.univ.image (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2) ∪ Finset.univ.image (fun β => P.determinant_ratio (𝒰.u β)),
      fun β i => Finset.mem_union_left _ (Finset.mem_image_of_mem (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2)
        (Finset.mem_univ (β, i))),
      fun β => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun β => P.determinant_ratio (𝒰.u β))
        (Finset.mem_univ β))⟩
  set cardinality_val : ℝ := (Fintype.card γ : ℝ)
  set A : ℝ := C1 * (1 + cardinality_val)
  have hA : 0 ≤ A := mul_nonneg spectrum_map_comp_4 (by positivity)
  obtain ⟨e, he⟩ := hg (ε / 2) (by positivity)
    (main_rank_bound * (1 + cardinality_val + Fintype.card 𝒰.witt_eval2_map_commute * (C0 * (P.M + 2))))
  refine ⟨germ_at_zero ∪ unipotent_radical_subgroup ∪ unipotent_radical_subgroup.image (·⁻¹), Gc ∪ Gg ∪ ideal_dimension_formula ∪ G2, e, fun d hd η hη => ?_⟩
  obtain ⟨h_he_fst, h_extra_39, hgd⟩ := he d hd η hη
  have hA1 : 0 < A + 1 := by linarith
  have hN1 : 0 < (N : ℝ) + Sc.card * A + 1 := by positivity
  obtain ⟨ρ, h_delta_bound_7, rho_cont_diff, h_pow_bound_6, rho_existence⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * (A + 1) ≤ h_he_fst ∧
      ρ * (N + Sc.card * A + 1) ≤ ε / 2 :=
    ⟨min 1 (min (h_he_fst / (A + 1)) ((ε / 2) / (N + Sc.card * A + 1))),
      lt_min one_pos (lt_min (div_pos h_extra_39 hA1) (div_pos (by positivity) hN1)), min_le_left _ _,
      (le_div_iff₀ hA1).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ hN1).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ρ, h_delta_bound_7, ?_⟩
  intro F _ _ hF z₀ z hG₀ hG h_step hcst h_zero_condition
  obtain ⟨hdisc, a, b, hab⟩ := h_zero_condition
  have h_continuous_on_5 : ∀ g ∈ Gc, g ∈ z.A := fun g h => hG g (by simp [h])
  have h_thousand_le : ∀ g ∈ Gg, g ∈ z.A := fun g h => hG g (by simp [h])
  have wronskian_valuation_bounds : ∀ g ∈ ideal_dimension_formula, g ∈ z.A := fun g h => hG g (by simp [h])
  have term_wlvqbu : ∀ g ∈ G2, g ∈ z.A := fun g h => hG g (by simp [h])
  have h_min_spec : ∀ g ∈ germ_at_zero, g ∈ z₀.A := fun g h => hG₀ g (by simp [h])
  have complex_sign_to_zmod2 : ∀ y ∈ unipotent_radical_subgroup, y ≠ 0 → z₀.val y ≠ 0 := fun y hy hy0 => nonzero_val_eventually z₀ hy0
    (hG₀ y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
    (hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
  set s0 := loc_scale P z₀ with s0_def
  have finrank_pos_5 : (0 : ℝ) < d := by rw [← hF]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have term_uphutc : 1 ≤ ρ * s0 := le_trans (by linarith [log_discriminant_nonneg_ackermann_rate_bounds F]) hdisc
  have h_s0_pos : 0 < s0 := lt_of_not_ge fun h => by
    have := mul_nonpos_of_nonneg_of_nonpos h_delta_bound_7.le h; linarith
  have hs0 : 1 ≤ s0 := by have := mul_le_mul_of_nonneg_right rho_cont_diff h_s0_pos.le; linarith
  have height_sum_bound_5 : ∑ j, ht (z.val (c j)) ≤ cardinality_val * (ρ * s0) := by
    calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, ρ * s0 := Finset.sum_le_sum fun j _ => hcst j
      _ = cardinality_val * (ρ * s0) := by simp [cardinality_val]
  have hS1 : ∀ f ∈ Sc ∪ symmetric_positive_definite_imaginary, ht (z.val f) ≤ A * (ρ * s0) := fun f hf =>
    calc ht (z.val f) ≤ C1 * (1 + ∑ j, ht (z.val (c j))) := hR1 F z wronskian_valuation_bounds f hf
      _ ≤ C1 * ((1 + cardinality_val) * (ρ * s0)) := mul_le_mul_of_nonneg_left (by linarith) spectrum_map_comp_4
      _ = A * (ρ * s0) := by ring
  obtain ⟨a', b', hab'⟩ := compare F 𝒰.B (nonvanishing_index_type_height_bound_algebraic_independence P 𝒰 X ι) (Fin P.n) (Fin X.s) Sc
    (fun β => z₀.val (P.determinant_ratio (𝒰.u β))) (fun β i => z₀.val (𝒰.u β i))
    (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i))))
    (fun k => z.val k) (z.val ψ) N (hcon F z h_continuous_on_5).1 (fun β => complex_sign_to_zmod2 _ (h_eval_split_2 β) (𝒰.nonzero_charzero β))
    (fun β i => complex_sign_to_zmod2 _ (h_unipotent_radical_subgroup β i) (𝒰.ne_zero β i)) (fun w μ hμ hk β => by
      obtain ⟨e', kernel_nonzero, h1, h3⟩ := (hcon F z h_continuous_on_5).2 w μ hμ (fun y hy => hk ⟨y, hy⟩) β
      have hj : z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 P.shift_deriv (𝒰.u β))) = z₀.val (P.determinant_ratio (𝒰.u β)) := by
        rw [pair_field_embedding_compatibility]; exact h_step (Sum.inr (Sum.inr β))
      refine ⟨⟨(β, e'), fun h0 => kernel_nonzero (by rw [h0, val_zero_eq_zero_cost_monotonicity_and_valuation_properties])⟩,
        fun i' => ⟨e' i', h_step (Sum.inr (Sum.inl (β, e' i')))⟩, ?_, ?_⟩
      · rw [← hj]; exact h1
      · intro hw; rw [← hj]; exact h3 hw) a b
  rw [hF] at hab'
  have hlh : logHeight (fun i => z₀.val (P.x i)) = d * s0 := by
    rw [s0_def, loc_scale, hF]; field_simp
  rw [hlh] at hab
  have hK : (N : ℝ) + ∑ k : Sc, ht (z.val k) ≤ ε / 2 * s0 := by
    have e1 : ∑ k : Sc, ht (z.val k) ≤ Sc.card * (A * (ρ * s0)) := by
      calc ∑ k : Sc, ht (z.val k) ≤ ∑ _k : Sc, A * (ρ * s0) :=
            Finset.sum_le_sum fun k _ => hS1 k (Finset.mem_union_left _ k.2)
        _ = Sc.card * (A * (ρ * s0)) := by simp
    have e2 : (N : ℝ) ≤ N * (ρ * s0) := le_mul_of_one_le_right (Nat.cast_nonneg _) term_uphutc
    have phi_preserves_sum_condition : ((N : ℝ) + Sc.card * A) * ρ ≤ ε / 2 := by linarith
    have bounded_rational_projection_from_linear_map : ((N : ℝ) + Sc.card * A) * (ρ * s0) ≤ ε / 2 * s0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right phi_preserves_sum_condition h_s0_pos.le
    linarith
  have hfin : ε / 2 * d * s0 ≤ height_sum_diophantine_approximation_framework_2_2 (fun β : nonvanishing_index_type_height_bound_algebraic_independence P 𝒰 X ι => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
      (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a' b' := by
    have := mul_le_mul_of_nonneg_left hK finrank_pos_5.le
    linarith
  have h_rho_eval_nonzero : 0 ≤ ρ * A := mul_nonneg h_delta_bound_7.le hA
  have h_rho_le : ρ ≤ h_he_fst := by linarith
  have hD : 1 + Real.log |(discr F : ℝ)| ≤ h_he_fst * s0 :=
    hdisc.trans (mul_le_mul_of_nonneg_right h_rho_le h_s0_pos.le)
  have shimura_height_bound : ∀ y ∈ symmetric_positive_definite_imaginary, ht (z.val y) ≤ h_he_fst * s0 := fun y hy => by
    have := hS1 y (Finset.mem_union_right _ hy)
    have h2 : A * ρ ≤ h_he_fst := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 h_s0_pos.le
    linarith
  have hx : ∑ k, ht (z₀.val (P.x k)) ≤ (P.M + 1) * s0 := by
    calc ∑ k, ht (z₀.val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), s0 := Finset.sum_le_sum fun k _ => height_bound_by_weight coordinate P z₀ k
      _ = (P.M + 1) * s0 := by simp
  have h_ratio_well_def : ∀ i, ht (z₀.val (𝒰.gen i)) ≤ C0 * (P.M + 2) * s0 := fun i =>
    calc ht (z₀.val (𝒰.gen i)) ≤ C0 * (1 + ∑ k, ht (z₀.val (P.x k))) :=
          r_nonneg F z₀ h_min_spec _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      _ ≤ C0 * ((P.M + 2) * s0) := mul_le_mul_of_nonneg_left (by linarith) valuation_compat_3
      _ = C0 * (P.M + 2) * s0 := by ring
  have strong_kernel_prop : ∀ g ∈ Gg, ht (z.val g) ≤ main_rank_bound * (1 + cardinality_val + Fintype.card 𝒰.witt_eval2_map_commute * (C0 * (P.M + 2))) * s0 :=
    fun g hg => by
      have h1 := valuation_compat F z term_wlvqbu g hg
      rw [Fintype.sum_sum_type] at h1
      have h2 : ∑ i : 𝒰.witt_eval2_map_commute, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))) ≤
          Fintype.card 𝒰.witt_eval2_map_commute * (C0 * (P.M + 2) * s0) := by
        calc _ ≤ ∑ _i : 𝒰.witt_eval2_map_commute, C0 * (P.M + 2) * s0 := Finset.sum_le_sum fun i _ => by
              simp only [Sum.elim_inr, Function.comp_apply]; rw [h_step i]; exact h_ratio_well_def i
          _ = _ := by simp
      have h3 : ∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) ≤ cardinality_val * s0 := by
        simp only [Sum.elim_inl]
        have := mul_le_mul_of_nonneg_right rho_cont_diff h_s0_pos.le
        have h_nonneg_6 : 0 ≤ cardinality_val := by positivity
        exact height_sum_bound_5.trans (mul_le_mul_of_nonneg_left (by linarith) h_nonneg_6)
      calc ht (z.val g) ≤ main_rank_bound * (1 + (∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) +
            ∑ i : 𝒰.witt_eval2_map_commute, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))))) := h1
        _ ≤ main_rank_bound * ((1 + cardinality_val + Fintype.card 𝒰.witt_eval2_map_commute * (C0 * (P.M + 2))) * s0) :=
            mul_le_mul_of_nonneg_left (by linarith) implication_chain_17
        _ = _ := by ring
  exact hgd F hF z s0 h_s0_pos h_thousand_le hD shimura_height_bound strong_kernel_prop a' b' hfin

end bounded_height_framework_2.V.height_bound_algebraic_independence
