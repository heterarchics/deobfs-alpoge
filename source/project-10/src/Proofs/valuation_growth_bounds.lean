module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F]

private theorem val_eq_phi_on_sub (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  unfold valuation_data_diophantine_approximation_framework_2.val; simp [h]

private theorem valuation_zero_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [val_eq_phi_on_sub z (zero_mem _)]; exact map_zero z.φ

private theorem valuation_one_height_bound_algebraic_independence (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  rw [val_eq_phi_on_sub z (one_mem _)]; exact map_one z.φ

private theorem valuation_inv_nonzero (z : valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ≠ 0) (h : x ∈ z.A) (h' : x⁻¹ ∈ z.A) :
    z.val x ≠ 0 := by
  have key : z.φ ⟨x, h⟩ * z.φ ⟨x⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hx)
  rw [val_eq_phi_on_sub z h]; exact left_ne_zero_of_mul_eq_one key

end Values

section Bounds
variable {G G' : ℕ → ℕ}

private theorem grow_fun_quadratic_lower_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem monotone_growth_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  nlinarith [grow_fun_quadratic_lower_bound hG b]

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (monotone_growth_bound hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem growth_iterate_leq_lift (hL : Lift G G') {k b b' : ℕ} (hk : k ≤ 99) (hb : b ≤ b') :
    G^[k] b ≤ G' b' :=
  (iterate_monotone_teichmuller_lift_construction_3 hL.1 hk hb).trans (hL.2 b')

private theorem growing_function_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ 6 * x ≤ G^[i + 1] b := by
  have h := grow_fun_quadratic_lower_bound hG (G^[i] b)
  have hxy := Nat.mul_le_mul hx hy
  rw [Function.iterate_succ_apply']
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

end Bounds

section approximation_condition_weighted_triple_approximation

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, he⟩

private theorem predicate_g_monotone {g g' : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : field_extension_data g X y c w) :
    field_extension_data g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => monotone_in_degree_parameter_height_bound_implication_chain h (hS.size.1 j),
    fun l => monotone_in_degree_parameter_height_bound_implication_chain h (hS.size.2.1 l), fun i => monotone_in_degree_parameter_height_bound_implication_chain h (hS.size.2.2 i)⟩

private theorem predicate_subset_monotone {g : ℕ} {τ K : Type} [Field K] {y : τ → K} {S S' : Finset K}
    (h : bounded_family_operations g y S) (hS : S' ⊆ S) : bounded_family_operations g y S' :=
  ⟨(Finset.card_le_card hS).trans h.1, fun x hx => h.2 x (hS hx)⟩

private abbrev alg_indep_data_field_extension_transfer (X : transcendence_data_diophantine_approximation_framework_2) {τ : Type} [Fintype τ] (y : τ → X.K)
    (h : AlgebraicIndependent ℚ y) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := τ
  y := y
  indep := h

end approximation_condition_weighted_triple_approximation

private theorem derivation_nonzero_implies_nonzero {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] {d : ι → Derivation ℚ K K} {u : ι → K} (h : wronskian_determinant_diophantine_approximation_framework_2_2 d u ≠ 0) (i : ι) :
    u i ≠ 0 := by
  intro hi
  apply h
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private theorem monotonicity_in_exponent {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ}
    {t : σ → F} (h : e ≤ e') (hr : height_bound_exists_diophantine_approximation_framework_2 e r t) : height_bound_exists_diophantine_approximation_framework_2 e' r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := hr
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem log_discriminant_nonneg_field_extension_transfer_2 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private theorem height_nonneg_height_bound_algebraic_independence {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht; positivity

private abbrev nonvanishing_index_type_field_extension_transfer (X : transcendence_data_diophantine_approximation_framework_2) {K₀ B : Type} [Field K₀] (ι : K₀ →+* X.K) {n : ℕ}
    (u : B → Fin n → K₀) : Type :=
  {p : B × (Fin X.s → Fin n) // wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}

section Arithmetic

private theorem real_ineq_chain_one {Λ J K t s n g : ℝ} (h_neg_j_le_lambda : Λ ≤ J) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hn : n ≤ g)
    (left_kernel_of_one_minus_eps : 0 ≤ J) (ht : t ≤ K * (1 + s)) (hs : Λ * s ≤ n * J) : Λ * t ≤ K * (1 + g) * J := by
  have h1 := mul_le_mul_of_nonneg_left ht hΛ
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add h_neg_j_le_lambda (hs.trans (mul_le_mul_of_nonneg_right hn left_kernel_of_one_minus_eps))) hK
  linarith

private theorem real_ineq_chain_two {Λ J N K s m : ℝ} (h_neg_j_le_lambda : Λ ≤ J) (hN : 0 ≤ N) (k_j_eq_j : 0 ≤ K * J)
    (hm : m ≤ N) (hs : Λ * s ≤ m * (K * J)) : Λ * (N + s) ≤ (N + N * K) * J := by
  have h1 := mul_le_mul_of_nonneg_right hm k_j_eq_j
  have h2 := mul_le_mul_of_nonneg_right h_neg_j_le_lambda hN
  linarith

private theorem real_ineq_chain_three {Λ J M A k : ℝ} (hΛ : 0 < Λ) (hk : 0 ≤ k) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hM : k * M ≤ Λ) (hA : Λ * A ≤ M * J) : k * A ≤ J := by
  refine le_of_mul_le_mul_left ?_ hΛ
  have h1 := mul_le_mul_of_nonneg_left hA hk
  have h2 := mul_le_mul_of_nonneg_right hM left_kernel_of_one_minus_eps
  linarith

private theorem real_ineq_chain_four {d J k S S' A : ℝ} (hd : 0 < d) (hk : 0 < k) (h : d * J ≤ k * S)
    (h' : S ≤ S' + d * A) (hA : 2 * k * A ≤ J) : 1 / (2 * k) * d * J ≤ S' := by
  rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left h' hk.le
  have h2 := mul_le_mul_of_nonneg_left hA hd.le
  linarith

private theorem real_ineq_chain_five {t K s₁ s₂ a b g J : ℝ} (hK : 0 ≤ K) (left_kernel_of_one_minus_eps : 1 ≤ J)
    (ht : t ≤ K * (1 + (s₁ + s₂))) (h₁ : s₁ ≤ a * J) (h₂ : s₂ ≤ b * J) (hab : a + b ≤ g) :
    t ≤ K * (g + 1) * J := by
  have h3 := mul_le_mul_of_nonneg_right hab (by linarith : (0 : ℝ) ≤ J)
  have h4 := mul_le_mul_of_nonneg_left (by linarith : 1 + (s₁ + s₂) ≤ (g + 1) * J) hK
  linarith

end Arithmetic

private theorem main_determinant_method_result {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (gate : field_diophantine_bound G) (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2)
    {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K)
    (hS : field_extension_data g X y c w) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g)
    (hξ : ∀ β i, bounded_dependence_with_constant g y (ξ β i)) (hj : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, bounded_family_operations (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : valuation_data_diophantine_approximation_framework_2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
          G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
          (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b, δ * finrank ℚ F * J ≤
            height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          height_bound_exists_diophantine_approximation_framework_2 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ left_kernel_of_one_minus_eps _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [wronskian_determinant_diophantine_approximation_framework_2_2, Matrix.det_isEmpty, valuation_one_height_bound_algebraic_independence]
    rw [h1] at hle
    have h0 : height_sum_diophantine_approximation_framework_2_2 (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by
      simp [height_sum_diophantine_approximation_framework_2_2]
    have h_delta_nonneg : 0 < δ := by
      by_contra h; push Not at h; nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G g₂ := by exact_mod_cast (by nlinarith [grow_fun_quadratic_lower_bound hG g₂] : 1 ≤ G g₂)
    have hJ1 : 1 ≤ J := by nlinarith [log_discriminant_nonneg_field_extension_transfer_2 F]
    rw [h0] at hle
    exact absurd hle (not_le.mpr (by positivity))
  · exact gate g X τ γ ι y c w hS hs B ξ hB hξ hj

theorem field_prop_lift_preservation_2 : field_prop_lift_preserves_field_extension_transfer_9 := by
  intro compare G G' hL f_is_additive bounded_degree_polynomial_representation_height_integrality_etal contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n shift_deriv
    T₀ hT B _ u hnB hu det_ratio_eq
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have hg0 : g ≤ G g := monotone_growth_bound hG g
  obtain ⟨ψ, Sc, h_psi_prop_3, h_remainder_5, contraction_condition, h_psi, hcon⟩ :=
    contraction g X τ γ μ y c w hS K₀ hfg ι n shift_deriv T₀ hT B u hnB hu det_ratio_eq
  have h_power_ineq_2 : card (nonvanishing_index_type_field_extension_transfer X ι u) ≤ G g := by
    calc card (nonvanishing_index_type_field_extension_transfer X ι u) ≤ card (B × (Fin X.s → Fin n)) := Fintype.card_subtype_le _
      _ = card B * n ^ X.s := by simp [Fintype.card_prod]
      _ ≤ (g + 2) * (g + 2) ^ (g + 1) :=
          Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (g + 2) ^ (g + 2) := by ring
      _ ≤ G g := hG.2 g
  obtain ⟨h_height_bound_18, h_estimate, hgate⟩ := main_determinant_method_result hG gate (G g) X y c w (predicate_g_monotone hg0 hS) (nonvanishing_index_type_field_extension_transfer X ι u)
    (fun β => ι ∘ u β.1.1 ∘ β.1.2) h_power_ineq_2 (fun β i => monotone_in_degree_parameter_height_bound_implication_chain hg0 (hu _ _)) fun β => β.2
  obtain ⟨h_representation_2, h_degree_integral, hR1⟩ := bounded_degree_polynomial_representation_height_integrality_etal (alg_indep_data_field_extension_transfer X y hS.indep) (G g) γ c Sc
    ⟨show card τ ≤ _ by omega, by omega, fun j => monotone_in_degree_parameter_height_bound_implication_chain hg0 (hS.size.1 j)⟩
    (predicate_subset_monotone h_remainder_5 h_psi) fun f hf => by have h := contraction_condition f hf; rw [hS.base] at h; exact h
  have hgg : g ≤ G (G g) := hg0.trans (monotone_growth_bound hG _)
  obtain ⟨bounded_degree_representation, h_degree_bound_14, valuation_compat⟩ := bounded_degree_polynomial_representation_height_integrality_etal (alg_indep_data_field_extension_transfer X y hS.indep) (G (G g)) (γ ⊕ μ) (Sum.elim c w) h_height_bound_18
    ⟨show card τ ≤ _ by omega, by simp only [Fintype.card_sum]; omega,
      fun l => monotone_in_degree_parameter_height_bound_implication_chain hgg (l.rec (hS.size.1 ·) (hS.size.2.1 ·))⟩
    h_estimate fun f _ => by
      have h : f ∈ (⊤ : IntermediateField ℚ X.K) := IntermediateField.mem_top
      rw [← hS.top] at h; exact h
  obtain ⟨U, map_cast_mul, h_obtained_2, hU, hUcard⟩ : ∃ U : Finset X.K, (∀ a i, ι (u a i) ∈ U) ∧
      (∀ a, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) ∈ U) ∧ (∀ x ∈ U, x ≠ 0 ∧ bounded_dependence_with_constant g y x) ∧
      U.card ≤ g * g + g := by
    refine ⟨Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
      Finset.univ.image (fun a => ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a))), fun a i => Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), fun a => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a)), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨q, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨(map_ne_zero ι).mpr (derivation_nonzero_implies_nonzero (det_ratio_eq q.1).1 q.2), hu q.1 q.2⟩
      · exact ⟨(map_ne_zero ι).mpr (det_ratio_eq a).1, (det_ratio_eq a).2⟩
    · calc _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (B × Fin n)).card + (Finset.univ : Finset B).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
        _ = card B * n + card B := by simp
        _ ≤ g * g + g := by gcongr <;> omega
  have hi : ∀ i, 1 ≤ i → G g ≤ G^[i] g := fun i h1 =>
    iterate_monotone_teichmuller_lift_construction_3 (i := 1) hG h1 le_rfl
  have y_two_lower_bound : G g ≤ G (G g) := hi 2 (by norm_num)
  have cardinality_bounded_by_y_two : G g ≤ G (G (G g)) := hi 3 (by norm_num)
  have sigma_two_sigma_three_bound : G (G g) ≤ G (G (G g)) := iterate_monotone_teichmuller_lift_construction_3 (i := 2) (j := 3) hG (by norm_num) le_rfl
  have h_g_growth_bound : g * g + g ≤ G (G (G g)) := le_trans (by nlinarith [grow_fun_quadratic_lower_bound hG g]) cardinality_bounded_by_y_two
  have hg1 : 2 * (g + 1) ≤ G g := by nlinarith [grow_fun_quadratic_lower_bound hG g]
  refine ⟨h_psi_prop_3 ∪ h_height_bound_18 ∪ h_representation_2 ∪ bounded_degree_representation ∪ U ∪ U.image (·⁻¹), ⟨?_, ?_⟩, ?_⟩
  · calc _ ≤ h_psi_prop_3.card + h_height_bound_18.card + h_representation_2.card + bounded_degree_representation.card + U.card + (U.image (·⁻¹)).card := by
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact Finset.card_union_le _ _
      _ ≤ 6 * G (G (G g)) := by
          have := Finset.card_image_le (s := U) (f := (·⁻¹))
          have := h_remainder_5.1
          have := h_estimate.1
          have := h_degree_integral.1
          have := h_degree_bound_14.1
          omega
      _ ≤ G^[4] g := (growing_function_bounds (i := 3) hG le_rfl le_rfl).2.2
      _ ≤ G' g := growth_iterate_leq_lift hL (by norm_num) le_rfl
  · intro x hx
    obtain hx | hx | hx | hx | hx | hx :
        x ∈ h_psi_prop_3 ∨ x ∈ h_height_bound_18 ∨ x ∈ h_representation_2 ∨ x ∈ bounded_degree_representation ∨ x ∈ U ∨ x ∈ U.image (·⁻¹) := by
      simpa only [Finset.mem_union, or_assoc] using hx
    · exact monotone_in_degree_parameter_height_bound_implication_chain (growth_iterate_leq_lift (k := 1) hL (by norm_num) le_rfl) (h_remainder_5.2 x hx)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (growth_iterate_leq_lift (k := 2) hL (by norm_num) le_rfl) (h_estimate.2 x hx)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (growth_iterate_leq_lift (k := 2) hL (by norm_num) le_rfl) (h_degree_integral.2 x hx)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (growth_iterate_leq_lift (k := 3) hL (by norm_num) le_rfl) (h_degree_bound_14.2 x hx)
    · exact monotone_in_degree_parameter_height_bound_implication_chain (growth_iterate_leq_lift (k := 0) hL (by norm_num) le_rfl) (hU x hx).2
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      exact monotone_in_degree_parameter_height_bound_implication_chain (growth_iterate_leq_lift (k := 1) hL (by norm_num) le_rfl)
        (f_is_additive.1 (alg_indep_data_field_extension_transfer X y hS.indep) g x' x' (hU x' hx').2 (hU x' hx').2).2.2.2.1
  intro F _ _ g' r hg' hr z J h𝒢 hdisc h_extra_3 h_pos_weight a b hab
  have coeff_complex_height_bound : ∀ f ∈ h_psi_prop_3, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ hf
  have h_z_pow_mem : ∀ f ∈ h_height_bound_18, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ hf
  have coordinate_satisfies_H : ∀ f ∈ h_representation_2, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have hz2 : ∀ f ∈ bounded_degree_representation, f ∈ z.A := fun f hf => h𝒢 f <| Finset.mem_union_left _ <|
    Finset.mem_union_left _ <| Finset.mem_union_right _ hf
  have h_mem_u : ∀ x ∈ U, z.val x ≠ 0 := fun x hx => valuation_inv_nonzero z (hU x hx).1
    (h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    (h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (G' g' : ℝ) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hdisc h_extra_3
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have one_le_lambda : (1 : ℝ) ≤ Λ := by
    rw [← hΛ]
    exact_mod_cast le_trans (by nlinarith [grow_fun_quadratic_lower_bound hG g'] : 1 ≤ G g')
      (growth_iterate_leq_lift (k := 1) hL (by norm_num) le_rfl)
  have h_neg_j_le_lambda : Λ ≤ J := by
    have := mul_le_mul_of_nonneg_left (by linarith [log_discriminant_nonneg_field_extension_transfer_2 F] :
      (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|) (by linarith : (0 : ℝ) ≤ Λ)
    linarith
  have hJ1 : 1 ≤ J := one_le_lambda.trans h_neg_j_le_lambda
  have h_ht_bound : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    le_trans (le_mul_of_one_le_left (height_nonneg_height_bound_algebraic_independence _) one_le_lambda) (h_extra_3 j)
  obtain ⟨hψ, phi_vanishes_on_const⟩ := hcon F z coeff_complex_height_bound
  obtain ⟨a', b', hab'⟩ := compare F B (nonvanishing_index_type_field_extension_transfer X ι u) (Fin n) (Fin X.s) Sc
    (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β)))) (fun β i => z.val (ι (u β i)))
    (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u β.1.1 ∘ β.1.2))) (fun β i => z.val ((ι ∘ u β.1.1 ∘ β.1.2) i))
    (fun k => z.val k) (z.val ψ) (G g) hψ (fun β => h_mem_u _ (h_obtained_2 β)) (fun β i => h_mem_u _ (map_cast_mul β i))
    (fun v m hm hk β => by
      obtain ⟨e, kernel_nonzero, h1, h2⟩ := phi_vanishes_on_const v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => kernel_nonzero ((congrArg z.val h0).trans (valuation_zero_height_bound_algebraic_independence z))⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  have hγ : (card γ : ℝ) ≤ g := by exact_mod_cast (by omega : card γ ≤ g)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : Λ * ∑ j, ht (z.val (c j)) ≤ card γ * J := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_extra_3 j
      _ = card γ * J := by simp
  have hSc : Λ * ∑ k : Sc, ht (z.val k) ≤ Sc.card * (G (G g) * (1 + g) * J) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _k : Sc, (G (G g) * (1 + g) * J : ℝ) := Finset.sum_le_sum fun k _ =>
          real_ineq_chain_one h_neg_j_le_lambda (by linarith) (Nat.cast_nonneg _) hγ (by linarith)
            (hR1 F z coordinate_satisfies_H k k.2) eval2_homogeneous_scaling_compatible_embedding_lifting
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hA := real_ineq_chain_two h_neg_j_le_lambda (Nat.cast_nonneg (G g))
    (mul_nonneg (by positivity) (by linarith)) (by exact_mod_cast (predicate_subset_monotone h_remainder_5 h_psi).1) hSc
  have hN1 : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G' g' := by
    have q_bracket_bound : G (G g) * (1 + g) ≤ G^[3] g :=
      (growing_function_bounds (i := 2) hG le_rfl ((by omega : 1 + g ≤ G g).trans y_two_lower_bound)).2.1
    have pm_identity : G g * (G (G g) * (1 + g)) ≤ G^[4] g :=
      (growing_function_bounds (i := 3) hG (hi 3 (by norm_num)) q_bracket_bound).2.1
    have ev_negation_identity : G g + G g * (G (G g) * (1 + g)) ≤ G^[5] g :=
      (growing_function_bounds (i := 4) hG (hi 4 (by norm_num)) pm_identity).1
    have four_arg_typed_product : 2 * (g + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ G^[6] g :=
      (growing_function_bounds (i := 5) hG (hg1.trans (hi 5 (by norm_num))) ev_negation_identity).2.1
    exact four_arg_typed_product.trans (growth_iterate_leq_lift hL (by norm_num) (by omega))
  have n_ge_one : 2 * ((g : ℝ) + 1) * (G g + G g * (G (G g) * (1 + g))) ≤ Λ := by
    rw [← hΛ]; exact_mod_cast hN1
  have hA2 := real_ineq_chain_three (by linarith) (by positivity) (by linarith) n_ge_one hA
  have h_vanishing_graded := real_ineq_chain_four hd (by positivity) hab hab' hA2
  have hC : ∀ f ∈ h_height_bound_18, ht (z.val f) ≤ ((G (G (G g)) * (g + 1) : ℕ) : ℝ) * J := by
    intro f hf
    have h1 := valuation_compat F z hz2 f hf
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
      calc _ ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_ht_bound j
        _ = card γ * J := by simp
    have h3 : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
      calc _ ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => h_pos_weight l
        _ = card μ * J := by simp
    have h_card_sum_le_g : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact real_ineq_chain_five (Nat.cast_nonneg _) hJ1 h1 h2 h3 h_card_sum_le_g
  have h_scaled_bound_6 : G (G^[4] g + g') ≤ G' g' := by
    have h5 : G^[4] g + g' ≤ G^[5] g' := (growing_function_bounds (i := 4) hG
      (iterate_monotone_teichmuller_lift_construction_3 hG le_rfl (by omega))
      (iterate_monotone_teichmuller_lift_construction_3 (i := 0) hG (by norm_num) le_rfl)).1
    calc G (G^[4] g + g') ≤ G (G^[5] g') := hG.1 h5
      _ = G^[6] g' := (Function.iterate_succ_apply' G 5 g').symm
      _ ≤ G' g' := growth_iterate_leq_lift hL (by norm_num) le_rfl
  have h_sum_bound_15 : (G (G^[4] g + g') : ℝ) ≤ Λ := by rw [← hΛ]; exact_mod_cast h_scaled_bound_6
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') h.le]
  have hδ1 : (1 : ℝ) ≤ (G^[4] g : ℕ) * (1 / (2 * (g + 1 : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hg1.trans (hi 4 (by norm_num))
  have spectrum_map_comp : ((G (G (G g)) * (g + 1) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) := by
    have h : G (G (G g)) * (g + 1) ≤ G^[4] g := (growing_function_bounds (i := 3) hG le_rfl
      ((by omega : g + 1 ≤ G g).trans (hi 3 (by norm_num)))).2.1
    exact_mod_cast h
  have hr1 : (1 : ℝ) ≤ ((G^[4] g + g' : ℕ) : ℝ) * r := by
    rw [Nat.cast_add, add_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (G^[4] g) : (0 : ℝ) ≤ _) hr0]
  have h_discriminant_bound_2 : (G (G^[4] g + g') : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J :=
    (mul_le_mul_of_nonneg_right h_sum_bound_15 (by linarith [log_discriminant_nonneg_field_extension_transfer_2 F])).trans hdisc
  have hc1 : ∀ j, (G (G^[4] g + g') : ℝ) * ht (z.val (c j)) ≤ J := fun j =>
    (mul_le_mul_of_nonneg_right h_sum_bound_15 (height_nonneg_height_bound_algebraic_independence _)).trans (h_extra_3 j)
  have hd' : G^[4] g + finrank ℚ F ≤ G^[4] g + g' := by omega
  have hrel := hgate (G^[4] g) (1 / (2 * (g + 1 : ℝ))) ((G (G (G g)) * (g + 1) : ℕ) : ℝ)
    (hi 4 (by norm_num)) hδ1 spectrum_map_comp F (G^[4] g + g') r hd' hr1 z J h_z_pow_mem h_discriminant_bound_2 hc1 hC
    a' b' h_vanishing_graded
  rw [← Function.iterate_succ_apply' G 4 g] at hrel
  exact monotonicity_in_exponent (growth_iterate_leq_lift hL (by norm_num) le_rfl) hrel

end bounded_height_framework.V.algebraic_independence_bounding.Field
