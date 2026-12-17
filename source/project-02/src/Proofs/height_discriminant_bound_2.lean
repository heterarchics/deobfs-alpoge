import Proofs.abelian_variety_computability
import Proofs.additive_subgroup_transfer
import Proofs.fast_growing_iterate_bounds

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial valuation_height_bounds_3.derivation_height_main
  bounded_height_framework.V.algebraic_independence_bounding

namespace height_discriminant_bounds_2

theorem bound_by_exponential {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {g r d : ℕ} (hr : r ≤ g) {h real_param subexponential_growth Sc L : ℝ}
    (h_sum_eq_13 : 0 ≤ real_param) (h_smooth_number_bound : 0 ≤ subexponential_growth) (hL : 1 ≤ L)
    (hSc : Sc ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * ((G g : ℝ) * (real_param + subexponential_growth + d)))))
    (hh : h ≤ (G (G g + 3 * g + 1) : ℝ) * (0 + real_param + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L) :
    h ≤ (G' g : ℝ) * (real_param + subexponential_growth) + (G' (g + d) : ℝ) * L := by
  have hG := left_kernel_of_one_minus_eps.1
  have hlift := left_kernel_of_one_minus_eps.lift
  set A := G (G g + 3 * g + 1) with hA
  set M := (r + 1) * ((r + 1) * ((r + 1) * G g)) with hM
  have hsize : ∀ b, g ≤ b → A * M ≤ G^[5] b ∧ G g + 3 * g + 1 ≤ G^[3] b := by
    intro b hb
    have h1 : G g ≤ G^[1] b := by simpa using hG.lift_iterate_monotone (i := 1) (j := 1) le_rfl hb
    have h2 : g + 2 ≤ G^[1] b := (hG.grows_at_least_b_plus_two g).trans h1
    have h3 : 3 * g + 1 ≤ G^[2] b := by
      have := hG.entropy_subadditive h2 h2
      nlinarith
    have hg' : G g + 3 * g + 1 ≤ G^[3] b := by
      have := hG.c_plus_8_le_C (hG.up h1 (by norm_num : 1 ≤ 2)) h3
      simpa [add_assoc] using this
    have hA' : A ≤ G^[4] b := hG.iterate_bound_apply_g hg'
    have hr1 : r + 1 ≤ G^[1] b := by omega
    have norm_inv_two_real_le_one : (r + 1) * (r + 1) ≤ G^[2] b := hG.entropy_subadditive hr1 hr1
    have h_cubic_identity : (r + 1) * ((r + 1) * (r + 1)) ≤ G^[3] b := hG.entropy_subadditive (hG.up hr1 (by norm_num)) norm_inv_two_real_le_one
    have hM' : M ≤ G^[4] b := by
      have := hG.entropy_subadditive h_cubic_identity (hG.up h1 (by norm_num : 1 ≤ 3))
      rw [hM]
      calc (r + 1) * ((r + 1) * ((r + 1) * G g)) = (r + 1) * ((r + 1) * (r + 1)) * G g := by ring
        _ ≤ _ := this
    exact ⟨hG.entropy_subadditive hA' hM', hg'⟩
  obtain ⟨h5, -⟩ := hsize g le_rfl
  have hc1 : A + A * M ≤ G' g := by
    have ideal_to_etale : A ≤ G^[5] g := hG.up (hG.iterate_bound_apply_g (hsize g le_rfl).2) (by norm_num)
    exact hlift.le (hG.c_plus_8_le_C ideal_to_etale h5) (by norm_num)
  have norm_inv_two_complex_le_one : A * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by
    obtain ⟨h_rank_bound, hg3⟩ := hsize (g + d) (by omega)
    have hd : d ≤ G^[5] (g + d) := (Nat.le_add_left d g).trans (hG.le_iterate_self 5 _)
    have hB : G (G g + 3 * g + 1 + d) ≤ G^[6] (g + d) := by
      have h_poly_expr : d ≤ G^[3] (g + d) := (Nat.le_add_left d g).trans (hG.le_iterate_self 3 _)
      exact hG.up (hG.iterate_bound_apply_g (hG.c_plus_8_le_C hg3 h_poly_expr)) (by norm_num)
    exact hlift.le (hG.c_plus_8_le_C (hG.entropy_subadditive h_rank_bound hd) hB) (by norm_num)
  have h_geom_decay_ne_zero : (A : ℝ) + A * M ≤ G' g := by exact_mod_cast hc1
  have h_c_sq_bound_2 : (A : ℝ) * M * d + G (G g + 3 * g + 1 + d) ≤ G' (g + d) := by exact_mod_cast norm_inv_two_complex_le_one
  have h_congruence_mm : (M : ℝ) = ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (G g : ℝ))) := by
    rw [hM]; push_cast; ring
  have h_sc_bound_2 : Sc ≤ (M : ℝ) * (real_param + subexponential_growth + d) := by
    rw [h_congruence_mm]; nlinarith [hSc]
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ G (G g + 3 * g + 1 + d) := Nat.cast_nonneg _
  calc h ≤ (A : ℝ) * (0 + real_param + Sc) + (G (G g + 3 * g + 1 + d) : ℝ) * L := hh
    _ ≤ (A : ℝ) * (real_param + M * (real_param + subexponential_growth + d)) + (G (G g + 3 * g + 1 + d) : ℝ) * L := by
        gcongr
        linarith
    _ ≤ ((A : ℝ) + A * M) * (real_param + subexponential_growth) + ((A : ℝ) * M * d + G (G g + 3 * g + 1 + d)) * L := by
        have h1 : (A : ℝ) * M * d ≤ A * M * d * L := le_mul_of_one_le_right (by positivity) hL
        nlinarith [mul_nonneg h_poly_coeff_nonneg h_smooth_number_bound, mul_nonneg (mul_nonneg h_poly_coeff_nonneg omega1_relation) h_smooth_number_bound]
    _ ≤ (G' g : ℝ) * (real_param + subexponential_growth) + (G' (g + d) : ℝ) * L := by
        gcongr

theorem multivariate_polynomial_nonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ polynomial_log_height p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

theorem discriminant_log_bound_iterated_function_inequality (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end height_discriminant_bounds_2

open implies_opaque_from_opaque height_discriminant_bounds_2 in
theorem namespace_holds_abelian_variety_computability_2 : height_discriminant_bounds_2 := by
  intro model_bounded_2 presentation G G' left_kernel_of_one_minus_eps intro_hypothesis_2 homog_poly_span_dim g F _ A r c X m n σ law hσ hX analyticity_hyp hsize sigma_threshold h_p P z hz hP
  obtain ⟨n₀, ρ, ω, grothendieck_group, f, hρ, span, closed, hΛ, hf⟩ := existence_of_polynomial_model model_bounded_2 presentation c
  haveI : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  let S : number_field_setup := number_field_setup.mk F r (Fin n₀) ρ hρ ω grothendieck_group span closed hypothesis_bundle_discriminant_height_main
  have h_k_g_snd : ∀ Q y, c.unit_ratio_condition Q y → (Set.range Q.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
    intro Q y hQ
    have hy0 : y ≠ 0 := ((hf Q y).2 hQ).map_ne_zero_2
    refine ⟨fun h => (hX y hy0).2 ⟨Q, hQ, h⟩, fun h => ?_⟩
    obtain ⟨Q', hQ', hX'⟩ := (hX y hy0).1 h
    have e : f (.ofMul Q') = f (.ofMul Q) := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext ((hf Q' y).2 hQ') ((hf Q y).2 hQ)
    have e' : Q' = Q := by simpa using f.injective e
    exact e' ▸ hX'
  have fixes_iff_trivial := membership_iff_range_subset hf h_k_g_snd
  obtain ⟨cc, hexpr, hcc⟩ := intro_hypothesis_2 S g m n σ law hΛ hσ
    (fun y hy0 hy => by
      obtain ⟨Q, hQ, -⟩ := (hX y hy0).1 hy
      exact ⟨f (.ofMul Q), (hf Q y).2 hQ⟩)
    (fun P₁ Q₁ x y hP₁ hQ₁ hx hy => by
      obtain ⟨P', rfl⟩ : ∃ P', f (.ofMul P') = P₁ := ⟨(f.symm P₁).toMul, by simp⟩
      obtain ⟨Q', rfl⟩ : ∃ Q', f (.ofMul Q') = Q₁ := ⟨(f.symm Q₁).toMul, by simp⟩
      have h := analyticity_hyp P' Q' x y ((fixes_iff_trivial P').1 hP₁) ((fixes_iff_trivial Q').1 hQ₁) ((hf P' x).1 hx) ((hf Q' y).1 hy)
      refine ⟨h.1, fun j l hjl => ?_⟩
      have := (hf (P' * Q'⁻¹) _).2 (h.2 j l hjl)
      rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg] at this)
    hsize sigma_threshold h_p
  rcases homog_poly_span_dim S (G g + 3 * g + 1) (r + 1) (Fin m) σ cc hσ hexpr (by show Fintype.card (Fin m) + r + (r + 1) ≤ _; simp only [Fintype.card_fin]; omega)
    (fun i => (sigma_threshold i).trans (by omega)) (fun i b l => (hcc i b l).1.trans (by omega)) z (f (.ofMul P))
    ((hf P _).2 hz) ((fixes_iff_trivial P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimage_indices f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimage_iff_x, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← fixes_iff_trivial, ofMul_mul, map_add]
      exact hb _ ((mem_preimage_iff_x f H b).1 hb')
  · have h0 : S.ω.restricted_log_height_good_points_derivations z = 0 := omega_vanishing hΛ z
    rw [h0] at hz'
    refine .inr (bound_by_exponential left_kernel_of_one_minus_eps (by omega : r ≤ g)
      (Finset.sum_nonneg fun i _ => multivariate_polynomial_nonneg (σ i))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => multivariate_polynomial_nonneg (law j l))
      (discriminant_log_bound_iterated_function_inequality F) ?_ hz')
    calc ∑ a, ∑ b, ∑ l, polynomial_log_height (cc a b l)
        ≤ ∑ _a : Fin (r + 1), ∑ _b : Fin (r + 1), ∑ _l : Fin (r + 1), (G g : ℝ) *
          (∑ i, polynomial_log_height (σ i) + ∑ j, ∑ l, polynomial_log_height (law j l) + (finrank ℚ F : ℝ)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun l _ => (hcc a b l).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem namespace_holds_abelian_variety_computability_3 : alternative_conjecture_statement_abelian_variety_computability := by
  intro model_bounded_2 cut presentation F _ A r c X hX
  obtain ⟨n', σ, h_total_coeff_4, hσ⟩ := cut F A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, -, -, hΛ, hf⟩ := implies_opaque_from_opaque.existence_of_polynomial_model model_bounded_2 presentation c
  have hsplit : ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, (∀ i, aeval y (Fin.append ρ σ i) = 0) ↔
      (∀ i, aeval y (ρ i) = 0) ∧ ∀ i, aeval y (σ i) = 0 := fun y =>
    ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd n' i), fun i => by simpa using h (Fin.natAdd n i)⟩,
      fun h i => by
        induction i using Fin.addCases with
        | left i => simpa using h.1 i
        | right i => simpa using h.2 i⟩
  refine ⟨n + n', G.n, Fin.append ρ σ, G.law, fun i => ?_, fun y hy0 => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hρ i
    | right i => simpa using h_total_coeff_4 i
  · rw [hsplit]
    constructor
    · rintro ⟨norm_yt_bound, h_map_ne_zero⟩
      obtain ⟨o, ho⟩ := Function.ne_iff.1 hy0
      obtain ⟨Q, hQ⟩ : ∃ Q : G.pointed_stalk_hom hypothesis_bundle_discriminant_height_main, Q.compatibility_condition_extension_data_boundedness y :=
        gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ norm_yt_bound ⟨o, hΛ o, ho⟩
      have hc : c.unit_ratio_condition (f.symm Q).toMul y := (hf _ y).1 (by simpa using hQ)
      exact ⟨_, hc, (hσ _ y hc).2 h_map_ne_zero⟩
    · rintro ⟨Q, hQ, image_bound_2⟩
      have hQ' := (hf Q y).2 hQ
      exact ⟨fun i => hQ'.system_aeval_vanishing hρ i, (hσ Q y hQ).1 image_bound_2⟩
  · intro P Q x y _ _ hx hy
    have hx' := (hf P x).2 hx
    have hy' := (hf Q y).2 hy
    refine ⟨G.complete hypothesis_bundle_discriminant_height_main _ _ x y hx' hy', fun j l hjl => (hf _ _).1 ?_⟩
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, ← sub_eq_add_neg]
    exact G.sound hypothesis_bundle_discriminant_height_main _ _ x y hx' hy' j l hjl

end abelian_variety_computability
