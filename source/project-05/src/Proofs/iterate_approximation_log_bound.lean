module
public import Proofs.place_polynomial_evaluation_bound
public import Proofs.integral_valuation_restrict
public import Proofs.iterated_approximation_valuation_bounds
public import Proofs.iterate_monotone_bounds
public import Proofs.finite_place_height_bounds_2
public import Proofs.number_field_valuation_bounds
public import Proofs.valuation_ring_homomorphism_7
public import Proofs.height_finite_place_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial IsDedekindDomain bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding height_and_valuation_bounds iterated_approximation_valuations

namespace iterated_approximation_valuations

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.good_basis_structure_derivation_height_main o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem iterate2_preserves_approximation_property (hL : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (hΦ : Φ.setup_satisfies_conditions g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) {u₀ : K} (h_u0_le_u : bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) u₀)
    (t : Fin (r + 2)) : bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) (ratio_map ξ b β u₀ t) := by
  refine Fin.cases ?_ (fun l => ?_) t
  · simpa [ratio_map] using h_u0_le_u
  · simpa [ratio_map] using (quotient_and_perturbed_ratio_dependence hL hG hΦ hb β l).2

private theorem log_bound_from_linear_inequality {x y C : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : x ≤ C * y) (hC : 0 < C) :
    Real.log x ≤ Real.log C + Real.log y := by
  have hy' : 0 < y := by
    rcases hy.lt_or_eq with hy' | hy'
    · exact hy'
    · rw [← hy', mul_zero] at h; linarith
  rw [← Real.log_mul hC.ne' hy'.ne']
  exact Real.log_le_log hx h

end iterated_approximation_valuations

set_option maxHeartbeats 1000000 in
theorem main_result_108 : iterated_approximation_valuations := by
  intro G G' left_kernel_of_one_minus_eps hT g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ F _ _ z hz a b
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hL : size_bound_class.entropy_admissibility G := hT.1
  obtain ⟨s, hs⟩ := hΦ.2.2.2.1
  have is_homogeneous_2 := indicator_dual_orthogonality s Φ.e hs
  have hn : Φ.n ≤ g := by
    have h1 := Φ.independent.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1
    have := hΦ.2.1
    omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have h_deriv_approx_existence : ∀ {i : ℕ} {x : K}, i ≤ 99 → bounded_dependence_with_constant (G^[i] g) (vars_avoiding_subgroup c U ξ T) x →
      x ∈ z.A ∧ (x ≠ 0 → z.val x ≠ 0) := fun hi hx => hz _ (evaluation_divisibility_monotone hx (iterate_bound_under_domination left_kernel_of_one_minus_eps hi g))
  have hg2 : g ≤ G^[2] g := iterate_monotone_teichmuller_lift_construction_3 hG (i := 0) (by norm_num) le_rfl
  have h_inr_eq_one : ξ o = 1 := Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1
  have h_nonvanishing_2 : ω.Λ o = ∅ := Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.1
  have h_cross_block : z.val (ξ o) = 1 := by rw [h_inr_eq_one, height_and_valuation_bounds.valuation_preserves_one_algebraic_independence_derivations_2]
  have hermitian_matrix_eq : ∀ j, algebraMap k K (c j) ∈ z.A := fun j => (h_deriv_approx_existence (i := 0) (by norm_num) (constants_algebraically_independent hΦ j)).1
  have h_in_or_inv : ∀ l, ξ l ∈ z.A := fun l => (h_deriv_approx_existence (i := 0) (by norm_num) (interpolant_base_case hΦ l)).1
  have r_le_a_prime : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A := fun b l hb =>
    (h_deriv_approx_existence (i := 2) (by norm_num) (quotient_and_perturbed_ratio_dependence hL hG hΦ hb (fun _ => false) l).1).1
  have comap_eq_p : ∀ u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K,
      (∀ b β, ξ b ≠ 0 → bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) (u₀ b β)) →
      ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 → jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)) ∈ z.A := by
    intro u₀ h_u0_le_u b β τ hb
    have h := jacobian_determinant_dependence hL hG hΦ hg2 _ fun m => iterate2_preserves_approximation_property hL hG hΦ hb β (h_u0_le_u b β hb) (τ m)
    rw [← Function.iterate_add_apply] at h
    exact (h_deriv_approx_existence (by norm_num) h).1
  obtain ⟨h_b_finite, card_b_le_g⟩ := good_pair_finite_and_bounded (G := G) hG hΦ
  haveI : Fintype (height_data_structure_ultrafilter_limit_independence g Φ c U T) := Fintype.ofFinite _
  have h_coeff_bounded : ∀ β : height_data_structure_ultrafilter_limit_independence g Φ c U T, Φ.D β.1.2 β.1.1 / β.1.1 ∈ z.A := fun β =>
    (h_deriv_approx_existence (i := 3) (by norm_num) (inverse_and_derivative_ratio_conditions hL hG hΦ le_rfl β.2.1 β.1.2).2).1
  have h_u_leq_abs_a : ∀ β : height_data_structure_ultrafilter_limit_independence g Φ c U T, z.val β.1.1 ≠ 0 := fun β =>
    (h_deriv_approx_existence (i := 0) (by norm_num) β.2.1).2 fun h => β.2.2 (by rw [h, map_zero])
  set src : Fin (r + 1) → (Fin (r + 1) → Bool) → Option (height_data_structure_ultrafilter_limit_independence g Φ c U T) → K :=
    fun b β p => p.elim (perturbed_ratio ξ b β o) fun p => p.1.1 with hsrc
  have bounded_dependence_all : ∀ b β p, ξ b ≠ 0 → bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) (src b β p) := by
    intro b β p hb
    rcases p with _ | p
    · exact (quotient_and_perturbed_ratio_dependence hL hG hΦ hb β o).2
    · exact evaluation_divisibility_monotone p.2.1 hg2
  set flatten_fin_sum_index : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (height_data_structure_ultrafilter_limit_independence g Φ c U T) →
      Fin Φ.n → K := fun f m => ratio_map ξ f.1 f.2.1 (src f.1 f.2.1 f.2.2.2) (f.2.2.1 m) with three_component_tuple
  have h_bounded_dep_23 : ∀ f, ξ f.1 ≠ 0 → ∀ m, bounded_dependence_with_constant (G^[2] g) (vars_avoiding_subgroup c U ξ T) (flatten_fin_sum_index f m) := fun f hb m =>
    iterate2_preserves_approximation_property hL hG hΦ hb f.2.1 (bounded_dependence_all _ _ _ hb) _
  let Y := {f : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) × Option (height_data_structure_ultrafilter_limit_independence g Φ c U T) //
    ξ f.1 ≠ 0 ∧ jacobian_determinant_height_and_valuation_bounds Φ (flatten_fin_sum_index f) ≠ 0}
  have card_bound_8 : Fintype.card Y ≤ G^[20] g := by
    refine (Fintype.card_subtype_le _).trans ?_
    have hP : Fintype.card (height_data_structure_ultrafilter_limit_independence g Φ c U T) ≤ G^[3] g := by rw [← Nat.card_eq_fintype_card]; exact card_b_le_g
    have h := polynomial_exponential_bound_by_twenty_iterates hG hr hn hP
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
    calc _ = (r + 1) * 2 ^ (r + 1) * (r + 2) ^ Φ.n * (Fintype.card (height_data_structure_ultrafilter_limit_independence g Φ c U T) + 1) := by ring
      _ ≤ _ := h
  have hyA : ∀ f : Y, ∀ m, z.val (flatten_fin_sum_index f.1 m) ≠ 0 := fun f m =>
    (h_deriv_approx_existence (i := 2) (by norm_num) (h_bounded_dep_23 f.1 f.2.1 m)).2 fun h0 => f.2.2 (by
      unfold jacobian_determinant_height_and_valuation_bounds
      exact Matrix.det_eq_zero_of_row_eq_zero m fun t => by simp [h0])
  have h_extra_hypothesis_4 := height_bound_with_auxiliary_functions left_kernel_of_one_minus_eps hT hΦ (Y := Y) (fun f => flatten_fin_sum_index f.1) card_bound_8
    (fun f m => evaluation_divisibility_monotone (h_bounded_dep_23 f.1 f.2.1 m) (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) le_rfl))
    (fun f => f.2.2) z hz
  set ν : AbsoluteValue F ℝ → ℝ := fun w => max_one_abs_val_prod w fun j => z.val (algebraMap k K (c j)) with hν
  have h_one_le_nu : ∀ w, 1 ≤ ν w := fun w => max_one_abs_val_prod_ge_one w _
  have nonvanishing_exists : ∀ v : InfinitePlace F, ∃ f : Y,
      Real.log (v ((fun β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) ≤
        Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) + Real.log (v (z.val (jacobian_determinant_height_and_valuation_bounds Φ (flatten_fin_sum_index f.1)))) := by
    intro v
    have hK : 0 < (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n :=
      pow_pos (mul_pos (mul_pos (by positivity) (by positivity)) (pow_pos (by linarith [h_one_le_nu v.1]) _)) _
    have key : ∀ (q : K) (p : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        main_identity_prop Φ (indicator_one s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ f : Y, v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n * v (z.val (jacobian_determinant_height_and_valuation_bounds Φ (flatten_fin_sum_index f.1))) := by
      intro q p J hq h_bound_44 zero_character_bounded_denominator
      obtain ⟨b', β', τ, hb', hle⟩ := infinite_place_height_bound_place_height_bound hρ Φ s c g hΦ.2.2.1 z hermitian_matrix_eq h_in_or_inv r_le_a_prime q _ J hq h_bound_44
        (comap_eq_p _ fun b β hb => bounded_dependence_all b β p hb) v
      have j_squared_eq_neg_one : jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, height_and_valuation_bounds.valuation_zero_maps_zero, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 zero_character_bounded_denominator)) hle
      exact ⟨⟨(b', β', τ, p), hb', j_squared_eq_neg_one⟩, hle⟩
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, kernel_nonzero⟩ := hc
      obtain ⟨f, hf⟩ := key _ (some β) _ (recursive_sequence_inductive_step hρ Φ (indicator_one s) is_homogeneous_2 β.1.1 β.1.2) (h_coeff_bounded β) kernel_nonzero
      refine ⟨f, ?_⟩
      simp only [hβ, Option.elim]
      exact log_bound_from_linear_inequality (InfinitePlace.pos_iff.2 kernel_nonzero) (apply_nonneg v _) hf hK
    · have h_log_nonneg_16 : Real.log (v ((fun β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h0]
      obtain ⟨f, hf⟩ := key 1 none Fin.succ (recursive_sequence_base_case hρ Φ (indicator_one s) is_homogeneous_2 _) (one_mem _)
        (by rw [height_and_valuation_bounds.valuation_preserves_one_algebraic_independence_derivations_2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [h_log_nonneg_16]
      rw [height_and_valuation_bounds.valuation_preserves_one_algebraic_independence_derivations_2, map_one] at hf
      have := log_bound_from_linear_inequality one_pos (apply_nonneg v _) hf hK
      rwa [Real.log_one] at this
  have valuation_bound_submodule_2 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have h_place_forall : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := valuation_bound_submodule_2 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  set polynomial_growth_closure : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have h_nonzero_finite : ∀ w : FinitePlace F, ∃ f : Y,
      Real.log (w ((fun β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) -
          (if ∃ t, w ((fun (β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1
            then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        Real.log (ν w.1 ^ (g * Φ.n)) + (Real.log (w (z.val (jacobian_determinant_height_and_valuation_bounds Φ (flatten_fin_sum_index f.1)))) -
          (if ∃ t, w (z.val (flatten_fin_sum_index f.1 t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if polynomial_growth_closure w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have hK : 0 < ν w.1 ^ (g * Φ.n) := pow_pos (by linarith [h_one_le_nu w.1]) _
    have key : ∀ (q : K) (p : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T)) (J : Fin Φ.n → Fin (Φ.n + 1)),
        main_identity_prop Φ (indicator_one s) q (fun b β => src b β p) J → q ∈ z.A → z.val q ≠ 0 →
        ∃ (f : Y) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (flatten_fin_sum_index f.1 m)) ≠ 1 → w (z.val (src b' β' p)) ≠ 1 ∨ polynomial_growth_closure w) ∧
          (∀ l, w (z.val (perturbed_ratio ξ b' β' l)) ≠ 1 → polynomial_growth_closure w) ∧
          Real.log (w (z.val q)) ≤ Real.log (ν w.1 ^ (g * Φ.n)) + Real.log (w (z.val (jacobian_determinant_height_and_valuation_bounds Φ (flatten_fin_sum_index f.1)))) := by
      intro q p J hq h_bound_44 zero_character_bounded_denominator
      obtain ⟨b', β', τ, hb', hle, hunit⟩ := finite_place_height_bound_place_height_bound hρ Φ s c g hΦ.2.2.1 z hermitian_matrix_eq h_in_or_inv r_le_a_prime q _ J hq
        h_bound_44 (comap_eq_p _ fun b β hb => bounded_dependence_all b β p hb) w
      have h_res_eq_zero : 0 < w (z.val q) := FinitePlace.pos_iff.2 zero_character_bounded_denominator
      have j_squared_eq_neg_one : jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b' β' (src b' β' p) (τ m)) ≠ 0 := by
        intro h
        rw [h, height_and_valuation_bounds.valuation_zero_maps_zero, map_zero, mul_zero] at hle
        linarith
      refine ⟨⟨(b', β', τ, p), hb', j_squared_eq_neg_one⟩, b', β', fun m hm => ?_, hunit,
        log_bound_from_linear_inequality h_res_eq_zero (apply_nonneg w _) hle hK⟩
      rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
      · refine Or.inl ?_
        have hm' : w (z.val (ratio_map ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [ratio_map] using hm'
      · refine Or.inr (hunit l ?_)
        have hm' : w (z.val (ratio_map ξ b' β' (src b' β' p) (τ m))) ≠ 1 := hm
        rw [h] at hm'
        simpa [ratio_map] using hm'
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D β.1.2 β.1.1 / β.1.1) ≠ 0
    · obtain ⟨β, hβ, kernel_nonzero⟩ := hc
      obtain ⟨f, b', β', no_w_ne_one, -, nonvanishing_log_representation⟩ :=
        key _ (some β) _ (recursive_sequence_inductive_step hρ Φ (indicator_one s) is_homogeneous_2 β.1.1 β.1.2) (h_coeff_bounded β) kernel_nonzero
      refine ⟨f, ?_⟩
      have hp := h_place_forall w (∃ t, w (z.val (flatten_fin_sum_index f.1 t)) ≠ 1) (∃ t : Unit, w (z.val β.1.1) ≠ 1) (polynomial_growth_closure w)
        (fun ⟨m, hm⟩ => (no_w_ne_one m hm).imp (fun h => ⟨(), h⟩) id)
      simp only [hβ, Option.elim]
      linarith
    · have h_log_nonneg_16 : Real.log (w ((fun β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T) =>
          β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp
        · have h0 : z.val (Φ.D β.1.2 β.1.1 / β.1.1) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h0]
      obtain ⟨f, b', β', no_w_ne_one, h_bound_55, nonvanishing_log_representation⟩ := key 1 none Fin.succ (recursive_sequence_base_case hρ Φ (indicator_one s) is_homogeneous_2 _)
        (one_mem _) (by rw [height_and_valuation_bounds.valuation_preserves_one_algebraic_independence_derivations_2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [height_and_valuation_bounds.valuation_preserves_one_algebraic_independence_derivations_2, map_one, Real.log_one] at nonvanishing_log_representation
      have hp := h_place_forall w (∃ t, w (z.val (flatten_fin_sum_index f.1 t)) ≠ 1) False (polynomial_growth_closure w) (fun ⟨m, hm⟩ => by
        rcases no_w_ne_one m hm with h | h
        · exact Or.inr (h_bound_55 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w ((fun (β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T)) (_ : Unit) =>
          β.elim 1 fun β => z.val β.1.1) (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact valuation_bound_submodule_2 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [h_log_nonneg_16]
      linarith
  choose a' ha' using nonvanishing_exists
  choose b' hb' using h_nonzero_finite
  have h_nonzero_8 : ∀ (β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T)) (t : Unit),
      (fun (β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) β t ≠ 0 := by
    rintro (_ | β) t
    · simp
    · simpa using h_u_leq_abs_a β
  have h_measure_bound_5 : (Function.support fun w : FinitePlace F => Real.log (ν w.1)).Finite := by
    have hfin : (⋃ j, {w : FinitePlace F | 1 < w (z.val (algebraMap k K (c j)))}).Finite := by
      refine Set.finite_iUnion fun j => ?_
      by_cases hj : z.val (algebraMap k K (c j)) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (algebraMap k K (c j))) := hw
        rw [hj, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hj).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    by_contra hnot
    apply hw
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    have h1 : ν w.1 = 1 := Finset.prod_eq_one fun j _ => max_eq_left (hnot j)
    simp [h1]
  have h_mul_support : (Function.support fun w : FinitePlace F => Real.log (ν w.1 ^ (g * Φ.n))).Finite :=
    h_measure_bound_5.subset fun w hw h0 => hw (by
      show Real.log (ν w.1 ^ (g * Φ.n)) = 0
      rw [Real.log_pow, show Real.log (ν w.1) = 0 from h0, mul_zero])
  have rho_set_finite : {w | polynomial_growth_closure w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o h_nonvanishing_2
    rw [h_cross_block, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := height_comparison_inequality_height_and_valuation_bounds
    (fun β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T) => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))
    (fun (β : Option (height_data_structure_ultrafilter_limit_independence g Φ c U T)) (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b
    (fun f : Y => z.val (jacobian_determinant_height_and_valuation_bounds Φ (flatten_fin_sum_index f.1))) (fun f m => z.val (flatten_fin_sum_index f.1 m)) a' b' h_nonzero_8 hyA
    (fun v => Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n)) (fun w => Real.log (ν w.1 ^ (g * Φ.n)))
    h_mul_support polynomial_growth_closure rho_set_finite ha' (fun w => by convert hb' w)
  have h_height_bound_23 := h_extra_hypothesis_4 a' b'
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := schmidt_bunnell_jacobian.restricted_sum_le_omega ω (fun l => z.val (ξ l)) o h_cross_block h_nonvanishing_2 polynomial_growth_closure fun w h => h
  have h_quarter_nonneg : 0 ≤ ω.restricted_log_height_good_points_derivations (fun l => z.val (ξ l)) := by
    have h := schmidt_bunnell_jacobian.restricted_sum_le_omega ω (fun l => z.val (ξ l)) o h_cross_block h_nonvanishing_2 (fun _ => False)
      fun w h => h.elim
    simpa using h
  set C₀ : ℝ := Real.log ((r : ℝ) + 2) + g * Real.log 2 with hC₀
  have log_height_bound : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      (v.mult : ℝ) * (Φ.n * C₀) + (Φ.n * g) * ((v.mult : ℝ) * Real.log (ν v.1)) := by
    intro v
    have h_nonneg_6 : ν v.1 ≠ 0 := by linarith [h_one_le_nu v.1]
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ h_nonneg_6), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow, hC₀]
    ring
  have h_pow_le_9 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((((r : ℝ) + 2) * 2 ^ g * ν v.1 ^ g) ^ Φ.n) =
      finrank ℚ F * (Φ.n * C₀) + (Φ.n * g) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) := by
    rw [Finset.sum_congr rfl fun v _ => log_height_bound v, Finset.sum_add_distrib, sum_mult_equals_degree, ← Finset.mul_sum]
  have log_approx_bound : ∑ᶠ w : FinitePlace F, Real.log (ν w.1 ^ (g * Φ.n)) =
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) := by
    simp_rw [Real.log_pow]
    rw [mul_finsum]
    push_cast
    rfl
  set Hc : ℝ := ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) with h_continuous_on
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) + ∑ᶠ w : FinitePlace F, Real.log (ν w.1) =
      Hc := product_formula_log_height_iterated_approximation_valuations (F := F) fun j => z.val (algebraMap k K (c j))
  have h_hc_nonneg : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h4 : (4 * (Φ.n * g) : ℝ) ≤ G' g := by
    exact_mod_cast (quadratic_bound_by_five_iterates hG hn).trans (iterate_bound_under_domination left_kernel_of_one_minus_eps (i := 5) (by norm_num) g)
  have h_g_dominates : (1 : ℝ) ≤ G' g := by
    have h : g ≤ G' g := iterate_bound_under_domination left_kernel_of_one_minus_eps (i := 0) (by norm_num) g
    have : 1 ≤ G' g := by omega
    exact_mod_cast this
  have total_coeff_degree : (2 * (finrank ℚ F * (Φ.n * (g + 1 + g))) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast (cubic_bound_by_eight_iterates hG hn (d := finrank ℚ F)).trans
      (iterate_bound_under_domination left_kernel_of_one_minus_eps (i := 8) (by norm_num) _)
  have h_c0_bound_2 : C₀ ≤ g + 1 + g := by
    have h1 : Real.log ((r : ℝ) + 2) ≤ r + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r + 2 by positivity); linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hr' : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
    have h3 : (g : ℝ) * Real.log 2 ≤ g := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    rw [hC₀]; linarith
  have complexification_tensor_lift := log_discriminant_bound_good_points_derivations F
  have h_bound_34 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ G' (g + finrank ℚ F) / 2 * (1 + Real.log |(discr F : ℝ)|) := by
    have valuation_compat_3 : 0 ≤ C₀ := by
      rw [hC₀]
      have := Real.log_nonneg (show (1 : ℝ) ≤ r + 2 by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      positivity
    have e1 : (finrank ℚ F : ℝ) * (Φ.n * C₀) ≤ finrank ℚ F * (Φ.n * (g + 1 + g)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left h_c0_bound_2 (Nat.cast_nonneg _)
    have e2 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith
  have h_scaled_bound_11 : (Φ.n * g : ℝ) * Hc ≤ G' g / 4 * Hc := by
    apply mul_le_mul_of_nonneg_right _ h_hc_nonneg
    linarith
  have h_height_le_2 : ω.restricted_log_height_good_points_derivations (fun l => z.val (ξ l)) ≤ G' g * ω.restricted_log_height_good_points_derivations (fun l => z.val (ξ l)) := by
    nlinarith
  have h_log_height_bound_12 : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  unfold gluing_data_structure_derivation_height_main.auxiliary_height_bound_derivation_height_main
  rw [h_pow_le_9, log_approx_bound] at hcmp
  have bilinear_sum_eq : (Φ.n * g : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
      (g * Φ.n) * ∑ᶠ w : FinitePlace F, Real.log (ν w.1) = (Φ.n * g) * Hc := by
    rw [← hsum]; ring
  nlinarith


end valuation_height_bounds_4.derivation_height_main
