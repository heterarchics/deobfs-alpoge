module
public import Proofs.teichmuller_lift_construction

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding

private theorem good_function_structure_probabilistic_independence_bounds.growing_function_strictly_exceeds_input {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : x < G x :=
  lt_of_lt_of_le (by calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.lt_pow_self (by omega) |>.le) (hG.2 x)

private theorem quadratic_le_self_power (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> norm_num
  · have h₁ : 4 ≤ (m + 2) ^ 2 := by nlinarith
    have h₂ : (m + 1) ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 4 * (m + 1) ^ 2 ≤ (m + 2) ^ 2 * (m + 2) ^ 2 := Nat.mul_le_mul h₁ h₂
      _ = (m + 2) ^ 4 := by ring
      _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem good_function_structure_probabilistic_independence_bounds.growing_function_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m ∧ x * y ≤ G m ∧ 4 * (m + 1) ^ 2 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ G m := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 m)
  have h₄ : 4 * (m + 1) ^ 2 ≤ G m := (quadratic_le_self_power m).trans (hG.2 m)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]
  · exact h₄

private theorem good_function_structure_probabilistic_independence_bounds.iterate_monotone_in_exponent_height_bounds_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun x => (hG.growing_function_strictly_exceeds_input x).le) h b

private theorem main_estimates_and_descent.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by omega) hg)⟩

namespace matrix_word_data
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization Polynomial
open Fintype (card)

private theorem is_good_parameter.mono {γ ι ζ φ : Type} {𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ} {g g' : ℕ}
    (h : is_good_parameter g 𝒜) (hg : g ≤ g') : is_good_parameter g' 𝒜 := by
  have hp : ∀ q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ), bounded_univariate_poly_of_mv g q → bounded_univariate_poly_of_mv g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => (hq.2 k).mono hg⟩
  exact ⟨h.1.mono hg, hp _ h.2.1, fun f i => hp _ (h.2.2.1 f i), fun f => hp _ (h.2.2.2 f)⟩

theorem lift_preserves_trivial_property_teichmuller_lift_construction_3 : integrality_degree_monotone := by
  intro lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C r _ hn cylinder_indicator triple_from_pair hg hsize
    hδ hC hr
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have is_match_at : ∀ i, g ≤ G^[i] g := fun i => hG.iterate_monotone_in_exponent_height_bounds_transfer (Nat.zero_le i) g
  have hsq : 4 * (g + 1) ^ 2 ≤ G g := (hG.growing_function_bounds le_rfl le_rfl).2.2
  have hsq_sum : 4 * g ≤ 4 * (g + 1) ^ 2 := by nlinarith
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  obtain ⟨E, k', desc_factor, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  have h_bound_65 : E + k' ≤ G^[2] g := desc_factor.trans (hG.1 (by omega))
  obtain ⟨τ, h_tendsto_4, hτ⟩ := sum 𝒜.W.natDegree E
  have h₃ : 𝒜.W.natDegree + E ≤ G^[3] g := by
    rw [Function.iterate_succ_apply']
    exact (hG.growing_function_bounds (hN.trans (is_match_at 2)) (show E ≤ G^[2] g by omega)).1
  have h₄ : G (𝒜.W.natDegree + E) ≤ G^[4] g := by
    rw [Function.iterate_succ_apply']
    exact hG.1 h₃
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (G^[4] g) τ
    (by
      have := hG.iterate_monotone_in_exponent_height_bounds_transfer (show 1 ≤ 4 by omega) g
      simp only [Function.iterate_one] at this
      omega)
    (hsize.mono (is_match_at 4)) (h_tendsto_4.mono h₄)
  rw [← Function.iterate_succ_apply' G] at hℬs
  have et' : ℬ.coordinate_complexity_bound I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, poly_eval_via_split_hom]
  have h_decomp_symm : ℬ.decomposition_existence_witt_vector_valuation_filtration_2 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, q, h₀, he, hq, hR⟩ := triple_from_pair p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM cylinder_indicator hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    refine ⟨m, Q, A, R', q, h₀, he, hq, fun i => ⟨?_, fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
    exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk)
  have hcard : n + k' + e + d + card γ + card σ + card (Option ν) +
      card (Base 𝒜.W.natDegree g ζ) + card φ ≤ G^[5] g := by
    have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) ^ 2 := by nlinarith
    have h₃' : G^[2] g + 4 * (g + 1) ^ 2 ≤ G^[3] g := by
      rw [Function.iterate_succ_apply']
      exact (hG.growing_function_bounds le_rfl (hsq.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (show 1 ≤ 2 by omega) g))).1
    have := hG.iterate_monotone_in_exponent_height_bounds_transfer (show 3 ≤ 5 by omega) g
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    omega
  have hδ₀ : 0 ≤ δ := by
    by_contra hneg
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hr₀ : 0 ≤ r := by
    by_contra hneg
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_upper_bound_6 : (g : ℝ) ≤ (G^[5] g : ℕ) := by exact_mod_cast is_match_at 5
  obtain ⟨ρ, hρ, hc⟩ := h γ σ (Option ν) _ φ ℬ I n k' e d (G^[5] g) δ C r (by simp [hℬ.trivial])
    hn et' h_decomp_symm hcard hℬs (hδ.trans (mul_le_mul_of_nonneg_right h_upper_bound_6 hδ₀)) (hC.trans h_upper_bound_6)
    (hr.trans (mul_le_mul_of_nonneg_right h_upper_bound_6 hr₀))
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE cylinder_indicator hτ hℬ hc⟩
  have h_q_pow_le_rho : 0 ≤ ρ := by
    by_contra hneg
    nlinarith [(Nat.cast_nonneg (G (G^[5] g)) : (0 : ℝ) ≤ _)]
  have hG' : G (G^[5] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G]
    exact (hG.iterate_monotone_in_exponent_height_bounds_transfer (by omega) g).trans (hL.2 g)
  exact hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG') h_q_pow_le_rho)

end matrix_word_data

end bounded_height_framework.V.algebraic_independence_bounding
