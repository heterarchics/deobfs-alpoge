import Proofs.good_model_mobius_branch

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework bounded_height_framework.height_bound_implications.Core MvPolynomial NumberField IsDedekindDomain

namespace diophantine_approximation_dichotomy_2

theorem product_square_one_cases {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) : a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

theorem valuation_negation_when_product_is_one {L : Type} [Field L] [NumberField L] (w : pair_type_of_A_F L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) :
    normalized_valuation_ratio_core_diophantine_approximation w q a = -normalized_valuation_ratio_core_diophantine_approximation w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases product_square_one_cases h with rfl | rfl <;> simp
  rw [normalized_valuation_ratio_core_diophantine_approximation, normalized_valuation_ratio_core_diophantine_approximation, to_fin_conversion, this, WithZero.log_inv, ← neg_div, to_fin_conversion, to_fin_conversion]
  push_cast
  rfl

theorem log_norm_negation_product_one {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases product_square_one_cases h with rfl | rfl <;> simp

theorem valuation_power_iff {L : Type} [Field L] [NumberField L] (w : pair_type_of_A_F L) (y : L) {N : ℕ}
    (hN : N ≠ 0) :
    w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
      fun h => by rw [h, one_pow]⟩

theorem error_term_def {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (quadratic_form_bound_by_rank : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b)
    (hY : J / (n + 2) ≤ Y) (left_kernel_of_one_minus_eps : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) : J / b ≤
        s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have index_three : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have eisenstein_lambert_series : 0 ≤ J := le_trans (by positivity) left_kernel_of_one_minus_eps
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ index_three (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left covering_property_fast_growing_bounds_algebraic (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ index_three]
    refine le_trans ?_ left_kernel_of_one_minus_eps
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this index_three.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {geometric_bound_sequence : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

theorem homogeneous_component_sum (hH : height_bound_property_algebraic_height_bounds_5_4 G) (hS : alternative_case_structure G) (hW : height_bound_from_inequality d G geometric_bound_sequence) (hP : finite_place_bounds)
    (hF : galois_fixed_point_condition)
    (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1) {X b s r m n : ℕ}
    (S₀ : galois_descent_data_galois_descent_heights X b s r (charpoly_coeff_vector d x₀))
    (hsr : s + r = d) (hs : 0 < s) (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : diophantine_approximation_height_bounds.ht x₀ / (n + 2) ≤ diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d)
    (left_kernel_of_one_minus_eps : 100 * ((G b : ℝ) + 1) ^ 5 ≤ diophantine_approximation_height_bounds.ht x₀) (term_xorjil : Real.log X ≤ diophantine_approximation_height_bounds.ht x₀)
    (ht : geometric_bound_sequence (G b) m * Real.log X ≤ diophantine_approximation_height_bounds.ht x₀) :
    height_bound_exists_diophantine_approximation_framework_2 X (G b) S₀.restrict_evaluation_to_finset ∨ uniform_shift_bound_section_bundle_quotient (G (G b)) m (diophantine_approximation_height_bounds.ht x₀) S₀.restrict_evaluation_to_finset := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, aeval_homogeneous_scaling_span_integrality_transcendence, hat, hgen, det_bound_divisibility, hfr⟩
  obtain ⟨w, H, τ, approximation_existence_lattice_approximation_construction, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen det_bound_divisibility
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, h_z_eval⟩ := hfr approximation_existence_lattice_approximation_construction hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX aeval_homogeneous_scaling_span_integrality_transcendence ht hat
    (hH X b s r d F x₀ S₀ hd hX hb term_xorjil) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, dg_deg_bot_eq⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).val ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [dg_deg_bot_eq])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.sqrt_expression_nr Empty.elim S₀.restrict_evaluation_to_finset ϑ (w q) (β q) =
        valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [auxiliary_structure_system_frame.sqrt_expression_nr, valuation_indicator_algebraic_height_bounds_5]
      refine if_congr ?_ rfl rfl
      simp only [hβ, branch_data.val, valuation_power_iff _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right (q :=
          fun a => (w q).valuation L ((H q a).pair_def ζ fun i => σ i x₀) = 1)
    simp only [fun q => valuation_negation_when_product_is_one (w q) (q : Nat.Primes) (hph q), eps, log_norm_negation_product_one τ h_z_eval,
        sub_neg_eq_add]
    exact (error_term_def hs (by omega) hat.card (hn.trans hG) hY left_kernel_of_one_minus_eps).trans hsum

end diophantine_approximation_dichotomy_2
open diophantine_approximation_dichotomy_2

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem filter_monotone_in_gamma {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem one_in_zero_ball {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  have h0 : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (ω := ω) (γ := 0) (Q := (0 : computable_with_exp_bound K dep)) (zero_mem _) 0
  exact filter_monotone_in_gamma h h0

theorem product_submodule_monotone_filtered_submodule_main_theorem {M M' N N' : Submodule K (computable_with_exp_bound K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : computable_with_exp_bound K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem filtered_submodule_product_bound_filtered_submodule_main_theorem {ω : ι → ℝ} (γ γ' : ℝ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR

theorem mul_mem_span_mul_ball_add {ω : ι → ℝ} {M : Submodule K (computable_with_exp_bound K dep)} {s t : ℝ} {x y : computable_with_exp_bound K dep}
    (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω t) :
        x * y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact product_submodule_monotone_filtered_submodule_main_theorem le_rfl (filtered_submodule_product_bound_filtered_submodule_main_theorem s t) this

theorem mixed_submodule_monotone {ω : ι → ℝ} {M M' : Submodule K (computable_with_exp_bound K dep)} {s s' : ℝ} {x : computable_with_exp_bound K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s) : x ∈ M' * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s' :=
  product_submodule_monotone_filtered_submodule_main_theorem hM (filter_monotone_in_gamma hs) hx

theorem module_in_filtration_nonneg {ω : ι → ℝ} {M : Submodule K (computable_with_exp_bound K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : computable_with_exp_bound K dep}
    (hx : x ∈ M) : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (one_in_zero_ball (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

theorem filtration_element_transfer {N M : Submodule K (computable_with_exp_bound K dep)} (hNM : N ≤ M) {v a g Y : computable_with_exp_bound K dep}
    {k q s b : ℝ} (boolean_component_weight : v - (1 + a * g) ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k) (ha : a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hY : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 q) (h_fiberwise_renaming : g * Y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (nat_degree_le_k : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact product_submodule_monotone_filtered_submodule_main_theorem le_sup_left (filter_monotone_in_gamma hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mixed_submodule_monotone le_sup_right hs (mul_mem_span_mul_ball_add h_fiberwise_renaming ha)
  · exact mixed_submodule_monotone (hNM.trans le_sup_right) nat_degree_le_k (mul_mem_span_mul_ball_add boolean_component_weight hY)
end

section power_one_option
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
end power_one_option

theorem null_space_step {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n} {j : ℕ}
    {x : computable_with_exp_bound K fun _ : ι => n} (h1 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) (h2 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ evaluation_submodule_bounded_height_framework p K n k r ⊔ null p K n k r τ γ U j) * weight_le_submodule_graded_ideal_witt_constructions_2 p _
        K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem witt_poly_trunc_monotone_in_level {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k')
    (r : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => n)) : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (filter_monotone_in_gamma (Nat.cast_le.2 hk)))

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

end

end
