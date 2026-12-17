import Proofs.diophantine_approximation_chain
import Proofs.number_field_product_formula
import Proofs.log_height_bounds_2
import Proofs.canonical_height_bounds
import Proofs.minkowski_discriminant_bound

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.diophantine_approximation_main_4
open NumberField Module bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework_2.number_field_data (log_house)
open diophantine_approximation_height_bounds (ht)

namespace height_place_bounds

variable {F : Type} [Field F] [NumberField F]

theorem height_one_le_one_height_place_bounds_2 (F : Type) [Field F] [NumberField F] : 1 ≤ height_bound_constant_def F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h1 : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg hd
  have h2 := house_degree_nonneg F
  unfold height_bound_constant_def
  nlinarith

theorem ht_mul_le_valuation_height_bounds_5 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h := Height.logHeight₁_mul_le x y
  rw [← approximation_teichmuller.ideal_norm_height_bounds.log_height_bounds_3.finrank_mul_height_eq_logHeight, ← approximation_teichmuller.ideal_norm_height_bounds.log_height_bounds_3.finrank_mul_height_eq_logHeight,
    ← approximation_teichmuller.ideal_norm_height_bounds.log_height_bounds_3.finrank_mul_height_eq_logHeight, ← mul_add] at h
  exact le_of_mul_le_mul_left h hd

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h := Height.logHeight₁_pow x n
  rw [← approximation_teichmuller.ideal_norm_height_bounds.log_height_bounds_3.finrank_mul_height_eq_logHeight, ← approximation_teichmuller.ideal_norm_height_bounds.log_height_bounds_3.finrank_mul_height_eq_logHeight] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (ht_mul_le_valuation_height_bounds_5 x y⁻¹).trans_eq (by rw [(approximation_teichmuller.ideal_norm_height_bounds.restated_finrank_mul_height_eq_logHeight F).1 y])

theorem height_mul_le_add_height_bounds_and_polynomial_evaluation (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := ((bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 x y).1

theorem height_nonneg_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : 0 ≤ log_house x := ((bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 x x).2.2.2.1

theorem integral_height_pow_le_mul (x : 𝓞 F) (n : ℕ) : log_house (x ^ n) ≤ n * log_house x := by
  induction n with
  | zero =>
    have h := ((bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 x x).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one] at h
    simp [h, bounded_height_framework_2.iterate_F_R]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [height_mul_le_add_height_bounds_and_polynomial_evaluation (x ^ n) x]

theorem height_sum_le_log_bound {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, log_house (g i) ≤ B) :
    log_house (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, bounded_height_framework_2.iterate_F_R, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 (g a) (∑ i ∈ s, g i)).2.1
    push_cast
    have h4 : max (log_house (g a)) (log_house (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith [s.card.cast_nonneg (α := ℝ)]) h2
    linarith

theorem log_place_finite_support_height_place_bounds_2 {x : F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h
  apply hw
  simp only at h ⊢
  rw [h, Real.log_one]

theorem product_bound_inequality_height_place_bounds_2 {a b e g A' s c' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A') (hb : 0 ≤ b) (hb' : b ≤ s) (he : 0 ≤ e)
    (coroot_commutes_with_other_e : e ≤ s) (hg : 0 ≤ g) (hg' : g ≤ c') : a * b * e * g ≤ A' * s ^ 2 * c' := by
  have h1 : a * b ≤ A' * s := mul_le_mul ha' hb' hb (ha.trans ha')
  have h2 : a * b * e ≤ A' * s * s := mul_le_mul h1 coroot_commutes_with_other_e he (by nlinarith)
  have h3 : a * b * e * g ≤ A' * s * s * c' :=
    mul_le_mul h2 hg' hg (mul_nonneg (mul_nonneg (ha.trans ha') (hb.trans hb')) (hb.trans hb'))
  linarith


theorem finite_place_nonzero_pos (w : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < w x :=
  (by positivity : 0 ≤ w x).lt_of_ne (Ne.symm (by simpa using hx))

omit [NumberField F] in
theorem infinite_place_nonzero_pos (v : InfinitePlace F) {x : F} (hx : x ≠ 0) : 0 < v x :=
  (by positivity : 0 ≤ v x).lt_of_ne (Ne.symm (by simpa using hx))

theorem height_log_sum_bound {φ : Type} [Fintype φ] (A : ℕ) (R : ℝ) {U Θ : F} {n β : φ → F} (b : FinitePlace F → φ)
    (hU : U ≠ 0) (hΘ : Θ ≠ 0) (hn : ∀ f, n f ≠ 0) (hβ : ∀ f, β f ≠ 0)
    (log_height_division_bound : ∀ w : FinitePlace F, w (U * (n (b w) ^ A / (β (b w) * Θ))) ≤ 1)
    (hfin : ∀ f (S : Finset (FinitePlace F)), (∀ w ∈ S, b w = f) → ∑ w ∈ S, -Real.log (w (n f)) ≤ R) :
    ∑ᶠ w : FinitePlace F, Real.log (w U) ≤
      A * (Fintype.card φ * R) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) +
        ∑ᶠ w : FinitePlace F, Real.log (w Θ) := by
  classical
  set S : Finset (FinitePlace F) := (log_place_finite_support_height_place_bounds_2 hU).toFinset ∪ (log_place_finite_support_height_place_bounds_2 hΘ).toFinset ∪
    Finset.univ.biUnion fun f => (log_place_finite_support_height_place_bounds_2 (hβ f)).toFinset with hS
  have hsU : Function.support (fun w : FinitePlace F => Real.log (w U)) ⊆ S := fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)))
  have h_support_subset_13 : Function.support (fun w : FinitePlace F => Real.log (w Θ)) ⊆ S := fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw)))
  have support_subset_s : Function.support (fun w : FinitePlace F => Real.log (w (β (b w)))) ⊆ S := fun w hw =>
    Finset.mem_coe.2 (by
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b w, Finset.mem_univ _,
        (Set.Finite.mem_toFinset (log_place_finite_support_height_place_bounds_2 (hβ (b w)))).2 hw⟩))
  rw [finsum_eq_sum_of_support_subset _ hsU, finsum_eq_sum_of_support_subset _ support_subset_s,
    finsum_eq_sum_of_support_subset _ h_support_subset_13]
  have existence_special_eigenvector : ∀ w : FinitePlace F, Real.log (w U) ≤
      -(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ) := fun w => by
    have h1 := log_height_division_bound w
    have hU' := finite_place_nonzero_pos w hU
    have hn' := finite_place_nonzero_pos w (hn (b w))
    have hβ' := finite_place_nonzero_pos w (hβ (b w))
    have coeff_zero_eq_3 := finite_place_nonzero_pos w hΘ
    simp only [map_mul, map_div₀, map_pow] at h1
    have h2 : Real.log (w U * (w (n (b w)) ^ A / (w (β (b w)) * w Θ))) ≤ 0 :=
      Real.log_nonpos (by positivity) h1
    rw [Real.log_mul hU'.ne' (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hβ'.ne' coeff_zero_eq_3.ne'] at h2
    linarith
  have hsum : -∑ w ∈ S, Real.log (w (n (b w))) ≤ Fintype.card φ * R := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_fiberwise S b]
    calc ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n (b w)))
        = ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n f)) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2]
      _ ≤ ∑ _f : φ, R := Finset.sum_le_sum fun f _ => hfin f _ fun w hw => (Finset.mem_filter.1 hw).2
      _ = Fintype.card φ * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc ∑ w ∈ S, Real.log (w U)
      ≤ ∑ w ∈ S, (-(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ)) :=
        Finset.sum_le_sum fun w _ => existence_special_eigenvector w
    _ = A * -∑ w ∈ S, Real.log (w (n (b w))) + ∑ w ∈ S, Real.log (w (β (b w))) +
        ∑ w ∈ S, Real.log (w Θ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    _ ≤ A * (Fintype.card φ * R) + ∑ w ∈ S, Real.log (w (β (b w))) + ∑ w ∈ S, Real.log (w Θ) := by
        gcongr

theorem poly_exp_bound_208_2000 {A k p c E J : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hp : 0 ≤ p) (hc : 0 ≤ c) (hE : 1 ≤ E)
    (h_nonneg_product_25 : E ≤ J) :
    p * (A * ((k * c + 2) * J) + c * J + ((p + 2) * E + A * ((k * c + 2) * J) + (p * c + 2) * J + p) +
        (p * c + 2) * J) + (p + 5) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (k * c + 2) * J ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (p + 2) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      4 * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E ∧
      (p + 2) * E + 2 * A * p * E + 2 * A ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E := by
  set K := (A + 2) * (k + p + 2) ^ 2 * (c + 1) with hK
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have h_e_eq_zero : 0 ≤ E := by linarith
  have hA' : A ≤ A + 2 := by linarith
  have h_a_plus_two_ge_one : (1 : ℝ) ≤ A + 2 := by linarith
  have homomorphism_lift_via_surjection : k ≤ k + p + 2 := by linarith
  have hps : p ≤ k + p + 2 := by linarith
  have h1s : (1 : ℝ) ≤ k + p + 2 := by linarith
  have hcc : c ≤ c + 1 := by linarith
  have cover_refinement_2 : (1 : ℝ) ≤ c + 1 := by linarith
  have m1 := product_bound_inequality_height_place_bounds_2 hA hA' hp hps hk homomorphism_lift_via_surjection hc hcc
  have rho_inv_mul_eq_one := product_bound_inequality_height_place_bounds_2 hA hA' hp hps zero_le_one h1s zero_le_one cover_refinement_2
  have implication_chain_14 := product_bound_inequality_height_place_bounds_2 zero_le_one h_a_plus_two_ge_one hp hps zero_le_one h1s hc hcc
  have galois_division_valuation := product_bound_inequality_height_place_bounds_2 zero_le_one h_a_plus_two_ge_one hp hps hp hps zero_le_one cover_refinement_2
  have transfer_integral_closure := product_bound_inequality_height_place_bounds_2 zero_le_one h_a_plus_two_ge_one hp hps hp hps hc hcc
  have galois_analytic_div := product_bound_inequality_height_place_bounds_2 zero_le_one h_a_plus_two_ge_one hp hps zero_le_one h1s zero_le_one cover_refinement_2
  have stabilizer_axioms := product_bound_inequality_height_place_bounds_2 zero_le_one h_a_plus_two_ge_one zero_le_one h1s zero_le_one h1s zero_le_one cover_refinement_2
  have chart_existence := product_bound_inequality_height_place_bounds_2 zero_le_one h_a_plus_two_ge_one hk homomorphism_lift_via_surjection zero_le_one h1s hc hcc
  rw [← hK] at m1 rho_inv_mul_eq_one implication_chain_14 galois_division_valuation transfer_integral_closure galois_analytic_div stabilizer_axioms chart_existence
  have e1 : p * (p + 2) * E ≤ p * (p + 2) * J := mul_le_mul_of_nonneg_left h_nonneg_product_25 (by positivity)
  have e2 : (p + 5) * E ≤ (p + 5) * J := mul_le_mul_of_nonneg_left h_nonneg_product_25 (by positivity)
  have phi_preserves_sum_condition : p * p ≤ p * p * J := le_mul_of_one_le_right (by positivity) (by linarith)
  have bounded_rational_projection_from_linear_map : (p + 2) * E ≤ (p + 2) * J := mul_le_mul_of_nonneg_left h_nonneg_product_25 (by positivity)
  have bounded_height_and_index_main_implication : 2 * A ≤ 2 * A * E := le_mul_of_one_le_right (by positivity) hE
  have aeval_ring_hom_transcendence_composite_result := mul_le_mul_of_nonneg_right m1 j_squared_eq_neg_one
  have j_cusp_form_discriminant_decay := mul_le_mul_of_nonneg_right rho_inv_mul_eq_one j_squared_eq_neg_one
  have h_main_implication := mul_le_mul_of_nonneg_right implication_chain_14 j_squared_eq_neg_one
  have commutator_prop_imp := mul_le_mul_of_nonneg_right galois_division_valuation j_squared_eq_neg_one
  have h_exponential_bound := mul_le_mul_of_nonneg_right transfer_integral_closure j_squared_eq_neg_one
  have h_mul_le_14 := mul_le_mul_of_nonneg_right galois_analytic_div j_squared_eq_neg_one
  have h_mul_le_7 := mul_le_mul_of_nonneg_right stabilizer_axioms j_squared_eq_neg_one
  have mul_le_mul_right_7 := mul_le_mul_of_nonneg_right chart_existence j_squared_eq_neg_one
  have f2 := mul_le_mul_of_nonneg_right rho_inv_mul_eq_one h_e_eq_zero
  have pair_six_eq_bind := mul_le_mul_of_nonneg_right galois_analytic_div h_e_eq_zero
  have G_property_7 := mul_le_mul_of_nonneg_right stabilizer_axioms h_e_eq_zero
  have g2 : A * 1 * 1 * 1 ≤ K := product_bound_inequality_height_place_bounds_2 hA hA' zero_le_one h1s zero_le_one h1s zero_le_one cover_refinement_2
  have h_mul_le_mul_23 := mul_le_mul_of_nonneg_right g2 h_e_eq_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end height_place_bounds

open height_place_bounds in
theorem alias_of_multi_term_bound : height_place_bounds := by
  classical
  intro hden hdom directed_by_r ζ φ _ _ A C F _ _ J z β a b left_kernel_of_one_minus_eps hz hβ hzb hza
  have fourier_parity := height_one_le_one_height_place_bounds_2 F
  have hJ1 : 1 ≤ J := fourier_parity.trans left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have h_divisibility_4 : C ≤ max C 0 := le_max_left _ _
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have coeff_complex_height_bound : ∀ f i, ht (z f i) ≤ max C 0 * J := fun f i => (hz f i).trans (mul_le_mul_of_nonneg_right h_divisibility_4 j_squared_eq_neg_one)
  have h_beta_bound_2 : ∀ f, ht (β f) ≤ max C 0 * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right h_divisibility_4 j_squared_eq_neg_one)
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = ((Fintype.card ζ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have h_sum_height_bound : ∀ f, ∑ i, ht (z f i) + 2 * height_bound_constant_def F ≤ ν := fun f => by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => coeff_complex_height_bound f i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν]; nlinarith
  choose n w norm_sq_bound_2 h_choose_prop_2 h_finite_target using fun f => hden F ζ (z f) ν (h_sum_height_bound f)
  have quadratic_form_real_part_nonnegativity : ∀ f s, (n f s : F) ≠ 0 := fun f s h => (norm_sq_bound_2 f s).1 (by exact_mod_cast h)
  obtain ⟨y, hy, dominates⟩ := hdom F φ fun f => (n f true : F) ^ A / β f
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * n f true ^ A / β f := ⟨_, rfl⟩
  have h_sum_equals_theta : ∑ f', (y f' : F) * ((n f' true : F) ^ A / β f') = Θ := by
    rw [hΘ]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hx0 : ∀ f, (n f true : F) ^ A / β f ≠ 0 := fun f => div_ne_zero (pow_ne_zero _ (quadratic_form_real_part_nonnegativity f true)) (hβ f).1
  have h_cast_nonneg_4 : Θ ≠ 0 := by
    intro h0
    have h := dominates v₀ (a v₀)
    rw [h_sum_equals_theta, h0, map_zero] at h
    exact (infinite_place_nonzero_pos v₀ (hx0 (a v₀))).not_ge h
  obtain ⟨g, U, M, μ, h_bound_54, omega1_relation, wronskian_order_bound, hlist, scaled_torsion_identity, final_condition⟩ :=
    directed_by_r F φ fun f => (n f false : F) ^ A / (β f * Θ)
  have span_ne_bot_3 : (U : F) ≠ 0 := fun h => h_bound_54 (by exact_mod_cast h)
  obtain ⟨w_measure, error_nonzero⟩ : ∃ x : ℝ, x = ((Fintype.card φ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have sum_height_bound_2 : ∑ f, ht ((β f)⁻¹) + 2 * height_bound_constant_def F ≤ w_measure := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((approximation_teichmuller.ideal_norm_height_bounds.restated_finrank_mul_height_eq_logHeight F).1 (β f)).trans_le (h_beta_bound_2 f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [error_nonzero]; nlinarith
  obtain ⟨D, q, h_bound_27, -, -⟩ := hden F φ (fun f => (β f)⁻¹) w_measure sum_height_bound_2
  have hD0 : (D true : F) ≠ 0 := fun h => (h_bound_27 true).1 (by exact_mod_cast h)
  have h_root_intro : ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) = D true * Θ := by
    rw [hΘ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    have hqf : ((q true f : 𝓞 F) : F) = D true * (β f)⁻¹ := ((h_bound_27 true).2.2 f).1
    show (y f : F) * (n f true : F) ^ A * (q true f : F) = _
    rw [hqf]
    field_simp [(hβ f).1]
  have h_nonneg_sum : 0 ≤ (Fintype.card φ + 2 : ℝ) * height_bound_constant_def F + A * ν + w_measure := by
    have : 0 ≤ w_measure := by rw [error_nonzero]; positivity
    have : 0 ≤ ν := by rw [hν]; positivity
    have : 0 ≤ height_bound_constant_def F := by linarith
    positivity
  have log_house_bound_10 : log_house (∑ f, y f * n f true ^ A * q true f) ≤
      ((Fintype.card φ + 2 : ℝ) * height_bound_constant_def F + A * ν + w_measure) + Fintype.card φ := by
    have h := height_sum_le_log_bound Finset.univ (fun f => y f * n f true ^ A * q true f) h_nonneg_sum fun f _ => by
      have h1 := height_mul_le_add_height_bounds_and_polynomial_evaluation (y f * n f true ^ A) (q true f)
      have h2 := height_mul_le_add_height_bounds_and_polynomial_evaluation (y f) (n f true ^ A)
      have h3 := integral_height_pow_le_mul (n f true) A
      have h4 : (A : ℝ) * log_house (n f true) ≤ A * ν := mul_le_mul_of_nonneg_left (norm_sq_bound_2 f true).2.1 (Nat.cast_nonneg A)
      linarith [(hy f), ((h_bound_27 true).2.2 f).2]
    rwa [Finset.card_univ] at h
  have height_upper_bound : ht Θ ≤ ((Fintype.card φ + 2 : ℝ) * height_bound_constant_def F + A * ν + w_measure + Fintype.card φ) + w_measure := by
    have hq : Θ = ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) / D true := by
      rw [h_root_intro]; field_simp
    rw [hq]
    have h1 := ht_div_le ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) (D true : F)
    have h2 := bounded_height_framework_2.V.number_field_p_adic_transfer.height_bound_by_max_number_field_p_adic_transfer (∑ f, y f * n f true ^ A * q true f)
    have h3 := bounded_height_framework_2.V.number_field_p_adic_transfer.height_bound_by_max_number_field_p_adic_transfer (D true)
    linarith [(h_bound_27 true).2.1]
  have ht_bound : ∀ f, ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + ht Θ := fun f => by
    have h1 := ht_div_le ((n f false : F) ^ A) (β f * Θ)
    have h2 := ht_mul_le_valuation_height_bounds_5 (β f) Θ
    rw [ht_pow] at h1
    have h3 : (A : ℝ) * ht (n f false : F) ≤ A * ν := mul_le_mul_of_nonneg_left
      ((bounded_height_framework_2.V.number_field_p_adic_transfer.height_bound_by_max_number_field_p_adic_transfer _).trans (norm_sq_bound_2 f false).2.1) (Nat.cast_nonneg A)
    linarith [h_beta_bound_2 f]
  have height_sum_bound_3 : ∑ f, ht ((n f false : F) ^ A / (β f * Θ)) + (Fintype.card φ + 5) * height_bound_constant_def F ≤
      Fintype.card φ * (A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * height_bound_constant_def F + A * ν + w_measure +
        Fintype.card φ) + w_measure)) + (Fintype.card φ + 5) * height_bound_constant_def F := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      (show ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * height_bound_constant_def F +
        A * ν + w_measure + Fintype.card φ) + w_measure) by linarith [ht_bound f, height_upper_bound])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨hK1, hK2, h_one_le_pow, residue_ring_hom, h_analytic_at_8⟩ := poly_exp_bound_208_2000 (Nat.cast_nonneg A) (Nat.cast_nonneg (Fintype.card ζ))
    (Nat.cast_nonneg (Fintype.card φ)) hc0 fourier_parity left_kernel_of_one_minus_eps
  have noetherian_factorization : 100 * ((A + 2) * ((Fintype.card ζ : ℝ) + Fintype.card φ + 2) ^ 2 * (max C 0 + 1)) ≤
      (height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C : ℝ) := by
    unfold height_bound_coefficient_diophantine_approximation_main_5
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  have abs_norm_pos_2 := mul_le_mul_of_nonneg_right noetherian_factorization j_squared_eq_neg_one
  have cone_hypothesis := mul_le_mul_of_nonneg_right noetherian_factorization (by linarith : (0 : ℝ) ≤ height_bound_constant_def F)
  have h_log_house_bound_23 : ∀ x ∈ U :: μ :: (Finset.univ.toList.map g), log_house x ≤ height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C * J := fun x hx => by
    have h := hlist x hx
    rw [hν, error_nonzero] at height_sum_bound_3
    linarith
  have log_house_bound_16 := h_log_house_bound_23 U List.mem_cons_self
  have mem_cons_apply := h_log_house_bound_23 μ (List.mem_cons_of_mem _ List.mem_cons_self)
  have house_bound_uniform : ∀ f, log_house (g f) ≤ height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C * J := fun f => h_log_house_bound_23 (g f)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, Finset.mem_toList.2 (Finset.mem_univ f), rfl⟩)))
  have hinf : ∀ v : InfinitePlace F, A * (ν - 2) - Real.log (v (β (a v))) ≤ Real.log (v Θ) := fun v => by
    have h := dominates v (a v)
    rw [h_sum_equals_theta] at h
    have norm_sq_le_bound := infinite_place_nonzero_pos v (quadratic_form_real_part_nonnegativity (a v) true)
    have h_unit_def := infinite_place_nonzero_pos v (hβ (a v)).1
    simp only [map_div₀, map_pow] at h
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) h_unit_def.ne', Real.log_pow] at h1
    have h2 : (A : ℝ) * (ν - 2) ≤ A * Real.log (v (n (a v) true : F)) :=
      mul_le_mul_of_nonneg_left (h_choose_prop_2 (a v) v fun i => hza v i) (Nat.cast_nonneg A)
    linarith
  have h_nonzero_conductor : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_finite_rank_bound : (finrank ℚ F : ℝ) * (A * (ν - 2)) - ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) ≤
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg (v.mult))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor] at h
    linarith
  have h_weight_bound_17 := height_log_sum_bound A (finrank ℚ F * (2 * height_bound_constant_def F)) b span_ne_bot_3 h_cast_nonneg_4 (fun f => quadratic_form_real_part_nonnegativity f false)
    (fun f => (hβ f).1) (fun w => final_condition w (b w))
    (fun f S hS => h_finite_target f S fun w hw i => by have h := hzb w i; rwa [hS w hw] at h)
  have h_product_bound_3 := approximation_teichmuller.ideal_norm_height_bounds.product_formula_logarithms_zero_ideal_norm_height_bounds_2 F (U : F) span_ne_bot_3
  have h_eval_monic_zero := approximation_teichmuller.ideal_norm_height_bounds.product_formula_logarithms_zero_ideal_norm_height_bounds_2 F Θ h_cast_nonneg_4
  have ring_equiv_mul_div_identity : bounded_height_framework_2.iterate_F_R (Algebra.norm ℤ U) = ∑ v : InfinitePlace F, v.mult * Real.log (v (U : F)) :=
    ((bounded_height_framework_2.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_3 F).2 U U).2.2.2.2.2.2.2.1 h_bound_54
  have v_le_bound_expr : bounded_height_framework_2.V.logarithmic_height_sum_diophantine_approximation_framework_2 β a b ≤ bounded_height_framework_2.iterate_F_R (Algebra.norm ℤ U) - finrank ℚ F * A * ν + 2 * finrank ℚ F * A +
      2 * A * Fintype.card φ * finrank ℚ F * height_bound_constant_def F := by
    unfold bounded_height_framework_2.V.logarithmic_height_sum_diophantine_approximation_framework_2
    linarith
  have h_height_ratio_bound : bounded_height_framework_2.V.logarithmic_height_sum_diophantine_approximation_framework_2 β a b / finrank ℚ F ≤ bounded_height_framework_2.iterate_F_R (Algebra.norm ℤ U) / finrank ℚ F - A * ν + 2 * A +
      2 * A * Fintype.card φ * height_bound_constant_def F := by
    rw [div_le_iff₀ moller_character_formula]
    have e : bounded_height_framework_2.iterate_F_R (Algebra.norm ℤ U) / finrank ℚ F * finrank ℚ F = bounded_height_framework_2.iterate_F_R (Algebra.norm ℤ U) :=
      div_mul_cancel₀ _ moller_character_formula.ne'
    linarith
  refine ⟨n, w, y, g, U, M, μ, ν, (Fintype.card φ + 2) * height_bound_constant_def F, fun f s => norm_sq_bound_2 f s,
    fun f => ⟨hy f, house_bound_uniform f⟩, ?_, ?_, h_bound_54, log_house_bound_16, omega1_relation, ?_, mem_cons_apply, ?_, ?_, ?_⟩
  · rw [hν]; linarith
  · linarith
  · linarith
  · rw [← hΘ]; exact h_cast_nonneg_4
  · rw [← hΘ, scaled_torsion_identity]
    have h : (∑ f, (g f : F) * ((n f false : F) ^ A / (β f * Θ))) * Θ = ∑ f, (g f : F) * n f false ^ A / β f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp [(hβ f).1, h_cast_nonneg_4]
    rw [← h]; ring
  · unfold bounded_height_framework_2.algebraic_number_theory_minkowski.mean_log_abs_norm
    linarith

end bounded_height_framework_2.diophantine_approximation_bounds.diophantine_approximation_main_4
