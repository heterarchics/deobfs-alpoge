module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

namespace growth_bound_valuation_helpers

theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem triple_bound_of_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 3 * b ≤ G b := by
  have h1 : 3 * b ≤ (b + 2) ^ 2 := by nlinarith
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 b))

theorem iterate_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) : G^[n] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (growth_function_lower_bound_b hL.1) hn b).trans (hL.2 b)

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨total_coeff_degree, hsum⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hx
  exact ⟨H, hH, ⟨total_coeff_degree.trans hg, hsum.trans (Nat.pow_le_pow_right (by omega) hg)⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem pred_holds_for_one {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp [MvPolynomial.support_one, Nat.one_le_two_pow]

theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem ring_hom_comm_aeval {ι A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : ι → A)
    (p : MvPolynomial ι ℤ) : φ (aeval v p) = aeval (fun l => φ (v l)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem val_agrees_with_phi_valuation_filtration_derivatives {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by
  simp [bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2.val, hx]

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hx', val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

theorem val_aeval_on_A {ι K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K F) {w : ι → K} (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  let v : ι → z.A := fun l => ⟨w l, hw l⟩
  have he : aeval w p = z.A.subtype (aeval v p) := by
    rw [ring_hom_comm_aeval]
    rfl
  refine ⟨he ▸ (aeval v p).2, ?_⟩
  have boolean_component_weight : (fun l => z.val (w l)) = fun l => z.φ (v l) := funext fun l => val_agrees_with_phi_valuation_filtration_derivatives z (hw l)
  rw [boolean_component_weight, ← ring_hom_comm_aeval, val_agrees_with_phi_valuation_filtration_derivatives z (he ▸ (aeval v p).2)]
  congr 1
  exact Subtype.ext he

end growth_bound_valuation_helpers

open growth_bound_valuation_helpers in
theorem field_main_theorem : growth_bound_valuation_helpers := by
  classical
  intro G G' hL hS hQ E g ι _ w S hw h_finite hgen
  obtain ⟨h_bound_44, h_bound_67, hwa⟩ := hw
  have hq : ∀ f ∈ S, bounded_rational_expression (G g) w f := fun f hf =>
    hS.2.2.2.2.1 E g ι w f ⟨h_bound_44, h_bound_67, hwa⟩ (h_finite.2 f hf) (hgen f hf)
  choose! num den hnd using hq
  have h_g_dominates : g ≤ G g := growth_function_lower_bound_b hL.1 g
  have wronskian_valuation_bounds_2 : G g ≤ G' g := iterate_le_lift hL (n := 1) (by omega) g
  have term_svtywh : G (G g) ≤ G' g := iterate_le_lift hL (n := 2) (by omega) g
  refine ⟨S ∪ Finset.univ.image w ∪ S.image fun f => (aeval w (den f))⁻¹, ⟨?_, ?_⟩, ?_⟩
  · have h1 := Finset.card_union_le (S ∪ Finset.univ.image w) (S.image fun f => (aeval w (den f))⁻¹)
    have h2 := Finset.card_union_le S (Finset.univ.image w)
    have h3 : (Finset.univ.image w).card ≤ g := Finset.card_image_le.trans (by simpa using h_bound_67)
    have h4 : (S.image fun f => (aeval w (den f))⁻¹).card ≤ g := Finset.card_image_le.trans h_finite.1
    have h5 := triple_bound_of_growth hL.1 g
    have reduction_coordinate_height_dichotomy := h_finite.1
    omega
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (hx | ⟨l, rfl⟩) | ⟨f, hf, rfl⟩
    · exact approximation_monotone_in_degree_approximation_ring_operations (h_g_dominates.trans wronskian_valuation_bounds_2) (h_finite.2 x hx)
    · exact approximation_monotone_in_degree_approximation_ring_operations (h_g_dominates.trans wronskian_valuation_bounds_2) (hwa l)
    · obtain ⟨-, hb, kernel_nonzero, -⟩ := hnd f hf
      refine approximation_monotone_in_degree_approximation_ring_operations term_svtywh ((hS.2.1 E (G g) ι).1 w _ (fun l => approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (hwa l)) ?_)
      exact ⟨1, den f, pred_holds_for_one _, hb, kernel_nonzero, by rw [map_one, mul_inv_cancel₀ kernel_nonzero]⟩
  · intro F _ _ z hz f hf
    have h_w_ne_zero : ∀ l, w l ∈ z.A := fun l => hz _ (by simp)
    have hfA : f ∈ z.A := hz _ (by simp [hf])
    have h_compat : (aeval w (den f))⁻¹ ∈ z.A := hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
    obtain ⟨ha, hb, kernel_nonzero, heq⟩ := hnd f hf
    obtain ⟨bound_le_t, hbv⟩ := val_aeval_on_A z h_w_ne_zero (den f)
    obtain ⟨-, hav⟩ := val_aeval_on_A z h_w_ne_zero (num f)
    have house_one_le_one_house_function_and_theta_polynomials : z.val (aeval w (den f)) * z.val (aeval w (den f))⁻¹ = 1 := by
      rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z bound_le_t h_compat, mul_inv_cancel₀ kernel_nonzero, val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem]
      exact map_one z.φ
    have hne' : aeval (fun l => z.val (w l)) (den f) ≠ 0 := hbv ▸ left_ne_zero_of_mul_eq_one house_one_le_one_house_function_and_theta_polynomials
    have heq' : aeval (fun l => z.val (w l)) (den f) * z.val f = aeval (fun l => z.val (w l)) (num f) := by
      rw [← hbv, ← hav, ← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z bound_le_t hfA, heq]
    have h_approx_bound_10 := hQ (G g) F ι (fun l => z.val (w l)) (z.val f) ⟨num f, den f, ha, hb, hne', heq'⟩
    have hsum : 0 ≤ 1 + ∑ l, ht (z.val (w l)) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => height_nonneg_height_reduction_main_theorem _)
    exact h_approx_bound_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast term_svtywh) hsum)

end bounded_height_framework.V.algebraic_independence_bounding.Field
