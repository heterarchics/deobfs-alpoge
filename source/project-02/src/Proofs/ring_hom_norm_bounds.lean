import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open Metric Set

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma val_agrees_with_phi_height_bound_roth_theorem_2 {s : K} (hs : s ∈ R) (φ : complex_points_of_subalgebra R) : φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [complex_points_of_subalgebra.val, hs]

private lemma valuation_val_mul {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : complex_points_of_subalgebra R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 hs, val_agrees_with_phi_height_bound_roth_theorem_2 ht, val_agrees_with_phi_height_bound_roth_theorem_2 (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma ring_hom_preserves_pow_discriminant_height_main {s : K} (hs : s ∈ R) (e : ℕ) (φ : complex_points_of_subalgebra R) : φ.val (s ^ e) = φ.val s ^ e := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 hs, val_agrees_with_phi_height_bound_roth_theorem_2 (R.pow_mem hs e)]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ e

private lemma ring_hom_preserves_one_discriminant_height_main (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma ring_hom_invertible_nonzero {s : K} (hs : s ∈ R) (hi : s⁻¹ ∈ R) (kernel_nonzero : s ≠ 0) (φ : complex_points_of_subalgebra R) : φ.val s ≠ 0 := by
  intro h0
  have h1 := valuation_val_mul hs hi φ
  rw [mul_inv_cancel₀ kernel_nonzero, ring_hom_preserves_one_discriminant_height_main, h0, zero_mul] at h1
  exact one_ne_zero h1

end Values

section Growth
variable {n : ℕ}

private lemma sup_norm_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma mv_poly_eval_growth_bound_discriminant_height_main (P : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ ξ : lifting_data_valuation_ring_axioms n, ‖MvPolynomial.eval ξ P‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ P.totalDegree := by
  refine ⟨∑ s ∈ P.support, ‖P.coeff s‖, fun ξ => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := le_add_of_nonneg_right (sup_norm_nonneg ξ)
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ξ i‖ - 1), norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ s i‖ ≤ ∏ i, (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ s i := by
        gcongr with i
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hξ i) _
    _ = (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ P.totalDegree := by
        refine pow_le_pow_right₀ h1 ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma mem_space_of_norm_bound {X ι : Type} [TopologicalSpace X] [Fintype ι] (U : structure_with_polynomial_data X n)
    (g : ι → X → ℂ) (f : X → ℂ) (m : ℕ) (C : ℝ) (hg : ∀ i, U.polynomial_growth_holomorphic (g i)) (hf : U.monodromy_around_circle f)
    (h : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * squared_norm_sum_main_multivariable_approximation (fun i => g i x) ^ m) : U.polynomial_growth_holomorphic f := by
  refine ⟨hf, ?_⟩
  obtain ⟨K, hK⟩ := mv_poly_eval_growth_bound_discriminant_height_main U.Δ
  choose a C' hC' using fun i => (hg i).2
  set D := U.Δ.totalDegree
  set A := ∑ i, a i
  have hP : ∀ x : X, (1 : ℝ) ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := fun x => le_add_of_nonneg_right (sup_norm_nonneg _)
  have h_module_closure : ∀ i, ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖ ≤
      (max K 0 ^ (A - a i) * max (C' i) 0) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (A * (D + 1)) := by
    intro i x hx
    have hai : a i ≤ A := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    have hQ : (0 : ℝ) ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := zero_le_one.trans (hP x)
    have hΔ : ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ max K 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (D + 1) :=
      calc _ ≤ K * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ D := hK _
        _ ≤ max K 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hP x) (Nat.le_succ _)) (le_max_right _ _)
    have hgi : ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖ ≤
        max (C' i) 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a i * (D + 1)) :=
      (hC' i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _))
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖
        = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A - a i) * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
      _ ≤ (max K 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (D + 1)) ^ (A - a i) *
            (max (C' i) 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a i * (D + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΔ _) hgi (by positivity)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hQ _)) _)
      _ = _ := by
          rw [mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add]
          congr 2
          rw [mul_comm (D + 1), ← add_mul, Nat.sub_add_cancel hai]
  set S := ∑ i, (max K 0 ^ (A - a i) * max (C' i) 0) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * squared_norm_sum_main_multivariable_approximation (fun i => g i x) ≤
      S * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (2 * (A * (D + 1))) := by
    intro x hx
    rw [show squared_norm_sum_main_multivariable_approximation (fun i => g i x) = ∑ i, ‖g i x‖ ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * ‖g i x‖ ^ 2
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖) ^ 2 := by ring
      _ ≤ ((max K 0 ^ (A - a i) * max (C' i) 0) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (A * (D + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (h_module_closure i x hx) 2
      _ = _ := by ring
  refine ⟨A * m, Real.sqrt (max C 0 * S ^ m), fun x hx => ?_⟩
  have hQ : (0 : ℝ) ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := zero_le_one.trans (hP x)
  have hM : 0 ≤ max C 0 * S ^ m := mul_nonneg (le_max_right _ _) (pow_nonneg hS _)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A * m) * ‖f x‖) ^ 2
      = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * ‖f x‖ ^ 2 := by ring
    _ ≤ (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * (max C 0 * squared_norm_sum_main_multivariable_approximation (fun i => g i x) ^ m) :=
        mul_le_mul_of_nonneg_left ((h x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (sup_norm_nonneg _) _))) (by positivity)
    _ = max C 0 * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * squared_norm_sum_main_multivariable_approximation (fun i => g i x)) ^ m := by ring
    _ ≤ max C 0 * (S * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (2 * (A * (D + 1)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (sup_norm_nonneg _))
          (hsum x hx) m) (le_max_right _ _)
    _ = _ := by rw [mul_pow (Real.sqrt _), Real.sq_sqrt hM]; ring

end Growth

private lemma sum_pow_le_card_pow_sum_pow {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (m : ℕ) : (∑ i, x i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i, x i ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

private lemma sup_norm_product {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) :
    squared_norm_sum_main_multivariable_approximation (fun p : ι × κ => a p.1 * b p.2) = squared_norm_sum_main_multivariable_approximation a * squared_norm_sum_main_multivariable_approximation b := by
  simp only [squared_norm_sum_main_multivariable_approximation, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

private lemma triple_product_summation {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → ℂ) (b : κ → ℂ)
    (d : μ → ℂ) : squared_norm_sum_main_multivariable_approximation (fun p : ι × κ × μ => a p.1 * (b p.2.1 * d p.2.2)) = squared_norm_sum_main_multivariable_approximation a * (squared_norm_sum_main_multivariable_approximation b * squared_norm_sum_main_multivariable_approximation d) := by
  have h := sup_norm_product a (fun q : κ × μ => b q.1 * d q.2)
  rw [sup_norm_product b d] at h
  exact h

private lemma exp_log_identity_cone_fundamental_theory {V X₀ X₁ X₄ Q : ℝ} (hV : 0 < V) (h₀ : 0 < X₀) (h₁ : 0 < X₁) (h₄ : 0 < X₄)
    (hQ : 0 < Q) (c M j e r : ℕ) :
    Real.exp ((M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄)) * (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) = V ^ M * X₁ ^ j * (1 + X₄) ^ r := by
  have one_minus_s_sq : 0 < 1 + X₄ := by linarith
  have key : (M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄) =
        Real.log (V ^ M * X₁ ^ j * (1 + X₄) ^ r) - Real.log (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  rw [key, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  exact div_mul_cancel₀ _ (by positivity)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma cone_complex_point_norm_positivity {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (hg : g i ∈ R) (hi : (g i)⁻¹ ∈ R)
    (kernel_nonzero : g i ≠ 0) (φ : complex_points_of_subalgebra R) : 0 < squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag g) := by
  have h1 := Finset.single_le_sum (f := fun j => ‖φ.evaluate_tag g j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  refine lt_of_lt_of_le ?_ h1
  have := ring_hom_invertible_nonzero hg hi kernel_nonzero φ
  simp only [complex_points_of_subalgebra.evaluate_tag]
  positivity

private lemma valuation_norm_bound_cone_fundamental_theory {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (φ : complex_points_of_subalgebra R) :
    ‖φ.val (g i)‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag g) :=
  Finset.single_le_sum (f := fun j => ‖φ.evaluate_tag g j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Values

theorem cone_main_result_cone_fundamental_theory_10 : cone_form_condition := by
  intro _ _ k K _ _ _ _ n c P A a restrict_to_left_component R U h_good_regime h_triangle_ineq h_bound_115 _ h_witt h_partial_choice finrank_eq_3 _ M j e r hex
  obtain ⟨h, ⟨non_splitting_chain, house_zero_eq_zero_house_function_and_theta_polynomials, C, hC⟩, kernel_nonzero⟩ := hex
  have hw : ∀ i, A.w i ∈ R := h_witt.1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have mv_poly_bounded : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (h_witt.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R := fun b i => mv_poly_bounded b ((A.local_deriv_bound b).2.mem i).1
  have denominator_ne_zero_x : ∀ b, grid_point (a b) (A.z b) ∈ R ∧ (grid_point (a b) (A.z b))⁻¹ ∈ R := by
    intro b
    refine ⟨R.prod_mem fun i _ => hz b i, ?_⟩
    rw [grid_point, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (h_witt.2.2 b).2.2.2 i
  have hL : ∀ b, cone_weight_ratio A a b ∈ R ∧ (cone_weight_ratio A a b)⁻¹ ∈ R := by
    intro b
    have h1 := h_witt.2.2 b
    refine ⟨?_, ?_⟩
    · show A.atom_2 b / grid_point (a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (denominator_ne_zero_x b).2
    · show (A.atom_2 b / grid_point (a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (denominator_ne_zero_x b).1 h1.2.2.1
  set V : Fin A.N → K := fun b => A.σ b ^ c * cone_weight_ratio A a b with h_eval_5
  have hS : ∀ b, V b ∈ R ∧ (V b)⁻¹ ∈ R ∧ V b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (h_bound_115 b).1⟩
    show (A.σ b ^ c * cone_weight_ratio A a b)⁻¹ ∈ R
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_witt.2.2 b).1 c) (hL b).2
  set W : Fin (P.len + 1) → K := Fin.cons 1 (P.w 4) with h_span
  have noetherian_implies_local_constancy : ∀ p, W p ∈ R := by
    intro p
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p, rfl⟩
    · simp [W]
    · simpa [W] using (h_partial_choice 4 p).1
  obtain ⟨b₀, -⟩ := h_triangle_ineq.1 ⊤ (fun _ => ValuationSubring.mem_top _)
  have hN : Nonempty (Fin A.N) := ⟨b₀⟩
  have hlen : Nonempty (Fin P.len) := ⟨restrict_to_left_component b₀ 0⟩
  have hu : ∀ φ : complex_points_of_subalgebra R, squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (A.w ∘ A.o)) = 1 + squared_norm_sum_main_multivariable_approximation (U.p φ) := by
    intro φ
    rw [finrank_eq_3.proj]
    simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag, Fin.sum_univ_succ, Function.comp_apply, A.one, ring_hom_preserves_one_discriminant_height_main, norm_one, one_pow]
    rfl
  have hP : ∀ φ : complex_points_of_subalgebra R, 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p φ) := fun φ =>
    add_pos_of_pos_of_nonneg one_pos (sup_norm_nonneg _)
  have hW : ∀ φ : complex_points_of_subalgebra R, squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag W) = 1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4)) := by
    intro φ
    simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.evaluate_tag, W, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ring_hom_preserves_one_discriminant_height_main, norm_one, one_pow]
  have hV : ∀ φ : complex_points_of_subalgebra R, 0 < squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag V) := fun φ => cone_complex_point_norm_positivity V b₀ (hS b₀).1 (hS b₀).2.1 (hS b₀).2.2 φ
  have hpos : ∀ i (φ : complex_points_of_subalgebra R), 0 < squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w i)) := fun i φ =>
    cone_complex_point_norm_positivity _ (restrict_to_left_component b₀ i) (h_partial_choice i _).1 (h_partial_choice i _).2 ((h_good_regime b₀).1 i).1 φ
  obtain ⟨h_bound_exists, bound_witness, h_bound_47⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : complex_points_of_subalgebra R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) := by
    have := fun b => finrank_eq_3.height_one_set (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP0 := (hP φ).le
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP0
  have exp_nilpotent_intertiner : ∀ φ : complex_points_of_subalgebra R, Real.exp (target A P a U c M j e r φ) *
      (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 0)) ^ j * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4)) ^ e * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ (c * M)) =
        squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag V) ^ M * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 1)) ^ j * (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4))) ^ r := by
    intro φ
    have := exp_log_identity_cone_fundamental_theory (hV φ) (hpos 0 φ) (hpos 1 φ) (hpos 4 φ) (hP φ) c M j e r
    simp only [target, nonempty_gluing_data, cone_data_cone_fundamental_theory.image_of_e_as_finset, cone_data_cone_fundamental_theory.sigma_tendsto_at_top, structure_with_polynomial_data.α, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
  have log_bound_2 : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 *
      (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 0)) ^ j * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4)) ^ e * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ (c * M)) ≤
        max C 0 * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag V) ^ M * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 1)) ^ j * (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4))) ^ r) := by
    intro φ hφ
    rw [← exp_nilpotent_intertiner φ, ← mul_assoc (max C 0)]
    refine mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) ?_
    exact mul_nonneg (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
      (pow_nonneg (hP φ).le _)
  set u : K := P.w 0 (restrict_to_left_component b₀ 0) ^ j * P.w 4 (restrict_to_left_component b₀ 4) ^ e with hu_def
  have h_u_in_r : u ∈ R := R.mul_mem (R.pow_mem (h_partial_choice 0 _).1 _) (R.pow_mem (h_partial_choice 4 _).1 _)
  have h_inv_mem_r : u⁻¹ ∈ R := by
    rw [hu_def, mul_inv, ← inv_pow, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_partial_choice 0 _).2 _) (R.pow_mem (h_partial_choice 4 _).2 _)
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ ((h_good_regime b₀).1 0).1) (pow_ne_zero _ ((h_good_regime b₀).1 4).1)
  set G : Fin A.N ⊕ Fin P.len ⊕ Fin (P.len + 1) ⊕ Unit → K :=
    Sum.elim V (Sum.elim (P.w 1) (Sum.elim W fun _ => u⁻¹)) with h_zero
  have all_evals_vanish_4 : ∀ i, G i ∈ R := by
    rintro (b | p | p | -)
    · exact (hS b).1
    · exact (h_partial_choice 1 p).1
    · exact noetherian_implies_local_constancy p
    · exact h_inv_mem_r
  have h_step_witness : ∀ φ : complex_points_of_subalgebra R, squared_norm_sum_main_multivariable_approximation (fun i => φ.val (G i)) =
      squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag V) + (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 1)) + (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag W) + ‖φ.val u⁻¹‖ ^ 2)) := by
    intro φ
    simp only [squared_norm_sum_main_multivariable_approximation, Fintype.sum_sum_type, G, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, complex_points_of_subalgebra.evaluate_tag]
  have poly_growth_holomorphic : U.polynomial_growth_holomorphic h := by
    refine mem_space_of_norm_bound U (fun i φ => φ.val (G i)) h (M + j + r + 1) (max C 0)
      (fun i => finrank_eq_3.weakly_differentiable_of_norm_bounded _ (all_evals_vanish_4 i)) non_splitting_chain (fun φ hφ => ?_)
    set S := squared_norm_sum_main_multivariable_approximation (fun i => φ.val (G i))
    have hS0 : 0 ≤ S := sup_norm_nonneg _
    have hn1 := sup_norm_nonneg (φ.evaluate_tag V)
    have hn2 := sup_norm_nonneg (φ.evaluate_tag (P.w 1))
    have hn3 := sup_norm_nonneg (φ.evaluate_tag W)
    have h_n_ge_four : 0 ≤ ‖φ.val u⁻¹‖ ^ 2 := sq_nonneg _
    have hsum := h_step_witness φ
    have h_moment_condition : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag V) ≤ S := by linarith
    have h_one_mem_3 : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 1)) ≤ S := by linarith
    have h_tau_3 : 1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4)) ≤ S := by rw [← hW φ]; linarith
    have hiS : ‖φ.val u⁻¹‖ ^ 2 ≤ S := by linarith
    have h_u_le_pow13 : ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, ← valuation_val_mul h_u_in_r h_inv_mem_r, mul_inv_cancel₀ hu0, ring_hom_preserves_one_discriminant_height_main, norm_one, one_pow]
    have log_height_bound_4 : ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 ≤
        max C 0 * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag V) ^ M * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 1)) ^ j * (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4))) ^ r) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (log_bound_2 φ hφ)
      have complex_sign_to_zmod2 : ‖φ.val u‖ ^ 2 = (‖φ.val (P.w 0 (restrict_to_left_component b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (restrict_to_left_component b₀ 4))‖ ^ 2) ^ e := by
        rw [hu_def, valuation_val_mul (R.pow_mem (h_partial_choice 0 _).1 _) (R.pow_mem (h_partial_choice 4 _).1 _), ring_hom_preserves_pow_discriminant_height_main (h_partial_choice 0 _).1,
          ring_hom_preserves_pow_discriminant_height_main (h_partial_choice 4 _).1, norm_mul, norm_pow, norm_pow]
        ring
      rw [complex_sign_to_zmod2]
      calc (‖φ.val (P.w 0 (restrict_to_left_component b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (restrict_to_left_component b₀ 4))‖ ^ 2) ^ e
          ≤ squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 0)) ^ j * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4)) ^ e :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (valuation_norm_bound_cone_fundamental_theory _ _ φ) _)
              (pow_le_pow_left₀ (sq_nonneg _) (valuation_norm_bound_cone_fundamental_theory _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
              (pow_nonneg (hpos 0 φ).le _)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
            (one_le_pow₀ (le_add_of_nonneg_right (sup_norm_nonneg _)))
    calc ‖h φ‖ ^ 2 = ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 := by rw [mul_assoc, h_u_le_pow13, mul_one]
      _ ≤ max C 0 * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag V) ^ M * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 1)) ^ j * (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4))) ^ r) *
          ‖φ.val u⁻¹‖ ^ 2 := mul_le_mul_of_nonneg_right log_height_bound_4 h_n_ge_four
      _ ≤ max C 0 * (S ^ M * S ^ j * S ^ r) * S := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
            (pow_le_pow_left₀ hn1 h_moment_condition _) (pow_le_pow_left₀ hn2 h_one_mem_3 _) (pow_nonneg hn2 _) (pow_nonneg hS0 _))
            (pow_le_pow_left₀ (by linarith [sup_norm_nonneg (φ.evaluate_tag          (P.w 4))]) h_tau_3 _)
            (pow_nonneg (by linarith [sup_norm_nonneg (φ.evaluate_tag (P.w           4))]) _)
            (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg hS0 _))) (le_max_right _ _)) hiS h_n_ge_four
            (mul_nonneg (le_max_right _ _) (by positivity))
      _ = max C 0 * S ^ (M + j + r + 1) := by ring
  have h_eval_bound_4 : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact kernel_nonzero (funext H)
    exact ⟨φ, by_contra fun h' => hφ (house_zero_eq_zero_house_function_and_theta_polynomials φ h'), hφ⟩
  obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := finrank_eq_3.bounded_coefficient_condition h poly_growth_holomorphic h_eval_bound_4
  refine ⟨f, rational_in_zmultiples_implies_zero, fun O b hO B hB integrality_adjoint_kernel_2 l p => ?_⟩
  have hdom := hf (Fin A.N × Fin P.len × Fin (P.len + 1))
    (fun q => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))
    (h_bound_exists ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M) * (((Fintype.card (Fin P.len) : ℝ) ^ j) *
      ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r)))))
    (fun q => R.mul_mem (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (h_partial_choice 1 _).1 _) (R.pow_mem (noetherian_implies_local_constancy _) _)))
    (R.mul_mem (R.mul_mem (R.pow_mem (h_partial_choice 0 l).1 _) (R.pow_mem (h_partial_choice 4 p).1 _)) (R.pow_mem (hσ b) _))
    (fun φ hφ => ?_)
  · obtain ⟨⟨b', l', p'⟩, hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    refine ⟨l', ?_⟩
    set v := O.valuation
    have h_supported_2 : v (A.σ b) ^ (c * M) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have v_le_bound_expr : v (V b') ≤ v (V b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((h_bound_115 b').2 b))
      have heq : V b' = (A.σ b' / A.σ b) ^ c * (cone_weight_ratio A a b' / cone_weight_ratio A a b) * V b := by
        have l_pos := (h_bound_115 b).1
        have h_sigma_exists_2 : A.σ b ≠ 0 := A.ne b
        simp only [V, div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have aeval_sum_elim_eq_2 : v (W p') ≤ B := by
      rcases Fin.eq_zero_or_eq_succ p' with rfl | ⟨p'', rfl⟩
      · simpa [W] using hB
      · simpa [W] using integrality_adjoint_kernel_2 p''
    have h2 : v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (cone_weight_ratio A a b) ^ M) := by
      calc _ = v (f * (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))) := by
            simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (V b') ^ M * (v (P.w 1 l') ^ j * v (W p') ^ r) := by simp only [map_mul, map_pow]
        _ ≤ v (V b) ^ M * (v (P.w 1 l') ^ j * B ^ r) :=
            mul_le_mul' (pow_le_pow_left' v_le_bound_expr M) (mul_le_mul' le_rfl (pow_le_pow_left' aeval_sum_elim_eq_2 r))
        _ = _ := by
            simp only [V, map_mul, map_pow]
            rw [mul_pow, ← pow_mul, mul_comm c M]
            simp only [mul_comm, mul_left_comm, mul_assoc]
    calc _ = (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f)) :=
          (inv_mul_cancel_left₀ h_supported_2 _).symm
      _ ≤ (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (cone_weight_ratio A a b) ^ M)) :=
          mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ h_supported_2 _
  have hg : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
      (∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) * ((∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r) := by
    have ev : (φ.evaluate_tag fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
        fun q => φ.val (V q.1) ^ M * (φ.val (P.w 1 q.2.1) ^ j * φ.val (W q.2.2) ^ r) := by
      funext q
      simp only [complex_points_of_subalgebra.evaluate_tag]
      rw [valuation_val_mul (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (h_partial_choice 1 _).1 _) (R.pow_mem (noetherian_implies_local_constancy _) _)),
        valuation_val_mul (R.pow_mem (h_partial_choice 1 _).1 _) (R.pow_mem (noetherian_implies_local_constancy _) _), ring_hom_preserves_pow_discriminant_height_main (hS q.1).1, ring_hom_preserves_pow_discriminant_height_main (h_partial_choice 1 _).1,
        ring_hom_preserves_pow_discriminant_height_main (noetherian_implies_local_constancy _)]
    rw [ev, triple_product_summation (fun b => φ.val (V b) ^ M) (fun l => φ.val (P.w 1 l) ^ j) (fun p => φ.val (W p) ^ r)]
    simp only [squared_norm_sum_main_multivariable_approximation, norm_pow]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hV1 := sum_pow_le_card_pow_sum_pow (fun b : Fin A.N => ‖φ.val (V b)‖ ^ 2) (fun _ => sq_nonneg _) M
  have implies_sum_bounds := sum_pow_le_card_pow_sum_pow (fun l : Fin P.len => ‖φ.val (P.w 1 l)‖ ^ 2) (fun _ => sq_nonneg _) j
  have h_w_prime_times_w := sum_pow_le_card_pow_sum_pow (fun p : Fin (P.len + 1) => ‖φ.val (W p)‖ ^ 2) (fun _ => sq_nonneg _) r
  have eval_at_point_derivation_wronskian_galois_invariance : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag V) = ∑ b, ‖φ.val (V b)‖ ^ 2 := rfl
  have e1 : squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 1)) = ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := rfl
  have h_finset_exists : 1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4)) = ∑ p, ‖φ.val (W p)‖ ^ 2 := (hW φ).symm
  have h_alg_indep_apply : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  have hs : ‖h φ * φ.val (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))‖ ^ 2 =
      ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M)) := by
    rw [valuation_val_mul (R.mul_mem (R.pow_mem (h_partial_choice 0 l).1 _) (R.pow_mem (h_partial_choice 4 p).1 _)) (R.pow_mem (hσ b) _),
      valuation_val_mul (R.pow_mem (h_partial_choice 0 l).1 _) (R.pow_mem (h_partial_choice 4 p).1 _), ring_hom_preserves_pow_discriminant_height_main (h_partial_choice 0 l).1, ring_hom_preserves_pow_discriminant_height_main (h_partial_choice 4 p).1,
      ring_hom_preserves_pow_discriminant_height_main (hσ b)]
    simp only [norm_mul, norm_pow]
    ring
  rw [hs, hg]
  have quadratic_form_real_part_nonnegativity := (hpos 0 φ).le
  have h_n_ge_four := (hpos 4 φ).le
  calc ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M))
      ≤ ‖h φ‖ ^ 2 * (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 0)) ^ j * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4)) ^ e * (h_bound_exists * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ))) ^ (c * M)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (sq_nonneg _) (valuation_norm_bound_cone_fundamental_theory _ _ φ) _)
          (pow_le_pow_left₀ (sq_nonneg _) (valuation_norm_bound_cone_fundamental_theory _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg quadratic_form_real_part_nonnegativity _)) (pow_le_pow_left₀ (sq_nonneg _) (h_bound_47 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (mul_nonneg (pow_nonneg quadratic_form_real_part_nonnegativity _) (pow_nonneg h_n_ge_four _))) h_alg_indep_apply
    _ = h_bound_exists ^ (c * M) * (‖h φ‖ ^ 2 *
          (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 0)) ^ j * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4)) ^ e * (1 + squared_norm_sum_main_multivariable_approximation (U.p φ)) ^ (c * M))) := by
        rw [mul_pow]; ring
    _ ≤ h_bound_exists ^ (c * M) * (max C 0 *
          (squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag V) ^ M * squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 1)) ^ j * (1 + squared_norm_sum_main_multivariable_approximation (φ.evaluate_tag (P.w 4))) ^ r)) :=
        mul_le_mul_of_nonneg_left (log_bound_2 φ hφ) (pow_nonneg bound_witness _)
    _ ≤ h_bound_exists ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M * ∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) *
          ((Fintype.card (Fin P.len) : ℝ) ^ j * ∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) *
          ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r))) := by
        rw [eval_at_point_derivation_wronskian_galois_invariance, e1, h_finset_exists]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) (pow_nonneg bound_witness _)
        have hA : 0 ≤ ∑ b, ‖φ.val (V b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB' : 0 ≤ ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hC' : 0 ≤ ∑ p, ‖φ.val (W p)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul (mul_le_mul hV1 implies_sum_bounds (pow_nonneg hB' _) (le_trans (pow_nonneg hA _) hV1)) h_w_prime_times_w
          (pow_nonneg hC' _) (mul_nonneg (le_trans (pow_nonneg hA _) hV1) (le_trans (pow_nonneg hB' _) implies_sum_bounds))
    _ = _ := by ring

end bounded_height_framework.height_bound_conjectures_2.Cone
