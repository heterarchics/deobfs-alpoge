import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section

namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma eval_homogeneous_scalar_mul_gaussian_theta_transformations {σ : Type} {n : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) P = t ^ n * eval x P := by
  classical
  simp only [eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hP.degree_eq_sum_deg_support hd]
  ring

private lemma homogeneous_component_vanishes_on_cone {σ : Type} (C : Set (σ → ℂ))
    (hC : ∀ x ∈ C, ∀ t : ℂ, t ≠ 0 → t • x ∈ C) {P : MvPolynomial σ ℂ}
    (hP : ∀ x ∈ C, eval x P = 0) (k : ℕ) : ∀ x ∈ C, eval x (homogeneousComponent k P) = 0 := by
  classical
  intro x hx
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i P)) * Polynomial.X ^ i
  have hp : ∀ t : ℂ, p.eval t = eval (t • x) P := by
    intro t
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum,
      eval_homogeneous_scalar_mul_gaussian_theta_transformations (homogeneousComponent_isHomogeneous _ _), mul_comm]
  have house_zero_eq_zero_house_function_and_theta_polynomials : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := ({0} : Set ℂ)ᶜ) ?_ (Set.finite_singleton 0).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hp, hP _ (hC x hx t ht)]
  by_cases hk : k ≤ P.totalDegree
  · have h := congrArg (fun q => q.coeff k) house_zero_eq_zero_house_function_and_theta_polynomials
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at h
    simpa [Nat.lt_succ_of_le hk] using h
  · rw [homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private lemma homogeneous_poly_dehomogenize {n k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P.IsHomogeneous k) (h0 : P ≠ 0) :
    ∃ S : MvPolynomial (Fin n) ℂ, S ≠ 0 ∧
      ∀ y : Fin n → ℂ, eval y S = eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P := by
  have eval_diophantine_fn : ∀ (Q : MvPolynomial (Fin (n + 1)) ℂ) (y : Fin n → ℂ),
      eval y (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) Q) =
        eval (Fin.cons 1 y : Fin (n + 1) → ℂ) Q := by
    intro Q y
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, aeval_X, eval_X]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have aeval_homogeneous_scaling_independence_valuation := eval_diophantine_fn P
  refine ⟨_, fun hS => h0 ?_, aeval_homogeneous_scaling_independence_valuation⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ y : Fin n → ℂ, eval (Fin.cons 1 y : Fin (n + 1) → ℂ) P = 0 := fun y => by
    rw [← aeval_homogeneous_scaling_independence_valuation, hS, map_zero]
  have norm_map_le_2 : X 0 * P = 0 := by
    apply MvPolynomial.funext
    intro z
    by_cases hz : z 0 = 0
    · simp [hz]
    · have hzs : z = z 0 • (Fin.cons 1 (fun i => z i.succ / z 0) : Fin (n + 1) → ℂ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [mul_div_cancel₀ _ hz]
      rw [map_mul, map_zero, hzs, eval_homogeneous_scalar_mul_gaussian_theta_transformations hP, cubic_diophantine_bound_for_helper_fn, mul_zero, mul_zero]
  rcases mul_eq_zero.mp norm_map_le_2 with h | h
  · exact absurd h (X_ne_zero _)
  · exact h

private lemma polynomial_divisibility_lift {n : ℕ} {R : MvPolynomial (Fin n) ℂ} (h0 : R ≠ 0) :
    ∃ H : MvPolynomial (Fin (n + 1)) ℂ, H ≠ 0 ∧ ∀ z : Fin (n + 1) → ℂ,
      (z 0 ≠ 0 → eval (fun i => z i.succ / z 0) R = 0) → eval z H = 0 := by
  classical
  set D := R.totalDegree
  let H₀ : MvPolynomial (Fin (n + 1)) ℂ := ∑ k ∈ Finset.range (D + 1),
    X 0 ^ (D - k) * rename Fin.succ (homogeneousComponent k R)
  have aeval_homogeneous_scaling_independence_valuation : ∀ z : Fin (n + 1) → ℂ, z 0 ≠ 0 →
      eval z H₀ = z 0 ^ D * eval (fun i => z i.succ / z 0) R := by
    intro z hz
    have hz' : z ∘ Fin.succ = z 0 • (fun i => z i.succ / z 0) := by
      funext i
      simp [mul_div_cancel₀ _ hz]
    conv_rhs => rw [← sum_homogeneousComponent R]
    simp only [H₀, map_sum, map_mul, map_pow, eval_X, eval_rename, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hz', eval_homogeneous_scalar_mul_gaussian_theta_transformations (homogeneousComponent_isHomogeneous k R), ← mul_assoc,
      ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  refine ⟨X 0 * H₀, fun h => h0 ?_, fun z hz => ?_⟩
  · have hH : H₀ = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 (X_ne_zero _)
      · exact h1
    apply MvPolynomial.funext
    intro y
    have h1 := aeval_homogeneous_scaling_independence_valuation (Fin.cons 1 y) (by simp)
    rw [hH, map_zero] at h1
    simpa using h1.symm
  · by_cases h : z 0 = 0
    · simp [h]
    · rw [map_mul, aeval_homogeneous_scaling_independence_valuation z h, hz h]
      simp

variable {g M : ℕ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))}

private lemma action_preserves_set_membership (hL2 : inductive_hypothesis) (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one γ.1 τ ∈ symm_implies g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma subset_of_matrix_quadratic_form_bounds (hL2 : inductive_hypothesis) (Γ : Subgroup (multiplicative_submultiplicative g)) (X : Set (valuation_ring_structure g)) :
    X ⊆ orbit_action Γ X := by
  intro x hx
  refine ⟨1, Γ.one_mem, x, hx, ?_⟩
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have house_one_le_one_house_function_and_theta_polynomials : int_to_rat_matrix ((1 : multiplicative_submultiplicative g) : real_matrix g ℤ) = 1 := by
    simp [int_to_rat_matrix]
  rw [h1, house_one_le_one_house_function_and_theta_polynomials, (h3 x).1]

private lemma vanishing_on_saturation (hA2 : index_type_option) (hL : filtration_pair g M 𝒯) {X : Set (valuation_ring_structure g)} (hX : X ⊆ symm_implies g)
    {f : valuation_ring_structure g → ℂ} (hf : f ∈ unrestricted_homogeneous_eval_set M) (h : ∀ x ∈ X, f x = 0) :
    ∀ x ∈ orbit_action (stab_u g M) X, f x = 0 := by
  rintro x ⟨γ, hγ, τ', hτ', rfl⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, -, hs⟩ := ((hA2 g M 𝒯 hL).1 γ).1 hγ τ' (hX hτ')
  have h' : eval (rational_theta_series M τ') P = 0 := h τ' hτ'
  change eval (rational_theta_series M (H_det_one γ.1 τ')) P = 0
  rw [hs, eval_homogeneous_scalar_mul_gaussian_theta_transformations hP, h', mul_zero]

private lemma prime_ideal_on_nilpotent_locus (hA2 : index_type_option) (coeff_map_2 : coeff_map_ideal_image) (homogeneous_ideal_mem : rational_or_closure_prop) (h_chart_smooth_injective : non_splitting_chain) (hL : filtration_pair g M 𝒯)
    {𝔩 : Lie g} {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ) :
    ∀ f ∈ unrestricted_homogeneous_eval_set M, ∀ f' ∈ unrestricted_homogeneous_eval_set M, (∀ x ∈ shifted_set 𝔩 τ, f x * f' x = 0) →
      (∀ x ∈ shifted_set 𝔩 τ, f x = 0) ∨ ∀ x ∈ shifted_set 𝔩 τ, f' x = 0 := by
  intro f hf f' hf' H_product_rule
  obtain ⟨D, Φ, hΦ⟩ := coeff_map_2 g 𝔩 τ hN
  have hws : shifted_set 𝔩 τ ⊆ symm_implies g := fun x hx => hx.1
  have z_sub_x_ne_zero := (h_chart_smooth_injective g M 𝒯 hL (shifted_set 𝔩 τ) τ (ex_mem_degree_sum 𝔩 τ) D Φ hws hΦ).1
  have hdiff : ∀ f ∈ unrestricted_homogeneous_eval_set M, DifferentiableOn ℂ (fun w => f (Φ w)) D := by
    rintro f ⟨k, P, hP, -, rfl⟩
    exact z_sub_x_ne_zero _ ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 k P hP).c_prime_is_valid
  have hmem : ∀ w ∈ D, Φ w ∈ shifted_set 𝔩 τ := fun w hw => hΦ.mapped_sub ▸ Set.mem_image_of_mem Φ hw
  have cubic_diophantine_bound_for_helper_fn : ∀ (h : valuation_ring_structure g → ℂ), (∀ w ∈ D, h (Φ w) = 0) → ∀ x ∈ shifted_set 𝔩 τ, h x = 0 := by
    intro h hD x hx
    rw [← hΦ.mapped_sub] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hD w hw
  rcases (homogeneous_ideal_mem (ex_mem_degree_sum 𝔩 τ) D (fun w => f (Φ w)) hΦ.op hΦ.conv (hdiff f hf)).2 (fun w => f' (Φ w))
      (hdiff f' hf') (fun w hw => H_product_rule _ (hmem w hw)) with h | h
  · exact Or.inl (cubic_diophantine_bound_for_helper_fn f h)
  · exact Or.inr (cubic_diophantine_bound_for_helper_fn f' h)

private lemma irreducible_component_property (hL2 : inductive_hypothesis) (hA2 : index_type_option) (h_intro_117 : master_hypothesis) (hL : filtration_pair g M 𝒯) {𝔩 : Lie g}
    {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ) : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) (orbit_action (stab_u g M) (shifted_set 𝔩 τ)) := by
  have hws : shifted_set 𝔩 τ ⊆ symm_implies g := fun x hx => hx.1
  have hL' := hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL'
  refine ⟨{f | f ∈ unrestricted_homogeneous_eval_set M ∧ ∀ x ∈ shifted_set 𝔩 τ, f x = 0}, fun f hf => hf.1, ?_⟩
  ext x
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨action_preserves_set_membership hL2 γ (hws hτ'),
      fun f hf => vanishing_on_saturation hA2 hL hws hf.1 hf.2 _ ⟨γ, hγ, τ', hτ', rfl⟩⟩
  · rintro ⟨hx, hxf⟩
    have hC := h_intro_117 g M 𝒯 hL 𝔩 τ hN Empty (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    simp only at hC
    set A := span_set (Sum.elim (fun _ => 1) (fun e : Empty => e.elim))
      (Sum.elim (fun i τ => rational_theta_series M τ i) (fun e : Empty => e.elim)) (shifted_set 𝔩 τ)
    have hAs : ∀ z ∈ A, ∀ t : ℂ, t ≠ 0 → t • z ∈ A := by
      rintro z ⟨s, hs, τ', hτ', hz⟩ t ht
      refine ⟨t * s, mul_ne_zero ht hs, τ', hτ', fun i => ?_⟩
      cases i with
      | inl i => simp only [Pi.smul_apply, hz, smul_eq_mul, Sum.elim_inl, pow_one]; ring
      | inr e => exact e.elim
    let y : extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ Empty → ℂ := Sum.elim (rational_theta_series M x) (fun e => e.elim)
    have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
      rw [mem_zeroLocus_iff]
      intro R hR
      rw [mem_vanishingIdeal_iff] at hR
      have hcomp : ∀ k, eval y (homogeneousComponent k R) = 0 := by
        intro k
        set P : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ :=
          rename (Sum.elim id (fun e : Empty => e.elim)) (homogeneousComponent k R) with hP
        have h_nonvanishing_9 : P.IsHomogeneous k := (homogeneousComponent_isHomogeneous k R).rename_isHomogeneous
        have h_decomp_15 : ∀ z : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ,
            eval z P = eval (Sum.elim z (fun e : Empty => e.elim)) (homogeneousComponent k R) := by
          intro z
          rw [hP, eval_rename]
          have hz : z ∘ Sum.elim id (fun e : Empty => e.elim) = Sum.elim z (fun e : Empty => e.elim) := by
            funext i
            cases i with
            | inl i => rfl
            | inr e => exact e.elim
          rw [hz]
        have hf : (fun τ => eval (rational_theta_series M τ) P) ∈ unrestricted_homogeneous_eval_set M := ⟨k, P, h_nonvanishing_9, fun _ => Set.mem_univ _, rfl⟩
        have h_homogeneous_in_set : ∀ x' ∈ shifted_set 𝔩 τ, eval (rational_theta_series M x') P = 0 := by
          intro x' hx'
          rw [h_decomp_15]
          refine homogeneous_component_vanishes_on_cone A hAs (fun z hz => ?_) k _ ⟨1, one_ne_zero, x', hx', fun i => ?_⟩
          · exact hR z hz
          · cases i with
            | inl i => simp
            | inr e => exact e.elim
        have h := hxf _ ⟨hf, h_homogeneous_in_set⟩
        rw [h_decomp_15] at h
        exact h
      show eval y R = 0
      rw [← sum_homogeneousComponent R, map_sum]
      exact Finset.sum_eq_zero fun k _ => hcomp k
    obtain ⟨T, hT, type_nonempty⟩ := hB.chi_extended x hx
    obtain ⟨s, hs, τ', hτ', hyx⟩ := hC y hy ⟨T, hT, by simpa [y] using type_nonempty⟩
    have embed_extended_into_augmented : sieve_parameter_conditions (rational_theta_series M τ') (rational_theta_series M x) := ⟨s, hs, funext fun i => by simpa [y] using hyx (.inl i)⟩
    obtain ⟨γ, hγ, h_sep_property⟩ := hB.sep τ' (hws hτ') x hx embed_extended_into_augmented
    exact ⟨γ, hγ, τ', hτ', h_sep_property⟩

private lemma nonzero_eval_of_lie_element (hL2 : inductive_hypothesis) (galois_gl_finite_fiber_4 : galois_gl_finite_fiber) (hA2 : index_type_option) (coeff_map_2 : coeff_map_ideal_image) (homogeneous_ideal_mem : rational_or_closure_prop) (h_chart_smooth_injective : non_splitting_chain)
    (h_intro_117 : master_hypothesis) (hL : filtration_pair g M 𝒯) {𝔩 : Lie g} {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ) :
    is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) (orbit_action (stab_u g M) (shifted_set 𝔩 τ)) := by
  have hws : shifted_set 𝔩 τ ⊆ symm_implies g := fun x hx => hx.1
  have hsub := subset_of_matrix_quadratic_form_bounds hL2 (stab_u g M) (shifted_set 𝔩 τ)
  have h_height_bound_33 : ∀ x ∈ orbit_action (stab_u g M) (shifted_set 𝔩 τ), x ∈ symm_implies g := by
    rintro x ⟨γ, -, τ', hτ', rfl⟩
    exact action_preserves_set_membership hL2 γ (hws hτ')
  refine ⟨irreducible_component_property hL2 hA2 h_intro_117 hL hN, ⟨τ, hsub (galois_gl_finite_fiber_4 g 𝔩 τ hN).1⟩, ?_⟩
  rintro Y Z ⟨existence_uniqueness_of_solutions, hTY, rfl⟩ ⟨measure_satisfies_change_of_vars, h_torus, rfl⟩ map_eq_target
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨x₁, hx₁, h_x1_prop⟩, ⟨x₂, hx₂, hx₂'⟩⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at h_x1_prop hx₂'
  obtain ⟨f, h_witness_108, hf₁⟩ := h_x1_prop (h_height_bound_33 x₁ hx₁)
  obtain ⟨f', h_linear_indep, hf₂⟩ := hx₂' (h_height_bound_33 x₂ hx₂)
  have H_product_rule : ∀ x ∈ shifted_set 𝔩 τ, f x * f' x = 0 := by
    intro x hx
    rcases map_eq_target (hsub hx) with h | h
    · rw [h.2 f h_witness_108, zero_mul]
    · rw [h.2 f' h_linear_indep, mul_zero]
  rcases prime_ideal_on_nilpotent_locus hA2 coeff_map_2 homogeneous_ideal_mem h_chart_smooth_injective hL hN f (hTY h_witness_108) f' (h_torus h_linear_indep) H_product_rule with h | h
  · exact hf₁ (vanishing_on_saturation hA2 hL hws (hTY h_witness_108) h x₁ hx₁)
  · exact hf₂ (vanishing_on_saturation hA2 hL hws (h_torus h_linear_indep) h x₂ hx₂)

private lemma not_all_coefficients_vanish (hA2 : index_type_option) (h_indep_3 : holomorphic_approximation) (hL : filtration_pair g M 𝒯) {𝔩 : Lie g} {τ : valuation_ring_structure g}
    (hN : compatible_tau_lie 𝔩 τ) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (j : Fin (ex_mem_degree_sum 𝔩 τ + 1) → extended_index_type_sieve_bilinear_intersection_axioms g M) :
    ¬ F.faithful_variable_substitution (F.regular_add_scalar (rational_theta_series M) c₀ (orbit_action (stab_u g M) (shifted_set 𝔩 τ))) j := by
  intro hind
  have hA := hA2 g M 𝒯 hL
  have group_convolution_form : ∀ i : extended_index_type_sieve_bilinear_intersection_axioms g M, bounded_homogeneous_function_structure M 1 (fun x => rational_theta_series M x i) := by
    intro i
    have h := hA.2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)
    simpa using h
  obtain ⟨-, hrel⟩ := h_indep_3 g M 𝒯 hL 𝔩 τ hN (extended_index_type_sieve_bilinear_intersection_axioms g M) (fun _ => 1) (fun i x => rational_theta_series M x i) group_convolution_form
  let q : Fin (ex_mem_degree_sum 𝔩 τ + 1 + 1) → MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ := Fin.cons (X c₀) (fun i => X (j i))
  obtain ⟨R, r_nonneg, hR⟩ := hrel q
  let C' : Set (Fin (ex_mem_degree_sum 𝔩 τ + 1 + 1) → ℂ) :=
    (fun x i => eval x (q i)) '' span_set (fun _ : extended_index_type_sieve_bilinear_intersection_axioms g M => 1) (fun i x => rational_theta_series M x i) (shifted_set 𝔩 τ)
  have hq : ∀ (t : ℂ) (x : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ) i, eval (t • x) (q i) = t * eval x (q i) := by
    intro t x i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [q]
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ y ∈ C', ∀ t : ℂ, t ≠ 0 → t • y ∈ C' := by
    rintro _ ⟨x, ⟨s, hs, x', hx', hx⟩, rfl⟩ t ht
    refine ⟨t • x, ⟨t * s, mul_ne_zero ht hs, x', hx', fun i => ?_⟩, ?_⟩
    · simp [hx i, mul_assoc]
    · funext i
      simp [hq]
  have main_result_ref : ∀ y ∈ C', eval y R = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (mem_vanishingIdeal_iff.1 hR) x hx
    rw [comp_aeval_apply] at h
    simpa using h
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k R ≠ 0 := by
    by_contra h
    push Not at h
    apply r_nonneg
    rw [← sum_homogeneousComponent R]
    simp [h]
  obtain ⟨S, hS0, hS⟩ := homogeneous_poly_dehomogenize (homogeneousComponent_isHomogeneous k R) hk
  apply hS0
  apply hind S
  rw [F.regular_add_scalar, mem_vanishingIdeal_iff]
  rintro _ ⟨x, ⟨h_x_ne_zero, hx0⟩, rfl⟩
  rw [aeval_eq_eval, eval_rename, hS]
  apply homogeneous_component_vanishes_on_cone C' aeval_scaling_homogeneous_norm_and_integral_dependence main_result_ref k
  refine ⟨(rational_theta_series M x c₀)⁻¹ • rational_theta_series M x, ?_, ?_⟩
  · obtain ⟨γ, hγ, x', hx', rfl⟩ := h_x_ne_zero
    obtain ⟨s, hs, hs'⟩ := (hA.1 γ).1 hγ x' hx'.1
    refine ⟨(rational_theta_series M (H_det_one γ.1 x') c₀)⁻¹ * s, mul_ne_zero (inv_ne_zero hx0) hs, x', hx', fun i => ?_⟩
    simp [hs', mul_assoc]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [q, hx0]
    · simp [q, F.ratio_in_field, div_eq_inv_mul]

private lemma exists_nonvanishing_coefficient (hL2 : inductive_hypothesis) (hA2 : index_type_option) (coeff_map_2 : coeff_map_ideal_image) (h_chart_smooth_injective : non_splitting_chain) (formal_implicit_fn_hyp : formal_implicit_function)
    (hL : filtration_pair g M 𝒯) {𝔩 : Lie g} {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ) :
    ∃ (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (j : Fin (ex_mem_degree_sum 𝔩 τ) → extended_index_type_sieve_bilinear_intersection_axioms g M),
      (∃ x ∈ orbit_action (stab_u g M) (shifted_set 𝔩 τ), rational_theta_series M x c₀ ≠ 0) ∧
        F.faithful_variable_substitution (F.regular_add_scalar (rational_theta_series M) c₀ (orbit_action (stab_u g M) (shifted_set 𝔩 τ))) j := by
  obtain ⟨D, Φ, hch⟩ := coeff_map_2 g 𝔩 τ hN
  obtain ⟨non_splitting_chain_2, h_pred_trace_3⟩ := h_chart_smooth_injective g M 𝒯 hL (shifted_set 𝔩 τ) τ (ex_mem_degree_sum 𝔩 τ) D Φ (fun x hx => hx.1) hch
  have hsub : shifted_set 𝔩 τ ⊆ orbit_action (stab_u g M) (shifted_set 𝔩 τ) := subset_of_matrix_quadratic_form_bounds hL2 (stab_u g M) (shifted_set 𝔩 τ)
  obtain ⟨r, hr, ball_in_set⟩ := Metric.isOpen_iff.1 hch.op 0 hch.zero
  have htail : ∀ w ∈ Metric.ball (0 : Fin (ex_mem_degree_sum 𝔩 τ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply ball_in_set
    rw [mem_ball_zero_iff] at hw ⊢
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
      fun i => norm_le_pi_norm w i.succ) hw
  have hmem : ∀ w ∈ Metric.ball (0 : Fin (ex_mem_degree_sum 𝔩 τ + 1) → ℂ) r, Φ (Fin.tail w) ∈ shifted_set 𝔩 τ := fun w hw =>
    hch.mapped_sub ▸ Set.mem_image_of_mem Φ (htail w hw)
  have theta_diff_on : ∀ i : extended_index_type_sieve_bilinear_intersection_axioms g M, DifferentiableOn ℂ (fun v => rational_theta_series M (Φ v) i) D := by
    intro i
    have h := ((hA2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X i) (isHomogeneous_X ℂ i)).c_prime_is_valid
    have h' : differentiable_on_matrix_subset (fun τ' : valuation_ring_structure g => rational_theta_series M τ' i) := by simpa only [eval_X] using h
    exact non_splitting_chain_2 _ h'
  have tail_differentiable : Differentiable ℂ (fun w : Fin (ex_mem_degree_sum 𝔩 τ + 1) → ℂ => Fin.tail w) :=
    differentiable_pi.2 fun i => differentiable_apply i.succ
  have hdiff : DifferentiableOn ℂ
      (fun w : Fin (ex_mem_degree_sum 𝔩 τ + 1) → ℂ => (1 + w 0) • rational_theta_series M (Φ (Fin.tail w))) (Metric.ball 0 r) := by
    refine differentiableOn_pi.2 fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    refine DifferentiableOn.mul ((differentiable_apply 0).const_add 1).differentiableOn ?_
    exact (theta_diff_on i).comp tail_differentiable.differentiableOn htail
  obtain ⟨j, hj⟩ := formal_implicit_fn_hyp (ex_mem_degree_sum 𝔩 τ + 1) (extended_index_type_sieve_bilinear_intersection_axioms g M) _ r hr hdiff (h_pred_trace_3 1 one_ne_zero)
  refine ⟨j 0, fun i => j i.succ, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine X_ne_zero (R := ℂ) (0 : Fin (ex_mem_degree_sum 𝔩 τ + 1)) (hj _ fun w hw => ?_)
    simp only [eval_X, Pi.smul_apply, smul_eq_mul]
    rw [h _ (hsub (hmem w hw)), mul_zero]
  · intro R hR
    by_contra h0
    obtain ⟨H, h_alg_indep_apply, hH⟩ := polynomial_divisibility_lift h0
    refine h_alg_indep_apply (hj H fun w hw => hH _ fun hz => ?_)
    simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
    have hw0 : 1 + w 0 ≠ 0 := left_ne_zero_of_mul hz
    have hx0 : rational_theta_series M (Φ (Fin.tail w)) (j 0) ≠ 0 := right_ne_zero_of_mul hz
    have ratio_le_sum_cross := (MvPolynomial.mem_vanishingIdeal_iff.1 hR) _
      ⟨Φ (Fin.tail w), ⟨hsub (hmem w hw), hx0⟩, rfl⟩
    have hv' : eval (F.ratio_in_field (rational_theta_series M) (j 0) (Φ (Fin.tail w)) ∘ fun i => j i.succ) R = 0 := by
      rw [← eval_rename]
      exact ratio_le_sum_cross
    refine Eq.trans (congrArg (fun y => eval y R) (funext fun i => ?_)) hv'
    simp only [Function.comp_apply, F.ratio_in_field]
    exact mul_div_mul_left _ _ hw0

private lemma dimension_equals_expected (hL2 : inductive_hypothesis) (galois_gl_finite_fiber_4 : galois_gl_finite_fiber) (hA2 : index_type_option) (coeff_map_2 : coeff_map_ideal_image) (homogeneous_ideal_mem : rational_or_closure_prop) (h_indep_3 : holomorphic_approximation)
    (h_chart_smooth_injective : non_splitting_chain) (formal_implicit_fn_hyp : formal_implicit_function) (h_intro_117 : master_hypothesis) (exists_reduction_family_2 : exists_reduction_family) (hK1 : F.threshold_at_least_one_diophantine_approximation) (hK2 : F.subharmonic_constancy) (k_div_r_nonneg : F.dimension_equals_height)
    (hL : filtration_pair g M 𝒯) {𝔩 : Lie g} {τ : valuation_ring_structure g} (hN : compatible_tau_lie 𝔩 τ) :
    dim (unrestricted_homogeneous_eval_set M) (orbit_action (stab_u g M) (shifted_set 𝔩 τ)) = ex_mem_degree_sum 𝔩 τ := by
  have hsub := nonzero_eval_of_lie_element hL2 galois_gl_finite_fiber_4 hA2 coeff_map_2 homogeneous_ideal_mem h_chart_smooth_injective h_intro_117 hL hN
  have h_support_subset_2 : F.is_irreducible_component_irreducible_component_dimension_3 (symm_implies g) (F.G_composition (rational_theta_series M)) (orbit_action (stab_u g M) (shifted_set 𝔩 τ)) := hsub
  have infimum_related_value := exists_reduction_family_2 g M 𝒯 hL
  obtain ⟨c₀, j, hx, hind⟩ := exists_nonvanishing_coefficient hL2 hA2 coeff_map_2 h_chart_smooth_injective formal_implicit_fn_hyp hL hN
  have hdim := (k_div_r_nonneg (valuation_ring_structure g) (extended_index_type_sieve_bilinear_intersection_axioms g M) (symm_implies g) (rational_theta_series M) 𝒯 infimum_related_value).2 _ c₀ h_support_subset_2 hx
  have hprime := (((hK2 (valuation_ring_structure g) (extended_index_type_sieve_bilinear_intersection_axioms g M) (symm_implies g) (rational_theta_series M) 𝒯 infimum_related_value).2 c₀).1 _ h_support_subset_2 hx).1
  have hrank := (hK1 (extended_index_type_sieve_bilinear_intersection_axioms g M) _ hprime).1
  change F.dim (symm_implies g) (F.G_composition (rational_theta_series M)) _ = _
  rw [hdim]
  refine le_antisymm ?_ ((hrank _).2 ⟨j, hind⟩)
  by_contra hlt
  obtain ⟨j', hj'⟩ := (hrank (ex_mem_degree_sum 𝔩 τ + 1)).1 (Nat.succ_le_of_lt (not_le.1 hlt))
  exact not_all_coefficients_vanish hA2 h_indep_3 hL hN c₀ j' hj'

end matrix_quadratic_form_bounds

theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_result_2_2 : matrix_quadratic_form_bounds.inductive_hypothesis → matrix_quadratic_form_bounds.galois_gl_finite_fiber → matrix_quadratic_form_bounds.index_type_option → matrix_quadratic_form_bounds.coeff_map_ideal_image → matrix_quadratic_form_bounds.rational_or_closure_prop → matrix_quadratic_form_bounds.holomorphic_approximation → matrix_quadratic_form_bounds.non_splitting_chain → matrix_quadratic_form_bounds.formal_implicit_function → matrix_quadratic_form_bounds.master_hypothesis → matrix_quadratic_form_bounds.exists_reduction_family → matrix_quadratic_form_bounds.F.threshold_at_least_one_diophantine_approximation → matrix_quadratic_form_bounds.F.subharmonic_constancy → matrix_quadratic_form_bounds.F.dimension_equals_height → matrix_quadratic_form_bounds.primality_on_support := by
  intro hL2 galois_gl_finite_fiber_4 hA2 coeff_map_2 homogeneous_ideal_mem h_indep_3 h_chart_smooth_injective formal_implicit_fn_hyp h_intro_117 exists_reduction_family_2 hK1 hK2 k_div_r_nonneg g M 𝒯 hL
  exact ⟨fun 𝔩 τ hN => ⟨matrix_quadratic_form_bounds.nonzero_eval_of_lie_element hL2 galois_gl_finite_fiber_4 hA2 coeff_map_2 homogeneous_ideal_mem h_chart_smooth_injective h_intro_117 hL hN,
      matrix_quadratic_form_bounds.dimension_equals_expected hL2 galois_gl_finite_fiber_4 hA2 coeff_map_2 homogeneous_ideal_mem h_indep_3 h_chart_smooth_injective formal_implicit_fn_hyp h_intro_117 exists_reduction_family_2 hK1 hK2 k_div_r_nonneg hL hN⟩,
    fun 𝔩 τ hN => matrix_quadratic_form_bounds.prime_ideal_on_nilpotent_locus hA2 coeff_map_2 homogeneous_ideal_mem h_chart_smooth_injective hL hN⟩
