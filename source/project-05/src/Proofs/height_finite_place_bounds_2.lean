module
public import Proofs.nonarchimedean_jacobian_bound
public import Proofs.height_finite_place_bounds
public import Proofs.schmidt_bunnell_bound
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schmidt_bunnell_jacobian
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding derivations_and_power_series_independence derivations_and_power_series_independence.schmidt_bunnell_jacobian

private theorem finite_places_max_one_finite_support {F : Type} [Field F] [NumberField F] (θ : F) :
    (Function.mulSupport fun w : FinitePlace F => max 1 (w θ)).Finite := by
  by_cases h0 : θ = 0
  · simp [h0]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, max_self])

private theorem one_le_product_power_lower_bound (r g n : ℕ) (t : ℝ) :
    1 ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 t ^ g) ^ n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by have := r.cast_nonneg (α := ℝ); linarith) (one_le_pow₀ one_le_two))
    (one_le_pow₀ (le_max_left _ _)))

private theorem sum_log_places_upper_bound {F : Type} [Field F] [NumberField F] {r g n m : ℕ} (hr : r + 1 ≤ m)
    (hn : n ≤ m) (hg : g ≤ m) (θ : F) :
    ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) +
      ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) ≤
      2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ θ) := by
  have h_poly_coeff_nonneg : (0 : ℝ) < r + 1 := by positivity
  have hB0 : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  have hc0 : 0 ≤ Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 := by
    have h1 : 0 ≤ Real.log ((r : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have preservation : Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 ≤ 2 * m := by
    have h1 := Real.log_le_sub_one_of_pos h_poly_coeff_nonneg
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h3 : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
    have h4 : (g : ℝ) ≤ m := by exact_mod_cast hg
    have h5 : (0 : ℝ) ≤ g := g.cast_nonneg
    nlinarith
  have height_log_bound_2 : ∀ w : InfinitePlace F,
      Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
        n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) + (n * g) * Real.posLog (w θ) := by
    intro w
    have hw0 : 0 ≤ w θ := by rw [InfinitePlace.coe_apply]; exact w.1.nonneg θ
    have h1 : (0 : ℝ) < max 1 (w θ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [Real.log_pow, Real.log_mul (mul_pos h_poly_coeff_nonneg hB0).ne' (pow_pos h1 g).ne',
      Real.log_mul h_poly_coeff_nonneg.ne' hB0.ne', Real.log_pow, Real.log_pow,
      ← Real.posLog_eq_log_max_one hw0]
    push_cast
    ring
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
      n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) * finrank ℚ F +
        (n * g) * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) := by
    simp_rw [height_log_bound_2]
    rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsupp : Function.HasFiniteSupport fun w : FinitePlace F => Real.posLog (w θ) := by
    refine (finite_places_max_one_finite_support θ).subset fun w hw => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    exact hw (by rw [Real.posLog_eq_log_max_one hw0, h, Real.log_one])
  have hB : ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) =
      ((g * n : ℕ) : ℝ) * ∑ᶠ w : FinitePlace F, Real.posLog (w θ) := by
    rw [mul_finsum' _ _ hsupp]
    refine finsum_congr fun w => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    rw [Real.log_pow, ← Real.posLog_eq_log_max_one hw0]
  have hH := NumberField.logHeight₁_eq θ
  have hA1 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hB1 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w θ) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hg' : (g : ℝ) ≤ m := by exact_mod_cast hg
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  have hg0 : (0 : ℝ) ≤ g := g.cast_nonneg
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hconst : (n : ℝ) * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) ≤ 2 * (m + 1) ^ 2 := by
    nlinarith
  have hng : (n : ℝ) * g ≤ 2 * (m + 1) ^ 2 := by nlinarith
  have hconst' := mul_le_mul_of_nonneg_right hconst moller_character_formula
  have h_mul_le_3 := mul_le_mul_of_nonneg_right hng (add_nonneg hA1 hB1)
  rw [hA, hB, hH]
  push_cast
  nlinarith

theorem schmidt_bunnell_main_bound {G : ℕ → ℕ} (h_extra_hypothesis_4 : auxiliary_height_bound_multivariable G (shifted_bound_function_algebraic_independence_bounding G)) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {w_type : Type} [Fintype w_type]
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ) (hD : derivation_height_main.bounded_complexity_condition_derivation_height_main g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_cross_block : z o = 1) (ho : ω.Λ o = ∅)
    (hz : ∀ i, aeval z (ρ i) = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (m : ℕ)
    (hm : ∀ i ∉ T, bounded_height_number_field_structure m (poly_ring i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι) (hxc : ∀ l, x (witt_index_inr_inr_inr_inl l) = z l) (linear_term_eq : x n_dim = algebraMap k F θ)
    (hcov : ∀ i, i = n_dim ∨ ∃ l, i = witt_index_inr_inr_inr_inl l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (boolean_component_weight : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (poly_ring i)) = 0)
    (h_intro_63 : ∀ s, bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ρ z (fun l => v s (witt_index_inr_inr_inr_inl l))) {n : ℕ} (ν : Fin n ≃ T)
    (I₀ : Fin n → Fin ω.g) (hI₀ : wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o v witt_index_inr_inr_inr_inl ν I₀ ≠ 0)
    (exists_orthogonal_nilpotent_element : ¬ bounded_algebraic_dependence (G (algebraic_independence_bounding.scaled_triple_apply G m)) fun t : T => x t) :
    logHeight (wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o v witt_index_inr_inr_inr_inl ν) ≤
      1 / ((algebraic_independence_bounding.scaled_triple_apply G m : ℝ) + 1) *
          (5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (algebraMap k F θ) + m ^ 2 * finrank ℚ F) +
        shifted_bound_function_algebraic_independence_bounding G (algebraic_independence_bounding.scaled_triple_apply G m) (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ (algebraMap k F θ)) + ω.restricted_log_height_good_points_derivations z := by
  classical
  have hr : r + 1 ≤ m := hD.trivial_index_instantiation.r_plus_one_le_g.trans hgm
  have hn : n ≤ m := by
    have h1 := Fintype.card_congr ν
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    have h2 := T.card_le_univ
    omega
  choose a ha using fun w : InfinitePlace F =>
    main_bound_with_nonvanishing_determinant ω hD z o h_cross_block ho hz T x witt_index_inr_inr_inr_inl v h_intro_63 ν I₀ hI₀ w.1
  choose b hb using fun w : FinitePlace F =>
    main_bound_with_nonvanishing_determinant ω hD z o h_cross_block ho hz T x witt_index_inr_inr_inr_inl v h_intro_63 ν I₀ hI₀ w.1
  have hna : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w p q => FinitePlace.add_le w p q
  have hfin := finite_places_max_one_finite_support (algebraMap k F θ)
  have h_weighted_homog_sum := log_height_upper_bound_height_bounds_finite_places (wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o v witt_index_inr_inr_inr_inl ν) I₀ hI₀
    (cauchy_determinant (eval_extended_assignment T x z) (jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z)) (fun J t => eval_extended_assignment T x z (J t)) a b
    (fun w => (ha w).1) (fun w => (hb w).1) (fun w t => (hb w).2.1 t)
    (fun w : InfinitePlace F =>
      (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w (algebraMap k F θ)) ^ g) ^ n)
    (fun w => one_le_product_power_lower_bound r g n _) (fun w I => ((ha w).2.2.2 I).1)
    (fun w : FinitePlace F => max 1 (w (algebraMap k F θ)) ^ (g * n))
    (fun w => one_le_pow₀ (le_max_left _ _))
    (hfin.subset fun w hw => by
      simp only [Function.mem_mulSupport] at hw ⊢
      intro h; exact hw (by rw [h, one_pow]))
    (fun w I => ((hb w).2.2.2 I).2 (hna w))
  beta_reduce at h_weighted_homog_sum
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := restricted_sum_le_omega ω z o h_cross_block ho
    (fun w : FinitePlace F => ∃ t, w (eval_extended_assignment T x z (b w t)) ≠ 1)
    (fun w hw => (hb w).2.2.1 (hna w) hw)
  have hsize : m + 3 ≤ algebraic_independence_bounding.scaled_triple_apply G m := by
    unfold algebraic_independence_bounding.scaled_triple_apply
    have h1 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc m + 3 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (algebraic_independence_bounding.iterated_triple_apply G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h_card_embeddings : Fintype.card (T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r) ≤ algebraic_independence_bounding.scaled_triple_apply G m := by
    rw [card_sum_type_with_indexed_family T r]
    have h1 : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hr 2
    unfold algebraic_independence_bounding.scaled_triple_apply
    have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : m + 2 * m ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
    calc Fintype.card ι + 2 * (r + 1) ^ 2 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (algebraic_independence_bounding.iterated_triple_apply G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rcases h_extra_hypothesis_4 (algebraic_independence_bounding.scaled_triple_apply G m) T (extended_index_type_schmidt_bunnell_jacobian ι T r) (build_polynomials T poly_ring witt_index_inr_inr_inr_inl z) h_card_embeddings
      (fun i => (degree_bound_preserved_schmidt_bunnell_jacobian T poly_ring hm witt_index_inr_inr_inr_inl z i).mono hsize) F (eval_extended_assignment T x z)
      (jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z) (main_jacobian_condition T poly_ring x hx witt_index_inr_inr_inr_inl z hxc v hv1 boolean_component_weight) with hex | hfr
  · exact (exists_orthogonal_nilpotent_element hex).elim
  have hF := hfr a b (fun w => (ha w).1) (fun w => (hb w).1)
  have hE := logHeight_iterated_cover_bound T x z witt_index_inr_inr_inr_inl n_dim hxc hcov hr
  rw [linear_term_eq] at hE
  have h_k_exists := mul_le_mul_of_nonneg_left hE
    (by positivity : (0 : ℝ) ≤ 1 / ((algebraic_independence_bounding.scaled_triple_apply G m : ℝ) + 1))
  have hS := sum_log_places_upper_bound hr hn hgm (algebraMap k F θ)
  linarith

end valuation_height_bounds_4.derivation_height_main.schmidt_bunnell_jacobian
