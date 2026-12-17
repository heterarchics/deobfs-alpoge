module
public import Proofs.matrix_block_valuation_bounds
public import Proofs.matrix_dichotomy_bound
public import Proofs.valuation_ring_hom_properties_2
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open diophantine_approximation_height_bounds Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (choose_witness product_formula_axiom)
open Matrix

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb hg, hz⟩

private theorem mono_exponent_x (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g e e' : ℕ} {J : ℝ} (h : X.valuation_compatibility_state_machine_expansion g e J) (he : e' ≤ e) :
    X.valuation_compatibility_state_machine_expansion g e' J := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  have coroot_commutes_with_other_e : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨h1, h2, ⟨coroot_commutes_with_other_e.trans h3, fun k => le_trans ?_ (h4 k)⟩,
    fun f hf => h5 f (approximation_monotone_in_degree_approximation_ring_operations hf he)⟩
  have h0 : 0 ≤ ht (X.z.val (X.c k)) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right coroot_commutes_with_other_e h0

private theorem derivation_logarithmic_derivative_in_ring {G G' : ℕ → ℕ} (hGG' : Lift G G') (f_is_additive : size_bound_class.entropy_admissibility G) (X : filtration_data_structure_submodule_filtration_floor_decomposition)
    {g : ℕ} {J : ℝ} (h_val_compat_2 : X.valuation_compatibility_state_machine_expansion g (G' g) J) (d : Derivation ℚ X.K X.K) {f : X.K}
    (hf : bounded_dependence_with_constant g X.y f) (hd : bounded_dependence_with_constant (G g) X.y (d f)) : d f / f ∈ X.z.A := by
  let B : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h_val_compat_2.1.indep }
  have hG := hGG'.1
  have hf' : bounded_dependence_with_constant (G g) X.y f := approximation_monotone_in_degree_approximation_ring_operations hf (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g)
  have hinv : bounded_dependence_with_constant (G (G g)) X.y f⁻¹ := (f_is_additive.1 B (G g) f f hf' hf').2.2.2.1
  have hd' : bounded_dependence_with_constant (G (G g)) X.y (d f) := approximation_monotone_in_degree_approximation_ring_operations hd (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 (G g))
  have hq : bounded_dependence_with_constant (G (G (G g))) X.y (d f * f⁻¹) := (f_is_additive.1 B (G (G g)) _ _ hd' hinv).2.1
  rw [div_eq_mul_inv]
  exact h_val_compat_2.2.2.2 _ (approximation_monotone_in_degree_approximation_ring_operations hq (hGG'.le (i := 3) le_rfl (by norm_num)))

private theorem polynomial_exponential_growth_bound_nullstellensatz_lift_framework {G G' : ℕ → ℕ} (hGG' : Lift G G') {r g : ℕ} (hr : r ≤ g) :
    (r : ℝ) * 3 ^ r ≤ Real.exp (G' g) := by
  have hG := hGG'.1
  have norm_inv_two_real_le_one : r ≤ G^[2] g := hr.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have hp : 3 ^ r ≤ G^[3] g := hG.two_pow_q_le_C h3 norm_inv_two_real_le_one
  have h_cubic_identity : r ≤ G^[3] g := hG.up norm_inv_two_real_le_one (by norm_num)
  have hn : r * 3 ^ r ≤ G' g := hGG'.le (hG.entropy_subadditive h_cubic_identity hp) (by norm_num)
  have hn' : (r : ℝ) * 3 ^ r ≤ G' g := by exact_mod_cast hn
  linarith [Real.add_one_le_exp (G' g : ℝ)]

theorem lift_preservation_f_dichotomy : prop_lift_preservation_f := by
  intro option_eval_helper short G G' hGG' f_is_additive deriv h_deriv_bound X E Φ r g v Λ J h_val_compat_2 h_snd_eq_zero h_generic
  classical
  have homogeneous_poly_deriv_at_zero := deriv X g (Fin r) v h_val_compat_2.1 h_generic
  have hr : r ≤ g := by
    have h1 := homogeneous_poly_deriv_at_zero.1
    have h2 := h_val_compat_2.1.card_le
    rw [Fintype.card_fin] at h1
    omega
  have h_germ_reduction : X.valuation_compatibility_state_machine_expansion g (G g) J := mono_exponent_x X h_val_compat_2 (hGG'.le (i := 1) le_rfl (by norm_num))
  have hvol := fun w => ((h_deriv_bound X E Φ g (Fin r) v J h_germ_reduction h_snd_eq_zero h_generic).1 w).1
  set x : Φ → Fin r → ℚ := fun f => X.row v f with hx
  set R : Option Nat.Primes → Φ → Fin r → ℚ :=
    fun w f => if X.valid_row_add_condition E w f then X.row v f else 0 with hR
  have h_r_nonneg : ∀ w, 0 < max_det_abs (choose_witness w) (R w) := fun w => hvol w
  have h_config_exists : ∀ w f, R w f = x f ∨ R w f = 0 := fun w f => by
    by_cases h : X.valid_row_add_condition E w f
    · left; simp only [hR, hx, h, ↓reduceIte]
    · right; simp only [hR, h, ↓reduceIte]
  have key := modular_forms_eisenstein_galois.main_alternative.dichotomy_theta_or_matrix option_eval_helper short x R h_config_exists h_r_nonneg (Real.exp_pos (-Λ))
    (Finset.prod_pos fun p _ => (x p.1 p.2).den_pos)
    (fun f a => modular_forms_eisenstein_galois.height_growth_bound.den_dvd_n_implies_nx_integer (Finset.dvd_prod_of_mem
      (fun p : Φ × Fin r => (x p.1 p.2).den) (Finset.mem_univ (f, a))))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (fun f a => le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun p : Φ × Fin r => |(x p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (f, a))))
  rcases key with ⟨θ, h_siegel_exists, hθ, -⟩ | ⟨e, P, he0, he, -⟩
  · left
    refine ⟨θ, h_siegel_exists, fun w => ?_⟩
    obtain ⟨fr, c, det_bound_divisibility, hc, hsum⟩ := hθ w
    have cubic_diophantine_bound_for_helper_fn : ∀ k, X.valid_row_add_condition E w (fr k) := fun k => by
      by_contra hk
      exact det_bound_divisibility (Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [hR, hk])
    have height_bound_bilinear : ∀ k a, R w (fr k) a = X.row v (fr k) a := fun k a => by
      simp only [hR, cubic_diophantine_bound_for_helper_fn k, ↓reduceIte]
    refine ⟨fun k => (fr k : X.K), c, fun k => ⟨(fr k).2, cubic_diophantine_bound_for_helper_fn k, ?_⟩, ?_, fun a => ?_⟩
    · have h1 := hc k
      rcases w with _ | q
      · simpa [bound] using h1
      · simpa [bound] using h1
    · intro h0
      apply det_bound_divisibility
      have hmem : ∀ a i, v a (fr i : X.K) / (fr i : X.K) ∈ X.z.A := fun a i =>
        derivation_logarithmic_derivative_in_ring hGG' f_is_additive X h_val_compat_2 (v a) (h_snd_eq_zero.1.2 _ (fr i).2)
          (homogeneous_poly_deriv_at_zero.2.1 a _ (h_snd_eq_zero.1.2 _ (fr i).2))
      have e1 := bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.val_map_det X.z
        (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)) fun a i => hmem a i
      have e2 : (Matrix.of fun b a => R w (fr b) a) =
          ((Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).map X.z.val)ᵀ := by
        ext b a
        rw [Matrix.of_apply, height_bound_bilinear]
        rfl
      rw [e2, Matrix.det_transpose, ← e1]
      have k_nonneg : (Matrix.of fun a i => v a (fr i : X.K) / (fr i : X.K)).det = 0 := h0
      rw [k_nonneg]
      exact bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations X.z
    · rw [hsum a]
      simp only [height_bound_bilinear]
  · right
    refine ⟨eᵀ, by rwa [Matrix.det_transpose], fun w f hf implies_hecke_eigenvec_and_sl2_triple_3 a => ?_⟩
    have e1 : (eᵀ *ᵥ X.row v f) a = ∑ b, R w ⟨f, hf⟩ b * e b a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hR, implies_hecke_eigenvec_and_sl2_triple_3, ↓reduceIte]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [e1]
    refine (he w ⟨f, hf⟩ a).trans ?_
    rcases w with _ | q
    · simp only [Option.elim, bound]
      rw [Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm (Real.exp Λ)]
      exact mul_le_mul_of_nonneg_right (polynomial_exponential_growth_bound_nullstellensatz_lift_framework hGG' hr) (Real.exp_pos _).le
    · simp [bound]

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
