module
public import Proofs.gaussian_theta_embedding
public import Proofs.theta_shift_identity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

theorem span_full_independent_selection {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (h_deformation : Submodule.span K (Set.range v) = ⊤) :
    ∃ γ : κ → L, ∀ u : κ → K, ∑ j, u j • v (γ j) = 0 → u = 0 := by
  classical
  obtain ⟨t, ht, height_one_spectrum_of_maximal, hti⟩ := exists_linearIndependent K (Set.range v)
  let B := Module.Basis.mk hti (by rw [Subtype.range_coe, height_one_spectrum_of_maximal, h_deformation])
  let _ := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card κ = Fintype.card t := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ t := Fintype.equivOfCardEq hcard
  choose γ hγ using fun j => ht (e j).2
  refine ⟨γ, fun u hu => funext fun j => Fintype.linearIndependent_iff.1 (hti.comp e e.injective) u ?_ j⟩
  simpa only [Function.comp_apply, ← hγ] using hu

theorem span_not_full_linear_dependence {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (h_deformation : Submodule.span K (Set.range v) ≠ ⊤) :
    ∃ a : κ → K, a ≠ 0 ∧ ∀ l, ∑ i, a i * v l i = 0 := by
  classical
  obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h_deformation) inferInstance
  let a : κ → K := fun i => f fun j => if i = j then 1 else 0
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ u : κ → K, f u = ∑ i, a i * u i := fun u => by
    rw [LinearMap.pi_apply_eq_sum_univ f u]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨a, fun ha0 => rational_in_zmultiples_implies_zero (LinearMap.ext fun u => ?_), fun l => ?_⟩
  · rw [bilinear_form_add_left_pointwise_product_bilinear_shift u, ha0]
    simp
  · rw [← bilinear_form_add_left_pointwise_product_bilinear_shift]
    have hm : f (v l) ∈ (Submodule.span K (Set.range v)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, rfl⟩)
    rwa [hf, Submodule.mem_bot] at hm

theorem pointwise_to_global_linear_dependence {κ L : Type} [Fintype κ] (w : κ → L → localized_ring_gaussian_theta_transformations g)
    (h : ∀ y : invertible_matrix_opens g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l, ∑ i, c i * (w i l).1 y = 0) :
    ∃ q : κ → localized_ring_gaussian_theta_transformations g, q ≠ 0 ∧ ∀ l, ∑ i, q i * w i l = 0 := by
  classical
  have inj : Function.Injective (algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g))) :=
    IsFractionRing.injective _ _
  by_cases h_deformation : Submodule.span (FractionRing (localized_ring_gaussian_theta_transformations g))
      (Set.range fun l i => algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) (w i l)) = ⊤
  · exfalso
    obtain ⟨γ, hγ⟩ := span_full_independent_selection _ h_deformation
    let A : Matrix κ κ (localized_ring_gaussian_theta_transformations g) := Matrix.of fun i j => w i (γ j)
    have hA : A.det ≠ 0 := by
      intro h0
      obtain ⟨u, hu0, lex_value_group⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hsum : ∑ j, algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) (u j) •
          (fun i => algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) (w i (γ j))) = 0 := by
        funext i
        have hi := congrArg (algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g))) (congrFun lex_value_group i)
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, map_sum, map_mul,
          map_zero] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hi]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hu := hγ _ hsum
      refine hu0 (funext fun j => inj ?_)
      rw [Pi.zero_apply, map_zero]
      exact congrFun hu j
    obtain ⟨y, hy⟩ : ∃ y : invertible_matrix_opens g, A.det.1 y ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hA (Subtype.ext ?_)
      funext y
      rw [hno y]
      rfl
    obtain ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h y
    have det_bound_divisibility : (A.map fun f => f.1 y).det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hc, funext fun j => ?_⟩
      simpa [Matrix.vecMul, dotProduct, A] using nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (γ j)
    have hy' : A.det.1 y = (A.map fun f => f.1 y).det := by
      have := AlgHom.map_det (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring y) A
      rw [AlgHom.mapMatrix_apply] at this
      exact this
    exact hy (hy'.trans det_bound_divisibility)
  · obtain ⟨a, ha, hrel⟩ := span_not_full_linear_dependence _ h_deformation
    have h_alg_extension_eq : ∀ l, ∑ i, a i * algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) (w i l) = 0 := hrel
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (localized_ring_gaussian_theta_transformations g)) Finset.univ a
    choose q hq using fun i => hb i (Finset.mem_univ i)
    have corollary_Q : algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) (b : localized_ring_gaussian_theta_transformations g) ≠ 0 :=
      (map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero b)
    refine ⟨q, fun zero_character_bounded_denominator => ha (funext fun i => ?_), fun l => inj ?_⟩
    · have h_inv_ge_one := hq i
      rw [zero_character_bounded_denominator, Pi.zero_apply, map_zero, Algebra.smul_def] at h_inv_ge_one
      exact (mul_eq_zero.1 h_inv_ge_one.symm).resolve_left corollary_Q
    · rw [map_sum, map_zero]
      simp only [map_mul, hq, Algebra.smul_def, mul_assoc]
      rw [← Finset.mul_sum, h_alg_extension_eq l, mul_zero]

theorem foldr_distributes_over_linear_combination {κ : Type} [Fintype κ] (l : List (Fin g)) (a : κ → localized_ring_gaussian_theta_transformations g)
    (G : κ → extended_algebra_abbreviation g) :
    l.foldr (fun j G => derivation_j j G) (∑ i, include_algebra_map g (a i) * G i) =
      ∑ i, include_algebra_map g (a i) * l.foldr (fun j G => derivation_j j G) (G i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, ih, map_sum, Derivation.leibniz, derivation_j_kills_base, mul_zero,
      add_zero, smul_eq_mul]

theorem operator_preserves_vanishing {G : extended_algebra_abbreviation g} {y : extended_domain_as_option g → ℂ}
    (hG : ∀ x : opens_sigma_g g, (fun s => x.1 (.inl s)) = y → G.1 x = 0) (j : Fin g) (x : opens_sigma_g g)
    (hx : (fun s => x.1 (.inl s)) = y) : (derivation_j j G).1 x = 0 := by
  have hl : ∀ t : ℂ, (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : sigma_g_type g → ℂ) (.inl s)) =
      fun s => x.1 (.inl s) := fun t => funext fun s => by simp
  have hmem : ∀ t : ℂ, x.1 + t • Pi.single (.inr (some j)) 1 ∈ opens_sigma_g g := fun t => by
    show (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : sigma_g_type g → ℂ) (.inl s)) ∈ invertible_matrix_opens g
    rw [hl]
    exact x.2
  have hD : (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single (.inr (some j)) 1) G).1 x = 0 := by
    refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ G (F := smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G)
      (fun z => (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x G z).symm) x ?_
    have hc : (fun t : ℂ => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G (x.1 + t • Pi.single (.inr (some j)) 1)) = fun _ => 0 := by
      funext t
      rw [show x.1 + t • Pi.single (.inr (some j)) 1 = (⟨_, hmem t⟩ : opens_sigma_g g).1 from rfl,
        smooth_function_subalgebra_ring_localization_derivation.extend_coe_x]
      refine hG _ ?_
      rw [← hx]
      exact hl t
    rw [hc]
    exact hasDerivAt_const _ _
  show (2 * Real.pi * I : ℂ)⁻¹ * (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single (.inr (some j)) 1) G).1 x = 0
  rw [hD, mul_zero]

theorem product_evaluation_formula_gaussian_theta_transformations {M m : ℕ} (β : Fin m → derivation_rank_kernel_structure g M) (x : opens_sigma_g g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (∏ j, normalized_polynomial M (β j)) = x.1 (.inr none) ^ m *
      ∏ j, rational_point_lattice_term 0 M (matrix_from_extended_function fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k)))
        (β j) := by
  have hθ : ∀ c : derivation_rank_kernel_structure g M, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (normalized_polynomial M c) = x.1 (.inr none) *
      rational_point_lattice_term 0 M (matrix_from_extended_function fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k))) c :=
    fun _ => rfl
  rw [map_prod]
  simp only [hθ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem pigeonhole_linear_dependence_products {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {κ : Type} [Fintype κ]
    (hκ : (m * M ^ 2) ^ g < Fintype.card κ) (β : κ → Fin m → derivation_rank_kernel_structure g M) :
    ∃ q : κ → localized_ring_gaussian_theta_transformations g, q ≠ 0 ∧ ∑ i, include_algebra_map g (q i) * ∏ j, normalized_polynomial M (β i j) = 0 := by
  classical
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ (a : κ → localized_ring_gaussian_theta_transformations g) (l : List (Fin g)),
      algHom_embedding g (l.foldr (fun j G => derivation_j j G)
        (∑ i, include_algebra_map g (a i) * ∏ j, normalized_polynomial M (β i j))) =
        ∑ i, a i * algHom_embedding g (l.foldr (fun j G => derivation_j j G) (∏ j, normalized_polynomial M (β i j))) := by
    intro a l
    rw [foldr_distributes_over_linear_combination, map_sum]
    simp only [map_mul, algHom_left_inverse]
  have existence_special_eigenvector : ∀ y : invertible_matrix_opens g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l : List (Fin g), ∑ i, c i *
      (algHom_embedding g (l.foldr (fun j G => derivation_j j G) (∏ j, normalized_polynomial M (β i j)))).1 y = 0 := by
    intro y
    have hτ : symmetric_positive_definite_complex_matrix (matrix_from_extended_function y.1) := y.2
    choose lc hlc using fun i => product_expansion_via_lattice hM hm hτ (β i)
    have not_indep_x : ¬ LinearIndependent ℂ lc := by
      intro hli
      have h1 := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 not_indep_x
    have hcu : ∀ u, ∑ i, c i * lc i u = 0 := fun u => by
      simpa [Finset.sum_apply] using congrFun hc u
    refine ⟨c, fun h => hi₀ (by simp [h]), fun l => ?_⟩
    have hH : ∀ x : opens_sigma_g g, (fun s => x.1 (.inl s)) = y.1 →
        (∑ i, include_algebra_map g (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (c i)) * ∏ j, normalized_polynomial M (β i j)).1 x = 0 := by
      intro x hx
      have ratio_le_sum_cross : ∀ G : extended_algebra_abbreviation g, G.1 x = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x G := fun _ => rfl
      have ha : ∀ i, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (include_algebra_map g (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (c i))) = c i := fun _ => rfl
      rw [ratio_le_sum_cross, map_sum]
      simp only [map_mul, ha, product_evaluation_formula_gaussian_theta_transformations]
      rw [hx]
      simp only [hlc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h2 := congrArg (fun s => x.1 (.inr none) ^ m * s *
        scaled_lattice_sum 0 (m * M) ((m : ℂ)⁻¹ • matrix_from_extended_function y.1) (fun j => ((u j : ℕ) : ℝ) / M)
          ((1 : ℂ) • fun k => x.1 (.inr (some k)))) (hcu u)
      simp only [zero_mul, mul_zero, Finset.mul_sum, Finset.sum_mul] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hD : ∀ l : List (Fin g), ∀ x : opens_sigma_g g, (fun s => x.1 (.inl s)) = y.1 →
        (l.foldr (fun j G => derivation_j j G)
          (∑ i, include_algebra_map g (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (c i)) * ∏ j, normalized_polynomial M (β i j))).1 x = 0 := by
      intro l
      induction l with
      | nil => exact hH
      | cons j l ih => exact operator_preserves_vanishing ih j
    have h1 : (algHom_embedding g (l.foldr (fun j G => derivation_j j G)
        (∑ i, include_algebra_map g (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (c i)) * ∏ j, normalized_polynomial M (β i j)))).1 y = 0 :=
      hD l ⟨Sum.elim y.1 fun t => t.elim (y.1 none) fun _ => 0, y.2⟩ rfl
    have ratio_le_sum_cross : ∀ G : localized_ring_gaussian_theta_transformations g, G.1 y = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring y G := fun _ => rfl
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, ratio_le_sum_cross, map_sum] at h1
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  obtain ⟨q, zero_character_bounded_denominator, hq⟩ := pointwise_to_global_linear_dependence _ existence_special_eigenvector
  refine ⟨q, zero_character_bounded_denominator, vanishing_implies_zero_gaussian_theta_transformations_4 (m := m) ?_ fun l => ?_⟩
  · intro x x' hxx'
    have hl : (fun s => x.1 (.inl s)) = fun s => x'.1 (.inl s) := funext fun s => hxx' _ (by simp)
    have hz : (fun k => x.1 (.inr (some k))) = fun k => x'.1 (.inr (some k)) :=
      funext fun k => hxx' _ (by simp)
    have ratio_le_sum_cross : ∀ (z : opens_sigma_g g) (G : extended_algebra_abbreviation g), G.1 z = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring z G := fun _ _ => rfl
    have hb : ∀ (z : opens_sigma_g g) (G : localized_ring_gaussian_theta_transformations g),
        smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring z (include_algebra_map g G) = smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G fun s => z.1 (.inl s) :=
      fun z G => (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x G ⟨_, z.2⟩).symm
    rw [ratio_le_sum_cross x, ratio_le_sum_cross x', map_sum, map_sum]
    simp only [map_mul, hb, product_evaluation_formula_gaussian_theta_transformations]
    rw [hl, hz, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    exact hq l

end bounded_height_framework_2.gaussian_theta_transformations
