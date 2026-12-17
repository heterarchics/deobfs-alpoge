import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace degree_bound_existence_holds

variable {K W σ κ : Type} [Field K] [AddCommGroup W] [Module K W]

theorem aeval_linear_form_mul (e : Basis σ K W) (l : W →ₗ[K] K) (w : W) :
    aeval (fun i => l (e i)) (valuation_eventually_max e w) = l w := by
  have h :
      (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap ∘ₗ valuation_eventually_max e = l :=
    e.ext fun i => by simp [valuation_eventually_max]
  exact LinearMap.congr_fun h w

theorem bind1_change_of_basis (e : Basis σ K W) (f : Basis κ K W) (w : W) :
    bind₁ (fun k => valuation_eventually_max e (f k)) (valuation_eventually_max f w) = valuation_eventually_max e w := by
  have h : (bind₁ (fun k => valuation_eventually_max e (f k)) :
      MvPolynomial κ K →ₐ[K] MvPolynomial σ K).toLinearMap ∘ₗ valuation_eventually_max f = valuation_eventually_max e :=
    f.ext fun k => by simp [valuation_eventually_max]
  exact LinearMap.congr_fun h w

theorem bind1_preserves_nonzero (e : Basis σ K W) (f : Basis κ K W) {φ : MvPolynomial σ K} (h : φ ≠ 0) :
    bind₁ (fun i => valuation_eventually_max f (e i)) φ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (bind₁ (fun k => valuation_eventually_max e (f k))) h0
  rw [bind₁_bind₁, map_zero] at h1
  simp only [bind1_change_of_basis] at h1
  simpa [valuation_eventually_max, bind₁_X_left] using h1

theorem ring_hom_preserves_pow_discriminant_height_main {A : Type} [CommRing A] [Algebra K A] (V : ValuationSubring K) (ev : A →ₐ[K] K)
    (T : Set A) (γ : V.ValueGroup) (hT : ∀ a ∈ T, V.valuation (ev a) ≤ γ) :
    ∀ m : ℕ, ∀ a ∈ T ^ m, V.valuation (ev a) ≤ γ ^ m
  | 0, a, ha => by
    rw [pow_zero, Set.mem_one] at ha
    simp [ha]
  | m + 1, a, ha => by
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.mp ha
    rw [map_mul, map_mul, pow_succ]
    exact mul_le_mul' (ring_hom_preserves_pow_discriminant_height_main V ev T γ hT m b hb) (hT c hc)

end degree_bound_existence_holds

theorem degree_bound_existence_holds : degree_bound_existence_alias := by
  intro L Ω K _ _ _ _ _ t x hL hx W _ _ _ G
  have := hx.closed
  have := hL.l_alg_closed
  let f := Module.finBasis K W
  let S : Finset K := insert 1 (G.biUnion fun g => Finset.univ.image (f.repr g))
  have hS : finset_nontrivial S := ⟨1, Finset.mem_insert_self _ _, one_ne_zero⟩
  refine ⟨norm_of_finset K S, fun σ _ e m D φ hφ hsym => ?_⟩
  have hinj : Function.Injective (card_le_pow_self Ω : L → K) := fun a b h =>
    (algebraMap L Ω).injective ((algebraMap Ω K).injective h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (finrank K W) → L,
      aeval (fun k => (card_le_pow_self Ω (ℓ k) : K)) (bind₁ (fun i => valuation_eventually_max f (e i)) φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply degree_bound_existence_holds.bind1_preserves_nonzero e f hφ
    refine MvPolynomial.funext_set (fun _ => Set.range (card_le_pow_self Ω : L → K))
      (fun _ => Set.infinite_range_of_injective hinj) fun y hy => ?_
    choose ℓ hℓ using fun k => hy k (Set.mem_univ k)
    have hy' : y = fun k => card_le_pow_self Ω (ℓ k) := funext fun k => (hℓ k).symm
    rw [hy', ← coe_aeval_eq_eval, map_zero]
    exact hc ℓ
  let l : W →ₗ[K] K := ∑ k, (card_le_pow_self Ω (ℓ k) : K) • f.coord k
  have hl : ∀ w, l w = ∑ k, (card_le_pow_self Ω (ℓ k) : K) * f.repr w k := fun w => by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply,
      smul_eq_mul]
  have diophantine_approximation_height_bound_3 : (fun k => l (f k)) = fun k => (card_le_pow_self Ω (ℓ k) : K) := funext fun k => by
    simp [hl, Finsupp.single_apply]
  have homogeneous_form_eval_diophantine_approximation_main_2 : aeval (fun i => l (e i)) φ ≠ 0 := by
    rw [← diophantine_approximation_height_bound_3, aeval_bind₁] at hℓ
    simpa only [degree_bound_existence_holds.aeval_linear_form_mul] using hℓ
  refine bounded_iff_exists_valuation_bound.mpr ⟨_, homogeneous_form_eval_diophantine_approximation_main_2, fun V hV => ?_⟩
  have hg : ∀ a ∈ valuation_eventually_max e '' (G : Set W),
      V.valuation (aeval (fun i => l (e i)) a) ≤ weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V := by
    rintro _ ⟨g, hg, rfl⟩
    rw [degree_bound_existence_holds.aeval_linear_form_mul, hl]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    have h1 : V.valuation (card_le_pow_self Ω (ℓ k) : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (hV (ℓ k))
    have h2 : V.valuation (f.repr g k) ≤ weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V := by
      have := valuation_of_element_le_integral_closure (K := K) hS V (s := f.repr g k)
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, by simp⟩))
      simpa using this
    simpa using mul_le_mul' h1 h2
  have h3 :=
    mem_sub_map (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap (hsym V hV)
  have h4 := valuation_coefficient_bound_valuation_module_main_theorems (γ' := weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V ^ m) (fun s hs => by
    obtain ⟨a, ha, rfl⟩ := hs
    exact degree_bound_existence_holds.ring_hom_preserves_pow_discriminant_height_main V _ _ _ hg m a ha) h3
  rw [S_bound_add_le_shift, valuation_nsmul_divisor]
  exact h4

end bounded_height_framework.scheme_height_bounds.integral_element_structure
