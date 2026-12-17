import Proofs.theta_series_fiber

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex
open MvPolynomial Filter IntermediateField
variable {A κ ι : Type} {ζ : ℂ} {Y : Set A} {θ : A → κ → ℂ}

theorem eventually_bounded_coefficients (P : MvPolynomial ι ℤ) : ∀ᶠ R : ℕ in atTop, P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ m ∈ P.support, (P.coeff m).natAbs)] with R a b
  refine ⟨a, fun m => ?_⟩
  by_cases h : m ∈ P.support
  · rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) h).trans b
  · rw [notMem_support_iff.1 h, abs_zero]
    positivity
def lie_algebra_data (κ : Type) (ζ : ℂ) : Subsemiring (MvPolynomial κ ℂ) where
  carrier := {G | ∃ n : ℤ, n ≠ 0 ∧ ∃ H : MvPolynomial (Option κ) ℤ, ∀ u, aeval (fun o => o.elim ζ u) H = n * eval u G}
  one_mem' := ⟨1, one_ne_zero, 1, by simp⟩
  zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
  mul_mem' := fun ⟨n, a, H, h⟩ ⟨n', a', H', h'⟩ => ⟨n * n', mul_ne_zero a a', H * H', fun u => by
    rw [map_mul, map_mul, h, h', Int.cast_mul]; ring⟩
  add_mem' := fun ⟨n, a, H, h⟩ ⟨n', a', H', h'⟩ => ⟨n * n', mul_ne_zero a a', n' • H + n • H', fun u => by
    rw [map_add, map_add, map_zsmul, map_zsmul, h, h', Int.cast_mul, zsmul_eq_mul, zsmul_eq_mul]; ring⟩
def morphism_compatibility_structure (κ : Type) (K : IntermediateField ℚ ℂ) : Subring (MvPolynomial κ ℂ) := (MvPolynomial.map K.toSubfield.subtype).range
variable {K : IntermediateField ℚ ℂ} {P : MvPolynomial κ ℂ}
theorem mem_range_up_iff_coeff_in_K : P ∈ morphism_compatibility_structure κ K ↔ ∀ m, P.coeff m ∈ K := (theta_series_lie_algebra.over_subfield_iff_liftable (K := K.toSubfield)).symm
theorem variable_in_polynomials_over_field (i : κ) : X i ∈ morphism_compatibility_structure κ K := ⟨X i, map_X _ _⟩
theorem over_rename_preserves (f : κ → ι) (h : P ∈ morphism_compatibility_structure κ K) : rename f P ∈ morphism_compatibility_structure ι K := by
  obtain ⟨Q, rfl⟩ := h
  exact ⟨rename f Q, map_rename _ _ _⟩
theorem bind_preserves_polynomials_over_field {f : κ → MvPolynomial ι ℂ} (h : P ∈ morphism_compatibility_structure κ K) (h' : ∀ i, f i ∈ morphism_compatibility_structure ι K) : bind₁ f P ∈ morphism_compatibility_structure ι K :=
  mem_range_up_iff_coeff_in_K.2 (theta_series_lie_algebra.over_bind1 (K := K.toSubfield) (mem_range_up_iff_coeff_in_K.1 h) f fun i => mem_range_up_iff_coeff_in_K.1 (h' i))
theorem homogeneous_component_preserves_field (n : ℕ) (h : P ∈ morphism_compatibility_structure κ K) : homogeneousComponent n P ∈ morphism_compatibility_structure κ K := mem_range_up_iff_coeff_in_K.2 fun m => by
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [mem_range_up_iff_coeff_in_K.1 h m, zero_mem _]
theorem ad_scaling_real_extended (a : IsAlgebraic ℚ ζ) (h : P ∈ morphism_compatibility_structure κ (adjoin ℚ {ζ})) : P ∈ lie_algebra_data κ ζ := by
  have c : ∀ z ∈ Algebra.adjoin ℚ {ζ}, (C z : MvPolynomial κ ℂ) ∈ lie_algebra_data κ ζ := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, one_ne_zero, X none, fun u => by simp [show x = ζ from hx]⟩
    | algebraMap q => exact ⟨q.den, by exact_mod_cast q.den_ne_zero, C q.num, fun u => by
        rw [aeval_C, eval_C, eq_intCast, eq_ratCast]; exact_mod_cast (Rat.den_mul_eq_num q).symm⟩
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
  rw [P.as_sum]
  refine sum_mem fun m _ => ?_
  rw [monomial_eq]
  exact mul_mem (c _ ((adjoin_simple_toSubalgebra_of_isAlgebraic a).le (mem_range_up_iff_coeff_in_K.1 h m)))
    (prod_mem (t := m.support) fun i _ => pow_mem (show X i ∈ lie_algebra_data κ ζ from ⟨1, one_ne_zero, X (some i), by simp⟩) _)
theorem lt_def_2 (a : IsAlgebraic ℚ ζ) [Finite ι] {E : ι → MvPolynomial κ ℂ} (h : ∀ i, E i ∈ morphism_compatibility_structure κ (adjoin ℚ {ζ})) :
    ∃ H : ι → MvPolynomial (Option κ) ℤ, (∀ᶠ R : ℕ in atTop, ∀ i, (H i).totalDegree ≤ R ∧ ∀ m, |(H i).coeff m| ≤ R) ∧
      ∀ i u, aeval (fun o => o.elim ζ u) (H i) = 0 ↔ eval u (E i) = 0 := by
  choose n n0 H hH using fun i => ad_scaling_real_extended a (h i)
  exact ⟨H, eventually_all.2 fun i => eventually_bounded_coefficients _, fun i u => by rw [hH, mul_eq_zero, or_iff_right (Int.cast_ne_zero.2 (n0 i))]⟩
theorem factorization_exponent_stability_result (a : IsAlgebraic ℚ ζ) : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ aeval (fun _ => ζ) P = 0 := by
  obtain ⟨p, p0, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a
  exact ⟨p.toMvPolynomial (), fun z => p0 (Polynomial.toMvPolynomial_injective () (z.trans (map_zero _).symm)),
    (aeval_toMvPolynomial _ _ _).trans e⟩
theorem algebraic_fixed_point {s : Set ℂ} (f : s.Finite) (h : ∀ z ∈ s, IsAlgebraic ℚ z) : ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ z ∈ s, z ∈ adjoin ℚ {ζ} := by
  have := f.to_subtype
  have := finiteDimensional_adjoin (K := ℚ) fun z u => (h z u).isIntegral
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ (adjoin ℚ s)
  exact ⟨a, isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic a), fun z u =>
    (adjoin_simple_le_iff (K := (adjoin ℚ {(a : ℂ)}).comap (adjoin ℚ s).val)).2 (mem_adjoin_simple_self ℚ (a : ℂ))
      (show (⟨z, subset_adjoin _ _ u⟩ : adjoin ℚ s) ∈ adjoin ℚ {a} by rw [ha]; trivial)⟩
theorem row_update_single (P : MvPolynomial κ ℂ) (x : κ → ℂ) :
    (∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0) ↔ ∀ n ≤ P.totalDegree, eval x (homogeneousComponent n P) = 0 := by
  have e : ∀ s : ℂ, eval (s • x) P = ∑ n ∈ Finset.range (P.totalDegree + 1), eval x (homogeneousComponent n P) * s ^ n := fun s =>
    (congrArg _ (sum_homogeneousComponent P).symm).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun n _ =>
      (theta_series_lie_algebra.hom_preserves_smul (homogeneousComponent_isHomogeneous n P) s x).trans (mul_comm _ _)))
  refine ⟨fun h n l => ?_, fun h s _ => (e s).trans (Finset.sum_eq_zero fun n l =>
    mul_eq_zero_of_left (h n (Finset.mem_range_succ_iff.1 l)) _)⟩
  have := congrArg (·.coeff n) (Polynomial.eq_zero_of_infinite_isRoot
    (∑ n ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial n (eval x (homogeneousComponent n P)))
    ((Set.finite_singleton 0).infinite_compl.mono fun s u => by
      simpa only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_finset_sum, Polynomial.eval_monomial, ← e] using h s u))
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range_succ_iff, l, if_true,
    Polynomial.coeff_zero] using this
variable [Fintype κ]
theorem def_dense_subspace_set {L : Set ℂ} (d : matrix_quadratic_form_bounds.F.homogeneous_span_condition θ L Y) : ∃ 𝒢 : Finset (MvPolynomial κ ℂ),
    (∀ G ∈ 𝒢, (∃ k, G.IsHomogeneous k) ∧ (∀ m, G.coeff m ∈ L) ∧ ∀ y ∈ Y, eval (θ y) G = 0) ∧ ∀ u, (∀ G ∈ 𝒢, eval u G = 0) →
      ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ y ∈ Y, eval (θ y) P = 0) → eval u P = 0 := by
  obtain ⟨𝒢, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial κ ℂ)
    {G : MvPolynomial κ ℂ | (∃ k, G.IsHomogeneous k) ∧ (∀ m, G.coeff m ∈ L) ∧ ∀ y ∈ Y, eval (θ y) G = 0}).1 (IsNoetherian.noetherian _)
  exact ⟨𝒢, s, fun u hu k P h v => (Submodule.span_le (p := (RingHom.ker (eval u)).restrictScalars ℂ)).2
    (fun Q q => (Submodule.span_le (p := RingHom.ker (eval u))).2 hu (e.le (Submodule.subset_span ⟨⟨_, q.1⟩, q.2⟩))) (d k P h v)⟩
theorem homogeneous_poly_linear_indep {𝒯 : Finset (Finset κ)} (monomial_to_poly : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) : ∃ (N : ℕ) (m : 𝒯 × κ → MvPolynomial κ ℂ),
    (∀ y ∈ Y, ∃ p, eval (θ y) (m p) ≠ 0) ∧ ∀ p, (m p).IsHomogeneous N ∧ (∀ K, m p ∈ morphism_compatibility_structure κ K) ∧
      (∃ Q, ∀ u, eval u (m p) = (∏ i ∈ p.1.1, u i) * eval u Q) ∧ ∀ u, eval u (m p) ≠ 0 → u ≠ 0 := by
  have e : ∀ (u : κ → ℂ) (T : Finset κ) Q, eval u ((∏ i ∈ T, X i) * Q) = (∏ i ∈ T, u i) * eval u Q := fun u T Q => by
    simp only [map_mul, map_prod, eval_X]
  refine ⟨Fintype.card κ + 1, fun p => (∏ i ∈ p.1.1, X i) * X p.2 ^ (Fintype.card κ - p.1.1.card + 1), fun y h => ?_,
    fun p => ⟨?_, fun K => mul_mem (prod_mem fun i _ => variable_in_polynomials_over_field i) (pow_mem (variable_in_polynomials_over_field _) _), ⟨_, fun u => e u _ _⟩, fun u h z => h ?_⟩⟩
  · obtain ⟨T, a, b⟩ := monomial_to_poly.Z_F_family y h
    obtain ⟨j, c⟩ := Function.ne_iff.1 (monomial_to_poly.ne y h)
    exact ⟨(⟨T, a⟩, j), (e _ _ _).trans_ne (mul_ne_zero b (by rw [map_pow, eval_X]; exact pow_ne_zero _ c))⟩
  · have := (IsHomogeneous.prod p.1.1 _ (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul
      (isHomogeneous_X_pow p.2 (Fintype.card κ - p.1.1.card + 1))
    rwa [← Finset.card_eq_sum_ones, ← add_assoc, Nat.add_sub_cancel' p.1.1.card_le_univ] at this
  · simp [z]
end fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex
