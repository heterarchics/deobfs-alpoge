module
public import Proofs.noether_schwartz_fiber
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.option_elimination_reduction
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace transcendence_height_bounds

theorem coeff_natabs_sub_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P - Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset (support_sub σ P Q)
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by rw [coeff_sub]; exact Int.natAbs_sub_le _ _
    _ = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs + ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
        Finset.sum_add_distrib
    _ = _ := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm

theorem norm_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (u : σ) :
    ∑ a ∈ (P * X u).support, ((P * X u).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem coeff_natabs_bound_mul_X_sub_one {σ : Type} {e : ℕ} (he : 1 ≤ e) {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure (e - 1) P)
    (u : σ) : bounded_height_number_field_structure e (P * X u - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hP
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (by simp)), ?_⟩
  · rw [totalDegree_X]
    have := hP.1
    omega
  · refine (coeff_natabs_sub_triangle _ _).trans ?_
    rw [norm_mul_X]
    have h1 : ∑ a ∈ (1 : MvPolynomial σ ℤ).support, ((1 : MvPolynomial σ ℤ).coeff a).natAbs ≤ 1 := by
      simp
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h3 := hP.2
    rw [pow_succ]
    omega

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (f : σ → τ) :
    bounded_height_number_field_structure g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

theorem coeff_bound_fn_pos (M g : ℕ) : 1 ≤ aux_bound_exp M g :=
  Nat.one_le_pow _ _ (by omega)

theorem coeff_bound_fn_ge_g (M g : ℕ) : g ≤ aux_bound_exp M g :=
  (by omega : g ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

def lift_polynomial_system_coefficient_bounds_and_alg_independence {σ γ κ' : Type} (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (R : Finset (MvPolynomial γ ℤ))
    (μ : MvPolynomial γ ℤ) : κ' ⊕ (R ⊕ Unit) → MvPolynomial (σ ⊕ (γ ⊕ Unit)) ℤ
  | .inl i => rename (Sum.map id Sum.inl) (V i)
  | .inr (.inl r) => rename (Sum.inr ∘ Sum.inl) r.1
  | .inr (.inr _) => rename (Sum.inr ∘ Sum.inl) μ * X (Sum.inr (Sum.inr ())) - 1

theorem lift_polynomial_system_vanishing_equiv {σ γ κ' Ω : Type} [CommRing Ω] (V : κ' → MvPolynomial (σ ⊕ γ) ℤ)
    (R : Finset (MvPolynomial γ ℤ)) (μ : MvPolynomial γ ℤ) (t : σ → Ω) (y : γ ⊕ Unit → Ω) :
    (∀ i, aeval (Sum.elim t y) (lift_polynomial_system_coefficient_bounds_and_alg_independence V R μ i) = 0) ↔
      (∀ i, aeval (Sum.elim t (y ∘ Sum.inl)) (V i) = 0) ∧ (∀ r ∈ R, aeval (y ∘ Sum.inl) r = 0) ∧
        aeval (y ∘ Sum.inl) μ * y (Sum.inr ()) = 1 := by
  have e1 : Sum.elim t y ∘ Sum.map id Sum.inl = Sum.elim t (y ∘ Sum.inl) := by
    funext x
    cases x <;> rfl
  have e2 : Sum.elim t y ∘ (Sum.inr ∘ Sum.inl) = y ∘ Sum.inl := rfl
  simp only [Sum.forall, lift_polynomial_system_coefficient_bounds_and_alg_independence, aeval_rename, e1, e2, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
    Sum.elim_inr, Subtype.forall]
  constructor
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, hy ()⟩
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, fun _ => hy⟩

def alg_indep_generators (σ : Type) : σ → AlgebraicClosure (FractionRing (MvPolynomial σ ℚ)) :=
  ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).comp (algebraMap (MvPolynomial σ ℚ) _)).toRatAlgHom ∘ X

theorem variables_algebraically_independent_coefficient_bounds_and_alg_independence (σ : Type) : AlgebraicIndependent ℚ (alg_indep_generators σ) :=
  (algebraicIndependent_X σ ℚ).map'
    ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).injective.comp (IsFractionRing.injective _ _))

theorem aeval_nonvanishing {σ Ω : Type} [Field Ω] [CharZero Ω] {t : σ → Ω} (ht : AlgebraicIndependent ℚ t)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h
  apply hP
  have h' : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  exact map_injective _ (algebraMap ℤ ℚ).injective_int ((ht h').trans (map_zero _).symm)

end transcendence_height_bounds

open transcendence_height_bounds in
theorem namespace_alias : lift_preserves_property_d_prop := by
  intro main_result_ref σ γ ι κ κ' _ _ _ _ M g V Y _ hι hV hY hgen Ω _ _ _ t c hVc
  obtain ⟨μ, R, hμ, w_is_integral, hR, h_evals_vanish⟩ := main_result_ref γ ι κ Ω M g Y c hι hY
  have he := coeff_bound_fn_pos M g
  have hB : ∀ i, bounded_height_number_field_structure (aux_bound_exp M g) (lift_polynomial_system_coefficient_bounds_and_alg_independence V R μ i) := by
    rintro (i | r | _)
    · exact height_rename_injective_number_field_approximation_and_witt_vectors (poly_degree_monotone_algebraic_independence_bounding (coeff_bound_fn_ge_g M g) (hV i)) _
    · exact height_rename_injective_number_field_approximation_and_witt_vectors (hR r.1 r.2).1 _
    · exact coeff_natabs_bound_mul_X_sub_one he (height_rename_injective_number_field_approximation_and_witt_vectors hμ _) _
  have hcard : card (γ ⊕ Unit) ≤ M + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  have h_solution_exists : fiber_nonempty_noether_lemma_and_nullstellensatz (lift_polynomial_system_coefficient_bounds_and_alg_independence V R μ) t :=
    ⟨Sum.elim c fun _ => (aeval c μ)⁻¹, (lift_polynomial_system_vanishing_equiv V R μ t _).2
      ⟨hVc, fun r hr => (hR r hr).2, mul_inv_cancel₀ w_is_integral⟩⟩
  obtain ⟨μs, upper_endpoint_nnreal, -, hμst, hRs, hS⟩ := main_result_ref σ (γ ⊕ Unit) _ Ω (M + 1) _ (lift_polynomial_system_coefficient_bounds_and_alg_independence V R μ) t hcard hB
  by_cases hex : ∃ r ∈ upper_endpoint_nnreal, r ≠ 0
  · obtain ⟨r, hr, hr0⟩ := hex
    exact Or.inl ⟨r, hr0, (hRs r hr).1, (hRs r hr).2⟩
  push Not at hex
  right
  have hμs : μs ≠ 0 := by
    rintro rfl
    simp at hμst
  have h_ratio_well_def := variables_algebraically_independent_coefficient_bounds_and_alg_independence σ
  obtain ⟨y, hy⟩ := (hS _ (alg_indep_generators σ) (aeval_nonvanishing h_ratio_well_def hμs)
    (fun r hr => by rw [hex r hr, map_zero])).2 h_solution_exists
  obtain ⟨h_busemann_retraction, r_eq_aeval_ratio, h_mu_lt_norm⟩ := (lift_polynomial_system_vanishing_equiv V R μ _ y).1 hy
  exact (h_evals_vanish _ (y ∘ Sum.inl) (left_ne_zero_of_mul_eq_one h_mu_lt_norm) r_eq_aeval_ratio).1 (hgen _ _ _ h_ratio_well_def h_busemann_retraction)

end bounded_height_framework.option_elimination_reduction
