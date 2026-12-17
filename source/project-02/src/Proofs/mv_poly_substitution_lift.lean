module
public import Proofs.weighted_eval_vanishing
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.pullback_context.substitution_evaluation_and_degree_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

def subst_as_aeval {τ σ F : Type} [CommRing F] (w : τ → F) : MvPolynomial (τ ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F :=
  aeval (Sum.elim (fun k => C (w k)) X)

theorem subst_eq_aeval {τ σ F : Type} [CommRing F] (w : τ → F) (R : MvPolynomial (τ ⊕ σ) ℤ) :
    subst w R = subst_as_aeval w R := rfl

def lifted_polynomial {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) : MvPolynomial (τ ⊕ σ) ℤ :=
  ∑ α : Q.support, X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) 1

theorem lift_eval_correctness {τ σ F S : Type} [CommRing F] [CommRing S] [Algebra F S] (Q : MvPolynomial σ F)
    (p : Q.support → τ) (φ : τ ⊕ σ → S) (hφ : ∀ α, φ (Sum.inl (p α)) = algebraMap F S (Q.coeff α)) :
    aeval φ (lifted_polynomial Q p) = aeval (φ ∘ Sum.inr) Q := by
  classical
  conv_rhs => rw [Q.as_sum]
  rw [lifted_polynomial, map_sum, map_sum, ← Finset.sum_coe_sort Q.support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, hφ, aeval_monomial, aeval_monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp

theorem eval_hom_recovers_mv_polynomial {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) (w : τ → F)
    (hw : ∀ α, w (p α) = Q.coeff α) : subst_as_aeval w (lifted_polynomial Q p) = Q := by
  have h := lift_eval_correctness (S := MvPolynomial σ F) Q p (Sum.elim (fun k => C (w k)) X)
    (fun α => by simp [hw, MvPolynomial.algebraMap_eq])
  simp only [Function.comp_def, Sum.elim_inr, aeval_X_left_apply] at h
  rw [subst_as_aeval]
  convert h using 3 <;> exact Subsingleton.elim _ _

theorem decompose_encodable {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    bounded_height_number_field_structure (Q.totalDegree + 1 + Q.support.card) (lifted_polynomial Q p) := by
  classical
  have hm : ∀ α : Q.support, bounded_height_number_field_structure Q.totalDegree
      (monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) (1 : ℤ) : MvPolynomial (τ ⊕ σ) ℤ) := by
    intro α
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact le_totalDegree α.2
    · change mv_polynomial_l1_norm_polynomial_l1_norm_height _ ≤ _
      rw [mv_polynomial_l1_norm_monomial]
      simpa using Nat.one_le_two_pow
  have h := height_finset_sum_number_field_approximation_and_witt_vectors (σ := τ ⊕ σ) (g := 1 + Q.totalDegree) Finset.univ
    (fun α : Q.support => X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) (1 : ℤ))
    (fun α _ => valuation_mul_ball_containment_transcendence (degree_of_variable _) (hm α))
  simpa [lifted_polynomial, Finset.card_univ, Fintype.card_coe, add_comm] using h

theorem eval_coeff_via_rename_swap {π σ F : Type} [CommRing F] (w : π → F) (R : MvPolynomial (π ⊕ σ) ℤ) (β : σ →₀ ℕ) :
    (subst_as_aeval w R).coeff β = aeval w ((sumAlgEquiv ℤ σ π (rename Sum.swap R)).coeff β) := by
  have h : (subst_as_aeval w : MvPolynomial (π ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F).toRingHom =
      (map (aeval w).toRingHom).comp ((sumAlgEquiv ℤ σ π).toRingHom.comp (rename Sum.swap).toRingHom) := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | i <;> simp [subst_as_aeval, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  have := congrArg (fun f => (f R).coeff β) h
  simpa [coeff_map] using this

theorem pderiv_aeval_chain_rule_schmidt_bunnell_jacobian {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (f : σ → MvPolynomial σ' A) (i : σ) (i' : σ') (hf : ∀ j, pderiv i' (f j) = if j = i then 1 else 0)
    (P : MvPolynomial σ R) : pderiv i' (aeval f P) = aeval f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hf, Derivation.leibniz, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp [mul_comm]

theorem total_degree_bound_under_aeval {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (f : σ → MvPolynomial σ' A) (hf : ∀ j, (f j).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simpa [Finsupp.sum] using le_totalDegree hα

theorem support_card_bound_substitution_evaluation_and_degree_bounds {σ F : Type} [Fintype σ] [CommRing F] (Q : MvPolynomial σ F) :
    Q.support.card ≤ (Q.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have h : Fintype.card Q.support ≤ Fintype.card (σ → Fin (Q.totalDegree + 1)) :=
    Fintype.card_le_of_injective (fun α i => ⟨(α : σ →₀ ℕ) i,
      Nat.lt_succ_of_le ((monomial_le_degreeOf i α.2).trans (degreeOf_le_totalDegree Q i))⟩)
      (fun α β h => Subtype.ext (Finsupp.ext fun i => by simpa using congrFun h i))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

def mv_to_poly_equiv {τ : Type} {s : ℕ} (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ (τ ⊕ Fin s) (rename (Sum.elim (fun k => some (Sum.inl k)) (Option.map Sum.inr)) R)

theorem homogeneous_preserved_under_option_elim {τ : Type} {s g : ℕ} {R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ} (hR : bounded_height_number_field_structure g R) :
    bounded_univariate_poly_of_mv g (mv_to_poly_equiv R) :=
  g_tightness_option_equiv (height_rename_injective_number_field_approximation_and_witt_vectors hR _)

theorem option_elim_map_commutes_with_eval {τ F : Type} [CommRing F] {s : ℕ} (w : τ → F) (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    (mv_to_poly_equiv R).map (subst_as_aeval w : MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom =
      optionEquivLeft F (Fin s) (subst_as_aeval w R) := by
  have h : (Polynomial.mapRingHom (subst_as_aeval w : MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom).comp
      ((optionEquivLeft ℤ (τ ⊕ Fin s)).toRingHom.comp (rename (Sum.elim (fun k => some (Sum.inl k))
        (Option.map Sum.inr))).toRingHom) =
      (optionEquivLeft F (Fin s)).toRingHom.comp (subst_as_aeval w).toRingHom := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | (_ | i) <;> simp [subst_as_aeval, optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C]
  exact RingHom.congr_fun h R

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.pullback_context.substitution_evaluation_and_degree_bounds

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.pullback_context.substitution_evaluation_and_degree_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height bounded_height_framework.V.integral_over_ideal

theorem evaluation_composition_identity_substitution_evaluation_and_degree_bounds {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F) (t : Fin s → K) :
    ring_hom_from_pq (algebraMap F K ∘ c') t = (aeval t).toRingHom.comp
      (subst_as_aeval c' : MvPolynomial (γ' ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom :=
  ringHom_ext (fun r => by simp [ring_hom_from_pq]) (fun i => by rcases i with k | i <;> simp [ring_hom_from_pq, subst_as_aeval])

theorem option_equiv_eval_const {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (t : Fin s → K) (y : K)
    (Q : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) Q).eval₂ (aeval t).toRingHom y = aeval (fun o : Option (Fin s) => o.elim y t) Q := by
  have h : (Polynomial.eval₂RingHom (aeval t).toRingHom y).comp (optionEquivLeft F (Fin s)).toRingHom =
      (aeval (fun o : Option (Fin s) => o.elim y t)).toRingHom :=
    ringHom_ext (fun r => by simp [optionEquivLeft_C])
      (fun i => by rcases i with _ | i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some])
  exact RingHom.congr_fun h Q

def loc_scale {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (q.coeff k * ℓ ^ (D - k)) * Polynomial.X ^ k

theorem aeval_scaled_coeff {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) (k : ℕ) :
    (loc_scale ℓ D q).coeff k = if k ≤ D then q.coeff k * ℓ ^ (D - k) else 0 := by
  rw [loc_scale, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem scaled_polynomial_degree_bound {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) :
    (loc_scale ℓ D q).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem scaled_polynomial_eval_formula {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ℓ : R) (D : ℕ) (q : Polynomial R)
    (y : S) : (loc_scale ℓ D q).eval₂ f (f ℓ * y) = f ℓ ^ D * ∑ k ∈ Finset.range (D + 1), f (q.coeff k) * y ^ k := by
  rw [loc_scale, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow,
    ← pow_sub_mul_pow (f ℓ) hk]
  ring

theorem homogeneous_bound_scaled_polynomial {σ : Type} {m D : ℕ} {ℓ : MvPolynomial σ ℤ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv m q) (hℓ : bounded_height_number_field_structure m ℓ) : bounded_univariate_poly_of_mv (D + m + D * m) (loc_scale ℓ D q) := by
  refine ⟨(scaled_polynomial_degree_bound ℓ D q).trans (by omega), fun k => ?_⟩
  rw [aeval_scaled_coeff]
  split_ifs with hk
  · refine poly_degree_monotone_algebraic_independence_bounding ?_ (valuation_mul_ball_containment_transcendence (hq.2 k) (height_pow_number_field_approximation_and_witt_vectors hℓ (D - k)))
    have := Nat.mul_le_mul_right m (Nat.sub_le D k)
    linarith
  · exact zero_polynomial_satisfies_property _

theorem poly_degree_bound_add_X_pow {σ : Type} {m d : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : bounded_univariate_poly_of_mv m p)
    (hd : d ≤ m) : bounded_univariate_poly_of_mv (m + 1) (Polynomial.X ^ d + p) := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by have := hp.1; omega)), fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  refine height_bound_addition_bound_increases ?_ (hp.2 k)
  split_ifs
  · simpa using height_constant_number_field_approximation_and_witt_vectors (σ := σ) (g := m) (m := 1) (by simpa using Nat.one_le_two_pow)
  · exact zero_polynomial_satisfies_property m

theorem nonvanishing_eval_extension {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F) (t : Fin s → K)
    (h_total_degree_bound_4 : K) (ℓ : MvPolynomial (γ' ⊕ Fin s) ℤ) (d : ℕ) (W : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
    (hW : W.degree = d) (hℓ : subst_as_aeval c' ℓ ≠ 0)
    (exists_orthogonal_nilpotent_element : ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < d →
      b.eval₂ (aeval t).toRingHom h_total_degree_bound_4 = 0 → b = 0) :
    separable_polynomial_condition (algebraMap F K ∘ c') t (ring_hom_from_pq (algebraMap F K ∘ c') t ℓ * h_total_degree_bound_4) W := by
  intro a ha hav k
  by_cases h0 : a = 0
  · simp [h0]
  have he := evaluation_composition_identity_substitution_evaluation_and_degree_bounds c' t
  have block_sign_matrix : a.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hW ▸ ha)
  have hb : ((a.map (subst_as_aeval c').toRingHom).comp (Polynomial.C (subst_as_aeval c' ℓ) * Polynomial.X)).natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_comp_le) ?_
    have h1 : (Polynomial.C (subst_as_aeval c' ℓ) * Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h2 : (a.map (subst_as_aeval c').toRingHom).natDegree ≤ a.natDegree := Polynomial.natDegree_map_le
    calc (a.map (subst_as_aeval c').toRingHom).natDegree * (Polynomial.C (subst_as_aeval c' ℓ) * Polynomial.X).natDegree
        ≤ a.natDegree * 1 := Nat.mul_le_mul h2 h1
      _ < d := by simpa using block_sign_matrix
  have homogeneous_form_eval_diophantine_approximation_main_2 : ((a.map (subst_as_aeval c').toRingHom).comp (Polynomial.C (subst_as_aeval c' ℓ) * Polynomial.X)).eval₂
      (aeval t).toRingHom h_total_degree_bound_4 = 0 := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h1 : (aeval t).toRingHom (subst_as_aeval c' ℓ) = ring_hom_from_pq (algebraMap F K ∘ c') t ℓ := by rw [he]; rfl
    rw [h1, ← he]
    exact hav
  rcases Polynomial.comp_eq_zero_iff.mp (exists_orthogonal_nilpotent_element _ hb homogeneous_form_eval_diophantine_approximation_main_2) with h | ⟨_, h⟩
  · have h1 := congrArg (fun q => q.coeff k) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [he]
    change (aeval t) ((subst_as_aeval c').toRingHom (a.coeff k)) = 0
    rw [h1, map_zero]
  · have h1 := congrArg (fun q => q.coeff 1) h
    simp at h1
    exact absurd h1 hℓ

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.pullback_context.substitution_evaluation_and_degree_bounds

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.pullback_context.substitution_evaluation_and_degree_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height

theorem pderiv_commutes_with_eval_substitution {τ σ F : Type} [CommRing F] [DecidableEq σ] (w : τ → F) (i : σ)
    (R : MvPolynomial (τ ⊕ σ) ℤ) : pderiv i (subst_as_aeval w R) = subst_as_aeval w (pderiv (Sum.inr i) R) := by
  classical
  refine pderiv_aeval_chain_rule_schmidt_bunnell_jacobian _ (Sum.inr i) i (fun j => ?_) R
  rcases j with k | j
  · simp
  · simp [pderiv_X, Pi.single_apply]

def eval_eliminate_index_vars {τ ι : Type} {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ →ₐ[ℤ] MvPolynomial (τ ⊕ Option (Fin s)) ℤ :=
  aeval (Sum.elim (fun k => X (Sum.inl k)) (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o))))

def eval_eliminate_index_vars_field {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (ι ⊕ Option (Fin s)) F →ₐ[F] MvPolynomial (Option (Fin s)) F :=
  aeval (Sum.elim (fun l => C (μ l : F)) X)

theorem eval_elim_commutes_with_substitution {τ ι F : Type} [CommRing F] {s : ℕ} (w : τ → F) (μ : ι → ℕ)
    (R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ) :
    subst_as_aeval w (eval_eliminate_index_vars μ R) = eval_eliminate_index_vars_field μ (subst_as_aeval w R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp [subst_as_aeval, eval_eliminate_index_vars, eval_eliminate_index_vars_field]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    rcases i with k | l | o <;> simp [subst_as_aeval, eval_eliminate_index_vars, eval_eliminate_index_vars_field]

theorem eval_elim_totalDegree_nonincreasing {ι F : Type} [Field F] {s : ℕ} (μ : ι → ℕ) (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    (eval_eliminate_index_vars_field μ R).totalDegree ≤ R.totalDegree :=
  total_degree_bound_under_aeval _ (fun j => by
    rcases j with l | o
    · exact (totalDegree_C _).le.trans zero_le_one
    · exact (totalDegree_X o).le) R

theorem pderiv_commutes_with_eval_elim {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ) (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv none (eval_eliminate_index_vars_field μ R) = eval_eliminate_index_vars_field μ (pderiv (Sum.inr none) R) := by
  classical
  refine pderiv_aeval_chain_rule_schmidt_bunnell_jacobian _ (Sum.inr none) none (fun j => ?_) R
  rcases j with l | o
  · simp
  · simp [pderiv_X, Pi.single_apply]

theorem divisor_totalDegree_le_dividend {σ F : Type} [Field F] {V W : MvPolynomial σ F} (hW : W ≠ 0) (h : V ∣ W) :
    V.totalDegree ≤ W.totalDegree := by
  obtain ⟨q, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hW) (right_ne_zero_of_mul hW)]
  omega

theorem poly_height_le_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv g q)
    (hg : g ≤ g') : bounded_univariate_poly_of_mv g' q :=
  ⟨h.1.trans hg, fun k => poly_degree_monotone_algebraic_independence_bounding hg (h.2 k)⟩

theorem constant_one_genericity {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  simpa using height_constant_number_field_approximation_and_witt_vectors (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.pullback_context.substitution_evaluation_and_degree_bounds
