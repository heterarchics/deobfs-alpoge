module
public import Proofs.height_bound_descent
public import Proofs.fast_growing_iterate_bounds
public import Proofs.mv_polynomial_l1_norm
public import Proofs.coefficient_vanishing_derivations

public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace polynomial_coefficient_bounds_2

def split_mv_polynomial {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem subst_eq_map_aeval_split {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (split_mv_polynomial Q) := by
  unfold subst split_mv_polynomial
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem subst_coeff_eq_aeval_homogeneous {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((split_mv_polynomial Q).coeff m) := by
  rw [subst_eq_map_aeval_split, coeff_map]
  rfl

theorem sumAlgEquiv_coeff_coeff_algebraic_independence_bounding {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    ((sumAlgEquiv R S₁ S₂ V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem sum_elim_degree_add {S₁ S₂ : Type} (β : S₁ →₀ ℕ) (γ : S₂ →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem split_coeff_total_degree_bound {R S₁ S₂ : Type} [CommSemiring R] (V : MvPolynomial (S₁ ⊕ S₂) R)
    (β : S₁ →₀ ℕ) : ((sumAlgEquiv R S₁ S₂ V).coeff β).totalDegree ≤ V.totalDegree := by
  refine Finset.sup_le fun γ hγ => ?_
  rw [mem_support_iff, sumAlgEquiv_coeff_coeff_algebraic_independence_bounding] at hγ
  have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (mem_support_iff.2 hγ)
  rw [sum_elim_degree_add] at hle
  change γ.degree ≤ _
  omega

theorem split_coeff_vanishes_high_degree {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (split_mv_polynomial Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree := le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [split_mv_polynomial, bounded_poly_closure_properties.sumAlgEquiv_coeff_coeff_algebraic_independence_bounding] using key

theorem split_coeff_preserves {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ} (hQ : main_estimates_and_descent g Q)
    (m : ι →₀ ℕ) : main_estimates_and_descent g ((split_mv_polynomial Q).coeff m) :=
  bounded_poly_closure_properties.height_sum_alg_equiv_coeff (bounded_poly_closure_properties.height_rename_algebraic_independence_bounding hQ _) m

def jacobian_matrix_complement_polynomial_split_and_degree_bounds {ι F : Type} [CommRing F] (T : Finset ι) (q : ι → MvPolynomial ι F) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι F) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem sum_outside_finite_set {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem jacobian_det_nonzero_polynomial_split_and_degree_bounds {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) (x : ι → F) (hx : jacobian_nondegeneracy_algebraic_independence_bounding T q x) : aeval x (jacobian_matrix_complement_polynomial_split_and_degree_bounds T q).det ≠ 0 := by
  intro det_bound_divisibility
  set M := (jacobian_matrix_complement_polynomial_split_and_degree_bounds T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← det_bound_divisibility, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, cons_le_sum_pairs, fatou_component⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_outside_finite_set T _ fun l hl => by simp [w, hl]]
    have tendsto_v := congrFun fatou_component ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, jacobian_matrix_complement_polynomial_split_and_degree_bounds, Matrix.of_apply,
      Pi.zero_apply] at tendsto_v
    rw [← tendsto_v]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine cons_le_sum_pairs (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

theorem jacobian_derivate_determinant {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (q : ι → MvPolynomial ι F) : ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι F) (MvPolynomial ι F),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (jacobian_matrix_complement_polynomial_split_and_degree_bounds T q).det else 0 := by
  refine ⟨fun k => ∑ l, (jacobian_matrix_complement_polynomial_split_and_degree_bounds T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ, fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (jacobian_matrix_complement_polynomial_split_and_degree_bounds T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (jacobian_matrix_complement_polynomial_split_and_degree_bounds T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [jacobian_matrix_complement_polynomial_split_and_degree_bounds, mul_comm] using h
  · simpa [jacobian_matrix_complement_polynomial_split_and_degree_bounds, mul_comm, hkj, Ne.symm hkj] using h

theorem sumAlgEquiv_eval_commute {N R ι F : Type} [CommRing F] (z : N → MvPolynomial ι F) (e : R → ι)
    (W : MvPolynomial (N ⊕ R) F) :
    eval z (map (rename e).toRingHom (sumAlgEquiv F N R W)) = aeval (Sum.elim z fun r => X (e r)) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

def fin_to_finsupp_polynomial_split_and_degree_bounds {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem fin_to_finsupp_injective_polynomial_split_and_degree_bounds {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (fin_to_finsupp_polynomial_split_and_degree_bounds : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [fin_to_finsupp_polynomial_split_and_degree_bounds] using DFunLike.congr_fun h j)

def bounded_degree_poly_polynomial_split_and_degree_bounds {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (fin_to_finsupp_polynomial_split_and_degree_bounds β) (a β)

theorem bounded_degree_poly_coeff_polynomial_split_and_degree_bounds {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (bounded_degree_poly_polynomial_split_and_degree_bounds a).coeff (fin_to_finsupp_polynomial_split_and_degree_bounds β) = a β := by
  classical
  rw [bounded_degree_poly_polynomial_split_and_degree_bounds, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (fin_to_finsupp_injective_polynomial_split_and_degree_bounds h) hβ'
  · simp

theorem bounded_degree_poly_coeff_zero_or_from_data {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} (a : (κ → Fin (D + 1)) → F)
    (α : κ →₀ ℕ) : (bounded_degree_poly_polynomial_split_and_degree_bounds a).coeff α = 0 ∨ ∃ β, (bounded_degree_poly_polynomial_split_and_degree_bounds a).coeff α = a β := by
  classical
  by_cases h : ∃ β : κ → Fin (D + 1), fin_to_finsupp_polynomial_split_and_degree_bounds β = α
  · obtain ⟨β, rfl⟩ := h
    exact .inr ⟨β, bounded_degree_poly_coeff_polynomial_split_and_degree_bounds a β⟩
  · refine .inl ?_
    rw [bounded_degree_poly_polynomial_split_and_degree_bounds, coeff_sum]
    exact Finset.sum_eq_zero fun β _ => by
      rw [coeff_monomial]
      exact ite_eq_right_iff.2 fun h' => (h ⟨β, h'⟩).elim

theorem bounded_degree_poly_total_degree_bound {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) : (bounded_degree_poly_polynomial_split_and_degree_bounds a).totalDegree ≤ card κ * D := by
  classical
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, (fin_to_finsupp_polynomial_split_and_degree_bounds β) j = ∑ j, (β j : ℕ) := by simp [fin_to_finsupp_polynomial_split_and_degree_bounds]
    _ ≤ ∑ _j : κ, D := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (β j).2
    _ = card κ * D := by simp

theorem bounded_degree_poly_aeval_polynomial_split_and_degree_bounds {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A] [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (bounded_degree_poly_polynomial_split_and_degree_bounds a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [bounded_degree_poly_polynomial_split_and_degree_bounds, aeval_monomial, Finsupp.prod_fintype, fin_to_finsupp_polynomial_split_and_degree_bounds, Algebra.smul_def]

theorem bounded_degree_poly_ne_zero_polynomial_split_and_degree_bounds {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ} {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : bounded_degree_poly_polynomial_split_and_degree_bounds a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := bounded_degree_poly_coeff_polynomial_split_and_degree_bounds a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)


def extended_generator_map_polynomial_split_and_degree_bounds {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

def product_of_extended_generators {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, extended_generator_map_polynomial_split_and_degree_bounds T ρ l j ^ (β j : ℕ)

theorem product_generators_degree_bound {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {g D : ℕ} (hg : 1 ≤ g) (hρ : ∀ i, main_estimates_and_descent g (ρ i))
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    main_estimates_and_descent (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (product_of_extended_generators T ρ l β) := by
  have hgen : ∀ j, main_estimates_and_descent g (extended_generator_map_polynomial_split_and_degree_bounds T ρ l j) := by
    rintro (i | o)
    · exact hρ i
    · exact bounded_poly_closure_properties.poly_degree_monotone_algebraic_independence_bounding hg (bounded_poly_closure_properties.poly_variable_degree_bound _)
  have := bounded_poly_closure_properties.height_finset_prod_algebraic_independence_bounding Finset.univ (fun j => extended_generator_map_polynomial_split_and_degree_bounds T ρ l j ^ (β j : ℕ)) fun j _ =>
    bounded_poly_closure_properties.poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (bounded_poly_closure_properties.height_pow_algebraic_independence_bounding (hgen j) (β j : ℕ))
  simpa [product_of_extended_generators] using this

theorem subst_product_generators {π ι F : Type} [Fintype ι] [DecidableEq ι] [CommRing F] (p : π → F) (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) {D : ℕ} (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (product_of_extended_generators T ρ l β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => X (o.elim l Subtype.val)) j ^ (β j : ℕ) := by
  simp only [subst, product_of_extended_generators, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | o <;> simp [extended_generator_map_polynomial_split_and_degree_bounds]

theorem exists_nonzero_finitely_supported_orthogonal {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F] (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0) (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (fin_to_finsupp_polynomial_split_and_degree_bounds m)
  have existence_of_differentiable_determinant_function : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot existence_of_differentiable_determinant_function
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have mem_map_witness : m = fin_to_finsupp_polynomial_split_and_degree_bounds fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [fin_to_finsupp_polynomial_split_and_degree_bounds]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [mem_map_witness]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

theorem ht_nonneg_height_degree_bounds_3 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem height_zero_height_bound_algebraic_independence {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht]

theorem schmidt_subspace_bound_polynomial_split_and_degree_bounds {π ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [NumberField F] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F) (l : ι) {D : ℕ}
    (a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F) (r : ℝ) (hx : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst p (ρ i)) x)
    (ha : a ≠ 0) (hr : ∀ β, ht (a β) ≤ r) (hr0 : 0 ≤ r)
    (hsum : ∑ β, a β • subst p (product_of_extended_generators T ρ l β) = 0) :
    height_bound_exists_diophantine_approximation_framework_2 (card ({i // i ∉ T} ⊕ Option T) * D) r fun o : Option T => o.elim (x l) fun t => x t := by
  set q : ι → MvPolynomial ι F := fun i => subst p (ρ i) with hq
  set e : Option T → ι := fun o => o.elim l Subtype.val with he
  set W := bounded_degree_poly_polynomial_split_and_degree_bounds a with h_span_2
  have hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) fun o => X (e o)) W = 0 := by
    rw [h_span_2, bounded_degree_poly_aeval_polynomial_split_and_degree_bounds, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_product_generators]
  set W' := sumAlgEquiv F {i // i ∉ T} (Option T) W with hW'
  have kernel_nonzero : W' ≠ 0 := fun h => bounded_degree_poly_ne_zero_polynomial_split_and_degree_bounds ha ((sumAlgEquiv F _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, exists_orthogonal_nilpotent_element⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 kernel_nonzero)
  obtain ⟨derivation_on_ideal_derivation_extension_algebraic, norm_quotient_ge_one⟩ := jacobian_derivate_determinant T q
  have key := bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.size_bound_class.coefficient_vanishing_under_derivations_main (MvPolynomial ι F) F {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (jacobian_matrix_complement_polynomial_split_and_degree_bounds T q).det derivation_on_ideal_derivation_extension_algebraic (map (rename e).toRingHom W') β
    (fun j => hx.1 j j.2) (jacobian_det_nonzero_polynomial_split_and_degree_bounds T q x hx) norm_quotient_ge_one
    (by rw [hW', sumAlgEquiv_eval_commute]; exact hW) (fun β' hβ' => exists_orthogonal_nilpotent_element β' (support_map_subset _ _ hβ'))
  refine ⟨W'.coeff β, mem_support_iff.1 hβ, ?_, fun α => ?_, ?_⟩
  · exact (split_coeff_total_degree_bound W β).trans (bounded_degree_poly_total_degree_bound a)
  · rw [hW', sumAlgEquiv_coeff_coeff_algebraic_independence_bounding]
    rcases bounded_degree_poly_coeff_zero_or_from_data a (Finsupp.sumElim β α) with h | ⟨β', h⟩
    · rw [h, height_zero_height_bound_algebraic_independence]; exact hr0
    · rw [h]; exact hr β'
  · rw [coeff_map] at key
    change aeval x (rename e (W'.coeff β)) = 0 at key
    rw [aeval_rename] at key
    have existence_special_eigenvector : (fun o : Option T => o.elim (x l) fun t => x t) = x ∘ e := by
      funext o
      cases o <;> rfl
    rw [← coe_aeval_eq_eval, existence_special_eigenvector]
    exact key

end polynomial_coefficient_bounds_2
open polynomial_coefficient_bounds_2 in
theorem height_module_instance_height_bound_descent_and_lift : polynomial_coefficient_bounds_2 := by
  classical
  intro G G' hL hK g F π ι _ _ _ _ p T ρ x hcard hρ hx l
  have hG := hL.1
  have hg1 : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have left_kernel_of_one_minus_eps : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set vec_to_int := card ({i // i ∉ T} ⊕ Option T) with h_extra_11
  set D := (vec_to_int * g + 1) ^ card ι with hD
  set n := vec_to_int * (D * g) with hn
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), main_estimates_and_descent n (product_of_extended_generators T ρ l β) :=
    fun β => product_generators_degree_bound T ρ l hg1 hρ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (split_mv_polynomial (product_of_extended_generators T ρ l β)).coeff m with hA
  have aeval_coeff_eq : ∀ m β, aeval p (A m β) = (subst p (product_of_extended_generators T ρ l β)).coeff m :=
    fun m β => (subst_coeff_eq_aeval_homogeneous _ _ _).symm
  have h_factorization_11 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hle : n + 1 ≤ (vec_to_int * g + 1) * (D + 1) := by
      calc n + 1 ≤ vec_to_int * (D * g) + (vec_to_int * g + D + 1) := by omega
        _ = (vec_to_int * g + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ ((vec_to_int * g + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) (by positivity)
      _ = (D + 1) ^ vec_to_int := by rw [left_kernel_of_one_minus_eps, pow_succ']
  obtain ⟨a₀, ha₀, h_sum_eq_n⟩ := exists_nonzero_finitely_supported_orthogonal (fun β => subst p (product_of_extended_generators T ρ l β)) n
    (fun β m i hi => by rw [subst_coeff_eq_aeval_homogeneous, split_coeff_vanishes_high_degree _ m i ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure β).1.trans_lt hi), map_zero])
    h_factorization_11
  have hex : ∃ a : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → F, a ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * a β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι F => P.coeff m) h_sum_eq_n
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι F).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, aeval_coeff_eq, mul_comm]
  set g₁ := (D + 1) ^ vec_to_int + n with hg₁
  obtain ⟨a, ha, h_approx_bound_12, h_aeval_eq_zero⟩ := hK g₁ F π (ι →₀ ℕ) _ p A
    (by simp only [Fintype.card_fun, Fintype.card_fin, hg₁]; convert Nat.le_add_right _ n using 2)
    (fun m β => bounded_poly_closure_properties.poly_degree_monotone_algebraic_independence_bounding (by omega) (split_coeff_preserves (homogeneous_poly_eval_bound_galois_valuation_analytic_structure β) m)) hex
  have hsum : ∑ β, a β • subst p (product_of_extended_generators T ρ l β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : F)).trans (by simp)
    rw [← h_aeval_eq_zero m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, aeval_coeff_eq, mul_comm]
  have hr0 : (0 : ℝ) ≤ 1 + ∑ k, ht (p k) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ht_nonneg_height_degree_bounds_3 (p k))
  obtain ⟨H, h_alg_indep_apply, h_property, polynomial_eval_result, h_witness_23⟩ :=
    schmidt_subspace_bound_polynomial_split_and_degree_bounds p T ρ x l a _ hx ha h_approx_bound_12 (mul_nonneg (Nat.cast_nonneg _) hr0) hsum
  have h_vec_le_g : vec_to_int ≤ G^[1] g := by
    rw [left_kernel_of_one_minus_eps]
    exact hG.c_plus_8_le_C (i := 0) hcard hg1
  have h4 : D ≤ G^[4] g :=
    hG.two_pow_q_le_C (hG.c_plus_8_le_C (hG.entropy_subadditive h_vec_le_g (hG.le_iterate_self 1 g)) (hG.up (i := 0) hg1 (by norm_num)))
      (hG.up (i := 0) hcard (by norm_num))
  have h5 : D + 1 ≤ G^[5] g := hG.c_plus_8_le_C h4 (hG.up (i := 0) hg1 (by norm_num))
  have h7 : g₁ ≤ G^[7] g :=
    hG.c_plus_8_le_C (hG.two_pow_q_le_C h5 (hG.up h_vec_le_g (by norm_num)))
      (hG.entropy_subadditive (hG.up h_vec_le_g (by norm_num)) (hG.entropy_subadditive h4 (hG.le_iterate_self 4 g)))
  have h_pos_zero_two : G g₁ ≤ G' g := hL.le (hG.iterate_bound_apply_g h7) (by norm_num)
  have total_coeff_degree : vec_to_int * D ≤ G' g := hL.le (hG.entropy_subadditive (hG.up h_vec_le_g (by norm_num)) h4) (by norm_num)
  exact ⟨H, h_alg_indep_apply, h_property.trans total_coeff_degree,
    fun α => (polynomial_eval_result α).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_pos_zero_two) hr0), h_witness_23⟩

end bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
