module
public import Proofs.hilbert_nullstellensatz_extension
public import Proofs.polynomial_split_coefficients

public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial bounded_height_framework_2.V.primcodable_structure
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain.polynomial_coefficient_bounds_2 (split_mv_polynomial subst_coeff_eq_aeval_coeff_height_degree_bounds_2 split_coeff_vanishes_high_degree
  split_coeff_preserves sum_outside_finite_set bounded_degree_poly_polynomial_split_and_degree_bounds bounded_degree_poly_aeval_polynomial_split_and_degree_bounds bounded_degree_poly_ne_zero_polynomial_split_and_degree_bounds torsion_fixed_subgroup)
open Fintype (card)

namespace jacobian_determinant_valuation_bounds

def jacobian_matrix_jacobian_determinant_valuation_bounds {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)

theorem jacobian_det_as_derivation {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (jacobian_matrix_jacobian_determinant_valuation_bounds T q).det else 0 := by
  refine ⟨fun k => ∑ l, (jacobian_matrix_jacobian_determinant_valuation_bounds T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ, fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (jacobian_matrix_jacobian_determinant_valuation_bounds T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (jacobian_matrix_jacobian_determinant_valuation_bounds T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [jacobian_matrix_jacobian_determinant_valuation_bounds, mul_comm] using h
  · simpa [jacobian_matrix_jacobian_determinant_valuation_bounds, mul_comm, hkj, Ne.symm hkj] using h

theorem jacobian_matrix_det_nonzero {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K] [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : jacobian_nondegeneracy_algebraic_independence_bounding T q x) :
    aeval x (jacobian_matrix_jacobian_determinant_valuation_bounds T q).det ≠ 0 := by
  intro det_bound_divisibility
  set M := (jacobian_matrix_jacobian_determinant_valuation_bounds T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← det_bound_divisibility, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, cons_le_sum_pairs, ratio_le_sum_cross⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_outside_finite_set T _ fun l hl => by simp [w, hl]]
    have tendsto_v := congrFun ratio_le_sum_cross ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, jacobian_matrix_jacobian_determinant_valuation_bounds, Matrix.of_apply,
      Pi.zero_apply] at tendsto_v
    rw [← tendsto_v]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine cons_le_sum_pairs (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

def span_power {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)

def monomial_product_jacobian_determinant_valuation_bounds {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, span_power T ρ h j ^ (β j : ℕ)

theorem product_valuation_bound_jacobian_determinant_valuation_bounds {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, bounded_height_number_field_conditions g (ρ i)) (hh : bounded_height_number_field_conditions g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    bounded_height_number_field_conditions (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (monomial_product_jacobian_determinant_valuation_bounds T ρ h β) := by
  have hgen : ∀ j, bounded_height_number_field_conditions g (span_power T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hg (polynomial_l1_norm_height.coeff_bound_variable_coefficient_bound_shift _)
  have := polynomial_l1_norm_height.gheight_finset_prod Finset.univ (fun j => span_power T ρ h j ^ (β j : ℕ)) fun j _ =>
    polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (polynomial_l1_norm_height.pow_ball_containment_algebraic_dependence (hgen j) (β j : ℕ))
  simpa [monomial_product_jacobian_determinant_valuation_bounds] using this

theorem subst_product_distributes {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ) (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (monomial_product_jacobian_determinant_valuation_bounds T ρ h β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) j ^ (β j : ℕ) := by
  simp only [subst, monomial_product_jacobian_determinant_valuation_bounds, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [span_power]

def constraint_vector {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ} (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)

theorem sum_equiv_valuation_bound {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, bounded_height_number_field_conditions b (y β)) :
    bounded_height_number_field_conditions (b + card J * D + card (J → Fin (D + 1))) (constraint_vector y) := by
  have h_nat_degree_bound_3 : ∀ β : J → Fin (D + 1), bounded_height_number_field_conditions (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := polynomial_l1_norm_height.gheight_finset_prod (σ := π ⊕ J) Finset.univ (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (polynomial_l1_norm_height.pow_ball_containment_algebraic_dependence (polynomial_l1_norm_height.coeff_bound_variable_coefficient_bound_shift (Sum.inr j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := polynomial_l1_norm_height.order_bound_sum Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => polynomial_l1_norm_height.coeff_bound_mul_coefficient_bound_shift (polynomial_l1_norm_height.height_rename_height_degree_bounds_2 (hy β) _) (h_nat_degree_bound_3 β)
  simpa [constraint_vector] using this

theorem subst_sum_equiv_eq_aeval {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    subst p (constraint_vector y) = bounded_degree_poly_polynomial_split_and_degree_bounds fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (bounded_degree_poly_polynomial_split_and_degree_bounds _), bounded_degree_poly_aeval_polynomial_split_and_degree_bounds]
  simp only [constraint_vector, map_sum, map_mul, map_prod, map_pow, subst, aeval_rename, aeval_X, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)

def reindex_kappa_iota_psi {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))

def coeff_after_reorder {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename reindex_kappa_iota_psi V)).coeff β

theorem map_sum_equiv_compat {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) : MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename reindex_kappa_iota_psi V)) = sumAlgEquiv κ N O (subst p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ =>
    simp only [subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [reindex_kappa_iota_psi]

theorem coeff_subst_reorder {π N O κ : Type} [CommRing κ] (p : π → κ) (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : subst p (coeff_after_reorder V β) = (sumAlgEquiv κ N O (subst p V)).coeff β := by
  rw [← map_sum_equiv_compat, coeff_map]
  rfl

theorem eval_map_sum_equiv {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp

theorem nonzero_coeff_vanishing {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K] [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : jacobian_nondegeneracy_algebraic_independence_bounding T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (h_w_nonneg : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have kernel_nonzero : W' ≠ 0 := fun h => h_w_nonneg ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, exists_orthogonal_nilpotent_element⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 kernel_nonzero)
  obtain ⟨derivation_on_ideal_derivation_extension_algebraic, norm_quotient_ge_one⟩ := jacobian_det_as_derivation T q
  have key := bounded_height_framework_2.diophantine_approximation_bounds.reduction_axioms.size_bound_class.coefficient_vanishing_under_derivations_main (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (jacobian_matrix_jacobian_determinant_valuation_bounds T q).det derivation_on_ideal_derivation_extension_algebraic (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (jacobian_matrix_det_nonzero T q x hx) norm_quotient_ge_one
    (by rw [hW', eval_map_sum_equiv]; exact hW) (fun β' hβ' => exists_orthogonal_nilpotent_element β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key

theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : matrix_reduction_relation a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, is_match_at⟩ := hS
  have house_pow_le_pow_house : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (h_growth_axioms b)
  have homogeneous_component_id : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := house_pow_le_pow_house b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_mult_jacobian : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := house_pow_le_pow_house g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using house_pow_le_pow_house g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (house_pow_le_pow_house M L _ le_rfl (by nlinarith))
  have h_comap_aeval : G M ≤ G (G M) := by have := homogeneous_component_id (G M); omega
  have h_j_bound_4 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have term_wlvqbu := hmono hg₁
    have := homogeneous_component_id (G (G M))
    change _ ≤ G (G (G M))
    omega
  have fiber_product_construction : id ≤ G := fun b => by have := homogeneous_component_id b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le fiber_product_construction (show 4 ≤ 9 by norm_num) g).trans (is_match_at g))

end jacobian_determinant_valuation_bounds

open jacobian_determinant_valuation_bounds in
theorem base_case_implication_alias : base_case_implication_number_field_approximation_and_witt_vectors := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have h_q_pow_le_rho : ∀ i, bounded_height_number_field_conditions (g + 1) (ρ i) := fun i => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (Nat.le_succ g) (hρ i)
  have hh₀ : bounded_height_number_field_conditions (g + 1) h := polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (Nat.le_succ g) hh
  have left_kernel_of_one_minus_eps : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), bounded_height_number_field_conditions n (monomial_product_jacobian_determinant_valuation_bounds T ρ h β) := fun β => by
    simpa [left_kernel_of_one_minus_eps] using product_valuation_bound_jacobian_determinant_valuation_bounds T ρ h (Nat.le_add_left 1 g) h_q_pow_le_rho hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (split_mv_polynomial (monomial_product_jacobian_determinant_valuation_bounds T ρ h β)).coeff m with hA
  have aeval_coeff_eq : ∀ m β, aeval p (A m β) = (subst p (monomial_product_jacobian_determinant_valuation_bounds T ρ h β)).coeff m :=
    fun m β => (subst_coeff_eq_aeval_coeff_height_degree_bounds_2 _ _ _).symm
  have h_factorization_13 : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, left_kernel_of_one_minus_eps]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι := Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D) (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, h_sum_eq_n⟩ := torsion_fixed_subgroup (fun β => subst p (monomial_product_jacobian_determinant_valuation_bounds T ρ h β)) n
    (fun β m i hi => by rw [subst_coeff_eq_aeval_coeff_height_degree_bounds_2, split_coeff_vanishes_high_degree _ m i ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure β).1.trans_lt hi), map_zero])
    h_factorization_13
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) h_sum_eq_n
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, aeval_coeff_eq, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, h_aeval_eq_zero⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (Nat.le_add_left _ _) (split_coeff_preserves (homogeneous_poly_eval_bound_galois_valuation_analytic_structure β) m)) hex
  have hsum : ∑ β, aeval p (y β) • subst p (monomial_product_jacobian_determinant_valuation_bounds T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← h_aeval_eq_zero m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, aeval_coeff_eq, mul_comm]
  have h_w_nonneg : subst p (constraint_vector y) ≠ 0 := by
    rw [subst_sum_equiv_eq_aeval]
    exact bounded_degree_poly_ne_zero_polynomial_split_and_degree_bounds fun h0 => hβ₀ (congrFun h0 β₀)
  have h_aeval_expr : aeval (Sum.elim (fun j : {i // i ∉ T} => subst p (ρ j))
      fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) (subst p (constraint_vector y)) = 0 := by
    rw [subst_sum_equiv_eq_aeval, bounded_degree_poly_aeval_polynomial_split_and_degree_bounds, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [subst_product_distributes]
  obtain ⟨β, h_alg_indep_apply, h_witness_30⟩ := nonzero_coeff_vanishing T (fun i => subst p (ρ i)) x _ hx _ h_w_nonneg h_aeval_expr
  refine ⟨coeff_after_reorder (constraint_vector y) β, ?_, ?_, ?_⟩
  · have log_height_upper_bound_height_bounds_and_monotonicity := polynomial_power_inequality_witt_vector_valuation_filtration_3 hS hcard hD
    have hb := polynomial_l1_norm_height.sumAlgEquiv_coeff
      (polynomial_l1_norm_height.height_rename_height_degree_bounds_2 (sum_equiv_valuation_bound y hyb) reindex_kappa_iota_psi) β
    refine polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, left_kernel_of_one_minus_eps] at log_height_upper_bound_height_bounds_and_monotonicity ⊢
    exact log_height_upper_bound_height_bounds_and_monotonicity
  · rw [coeff_subst_reorder]
    exact h_alg_indep_apply
  · have existence_special_eigenvector : (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [coeff_subst_reorder, existence_special_eigenvector]
    exact h_witness_30

end bounded_height_framework_2.V.four_distinct_indices
