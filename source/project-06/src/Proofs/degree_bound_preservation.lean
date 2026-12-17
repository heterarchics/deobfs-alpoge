import Proofs.nonvanishing_factorization_chain
import Proofs.companion_matrix_content

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open scoped Matrix

namespace nonvanishing_property_implication

private theorem degree_bound_preserved_under_rename_degree_bound_algebraic_identities {σ : Type} {g : ℕ} {μ : MvPolynomial Unit ℤ} (h : main_estimates_and_descent g μ) :
    main_estimates_and_descent g (rename (fun _ : Unit => (none : Option σ)) μ) := by
  classical
  have hinj : Function.Injective (fun _ : Unit => (none : Option σ)) := fun a b _ => Subsingleton.elim a b
  refine ⟨(totalDegree_rename_le _ μ).trans h.1, le_trans (le_of_eq ?_) h.2⟩
  rw [support_rename_of_injective hinj,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hinj hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ hinj]

private theorem pow_bounded_complexity_framework {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P) (k : ℕ) :
    main_estimates_and_descent (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.max_coeff_pow_le_pow_polynomial_l1_norm_height P k
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

private theorem option_equiv_left_coeff_preserves_degree_bound {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : main_estimates_and_descent g H) (k : ℕ) : main_estimates_and_descent g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

private theorem option_eval2_eq_aeval {σ K : Type} [CommRing K] [Algebra ℤ K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

private theorem vgt_sum_finite {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (h : ∀ i ∈ s, main_estimates_and_descent n (f i)) : main_estimates_and_descent (n + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algebraic_sum_product_matrix.zero_has_property n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact algebraic_sum_product_matrix.degree_add_height_degree_bounds_2
      (algebraic_sum_product_matrix.integrality_degree_monotone_polynomial_homogenization_lift (Nat.le_add_right _ _) (h a (Finset.mem_insert_self a s)))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem height_matrix_product {σ ι : Type} [Fintype ι] {a b : ℕ} (A B : Matrix ι ι (MvPolynomial σ ℤ))
    (hA : ∀ i j, main_estimates_and_descent a (A i j)) (hB : ∀ i j, main_estimates_and_descent b (B i j)) (i j : ι) :
    main_estimates_and_descent (a + b + Fintype.card ι) ((A * B) i j) := by
  have h := vgt_sum_finite Finset.univ (fun l => A i l * B l j) (a + b)
    fun l _ => algebraic_sum_product_matrix.product_degree_bound_homogenization_degree_bounds_2 (hA i l) (hB l j)
  rw [Finset.card_univ] at h
  rw [Matrix.mul_apply]
  exact h

private theorem height_matrix_power {σ ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ}
    (A : Matrix ι ι (MvPolynomial σ ℤ)) (hA : ∀ i j, main_estimates_and_descent a (A i j)) (j : ℕ) (i l : ι) :
    main_estimates_and_descent (j * (a + Fintype.card ι)) ((A ^ j) i l) := by
  induction j generalizing i l with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact algebraic_sum_product_matrix.one_has_property _
    · exact algebraic_sum_product_matrix.zero_has_property _
  | succ j ih =>
    rw [pow_succ]
    refine algebraic_sum_product_matrix.integrality_degree_monotone_polynomial_homogenization_lift (le_of_eq ?_) (height_matrix_product _ _ ih hA i l)
    ring

private theorem companion_matrix_eigenvalue {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K) (q : Polynomial R)
    (hq : q.Monic) (α : K) (hα : q.eval₂ φ α = 0) (i : Fin q.natDegree) :
    ∑ k : Fin q.natDegree, φ (algebraic_sum_product_matrix.companion_matrix_hensel_lift_main_2_3 q i k) * α ^ (k : ℕ) = α ^ ((i : ℕ) + 1) := by
  by_cases hd : (i : ℕ) + 1 = q.natDegree
  · have hk : ∀ k : Fin q.natDegree,
        φ (algebraic_sum_product_matrix.companion_matrix_hensel_lift_main_2_3 q i k) * α ^ (k : ℕ) = -(φ (q.coeff k) * α ^ (k : ℕ)) := by
      intro k
      have kernel_nonzero : (i : ℕ) + 1 ≠ k := by omega
      simp only [algebraic_sum_product_matrix.companion_matrix_hensel_lift_main_2_3, kernel_nonzero, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k => φ (q.coeff k) * α ^ k)]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hq, map_one,
      one_mul] at hα
    rw [hd]
    linear_combination -hα
  · have hlt : (i : ℕ) + 1 < q.natDegree := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [algebraic_sum_product_matrix.companion_matrix_hensel_lift_main_2_3]
    · intro k _ hk
      have kernel_nonzero : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [algebraic_sum_product_matrix.companion_matrix_hensel_lift_main_2_3, kernel_nonzero, hd]
    · simp

private theorem matrix_power_eigenvector {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι] (T : Matrix ι ι S)
    (u : ι → S) (α : S) (h : T *ᵥ u = α • u) (j : ℕ) : (T ^ j) *ᵥ u = α ^ j • u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]

private theorem matrix_vector_mul_distributes_over_sum {S ι κ : Type} [CommRing S] [Fintype ι] (s : Finset κ) (r : κ → S)
    (A : κ → Matrix ι ι S) (u : ι → S) : (∑ j ∈ s, r j • A j) *ᵥ u = ∑ j ∈ s, r j • (A j *ᵥ u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, Matrix.smul_mulVec, ih]

private theorem root_implies_coefficient_divisibility {S : Type} [CommRing S] [IsDomain S] (p : Polynomial S) (t : S)
    (ht : t ≠ 0) (hp : p.eval t = 0) (n : ℕ) (hn : ∀ d < n, p.coeff d = 0) : t ∣ p.coeff n := by
  obtain ⟨q, rfl⟩ := Polynomial.X_pow_dvd_iff.2 hn
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hp
  have hq : q.eval t = 0 := (mul_eq_zero.1 hp).resolve_left (pow_ne_zero _ ht)
  rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  have h := congrArg (Polynomial.eval t) (Polynomial.divX_mul_X_add q)
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hq] at h
  exact ⟨-(q.divX.eval t), by linear_combination h⟩

end nonvanishing_property_implication

open nonvanishing_property_implication in
theorem main_nonvanishing_implication : transcendence_height_bound_framework.nonvanishing_property_implication := by
  intro hχ g k σ _ _ θ Φ Ψ hθ hΦ hΨ
  classical
  obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hθ
  set φ : MvPolynomial σ ℤ →+* MvPolynomial σ k := (aeval (X : σ → MvPolynomial σ k)).toRingHom with phi_def
  have hφ : ∀ p, φ p = map (Int.castRingHom k) p := fun p => by
    rw [phi_def]
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp]; simp
  have h_integral_inj_hom : Function.Injective φ := by
    have h : (φ : MvPolynomial σ ℤ → MvPolynomial σ k) = map (Int.castRingHom k) := funext hφ
    rw [h]
    exact map_injective _ (Int.castRingHom k).injective_int
  have hRb := degree_bound_preserved_under_rename_degree_bound_algebraic_identities (σ := σ) mu_factor
  set P := optionEquivLeft ℤ σ (rename (fun _ : Unit => (none : Option σ)) μ) with h_p_def_2
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2
    ((map_ne_zero_iff _ (rename_injective _ fun a b _ => Subsingleton.elim a b)).2 hμ0)
  have h_eval_zero : P.eval₂ φ (C θ) = 0 := by
    have h : ∀ q : MvPolynomial Unit ℤ, aeval (fun o : Option σ => o.elim (C θ) (X : σ → MvPolynomial σ k))
        (rename (fun _ : Unit => (none : Option σ)) q) = C (aeval (fun _ : Unit => θ) q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp [hp]
    rw [phi_def, h_p_def_2, option_eval2_eq_aeval, h, poly_vanishing_at_theta, map_zero]
  have total_coeff_degree_inst : P.natDegree ≤ g := by
    rw [h_p_def_2, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ none).trans hRb.1
  have hd : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, Polynomial.eval₂_C] at h_eval_zero
    refine hP0 ?_
    rw [hC, (map_eq_zero_iff φ h_integral_inj_hom).1 h_eval_zero, map_zero]
  set c := P.leadingCoeff
  have hc0 : φ c ≠ 0 := (map_ne_zero_iff φ h_integral_inj_hom).2 (Polynomial.leadingCoeff_ne_zero.2 hP0)
  have hcb : main_estimates_and_descent g c := option_equiv_left_coeff_preserves_degree_bound hRb _
  set W := P.integralNormalization with h_span_2
  have h_int_structure : W.Monic := Polynomial.monic_integralNormalization hP0
  have w_integral_x : W.natDegree = P.natDegree := Polynomial.natDegree_integralNormalization
  have h_bound_58 : ∀ j, main_estimates_and_descent (g * g) (W.coeff j) := fun j => by
    rw [h_span_2, Polynomial.integralNormalization_coeff]
    split_ifs
    · exact algebraic_sum_product_matrix.one_has_property _
    · have h := algebraic_sum_product_matrix.product_degree_bound_homogenization_degree_bounds_2 (option_equiv_left_coeff_preserves_degree_bound hRb j)
        (pow_bounded_complexity_framework (option_equiv_left_coeff_preserves_degree_bound hRb P.natDegree) (P.natDegree - 1 - j))
      refine algebraic_sum_product_matrix.integrality_degree_monotone_polynomial_homogenization_lift ?_ h
      have ht : (P.natDegree - 1 - j) + 1 ≤ g := by omega
      calc g + (P.natDegree - 1 - j) * g = ((P.natDegree - 1 - j) + 1) * g := by ring
        _ ≤ g * g := Nat.mul_le_mul_right g ht
  set α : MvPolynomial σ k := φ c * C θ with h_alpha_def
  have h_dvd_factor : W.eval₂ φ α = 0 := by
    have h := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd φ (C θ)
    rw [h_eval_zero, mul_zero] at h
    exact h
  set T := algebraic_sum_product_matrix.companion_matrix_hensel_lift_main_2_3 W
  have h_t_upper : ∀ a b, main_estimates_and_descent (g * g) (T a b) := algebraic_sum_product_matrix.companion_matrix_entries_content_bounded W h_bound_58
  set u : Fin W.natDegree → MvPolynomial σ k := fun i => α ^ (i : ℕ) with hu_def
  have h_mem_filter : (T.map φ) *ᵥ u = α • u := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← pow_succ']
    exact companion_matrix_eigenvalue φ W h_int_structure α h_dvd_factor i
  set Q := optionEquivLeft ℤ σ Φ with q_zero_eq
  have h_aeval_bound : Q.natDegree ≤ g := by
    rw [q_zero_eq, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ none).trans hΦ.1
  set M : Matrix (Fin W.natDegree) (Fin W.natDegree) (MvPolynomial σ ℤ) :=
    ∑ j ∈ Finset.range (g + 1), (c ^ (g - j) * Q.coeff j) • T ^ j with matrix_def_proof
  have he : Fintype.card (Fin W.natDegree) ≤ g := by
    rw [Fintype.card_fin, w_integral_x]
    exact total_coeff_degree_inst
  have hMb : ∀ a b, main_estimates_and_descent ((g + 1) ^ 3) (M a b) := by
    intro a b
    rw [matrix_def_proof, Matrix.sum_apply]
    refine algebraic_sum_product_matrix.integrality_degree_monotone_polynomial_homogenization_lift ?_ (vgt_sum_finite _ _ (g * g + g + g * (g * g + g)) fun j hj => ?_)
    · rw [Finset.card_range]
      nlinarith
    · have hj : j ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [Matrix.smul_apply, smul_eq_mul]
      refine algebraic_sum_product_matrix.integrality_degree_monotone_polynomial_homogenization_lift ?_ (algebraic_sum_product_matrix.product_degree_bound_homogenization_degree_bounds_2
        (algebraic_sum_product_matrix.product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework hcb (g - j)) (option_equiv_left_coeff_preserves_degree_bound hΦ j))
        (height_matrix_power T h_t_upper j a b))
      have h1 : (g - j) * g ≤ g * g := Nat.mul_le_mul_right g (Nat.sub_le g j)
      have h2 : j * (g * g + Fintype.card (Fin W.natDegree)) ≤ g * (g * g + g) :=
        Nat.mul_le_mul hj (by omega)
      omega
  have h_map_split_aeval : M.map φ = ∑ j ∈ Finset.range (g + 1), φ (c ^ (g - j) * Q.coeff j) • (T.map φ) ^ j := by
    ext a b
    simp only [matrix_def_proof, Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul,
      ← Matrix.map_pow]
  have hsum : ∑ j ∈ Finset.range (g + 1), φ (c ^ (g - j) * Q.coeff j) * α ^ j = φ c ^ g * Ψ := by
    have injectivity_proof : Ψ = Q.eval₂ φ (C θ) := by rw [phi_def, q_zero_eq, option_eval2_eq_aeval]
    rw [injectivity_proof, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le h_aeval_bound), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [map_mul, map_pow, h_alpha_def, mul_pow, ← pow_sub_mul_pow (φ c) hj']
    ring
  have h_mul_vec_zero : (M.map φ) *ᵥ u = (φ c ^ g * Ψ) • u := by
    rw [h_map_split_aeval, matrix_vector_mul_distributes_over_sum, ← hsum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [matrix_power_eigenvector _ u α h_mem_filter j, smul_smul]
  have hu0 : u ≠ 0 := fun h => by
    have h1 := congrFun h ⟨0, by omega⟩
    simp [hu_def] at h1
  have height_of_finite_family_nonneg : φ c ^ g * Ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hc0) hΨ
  have h_chi_ne_zero : (M.charpoly.map φ).eval (φ c ^ g * Ψ) = 0 := by
    rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, ?_⟩
    rw [Matrix.sub_mulVec, h_mul_vec_zero]
    funext x
    simp [Matrix.scalar_apply]
  have hdvd : φ c ^ g * Ψ ∣ φ M.charpoly.trailingCoeff := by
    have h := root_implies_coefficient_divisibility (M.charpoly.map φ) _ height_of_finite_family_nonneg h_chi_ne_zero M.charpoly.natTrailingDegree
      fun d hd => by rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd, map_zero]
    rw [Polynomial.coeff_map] at h
    exact h
  have hB := hχ M ((g + 1) ^ 3) hMb
  refine ⟨M.charpoly.trailingCoeff, Polynomial.trailingCoeff_nonzero_iff_nonzero.2 (Matrix.charpoly_monic M).ne_zero,
    algebraic_sum_product_matrix.integrality_degree_monotone_polynomial_homogenization_lift ?_ (hB.2 _), ?_⟩
  · have h3 : Fintype.card (Fin W.natDegree) + (g + 1) ^ 3 + 1 ≤ (g + 2) ^ 3 := by nlinarith
    calc (Fintype.card (Fin W.natDegree) + (g + 1) ^ 3 + 1) ^ 2 ≤ ((g + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (g + 2) ^ 6 := by ring
  · rw [← hφ]
    exact (dvd_mul_left Ψ (φ c ^ g)).trans hdvd

end bounded_height_framework.transcendence_height_bound_framework
