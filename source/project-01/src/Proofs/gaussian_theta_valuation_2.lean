module
public import Proofs.gaussian_theta_algebraic
public import Proofs.positive_m_gaussian_property
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

section Descent

variable {ι : Type} [Fintype ι]

private theorem valuation_pow_gaussian_theta_transformations {d : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) (n : ℕ) :
    is_polynomial_of_degree (d * n) (F ^ n) := by
  induction n with
  | zero => simpa using degree_algebraMap_eq_zero (g := g) 1
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact ih.mul hF

private theorem product_preserves_bound {κ : Type*} (s : Finset κ) {d : κ → ℕ} {G : κ → localized_ring_gaussian_theta_transformations g}
    (h : ∀ i ∈ s, is_polynomial_of_degree (d i) (G i)) : is_polynomial_of_degree (∑ i ∈ s, d i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_algebraMap_eq_zero (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem valuation_sum_gaussian_theta_transformations {κ : Type*} (s : Finset κ) {d : ℕ} {G : κ → localized_ring_gaussian_theta_transformations g}
    (h : ∀ i ∈ s, is_polynomial_of_degree d (G i)) : is_polynomial_of_degree d (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_element_has_degree_zero_in_localized_ring (g := g) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem valuation_homogeneous_aeval {S : Type*} [CommRing S] [Algebra S (localized_ring_gaussian_theta_transformations g)]
    (h0 : ∀ c : S, is_polynomial_of_degree 0 (algebraMap S (localized_ring_gaussian_theta_transformations g) c)) {k : ℕ} {F : ι → localized_ring_gaussian_theta_transformations g}
    (hF : ∀ i, is_polynomial_of_degree k (F i)) {e : ℕ} {R : MvPolynomial ι S} (hR : R.IsHomogeneous e) :
    is_polynomial_of_degree (k * e) (MvPolynomial.aeval F R) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine valuation_sum_gaussian_theta_transformations _ fun s hs => ?_
  have total_coeff_degree : ∑ i, s i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hR.degree_eq_sum_deg_support hs).symm
  have h1 := (h0 (R.coeff s)).mul
    (product_preserves_bound Finset.univ fun i _ => valuation_pow_gaussian_theta_transformations (hF i) (s i))
  rwa [zero_add, ← Finset.mul_sum, total_coeff_degree] at h1

omit [Fintype ι] in
private theorem integral_element_polynomial_relation_gaussian_theta_transformations {S : Type*} [CommRing S] [Algebra S (localized_ring_gaussian_theta_transformations g)]
    {F : ι → localized_ring_gaussian_theta_transformations g} {P : localized_ring_gaussian_theta_transformations g} (h : IsIntegral (Algebra.adjoin S (Set.range F)) P) :
    ∃ (m : ℕ) (R : ℕ → MvPolynomial ι S),
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0 := by
  obtain ⟨p, hp, hpP⟩ := h
  have hc : ∀ j, ∃ R : MvPolynomial ι S, MvPolynomial.aeval F R = (p.coeff j : localized_ring_gaussian_theta_transformations g) := by
    intro j
    have hj : (p.coeff j : localized_ring_gaussian_theta_transformations g) ∈ (MvPolynomial.aeval (R := S) F).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨R, hR⟩ := hj
    exact ⟨R, hR⟩
  choose R hR using hc
  refine ⟨p.natDegree, R, ?_⟩
  rw [hp.as_sum] at hpP
  simpa [Polynomial.eval₂_finsetSum, hR] using hpP

private theorem homogeneous_component_integral_relation {S : Type*} [CommRing S] [Algebra S (localized_ring_gaussian_theta_transformations g)]
    (h0 : ∀ c : S, is_polynomial_of_degree 0 (algebraMap S (localized_ring_gaussian_theta_transformations g) c)) {k T : ℕ} (hk : 0 < k)
    {F : ι → localized_ring_gaussian_theta_transformations g} (hF : ∀ i, is_polynomial_of_degree k (F i)) {P : localized_ring_gaussian_theta_transformations g} (hP : is_polynomial_of_degree (k * T) P)
    {m : ℕ} {R : ℕ → MvPolynomial ι S}
    (h : P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0) :
    P ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval F (MvPolynomial.homogeneousComponent ((m - j) * T) (R j)) * P ^ j = 0 := by
  classical
  set N := ∑ j ∈ Finset.range m, (R j).totalDegree + 1 with hN
  have h_s_eq_2 : ∀ j ∈ Finset.range m,
      ∑ e ∈ Finset.range N, MvPolynomial.homogeneousComponent e (R j) = R j := by
    intro j hj
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (R j)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun e he coroot_commutes_with_other_e => ?_).symm
    · have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _) hj
      omega
    · refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
      simp only [Finset.mem_range] at coroot_commutes_with_other_e
      omega
  let G : ℕ → localized_ring_gaussian_theta_transformations g := fun d => (if d = k * T * m then P ^ m else 0) +
    ∑ j ∈ Finset.range m, ∑ e ∈ Finset.range N,
      if k * e + k * T * j = d then MvPolynomial.aeval F (MvPolynomial.homogeneousComponent e (R j)) * P ^ j
      else 0
  have hG : ∀ d, is_polynomial_of_degree d (G d) := by
    intro d
    refine is_polynomial_of_degree.add ?_ (valuation_sum_gaussian_theta_transformations _ fun j _ => valuation_sum_gaussian_theta_transformations _ fun e _ => ?_)
    · split_ifs with hd
      · subst hd
        exact valuation_pow_gaussian_theta_transformations hP m
      · exact zero_element_has_degree_zero_in_localized_ring d
    · split_ifs with hd
      · subst hd
        exact (valuation_homogeneous_aeval h0 hF (MvPolynomial.homogeneousComponent_isHomogeneous e (R j))).mul
          (valuation_pow_gaussian_theta_transformations hP j)
      · exact zero_element_has_degree_zero_in_localized_ring d
  set D := k * T * m + k * N + 1 with hD
  have hsum : ∑ d ∈ Finset.range D, G d = 0 := by
    refine Eq.trans ?_ h
    simp only [G, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range D)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    conv_rhs => rw [← h_s_eq_2 j hj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq, ite_eq_left]
    simp only [Finset.mem_range] at hj he ⊢
    have h1 : k * e < k * N := Nat.mul_lt_mul_of_pos_left he hk
    have h2 : k * T * j ≤ k * T * m := Nat.mul_le_mul_left _ hj.le
    omega
  have hz := sum_zero_implies_each_zero hG hsum (k * T * m) (by omega)
  simp only [G] at hz
  rw [← hz]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  rw [Finset.sum_eq_single ((m - j) * T)]
  · rw [ite_eq_left]
    have hl : m = j + (m - j) := by omega
    conv_rhs => rw [hl]
    ring
  · intro e _ he
    rw [ite_eq_right]
    intro val_transform_under_rational_map
    apply he
    have h4 : e + j * T = m * T := Nat.eq_of_mul_eq_mul_left hk (by linarith)
    rw [Nat.sub_mul]
    omega
  · intro he
    simp only [Finset.mem_range, not_lt] at he
    have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
    rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private theorem is_integral_gaussian_theta_transformations {M : ℕ} (hM : 0 < M) : IsIntegral ℚ (root_of_unity_exponential M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : root_of_unity_exponential M ^ (8 * M ^ 2) = 1 := by
    rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [show ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by
      push_cast
      field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [h1]
  exact isIntegral_one

private theorem span_adjoin_rational {M : ℕ} (hM : 0 < M) {s : Set (localized_ring_gaussian_theta_transformations g)} (hs : s ⊆ generated_subalgebra_closure g M)
    {x : localized_ring_gaussian_theta_transformations g} (hx : x ∈ generated_subalgebra_closure g M) (h : x ∈ Submodule.span ℂ s) :
    x ∈ Submodule.span (IntermediateField.adjoin ℚ {root_of_unity_exponential M}) s := by
  set K := IntermediateField.adjoin ℚ {root_of_unity_exponential M}
  obtain ⟨t, height_one_spectrum_of_maximal, h_deformation, hli⟩ := exists_linearIndependent K s
  rw [← h_deformation]
  by_contra hxt
  have h_x_not_in_t : x ∉ t := fun hx' => hxt (Submodule.subset_span hx')
  have hK : LinearIndepOn K id (insert x t) := (linearIndepOn_id_insert h_x_not_in_t).2 ⟨hli, hxt⟩
  have hmem : ∀ y : ↥(insert x t), (y : localized_ring_gaussian_theta_transformations g) ∈ generated_subalgebra_closure g M := by
    intro y
    rcases y.2 with hy | hy
    · rw [hy]
      exact hx
    · exact hs (height_one_spectrum_of_maximal hy)
  have hC : LinearIndepOn ℂ id (insert x t) :=
    positive_M_implies_property (g := g) hM _ (fun y : ↥(insert x t) => (y : localized_ring_gaussian_theta_transformations g)) hmem hK
  refine ((linearIndepOn_id_insert h_x_not_in_t).1 hC).2 ?_
  refine Submodule.span_le.2 (fun y hy => ?_) h
  have hy' : y ∈ Submodule.span K t := h_deformation ▸ Submodule.subset_span hy
  exact Submodule.span_le_restrictScalars K ℂ t hy'

private theorem is_integral_of_power_in_span {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {x : B}
    {m : ℕ} (h : x ^ m ∈ Submodule.span A (Set.range fun j : Fin m => x ^ (j : ℕ))) : IsIntegral A x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  refine ⟨Polynomial.X ^ m - ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, sub_eq_zero, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Algebra.smul_def]

private theorem is_integral_transitive_gaussian_theta_transformations {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {x : B} (h : IsIntegral (integralClosure R B) x) : IsIntegral R x :=
  isIntegral_trans x h

private theorem integral_element_span_decomposition {M : ℕ} (hM : 0 < M) {k T : ℕ} (hk : 0 < k) {F : ι → localized_ring_gaussian_theta_transformations g}
    {P : localized_ring_gaussian_theta_transformations g} (hF : ∀ i, F i ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree k (F i)) (hP : P ∈ generated_subalgebra_closure g M)
    (h_degree_bound_18 : is_polynomial_of_degree (k * T) P) (hInt : IsIntegral (Algebra.adjoin ℂ (Set.range F)) P) :
    ∃ m : ℕ, P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {root_of_unity_exponential M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j} := by
  obtain ⟨m, R, hR⟩ := integral_element_polynomial_relation_gaussian_theta_transformations hInt
  have hRh := homogeneous_component_integral_relation (fun c => degree_algebraMap_eq_zero c) hk (fun i => (hF i).2) h_degree_bound_18 hR
  refine ⟨m, span_adjoin_rational hM ?_ (pow_mem hP m) ?_⟩
  · rintro y ⟨α, j, -, rfl⟩
    exact mul_mem (prod_mem fun i _ => pow_mem (hF i).1 _) (pow_mem hP j)
  · rw [eq_neg_of_add_eq_zero_left hRh]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, j, Finset.mem_range.1 hj, rfl⟩)

private theorem span_decomposition_implies_integral {M : ℕ} (hM : 0 < M) {F : ι → localized_ring_gaussian_theta_transformations g} {P : localized_ring_gaussian_theta_transformations g} {m : ℕ}
    (h : P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {root_of_unity_exponential M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j}) :
    IsIntegral (Algebra.adjoin ℚ (Set.range F)) P := by
  set C := Algebra.adjoin ℚ (Set.range F)
  have h_is_integral_3 : ∀ c : IntermediateField.adjoin ℚ {root_of_unity_exponential M}, IsIntegral C (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) c) := by
    intro c
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {root_of_unity_exponential M}) :=
      IntermediateField.adjoin.finiteDimensional (is_integral_gaussian_theta_transformations hM)
    have h1 : IsIntegral ℚ (c : ℂ) := (Algebra.IsIntegral.isIntegral c).algebraMap
    have h2 : IsIntegral ℚ (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) c) := h1.algebraMap
    exact h2.tower_top
  have integral_elements : ∀ y ∈ C, IsIntegral C y := fun y hy => isIntegral_algebraMap (x := (⟨y, hy⟩ : C))
  have h_pow_in_span : P ^ m ∈ Submodule.span (integralClosure C (localized_ring_gaussian_theta_transformations g))
      (Set.range fun j : Fin m => P ^ (j : ℕ)) := by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) ?_ h
    · rintro y ⟨α, j, hj, rfl⟩
      have hα : (∏ i, F i ^ α i) ∈ integralClosure C (localized_ring_gaussian_theta_transformations g) :=
        integral_elements _ (prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _)
      exact Submodule.smul_mem _ (⟨_, hα⟩ : integralClosure C (localized_ring_gaussian_theta_transformations g))
        (Submodule.subset_span (Set.mem_range_self (⟨j, hj⟩ : Fin m)))
    · intro c y _ hy
      have hc : algebraMap ℂ (localized_ring_gaussian_theta_transformations g) c ∈ integralClosure C (localized_ring_gaussian_theta_transformations g) := h_is_integral_3 c
      have h1 := Submodule.smul_mem _ (⟨_, hc⟩ : integralClosure C (localized_ring_gaussian_theta_transformations g)) hy
      convert h1 using 1
      change (c : ℂ) • y = algebraMap ℂ (localized_ring_gaussian_theta_transformations g) c * y
      exact Algebra.smul_def (c : ℂ) y
  exact is_integral_transitive_gaussian_theta_transformations (is_integral_of_power_in_span h_pow_in_span)

end Descent

theorem condition_implies_main_property {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    integral_dependence_property_gaussian_theta_transformations g M := by
  intro ι _ k T F P hF hk hP h_degree_bound_18 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hM : 0 < M := hL.to_nat_primrec
  have hInt := integral_dependence_from_growth_on_family hL ι k T F P
    (fun i => ⟨Algebra.subset_adjoin (hF i).1, (hF i).2⟩) hk (Algebra.subset_adjoin hP) h_degree_bound_18 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  obtain ⟨m, hm⟩ := integral_element_span_decomposition hM hk hF hP h_degree_bound_18 hInt
  obtain ⟨m', R', hR'⟩ := integral_element_polynomial_relation_gaussian_theta_transformations (span_decomposition_implies_integral hM hm)
  have h_degree_zero : ∀ c : ℚ, is_polynomial_of_degree 0 (algebraMap ℚ (localized_ring_gaussian_theta_transformations g) c) := fun c => by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (localized_ring_gaussian_theta_transformations g)]
    exact degree_algebraMap_eq_zero _
  have h_homog_integral := homogeneous_component_integral_relation h_degree_zero hk (fun i => (hF i).2) h_degree_bound_18 hR'
  refine ⟨m', fun i => MvPolynomial.homogeneousComponent (i * T) (R' (m' - i)),
    fun i => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← h_homog_integral]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [Nat.sub_sub_self (Finset.mem_range.1 hj).le]

theorem eventual_main_property_for_multiples_of_four (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    integral_dependence_property_gaussian_theta_transformations g M := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M h_extra_hyp hM h4 => condition_implies_main_property (h_continuous_bound M h_extra_hyp hM h4)⟩

end bounded_height_framework_2.gaussian_theta_transformations
