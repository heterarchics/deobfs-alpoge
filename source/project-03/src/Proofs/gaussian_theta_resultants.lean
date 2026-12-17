module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.polynomial_substitution_lift
public import Proofs.witt_vector_coefficients
public import Proofs.poly_degree_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem unique_complement_index {c c' : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'}
    (h : matches_bool_inl c t) (hc : c' ≠ c) : ¬ matches_bool_inl c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;>
    (simp_all only [ne_eq, matches_bool_inl]; try exact fun h' => hc h'.symm)

private def embed_index_gaussian_theta_transformations (t : height_bound_roth_theorem 𝒞 d₀ d') : tree_node_tree_pullback_submodule (fixed_degree_two 𝒞 d₀ d') :=
  ⟨(t, 0), by simp [fixed_degree_two]⟩

private def defining_polynomial_gaussian_theta_transformations (K : Type) [CommRing K] (c : Bool) :
    Polynomial (computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d')) :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (embed_index_gaussian_theta_transformations (index_d1_inj c k)) *
    X (embed_index_gaussian_theta_transformations (den c)) ^ (d' - 1 - (k : ℕ))) * Polynomial.X ^ (k : ℕ)

private def homogenize_polynomial_gaussian_theta_transformations_3 {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d'))) : Polynomial (computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d')) :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (H.coeff k * X (embed_index_gaussian_theta_transformations (den c)) ^ (D - k)) * Polynomial.X ^ k

private theorem resultant_commutes_with_ring_hom_gaussian_theta_transformations_3 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    discriminant_of_polynomial (c.map f) d (h.map f) = f (discriminant_of_polynomial c d h) := by
  unfold discriminant_of_polynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [multiplication_matrix, remainder_coeff_vector, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private theorem resultant_as_determinant {R : Type*} [CommRing R] {c : Polynomial R}
    (hc : c.Monic)
    {d : ℕ} (hd : c.natDegree = d) (h : Polynomial R) :
    discriminant_of_polynomial c d h = (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis
      (AdjoinRoot.mk c h)).det := by
  subst hd
  have hM : multiplication_matrix c c.natDegree h =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis (AdjoinRoot.mk c h) := by
    refine Matrix.ext fun i j => ?_
    erw [Algebra.leftMulMatrix_eq_repr_mul]
    erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk, mul_comm]
    rfl
  rw [discriminant_of_polynomial, hM]
  rfl

private theorem det_aeval_product_roots {L : Type*} [Field L] [IsAlgClosed L] {n : Type*}
    [Fintype n] [DecidableEq n] {d : ℕ} (hn : Fintype.card n = d) (A : Matrix n n L)
    (r : Fin d → L)
    (hA : A.charpoly = ∏ σ, (Polynomial.X - Polynomial.C (r σ))) (h : Polynomial L) :
    (Polynomial.aeval A h).det = ∏ σ, h.eval (r σ) := by
  have hsplit : Polynomial.C h.leadingCoeff *
      (h.roots.map fun β => Polynomial.X - Polynomial.C β).prod = h :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree)
  obtain ⟨a, s, rfl⟩ : ∃ (a : L) (s : Multiset L), h = Polynomial.C a *
      (s.map fun β => Polynomial.X - Polynomial.C β).prod := ⟨_, _, hsplit.symm⟩
  have hβ : ∀ β : L, (A - Polynomial.aeval A (Polynomial.C β)).det =
      ∏ σ, (r σ - β) := by
    intro β
    have h1 := Matrix.eval_charpoly A β
    rw [hA, Polynomial.eval_prod] at h1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    rw [Polynomial.aeval_C, show algebraMap L (Matrix n n L) β = Matrix.scalar n β from rfl,
      show A - Matrix.scalar n β = -(Matrix.scalar n β - A) by abel, Matrix.det_neg, ← h1, hn,
      show (fun σ => r σ - β) = fun σ => -(β - r σ) by funext σ; ring, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
  clear hsplit
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Polynomial.aeval_C,
      Polynomial.eval_C, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show algebraMap L (Matrix n n L) a = Matrix.scalar n a from rfl, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hn]
  | cons β s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul, Matrix.det_mul, ih,
      map_sub, Polynomial.aeval_X, hβ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem resultant_split_product {K : Type*} [Field K] {d : ℕ} (r : Fin d → K)
    (h : Polynomial K) :
    discriminant_of_polynomial (∏ σ, (Polynomial.X - Polynomial.C (r σ))) d h = ∏ σ, h.eval (r σ) := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  have h_nat_degree_bound_3 : (∏ σ, (Polynomial.X - Polynomial.C (r σ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (r σ)
  rw [← resultant_commutes_with_ring_hom_gaussian_theta_transformations_3 _ h_nat_degree_bound_3, map_prod]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  set c' := ∏ σ, (Polynomial.X - Polynomial.C (algebraMap K (AlgebraicClosure K) (r σ)))
  have hc' : c'.Monic := Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hd : c'.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  rw [resultant_as_determinant hc' hd, ← AdjoinRoot.aeval_eq,
    ← Polynomial.aeval_algHom_apply,
    det_aeval_product_roots (by simp [hd]) _ (fun σ => algebraMap K (AlgebraicClosure K) (r σ))]
  · simp only [Polynomial.eval_map, Polynomial.eval₂_hom]
  · rw [← AdjoinRoot.powerBasis'_gen hc', charpoly_leftMulMatrix,
      AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hc'.ne_zero, hc'.leadingCoeff, inv_one,
      map_one, mul_one]

private theorem main_resultant_bound (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth) (hP : 𝒞.weighted_homogeneity_condition p g e b P)
    (c : Bool) : ∃ H : Polynomial (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d')),
      H.natDegree ≤ p * degree_bound_formula_gaussian_theta_transformations_2 d₀ d' g e a ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, matches_bool_top c v.1.1) ∧
      ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
        (ρ : WittVector p S),
        (∀ i, eval_ring_hom_to_witt x
          (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
        IsUnit ((x (den c)).coeff 0) →
        ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).eval ρ = 0 →
        (x (den c)).coeff 0 ^ (p * degree_bound_formula_gaussian_theta_transformations_2 d₀ d' g e a) * key_scalar_expression g a b a₀ c P x ρ =
          (H.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x).toRingHom).eval (ρ.coeff 0) := by
  obtain ⟨H, total_coeff_degree, boolean_component_weight, hH⟩ := existence_of_degree_bounded_multiplier c (p * degree_bound_formula_gaussian_theta_transformations_2 d₀ d' g e a)
    (main_composite_expression (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p g a b a₀ c P)
    (fun u => degree_upper_bound_in_cone 𝒞 d₀ d' g e b a p a₀ c P hP u) vars_of_constructed_poly_satisfy_condition
  refine ⟨H, total_coeff_degree, boolean_component_weight, fun S _ _ x ρ log_height_rational_bound hu hρ => ?_⟩
  rw [hH x (ρ.coeff 0) hu.ne_zero, main_witt_evaluation_identity hP x ρ log_height_rational_bound hu hρ]

private theorem monic_poly_coeff_formula_gaussian_theta_transformations {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  classical
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, ite_eq_right (Nat.ne_of_lt h), zero_add, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    · simp only [add_zero]
    · intro k _
      rw [ite_eq_right]
      intro hk
      exact h (hk ▸ k.2)

private theorem defining_polynomial_monic (K : Type) [CommRing K] (c : Bool) :
    (defining_polynomial_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c).Monic := by
  unfold defining_polynomial_gaussian_theta_transformations
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem quotient_element_formula {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'}
    (h : matches_bool_inl c t) : normalized_coefficient_map x t = x t * Ring.inverse (x (den c)) := by
  unfold normalized_coefficient_map
  cases c
  · rw [ite_eq_right (unique_complement_index h (by decide)), ite_eq_left h]
  · rw [ite_eq_left h]

private theorem mapped_defining_poly_factors {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (c : Bool) (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S) (hu : IsUnit ((x (den c)).coeff 0))
    (hs : (monic_polynomial_degree_dprime c).map (eval_ring_hom_to_witt x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ))) :
    (defining_polynomial_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c).map
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d') x).toRingHom =
      ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  have quadratic_form_real_part_nonnegativity : (x (den c)).coeff 0 ≠ 0 := hu.ne_zero
  have hw : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ quadratic_form_real_part_nonnegativity
  have hinv : (Ring.inverse (x (den c))).coeff 0 = ((x (den c)).coeff 0)⁻¹ := by
    have h1 : (Ring.inverse (x (den c))).coeff 0 * (x (den c)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.inverse_mul_cancel _ hw, WittVector.one_coeff_zero]
    exact eq_inv_of_mul_eq_one_left h1
  have hφ : ∀ t,
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d') x).toRingHom (X (embed_index_gaussian_theta_transformations t)) =
        (x t).coeff 0 := by
    intro t
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    rfl
  set q := ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).map
    (WittVector.constantCoeff (p := p) (R := S)) with hq
  have h_prod_eq_q : q = ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0)) := by
    rw [hq, hs, Polynomial.map_prod]
    simp [Polynomial.map_sub, WittVector.constantCoeff_apply]
  have hq_bound_2 : q.natDegree = d' := by
    rw [h_prod_eq_q, Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C _)]
    simp
  have homogeneous_scaling_identity : ∀ s : Finset (Fin d'),
      (∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0))).scaleRoots
          ((x (den c)).coeff 0) =
        ∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.one_scaleRoots]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Polynomial.mul_scaleRoots_of_noZeroDivisors, ih, Polynomial.X_sub_C_scaleRoots]
  rw [← homogeneous_scaling_identity Finset.univ, ← h_prod_eq_q]
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, hq_bound_2, hq, Polynomial.coeff_map,
    Polynomial.coeff_map]
  unfold defining_polynomial_gaussian_theta_transformations monic_polynomial_degree_dprime
  rw [monic_poly_coeff_formula_gaussian_theta_transformations, monic_poly_coeff_formula_gaussian_theta_transformations]
  by_cases h : i < d'
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, map_pow, hφ]
    rw [eval_ring_hom_to_witt, MvPolynomial.eval₂Hom_X',
      quotient_element_formula x (c := c) (t := index_d1_inj c ⟨i, h⟩) rfl,
      WittVector.constantCoeff_apply, WittVector.mul_coeff_zero, hinv]
    have he : d' - i = (d' - 1 - i) + 1 := by omega
    rw [he, pow_succ]
    field_simp
  · rw [dite_eq_right h, dite_eq_right h]
    split_ifs with h2
    · subst h2
      simp
    · simp

private theorem homogenized_eval_identity_gaussian_theta_transformations {K S : Type} [CommRing K] [CommRing S]
    (φ : computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d') →+* S)
    (c : Bool) {D : ℕ} {H : Polynomial (computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d'))} (hD : H.natDegree ≤ D)
    (r : S) :
    ((homogenize_polynomial_gaussian_theta_transformations_3 c D H).map φ).eval (r * φ (X (embed_index_gaussian_theta_transformations (den c)))) =
      φ (X (embed_index_gaussian_theta_transformations (den c))) ^ D * (H.map φ).eval r := by
  unfold homogenize_polynomial_gaussian_theta_transformations_3
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (n := D + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hD)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
    map_pow, Polynomial.coeff_map]
  have hp : φ (X (embed_index_gaussian_theta_transformations (den c))) ^ D =
      φ (X (embed_index_gaussian_theta_transformations (den c))) ^ (D - k) * φ (X (embed_index_gaussian_theta_transformations (den c))) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hp, mul_pow]
  ring

private theorem resultant_variable_constraint {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d')))
    (hH : ∀ k, ∀ v ∈ (H.coeff k).vars, matches_bool_top c v.1.1) :
    ∀ v ∈ (discriminant_of_polynomial (defining_polynomial_gaussian_theta_transformations K c) d' (homogenize_polynomial_gaussian_theta_transformations_3 c D H)).vars, matches_bool_top c v.1.1 := by
  set A := MvPolynomial.supported K {v : tree_node_tree_pullback_submodule (fixed_degree_two 𝒞 d₀ d') | matches_bool_top c v.1.1} with hA
  set ι : A →+* computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d') := A.val.toRingHom with hι
  have hX : ∀ t : height_bound_roth_theorem 𝒞 d₀ d', matches_bool_top c t → (X (embed_index_gaussian_theta_transformations t) : computable_with_exp_bound K _) ∈ A :=
    fun t ht => by
      rcases subsingleton_or_nontrivial K with hK | hK
      · rw [Subsingleton.elim (X (embed_index_gaussian_theta_transformations t) : computable_with_exp_bound K (fixed_degree_two 𝒞 d₀ d')) 0]
        exact A.zero_mem
      · exact MvPolynomial.X_mem_supported.2 ht
  have hC : ∀ a ∈ A, Polynomial.C a ∈ Polynomial.lifts ι :=
    fun a ha => Polynomial.C_mem_lifts ι ⟨a, ha⟩
  have hm : defining_polynomial_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ Polynomial.lifts ι := by
    unfold defining_polynomial_gaussian_theta_transformations
    refine Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts ι _)
      (Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ (hC _ (A.mul_mem
        (hX (index_d1_inj c k) rfl) (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _))
  have hh : homogenize_polynomial_gaussian_theta_transformations_3 c D H ∈ Polynomial.lifts ι := by
    unfold homogenize_polynomial_gaussian_theta_transformations_3
    refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _
      (hC _ (A.mul_mem ?_ (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _)
    exact MvPolynomial.mem_supported.2 fun v boolean_component_weight => hH k v boolean_component_weight
  obtain ⟨q', hq', -, h_nat_degree_bound_3⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hm (defining_polynomial_monic K c)
  obtain ⟨h', hh'⟩ := (Polynomial.mem_lifts _).1 hh
  have key : discriminant_of_polynomial (defining_polynomial_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c) d'
      (homogenize_polynomial_gaussian_theta_transformations_3 c D H) ∈ A := by
    rw [← hq', ← hh', resultant_commutes_with_ring_hom_gaussian_theta_transformations_3 ι h_nat_degree_bound_3]
    exact (discriminant_of_polynomial q' d' h').2
  intro v boolean_component_weight
  exact MvPolynomial.mem_supported.1 key boolean_component_weight

private theorem existence_bounded_element_gaussian_theta_transformations (𝒞 : Cone) (d₀ d' g e b a k : ℕ) (a₀ : 𝒞.θ) (p : ℕ)
    [Fact p.Prime] (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth) (hP : 𝒞.weighted_homogeneity_condition p g e b P)
    (c : Bool) : ∃ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d'),
      main_witt_vector_identity (d₀ := d₀) (d' := d') p g a b
        (2 * degree_bound_formula_gaussian_theta_transformations_2 d₀ d' g e a * d' + k) a₀ c P R ∧
        ∀ v ∈ R.vars, matches_bool_top c v.1.1 := by
  set a₁ := degree_bound_formula_gaussian_theta_transformations_2 d₀ d' g e a with ha₁
  obtain ⟨H, total_coeff_degree, aeval_vanishes_2, hH⟩ := main_resultant_bound 𝒞 d₀ d' g e b a a₀ p P hP c
  rw [← ha₁] at total_coeff_degree hH
  refine ⟨discriminant_of_polynomial (defining_polynomial_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) d' (homogenize_polynomial_gaussian_theta_transformations_3 c (p * a₁) H) *
    X (embed_index_gaussian_theta_transformations (den c)) ^ (p * k), ?_, ?_⟩
  · intro S _ _ x ρ log_height_rational_bound hu hs
    set φ := (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d') x).toRingHom with hφ
    have hn : φ (X (embed_index_gaussian_theta_transformations (den c))) = (x (den c)).coeff 0 := by
      rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
      rfl
    have bounded_integral_power_and_root : ∀ σ,
        ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).eval (ρ σ) = 0 := by
      intro σ
      rw [hs, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
    have h1 : (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d') x)
        (discriminant_of_polynomial (defining_polynomial_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) d' (homogenize_polynomial_gaussian_theta_transformations_3 c (p * a₁) H) *
          X (embed_index_gaussian_theta_transformations (den c)) ^ (p * k)) =
        φ (discriminant_of_polynomial (defining_polynomial_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) d' (homogenize_polynomial_gaussian_theta_transformations_3 c (p * a₁) H)) *
          φ (X (embed_index_gaussian_theta_transformations (den c))) ^ (p * k) := by
      rw [← map_pow, ← map_mul]
      rfl
    rw [h1, hn, ← resultant_commutes_with_ring_hom_gaussian_theta_transformations_3 φ (defining_polynomial_monic _ c), mapped_defining_poly_factors c x ρ hu hs,
      resultant_split_product]
    have h2 : ∀ σ,
        ((homogenize_polynomial_gaussian_theta_transformations_3 c (p * a₁) H).map φ).eval ((ρ σ).coeff 0 * (x (den c)).coeff 0) =
        (x (den c)).coeff 0 ^ (p * a₁) * ((x (den c)).coeff 0 ^ (p * a₁) *
          key_scalar_expression g a b a₀ c P x (ρ σ)) := by
      intro σ
      rw [← hn, homogenized_eval_identity_gaussian_theta_transformations φ c total_coeff_degree, hn, hH S x (ρ σ) log_height_rational_bound hu (bounded_integral_power_and_root σ)]
    simp_rw [h2]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · classical
    intro v boolean_component_weight
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ boolean_component_weight) with h | h
    · exact resultant_variable_constraint c _ H aeval_vanishes_2 v h
    · have h' := MvPolynomial.vars_pow _ _ h
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at h'
      subst h'
      rfl

private theorem primrec_two_times_f_times_n :
    Primrec₂ fun N a : ℕ => 2 * degree_bound_formula_gaussian_theta_transformations_2 N N N N a * N := by
  have bound_add_diophantine_approximation_bounds_7 : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x + h x :=
    fun hf hh => Primrec.nat_add.comp hf hh
  have hmul : ∀ {f h : ℕ × ℕ → ℕ}, Primrec f → Primrec h → Primrec fun x => f x * h x :=
    fun hf hh => Primrec.nat_mul.comp hf hh
  change Primrec fun x : ℕ × ℕ => 2 * degree_bound_formula_gaussian_theta_transformations_2 x.1 x.1 x.1 x.1 x.2 * x.1
  unfold degree_bound_formula_gaussian_theta_transformations_2
  repeat (first | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _ |
    refine bound_add_diophantine_approximation_bounds_7 ?_ ?_ | refine hmul ?_ ?_)

theorem exists_computable_witt_bound_gaussian_theta_transformations_3 : exists_computable_witt_bound_gaussian_theta_transformations_2 := by
  refine ⟨fun N a => 2 * degree_bound_formula_gaussian_theta_transformations_2 N N N N a * N, fun _ _ => 0,
    primrec_two_times_f_times_n.to_comp, (Primrec₂.const 0).to_comp, ?_⟩
  intro 𝒞 N d₀ d' g e b a a₀ h₀ h' hg he _ p _ _ _ P hP c
  have hle : 2 * degree_bound_formula_gaussian_theta_transformations_2 d₀ d' g e a * d' ≤ 2 * degree_bound_formula_gaussian_theta_transformations_2 N N N N a * N :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2
      (degree_bound_monotone_gaussian_theta_transformations h₀ h' hg he le_rfl)) h'
  obtain ⟨R, hR, boolean_component_weight⟩ := existence_bounded_element_gaussian_theta_transformations 𝒞 d₀ d' g e b a
    (2 * degree_bound_formula_gaussian_theta_transformations_2 N N N N a * N - 2 * degree_bound_formula_gaussian_theta_transformations_2 d₀ d' g e a * d') a₀ p P hP c
  rw [Nat.add_sub_cancel' hle] at hR
  exact exists_reduced_form hR boolean_component_weight

end bounded_height_framework.gaussian_theta_transformations
