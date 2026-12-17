module

public import Proofs.factorization_existence_prop

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial Encodable bounded_height_framework.V.algebraic_independence_bounding

private abbrev eval_at_X (p : signed_nat_list) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : eval_ring_homomorphism_properties)
include hL

private lemma eval_at_X_additive (p q : signed_nat_list) : eval_at_X (p ++ q) = eval_at_X p + eval_at_X q :=
  (hL p q).1

private lemma eval_at_X_subtractive (p q : signed_nat_list) : eval_at_X (p.sub_2 q) = eval_at_X p - eval_at_X q :=
  (hL p q).2.1

private lemma eval_at_X_multiplicative (p q : signed_nat_list) : eval_at_X (p.mul q) = eval_at_X p * eval_at_X q :=
  (hL p q).2.2.1

private lemma eq_zero_iff_2 (p : signed_nat_list) : p.is_valid_partition = true ↔ eval_at_X p = 0 :=
  (hL p p).2.2.2.2.1

end Laws

section finsupp_weight_filtration

private abbrev eval_rename_X (N : ℕ) : Polynomial (MvPolynomial (Fin N) ℤ) →+* MvPolynomial ℕ ℤ :=
  Polynomial.eval₂RingHom (rename (Fin.val : Fin N → ℕ)).toRingHom (X N)

private def to_mv_polynomial_kahler_differential_scheme_theory (N : ℕ) (c : signed_nat_list) : MvPolynomial (Fin N) ℤ :=
  (c.map fun m => (if m.1 then -1 else 1) *
    ((m.2.filter (· < N)).map fun i => if h : i < N then X ⟨i, h⟩ else 1).prod).sum

private lemma map_with_padding_eq_rename_times_X_pow (N k : ℕ) (c : signed_nat_list) :
    eval_at_X (c.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      rename (Fin.val : Fin N → ℕ) (to_mv_polynomial_kahler_differential_scheme_theory N c) * X N ^ k := by
  simp only [eval_at_X, signed_nat_list.val, to_mv_polynomial_kahler_differential_scheme_theory, map_list_sum, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  have H_product_rule : rename (Fin.val : Fin N → ℕ) (((m.2.filter (· < N)).map
      fun i => if h : i < N then (X ⟨i, h⟩ : MvPolynomial (Fin N) ℤ) else 1).prod) =
      ((m.2.filter (· < N)).map X).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have : i < N := by simpa using (List.mem_filter.1 hi).2
    simp [this]
  simp only [Function.comp_apply, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate, map_mul, H_product_rule]
  split_ifs <;> simp

private lemma weight_flatMap (hL : eval_ring_homomorphism_properties) {α : Type} (l : List α) (g : α → signed_nat_list) :
    eval_at_X (l.flatMap g) = (l.map fun x => eval_at_X (g x)).sum := by
  induction l with
  | nil => simp [signed_nat_list.val]
  | cons x l ih => rw [List.flatMap_cons, eval_at_X_additive hL, ih, List.map_cons, List.sum_cons]

private lemma degree_sum_lt_of_each_lt {R : Type} [CommRing R] (l : List (Polynomial R)) (n : ℕ)
    (h : ∀ p ∈ l, p.degree < n) : l.sum.degree < n := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

private lemma exists_monic_polynomial_evaluating_to_weight (hL : eval_ring_homomorphism_properties) (N : ℕ) (w : List signed_nat_list) :
    ∃ W : Polynomial (MvPolynomial (Fin N) ℤ),
      W.Monic ∧ eval_rename_X N W = eval_at_X (signed_nat_list.pad_with_N N w) := by
  refine ⟨Polynomial.X ^ w.length + (w.zipIdx.map fun c =>
    Polynomial.C (to_mv_polynomial_kahler_differential_scheme_theory N c.1) * Polynomial.X ^ c.2).sum, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add (degree_sum_lt_of_each_lt _ _ fun p hp => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    have hk : c.2 < w.length := by
      have := List.mem_zipIdx hc
      omega
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hk)
  · rw [signed_nat_list.pad_with_N, show ∀ (x : Bool × List ℕ) (l : signed_nat_list), x :: l = [x] ++ l from fun _ _ => rfl,
      eval_at_X_additive hL, weight_flatMap hL]
    simp only [eval_rename_X, map_add, map_pow, map_list_sum, List.map_map, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    congr 1
    · simp [signed_nat_list.val, List.prod_replicate]
    · congr 1
      refine List.map_congr_left fun c _ => ?_
      rw [map_with_padding_eq_rename_times_X_pow]
      simp

private lemma monic_factors_into_irreducible_monic (N : ℕ) (W : Polynomial (MvPolynomial (Fin N) ℤ))
    (hW : W.Monic) : ∃ graded_module_commutators : List (Polynomial (MvPolynomial (Fin N) ℤ)), graded_module_commutators.prod = W ∧
      ∀ V ∈ graded_module_commutators, V.Monic ∧ Irreducible (V.map (algebraMap (MvPolynomial (Fin N) ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ)))) := by
  classical
  induction h : W.natDegree using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases hd : W.natDegree = 0
  · exact ⟨[], by simp [hW.natDegree_eq_zero.1 hd], by simp⟩
  set F := FractionRing (MvPolynomial (Fin N) ℤ)
  have is_unit_preserved_under_ring_map : (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)).natDegree = W.natDegree :=
    hW.natDegree_map _
  have norm_sq_eq_2 : ¬ IsUnit (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) := by
    intro hu
    exact hd (by rw [← is_unit_preserved_under_ring_map]; exact Polynomial.natDegree_eq_zero_of_isUnit hu)
  obtain ⟨g, hg, h_monomial_in⟩ := WfDvdMonoid.exists_irreducible_factor norm_sq_eq_2
    ((hW.map _).ne_zero)
  have : Fact (Irreducible g) := ⟨hg⟩
  set ϑ := AdjoinRoot.root g
  have h_threshold_pos : Polynomial.aeval ϑ W = 0 := by
    obtain ⟨q, hq⟩ := h_monomial_in
    have : Polynomial.aeval ϑ (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) = 0 := by
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rwa [Polynomial.aeval_map_algebraMap] at this
  have hint : IsIntegral (MvPolynomial (Fin N) ℤ) ϑ := ⟨W, hW, h_threshold_pos⟩
  set m := minpoly (MvPolynomial (Fin N) ℤ) ϑ
  have hm : m.Monic := minpoly.monic hint
  have : Module.IsTorsionFree (MvPolynomial (Fin N) ℤ) (AdjoinRoot g) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ) F (AdjoinRoot g)]
    exact (algebraMap F (AdjoinRoot g)).injective.comp (IsFractionRing.injective _ F)
  obtain ⟨V, hV⟩ := minpoly.isIntegrallyClosed_dvd hint h_threshold_pos
  have h_finite_dim_sub : V.Monic := by
    rw [hV] at hW
    exact hm.of_mul_monic_left hW
  have total_coeff_degree : V.natDegree < d := by
    have h1 : W.natDegree = m.natDegree + V.natDegree := by
      rw [hV]; exact hm.natDegree_mul h_finite_dim_sub
    have h2 : 0 < m.natDegree := minpoly.natDegree_pos hint
    omega
  obtain ⟨graded_module_commutators, hWs, cubic_diophantine_bound_for_helper_fn⟩ := ih _ total_coeff_degree V h_finite_dim_sub rfl
  refine ⟨m :: graded_module_commutators, by rw [List.prod_cons, hWs, hV], ?_⟩
  intro V' hV'
  rcases List.mem_cons.1 hV' with rfl | hV'
  · refine ⟨hm, ?_⟩
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hint]
    exact minpoly.irreducible (IsIntegral.tower_top hint)
  · exact cubic_diophantine_bound_for_helper_fn V' hV'


section coprime_pair_height_bounds

attribute [local instance 2000] Ring.toIntAlgebra

variable {N : ℕ} (W : Polynomial (MvPolynomial (Fin N) ℤ))

private abbrev coprime_pair_height_bounds : Type := AdjoinRoot (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ))))

variable [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))]

private def embed_variable_or_root (t : ℕ) : coprime_pair_height_bounds W :=
  if h : t < N then algebraMap (MvPolynomial (Fin N) ℤ) (coprime_pair_height_bounds W) (X ⟨t, h⟩)
  else if t = N then AdjoinRoot.root _ else 0

private lemma embed_variable_eq_algebra_map {t : ℕ} (h : t < N) :
    embed_variable_or_root W t = algebraMap (MvPolynomial (Fin N) ℤ) (coprime_pair_height_bounds W) (X ⟨t, h⟩) := by
  simp [embed_variable_or_root, h]

private lemma algebra_map_injective_kahler_differential_scheme_theory :
    Function.Injective (algebraMap (MvPolynomial (Fin N) ℤ) (coprime_pair_height_bounds W)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) (coprime_pair_height_bounds W)]
  exact (algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)) (coprime_pair_height_bounds W)).injective.comp
    (IsFractionRing.injective _ _)

private lemma adjoin_root_char_zero : CharZero (coprime_pair_height_bounds W) :=
  charZero_of_injective_algebraMap (algebra_map_injective_kahler_differential_scheme_theory W)

private lemma aeval_eq_aeval_root (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    aeval (embed_variable_or_root W) (eval_rename_X N Q) = Polynomial.aeval (AdjoinRoot.root _ : coprime_pair_height_bounds W) Q := by
  have hC : (aeval (embed_variable_or_root W)).toRingHom.comp (rename (Fin.val : Fin N → ℕ)).toRingHom =
      algebraMap (MvPolynomial (Fin N) ℤ) (coprime_pair_height_bounds W) := by
    refine MvPolynomial.ringHom_ext (fun z => by simp) (fun i => ?_)
    simp [embed_variable_or_root, i.2]
  have h := congrArg (fun φ : Polynomial (MvPolynomial (Fin N) ℤ) →+* coprime_pair_height_bounds W => φ Q)
    (Polynomial.ringHom_ext (f := (aeval (embed_variable_or_root W)).toRingHom.comp (eval_rename_X N))
      (g := (Polynomial.aeval (AdjoinRoot.root _ : coprime_pair_height_bounds W)).toRingHom)
      (fun r => by
        have := congrArg (fun φ => φ r) hC
        simpa [eval_rename_X] using this)
      (by simp [eval_rename_X, embed_variable_or_root]))
  simpa using h

private lemma rename_fin_val_in_supported (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

omit [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))] in
private lemma in_supported_kahler_differential_scheme_theory (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    eval_rename_X N Q ∈ supported ℤ (Set.Iio (N + 1)) := by
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  induction Q using Polynomial.induction_on with
  | C b => simpa [eval_rename_X] using hsub (rename_fin_val_in_supported b)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | monomial k b _ =>
    simp only [eval_rename_X, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    exact Subalgebra.mul_mem _ (hsub (rename_fin_val_in_supported b))
      (Subalgebra.pow_mem _ (X_mem_supported.2 (by simp)) _)

private lemma surjective_kahler_differential_scheme_theory (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (N + 1))) :
    ∃ Q, eval_rename_X N Q = f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    rcases Nat.lt_or_ge t N with applied_result | applied_result
    · exact ⟨Polynomial.C (X ⟨t, applied_result⟩), by simp [eval_rename_X]⟩
    · have : t = N := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨Polynomial.X, by simp [eval_rename_X, this]⟩
  | algebraMap z => exact ⟨Polynomial.C (C z), by simp [eval_rename_X]⟩
  | add x y _ _ hx hy =>
    obtain ⟨product_manifold_block_decomposition, rfl⟩ := hx
    obtain ⟨matrix_auxiliary_linear_relation_existence, rfl⟩ := hy
    exact ⟨product_manifold_block_decomposition + matrix_auxiliary_linear_relation_existence, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨product_manifold_block_decomposition, rfl⟩ := hx
    obtain ⟨matrix_auxiliary_linear_relation_existence, rfl⟩ := hy
    exact ⟨product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence, map_mul _ _ _⟩

private lemma monic_root_implies_divisibility (hW : W.Monic) (f : MvPolynomial ℕ ℤ)
    (hf : f ∈ supported ℤ (Set.Iio (N + 1))) (h0 : aeval (embed_variable_or_root W) f = 0) :
    eval_rename_X N W ∣ f := by
  obtain ⟨Q, rfl⟩ := surjective_kahler_differential_scheme_theory f hf
  rw [aeval_eq_aeval_root,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
  refine map_dvd _ ?_
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hW]
  have hinj : Function.Injective (Polynomial.map (algebraMap (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)))) :=
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
  refine hinj ?_
  rw [Polynomial.map_modByMonic _ hW, Polynomial.map_zero]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (hW.map _)).2 h0

private lemma root_element_fraction_decomposition (κ : coprime_pair_height_bounds W) :
    ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio N) ∧ p ∈ supported ℤ (Set.Iio (N + 1)) ∧
      aeval (embed_variable_or_root W) D ≠ 0 ∧ aeval (embed_variable_or_root W) D * κ = aeval (embed_variable_or_root W) p := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective κ
  obtain ⟨b, hb, h_poly_eval⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  refine ⟨rename Fin.val b, eval_rename_X N Q, ?_, ?_, ?_, ?_⟩
  · exact rename_fin_val_in_supported b
  · exact in_supported_kahler_differential_scheme_theory Q
  · have : aeval (embed_variable_or_root W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (coprime_pair_height_bounds W) b := by
      have := aeval_eq_aeval_root W (Polynomial.C b)
      simpa [eval_rename_X] using this
    rw [this]
    exact fun h => nonZeroDivisors.ne_zero hb
      ((map_eq_zero_iff _ (algebra_map_injective_kahler_differential_scheme_theory W)).1 h)
  · have h1 : aeval (embed_variable_or_root W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (coprime_pair_height_bounds W) b := by
      have := aeval_eq_aeval_root W (Polynomial.C b)
      simpa [eval_rename_X] using this
    rw [h1, aeval_eq_aeval_root,
      ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)), h_poly_eval,
      AdjoinRoot.aeval_eq, Algebra.smul_def, map_mul]
    rfl

end coprime_pair_height_bounds

section section_main_2

variable {a n : ℕ} (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ))
  [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
    (FractionRing (MvPolynomial (Fin (a + n)) ℤ)))))]

attribute [local instance] adjoin_root_char_zero
attribute [local instance 2000] Ring.toIntAlgebra

private def constant_unit_vector_in_adjoin_root : Fin a ⊕ Fin n → coprime_pair_height_bounds W := fun i =>
  embed_variable_or_root W (Sum.elim (fun i : Fin a => (i : ℕ)) (fun j : Fin n => a + j) i)

private lemma variable_injection_eq_algebra_map_comp : constant_unit_vector_in_adjoin_root W =
    algebraMap (MvPolynomial (Fin (a + n)) ℤ) (coprime_pair_height_bounds W) ∘ X ∘ finSumFinEquiv := by
  funext i
  rcases i with i | j
  · change embed_variable_or_root W i = _
    rw [embed_variable_eq_algebra_map W (by omega)]
    rfl
  · change embed_variable_or_root W (a + j) = _
    rw [embed_variable_eq_algebra_map W (by omega)]
    rfl

private lemma algebraic_independent_variables : AlgebraicIndependent ℚ (constant_unit_vector_in_adjoin_root W) := by
  have : IsScalarTower ℤ ℚ (coprime_pair_height_bounds W) := IsScalarTower.of_algebraMap_eq fun z => by simp
  have morphism_evaluation_at_points : AlgebraicIndependent ℤ (constant_unit_vector_in_adjoin_root W) := by
    rw [variable_injection_eq_algebra_map_comp]
    exact ((MvPolynomial.algebraicIndependent_X (R := ℤ) (σ := Fin (a + n))).map'
      (f := IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin (a + n)) ℤ) (coprime_pair_height_bounds W))
      (algebra_map_injective_kahler_differential_scheme_theory W)).comp _ finSumFinEquiv.injective
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  exact morphism_evaluation_at_points.extendScalars ℚ

private lemma aeval_mem_gen (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (a + n + 1))) :
    aeval (embed_variable_or_root W) f ∈ gen fun o : Option (Fin a ⊕ Fin n) =>
      o.elim (AdjoinRoot.root _ : coprime_pair_height_bounds W) (constant_unit_vector_in_adjoin_root W) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    refine IntermediateField.subset_adjoin _ _ ?_
    rcases Nat.lt_or_ge t (a + n) with applied_result | applied_result
    · rcases Nat.lt_or_ge t a with hypotheses_imply_all_satisfying | hypotheses_imply_all_satisfying
      · exact ⟨some (Sum.inl ⟨t, hypotheses_imply_all_satisfying⟩), by simp [constant_unit_vector_in_adjoin_root]⟩
      · refine ⟨some (Sum.inr ⟨t - a, by omega⟩), ?_⟩
        simp only [Option.elim_some, constant_unit_vector_in_adjoin_root, Sum.elim_inr, aeval_X]
        congr 1
        omega
    · have : t = a + n := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨none, by simp [this, embed_variable_or_root]⟩
  | algebraMap z => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma gen_is_top : (gen fun o : Option (Fin a ⊕ Fin n) =>
    o.elim (AdjoinRoot.root _ : coprime_pair_height_bounds W) (constant_unit_vector_in_adjoin_root W)) = ⊤ := by
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨D, p, hD, hp, hD0, h_prime_2⟩ := root_element_fraction_decomposition W κ
  have hD' : D ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hD
  have : κ = aeval (embed_variable_or_root W) p / aeval (embed_variable_or_root W) D := by
    rw [eq_div_iff hD0, mul_comm]
    exact h_prime_2
  rw [this]
  exact div_mem (aeval_mem_gen W p hp) (aeval_mem_gen W D hD')

private lemma root_is_algebraic_over_variables (hW : W.Monic) :
    IsAlgebraic (gen (constant_unit_vector_in_adjoin_root W)) (AdjoinRoot.root _ : coprime_pair_height_bounds W) := by
  have hmem : ∀ r : MvPolynomial (Fin (a + n)) ℤ,
      algebraMap _ (coprime_pair_height_bounds W) r ∈ gen (constant_unit_vector_in_adjoin_root W) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C z =>
      have : algebraMap (MvPolynomial (Fin (a + n)) ℤ) (coprime_pair_height_bounds W) (C z) = (z : coprime_pair_height_bounds W) := by
        simp
      rw [this]
      exact intCast_mem _ z
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨finSumFinEquiv.symm i, ?_⟩)
      rw [variable_injection_eq_algebra_map_comp]
      simp
  let φ := (algebraMap (MvPolynomial (Fin (a + n)) ℤ) (coprime_pair_height_bounds W)).codRestrict
    (gen (constant_unit_vector_in_adjoin_root W)) hmem
  refine ⟨W.map φ, (hW.map φ).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (gen (constant_unit_vector_in_adjoin_root W)) (coprime_pair_height_bounds W)).comp φ =
      algebraMap (MvPolynomial (Fin (a + n)) ℤ) (coprime_pair_height_bounds W) := RingHom.ext fun r => rfl
  rw [this, ← Polynomial.aeval_def,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

end section_main_2

attribute [local instance 2000] Ring.toIntAlgebra in
private lemma exists_irreducible_polynomial_with_check (hP : factorization_existence_property) (hA : variety_covering_property) (a n : ℕ)
    (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ)) (hW : W.Monic)
    (hirr : Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) :
    ∃ P : problem_type, eval_at_X P.1 = eval_rename_X (a + n) W ∧ P.check a (a + n) = true := by
  have : Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) := ⟨hirr⟩
  have : CharZero (coprime_pair_height_bounds W) := adjoin_root_char_zero W
  obtain ⟨J, A, hcomp⟩ := hA (coprime_pair_height_bounds W) a n (constant_unit_vector_in_adjoin_root W) (AdjoinRoot.root _)
    (algebraic_independent_variables W) (root_is_algebraic_over_variables W hW) (gen_is_top W)
  exact hP (coprime_pair_height_bounds W) a n (embed_variable_or_root W) (eval_rename_X (a + n) W) (in_supported_kahler_differential_scheme_theory W)
    (by
      rw [aeval_eq_aeval_root,
        ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (monic_root_implies_divisibility W hW) (root_element_fraction_decomposition W) J A hcomp

private lemma foldr_mul_eq_prod (hL : eval_ring_homomorphism_properties) (c : List problem_type) :
    eval_at_X (c.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (c.map fun P => eval_at_X P.1).prod := by
  induction c with
  | nil => simp [signed_nat_list.val]
  | cons P c ih => simp [eval_at_X_multiplicative hL, ih]

private lemma exists_certified_decomposition (hL : eval_ring_homomorphism_properties) (hP : factorization_existence_property) (hA : variety_covering_property) (a n : ℕ)
    (w : List signed_nat_list) :
    ∃ c, check_candidate (a, n, w) c = true := by
  obtain ⟨W, hW, h_monic_eval⟩ := exists_monic_polynomial_evaluating_to_weight hL (a + n) w
  obtain ⟨graded_module_commutators, H_product_rule, hWs⟩ := monic_factors_into_irreducible_monic (a + n) W hW
  have hP : ∀ V ∈ graded_module_commutators, ∃ P : problem_type, eval_at_X P.1 = eval_rename_X (a + n) V ∧
      P.check a (a + n) = true := fun V hV => exists_irreducible_polynomial_with_check hP hA a n V (hWs V hV).1 (hWs V hV).2
  obtain ⟨c, hc1, norm_inv_two_complex_le_one⟩ : ∃ c : List problem_type, c.map (fun P => eval_at_X P.1) =
      graded_module_commutators.map (eval_rename_X (a + n)) ∧ ∀ P ∈ c, P.check a (a + n) = true := by
    clear H_product_rule hWs
    induction graded_module_commutators with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons V graded_module_commutators ih =>
      obtain ⟨P, h1, h2⟩ := hP V List.mem_cons_self
      obtain ⟨c, hc1, norm_inv_two_complex_le_one⟩ := ih fun V' h => hP V' (List.mem_cons_of_mem _ h)
      refine ⟨P :: c, by simp [h1, hc1], ?_⟩
      intro P' hP'
      rcases List.mem_cons.1 hP' with rfl | hP'
      · exact h2
      · exact norm_inv_two_complex_le_one P' hP'
  refine ⟨c, ?_⟩
  simp only [check_candidate, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, norm_inv_two_complex_le_one⟩
  rw [eq_zero_iff_2 hL, eval_at_X_subtractive hL, sub_eq_zero, foldr_mul_eq_prod hL, hc1, ← map_list_prod,
    H_product_rule, h_monic_eval]

end finsupp_weight_filtration

theorem factorization_implies_property_main : factorization_implies_property_def := by
  intro hP hL hA i
  rcases h : (decode i : Option (ℕ × ℕ × List signed_nat_list)) with _ | ⟨a, n, w⟩
  · exact ⟨0, by simp [check_decode_match, h]⟩
  · obtain ⟨c, hc⟩ := exists_certified_decomposition hL hP hA a n w
    exact ⟨encode c, by simp [check_decode_match, h, hc]⟩

end bounded_height_framework.V.extended_scheme_height_properties
