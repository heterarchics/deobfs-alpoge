module

public import Proofs.formal_group_weierstrass

namespace valuation_height_bounds_4

open Polynomial WeierstrassCurve

section section_start_12

variable {k : Type} [Field k]

private noncomputable def quadratic_form_matrix {B : Type} [CommRing B] [Algebra k B]
    (a : Fin 3 → Fin 3 → k) (v : Fin 3 → B) : B :=
  ∑ i, ∑ j, algebraMap k B (a i j) * v i * v j

private def weierstrass_addsub_matrix (W : WeierstrassCurve k) : Fin 3 → Fin 3 → Fin 3 → k :=
  ![![![1, 0, -W.b₄], ![0, 0, -W.b₆], ![0, 0, -W.b₈]],
    ![![0, 0, W.b₂], ![2, 0, W.b₄], ![0, 0, W.b₆]],
    ![![0, 0, -4], ![0, 1, 0], ![0, 0, 0]]]

private lemma addsubmap_eval_basechange {B : Type} [CommRing B] [Algebra k B]
    (W : WeierstrassCurve k) (v : Fin 3 → B) (i : Fin 3) :
    (addSubMap (W.baseChange B) i).eval v = quadratic_form_matrix (weierstrass_addsub_matrix W i) v := by
  fin_cases i <;>
    simp [addSubMap, quadratic_form_matrix, weierstrass_addsub_matrix, Fin.sum_univ_three, baseChange, map_ofNat] <;>
    ring

private lemma addsubmap_eval (W : WeierstrassCurve k) (v : Fin 3 → k) (i : Fin 3) :
    (addSubMap W i).eval v = quadratic_form_matrix (weierstrass_addsub_matrix W i) v := by
  fin_cases i <;> simp [addSubMap, quadratic_form_matrix, weierstrass_addsub_matrix, Fin.sum_univ_three] <;> ring

private lemma quadratic_form_scales_by_g_squared {B : Type} [CommRing B] [Algebra k B] (a : Fin 3 → Fin 3 → k)
    (c : B) (v : Fin 3 → B) : quadratic_form_matrix a (fun i => c * v i) = c ^ 2 * quadratic_form_matrix a v := by
  simp only [quadratic_form_matrix, Fin.sum_univ_three]
  ring

private lemma bilinear_form_commutes_aeval {B : Type} [CommRing B] [Algebra k B] (ξ : B)
    (a : Fin 3 → Fin 3 → k) (v : Fin 3 → k[X]) :
    aeval ξ (quadratic_form_matrix a v) = quadratic_form_matrix a (fun i => aeval ξ (v i)) := by
  simp [quadratic_form_matrix, map_sum, map_mul]

private lemma bilinear_form_natDegree_bound {a : Fin 3 → Fin 3 → k} {v : Fin 3 → k[X]} {d : ℕ}
    (boolean_component_weight : ∀ i, (v i).natDegree ≤ d) : (quadratic_form_matrix a v).natDegree ≤ d + d := by
  unfold quadratic_form_matrix
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  rw [Polynomial.algebraMap_eq]
  exact natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans (boolean_component_weight i)) (boolean_component_weight j)

private lemma bilinear_form_leading_coeff {a : Fin 3 → Fin 3 → k} {v : Fin 3 → k[X]} {d : ℕ}
    (boolean_component_weight : ∀ i, (v i).natDegree ≤ d) :
    (quadratic_form_matrix a v).coeff (d + d) = quadratic_form_matrix a (fun i => (v i).coeff d) := by
  unfold quadratic_form_matrix
  simp only [finsetSum_coeff, Polynomial.algebraMap_eq, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul_add_eq_of_natDegree_le ((natDegree_C_mul_le _ _).trans (boolean_component_weight i)) (boolean_component_weight j),
    coeff_C_mul]

private noncomputable def max_natDegree (v : Fin 3 → k[X]) : ℕ :=
  max (max (v 0).natDegree (v 1).natDegree) (v 2).natDegree

private lemma each_le_max_natDegree (v : Fin 3 → k[X]) (i : Fin 3) :
    (v i).natDegree ≤ max_natDegree v := by
  fin_cases i <;> simp [max_natDegree]

private lemma max_natDegree_eq_of_bound {v : Fin 3 → k[X]} {d : ℕ} (hle : ∀ i, (v i).natDegree ≤ d)
    (kernel_nonzero : ∃ i, (v i).coeff d ≠ 0) : max_natDegree v = d := by
  refine le_antisymm (max_le (max_le (hle 0) (hle 1)) (hle 2)) ?_
  obtain ⟨i, hi⟩ := kernel_nonzero
  exact (le_natDegree_of_ne_zero hi).trans (each_le_max_natDegree v i)

private lemma exists_nonzero_leading_coeff_valuation_height_bounds_5 {v : Fin 3 → k[X]} (boolean_component_weight : v ≠ 0) :
    ∃ i, (v i).coeff (max_natDegree v) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, (v i).natDegree = max_natDegree v := by
    unfold max_natDegree
    rcases max_choice (max (v 0).natDegree (v 1).natDegree) (v 2).natDegree with h | h <;>
      rw [h]
    · rcases max_choice (v 0).natDegree (v 1).natDegree with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · exact ⟨2, rfl⟩
  by_cases h0 : v i = 0
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp boolean_component_weight
    simp only [Pi.zero_apply] at hj
    have hd : max_natDegree v = 0 := by rw [← hi, h0, natDegree_zero]
    have hj0 : (v j).natDegree = 0 := Nat.le_zero.mp (hd ▸ each_le_max_natDegree v j)
    refine ⟨j, ?_⟩
    have h := leadingCoeff_ne_zero.mpr hj
    rwa [leadingCoeff, hj0, ← hd] at h
  · refine ⟨i, ?_⟩
    have h := leadingCoeff_ne_zero.mpr h0
    rwa [leadingCoeff, hi] at h

private lemma coprime_nonzero_coeff_at_max_degree {N D : k[X]} (h : IsCoprime N D) :
    N.coeff (max N.natDegree D.natDegree) ≠ 0 ∨ D.coeff (max N.natDegree D.natDegree) ≠ 0 := by
  have boolean_component_weight : (![N, D, 0] : Fin 3 → k[X]) ≠ 0 := by
    intro hz
    have hN : N = 0 := congrFun hz 0
    have hD : D = 0 := congrFun hz 1
    rw [hN, hD] at h
    exact not_isCoprime_zero_zero h
  obtain ⟨i, hi⟩ := exists_nonzero_leading_coeff_valuation_height_bounds_5 boolean_component_weight
  have total_coeff_degree : max_natDegree ![N, D, 0] = max N.natDegree D.natDegree := by simp [max_natDegree]
  rw [total_coeff_degree] at hi
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi
  · exact absurd (by simp) hi

private def resultant_triple {B : Type} [CommRing B] (N D N' D' : B) : Fin 3 → B :=
  ![N * N', N * D' + D * N', D * D']

private lemma resultant_triple_spans_top {N D N' D' : k[X]} (h : IsCoprime N D) (h' : IsCoprime N' D') :
    Ideal.span (Set.range (resultant_triple N D N' D')) = ⊤ := by
  set I := Ideal.span (Set.range (resultant_triple N D N' D'))
  have h0 : N * N' ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have h1 : N * D' + D * N' ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have h2 : D * D' ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have r1 : N * D' ∈ I.radical := ⟨2, by
    rw [show (N * D') ^ 2 = N * D' * (N * D' + D * N') - D * D' * (N * N') by ring]
    exact I.sub_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h0)⟩
  have r2 : D * N' ∈ I.radical := ⟨2, by
    rw [show (D * N') ^ 2 = D * N' * (N * D' + D * N') - N * N' * (D * D') by ring]
    exact I.sub_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)⟩
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨c, e, hce⟩ := h'
  have one : (1 : k[X]) ∈ I.radical := by
    rw [show (1 : k[X]) = a * c * (N * N') + a * e * (N * D') + b * c * (D * N') +
        b * e * (D * D') by linear_combination (-(c * N' + e * D')) * hab - hce]
    exact add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.le_radical h0))
      (Ideal.mul_mem_left _ _ r1)) (Ideal.mul_mem_left _ _ r2))
      (Ideal.mul_mem_left _ _ (Ideal.le_radical h2))
  exact Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr one)

private lemma resultant_triple_degree {N D N' D' : k[X]} (h : IsCoprime N D)
    (h' : IsCoprime N' D') : max_natDegree (resultant_triple N D N' D') =
      max N.natDegree D.natDegree + max N'.natDegree D'.natDegree := by
  set d := max N.natDegree D.natDegree
  set d' := max N'.natDegree D'.natDegree
  have hN : N.natDegree ≤ d := le_max_left _ _
  have hD : D.natDegree ≤ d := le_max_right _ _
  have hN' : N'.natDegree ≤ d' := le_max_left _ _
  have hD' : D'.natDegree ≤ d' := le_max_right _ _
  apply max_natDegree_eq_of_bound
  · intro i
    fin_cases i
    · exact natDegree_mul_le_of_le hN hN'
    · exact (natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le_of_le hN hD') (natDegree_mul_le_of_le hD hN'))
    · exact natDegree_mul_le_of_le hD hD'
  · by_contra H
    push Not at H
    have e0 := H 0
    have e1 := H 1
    have e2 := H 2
    simp only [resultant_triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, coeff_add, coeff_mul_add_eq_of_natDegree_le hN hN',
      coeff_mul_add_eq_of_natDegree_le hN hD', coeff_mul_add_eq_of_natDegree_le hD hN',
      coeff_mul_add_eq_of_natDegree_le hD hD'] at e0 e1 e2
    rcases coprime_nonzero_coeff_at_max_degree h with hn | hn <;> rcases coprime_nonzero_coeff_at_max_degree h' with hn' | hn'
    · exact mul_ne_zero hn hn' e0
    · have : N'.coeff d' = 0 := (mul_eq_zero.mp e0).resolve_left hn
      rw [this, mul_zero, add_zero] at e1
      exact mul_ne_zero hn hn' e1
    · have : N.coeff d = 0 := (mul_eq_zero.mp e0).resolve_right hn'
      rw [this, zero_mul, zero_add] at e1
      exact mul_ne_zero hn hn' e1
    · exact mul_ne_zero hn hn' e2

private lemma addsubmap_spans_top {W : WeierstrassCurve k} [W.IsElliptic] {T : Fin 3 → k[X]}
    (hT : Ideal.span (Set.range T) = ⊤) :
    Ideal.span (Set.range fun i => quadratic_form_matrix (weierstrass_addsub_matrix W i) T) = ⊤ := by
  set J := Ideal.span (Set.range fun i => quadratic_form_matrix (weierstrass_addsub_matrix W i) T)
  have : (W.baseChange k[X]).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  have house_pow_le_pow_house : ∀ i, T i ^ 4 ∈ J := by
    intro i
    rw [← addSubMapCoeff_condition (W.baseChange k[X]) T i]
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
    rw [addsubmap_eval_basechange]
    exact Ideal.subset_span ⟨j, rfl⟩
  have hle : ⊤ ≤ J.radical := hT ▸ Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨4, house_pow_le_pow_house i⟩)
  exact Ideal.radical_eq_top.mp (top_le_iff.mp hle)

private lemma resultant_scalar_mul_valuation_height_bounds_5 {W : WeierstrassCurve k} [W.IsElliptic] {T : Fin 3 → k[X]}
    (hT : T ≠ 0) :
    max_natDegree (fun i => quadratic_form_matrix (weierstrass_addsub_matrix W i) T) = 2 * max_natDegree T := by
  have hle : ∀ i, (T i).natDegree ≤ max_natDegree T := each_le_max_natDegree T
  rw [two_mul]
  refine max_natDegree_eq_of_bound (fun i => bilinear_form_natDegree_bound hle) ?_
  have htop : (fun i => (T i).coeff (max_natDegree T)) ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_nonzero_leading_coeff_valuation_height_bounds_5 hT
    exact fun h => hi (congrFun h i)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (addSubMap_ne_zero W htop)
  refine ⟨i, ?_⟩
  rw [bilinear_form_leading_coeff hle, ← addsubmap_eval]
  simpa using hi

private lemma resultant_proportional_triples_equal {A S : Fin 3 → k[X]} (hA : Ideal.span (Set.range A) = ⊤)
    (hS : Ideal.span (Set.range S) = ⊤) (h : ∀ i j, A i * S j = A j * S i) :
    max_natDegree A = max_natDegree S := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (hS ▸ Submodule.mem_top : (1 : k[X]) ∈ Ideal.span (Set.range S))
  obtain ⟨e, he⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (hA ▸ Submodule.mem_top : (1 : k[X]) ∈ Ideal.span (Set.range A))
  have hA' : ∀ i, A i = (∑ j, c j * A j) * S i := by
    intro i
    calc A i = A i * ∑ j, c j * S j := by rw [hc, mul_one]
      _ = (∑ j, c j * A j) * S i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show A i * (c j * S j) = c j * (A i * S j) by ring, h i j]
        ring
  have hS' : ∀ i, S i = (∑ j, e j * S j) * A i := by
    intro i
    calc S i = S i * ∑ j, e j * A j := by rw [he, mul_one]
      _ = (∑ j, e j * S j) * A i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show S i * (e j * A j) = e j * (A j * S i) by ring, ← h i j]
        ring
  obtain ⟨i, hi⟩ : ∃ i, A i ≠ 0 := by
    by_contra H
    push Not at H
    simp [H] at he
  have hlm : (∑ j, c j * A j) * (∑ j, e j * S j) = 1 := by
    refine mul_right_cancel₀ hi ?_
    rw [one_mul, mul_assoc, ← hS' i, ← hA' i]
  obtain ⟨r, hr, lead_neq_r⟩ := Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hlm)
  have total_coeff_degree : ∀ i, (A i).natDegree = (S i).natDegree := by
    intro i
    rw [hA' i, ← lead_neq_r, natDegree_C_mul hr.ne_zero]
  simp only [max_natDegree, total_coeff_degree]

private lemma transcendental_point_rational_param {K : Type} [Field K] [Algebra k K] {W : WeierstrassCurve k}
    {ξ : K} (hξ : Transcendental k ξ) {Q : (W.baseChange K).toAffine.Point} {N D : k[X]}
    (h : coprime_rational_representation ξ Q N D) :
    ∃ c : K, c ≠ 0 ∧ aeval ξ N = c * Q.xRep 0 ∧ aeval ξ D = c * Q.xRep 1 := by
  obtain ⟨hcop, heq⟩ := h
  have hinj := transcendental_iff_injective.mp hξ
  have h_nonneg_product_9 : ¬ (N = 0 ∧ D = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hcop
  cases Q with
  | zero =>
    simp [Affine.Point.xRep] at heq
    have hD : D = 0 := hinj (by simpa using heq)
    refine ⟨aeval ξ N, fun hN => h_nonneg_product_9 ⟨hinj (by simpa using hN), hD⟩, ?_, ?_⟩ <;>
      simp [Affine.Point.xRep, heq]
  | some hxy =>
    simp [Affine.Point.xRep] at heq
    refine ⟨aeval ξ D, fun hD => h_nonneg_product_9 ⟨hinj ?_, hinj (by simpa using hD)⟩, ?_, ?_⟩
    · simp [← heq, hD]
    · simp [Affine.Point.xRep, ← heq, mul_comm]
    · simp [Affine.Point.xRep]

private lemma resultant_sym2x_evaluation {K : Type} [Field K] [Algebra k K] {W : WeierstrassCurve k}
    {ξ : K} {Q R : (W.baseChange K).toAffine.Point} {N D N' D' : k[X]} {c c' : K}
    (hQ : aeval ξ N = c * Q.xRep 0 ∧ aeval ξ D = c * Q.xRep 1)
    (hR : aeval ξ N' = c' * R.xRep 0 ∧ aeval ξ D' = c' * R.xRep 1) (i : Fin 3) :
    aeval ξ (resultant_triple N D N' D' i) = c * c' * Q.sym2x R i := by
  fin_cases i <;>
    simp [resultant_triple, Affine.Point.sym2x_eq, hQ.1, hQ.2, hR.1, hR.2] <;> ring

end section_start_12

public theorem degree_bound_sum_difference_valuation_height_bounds_5_3 : degree_bound_sum_difference_valuation_height_bounds_5_2 := by
  intro k K _ _ _ W hΔ ξ hξ Q R N D h0 h1 h2 h3
  classical
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  obtain ⟨c0, hc0, e0⟩ := transcendental_point_rational_param hξ h0
  obtain ⟨c1, hc1, e1⟩ := transcendental_point_rational_param hξ h1
  obtain ⟨c2, norm_inv_two_complex_le_one, e2⟩ := transcendental_point_rational_param hξ h2
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hc3, eval_rename_sum_inr_eq_aeval_map⟩ := transcendental_point_rational_param hξ h3
  obtain ⟨t, -, height_one_spectrum_of_maximal⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x Q R
  set T := resultant_triple (N 0) (D 0) (N 1) (D 1)
  set S := resultant_triple (N 2) (D 2) (N 3) (D 3)
  have v_le_bound_expr : ∀ i, aeval ξ (quadratic_form_matrix (weierstrass_addsub_matrix W i) T) =
      (c0 * c1) ^ 2 * t * (c2 * matrix_divisibility_implies_subspace_preservation)⁻¹ * aeval ξ (S i) := by
    intro i
    have hi : (addSubMap (W.baseChange K) i).eval (Q.sym2x R) =
        t * (Q + R).sym2x (Q - R) i := by
      have := congrFun height_one_spectrum_of_maximal i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    rw [bilinear_form_commutes_aeval, funext (resultant_sym2x_evaluation e0 e1), quadratic_form_scales_by_g_squared,
      ← addsubmap_eval_basechange, hi, resultant_sym2x_evaluation e2 eval_rename_sum_inr_eq_aeval_map]
    field_simp
  have h_shift_degree_eq : ∀ i j, quadratic_form_matrix (weierstrass_addsub_matrix W i) T * S j =
      quadratic_form_matrix (weierstrass_addsub_matrix W j) T * S i := by
    intro i j
    apply transcendental_iff_injective.mp hξ
    simp only [map_mul, v_le_bound_expr]
    ring
  have h_linear_indep_2 : Ideal.span (Set.range T) = ⊤ := resultant_triple_spans_top h0.1 h1.1
  have valuation_subring_integral_2 : T ≠ 0 := by
    intro hz
    rw [hz] at h_linear_indep_2
    simp at h_linear_indep_2
  have total_coeff_degree := resultant_proportional_triples_equal (addsubmap_spans_top (W := W) h_linear_indep_2)
    (resultant_triple_spans_top h2.1 h3.1) h_shift_degree_eq
  rw [resultant_scalar_mul_valuation_height_bounds_5 valuation_subring_integral_2, resultant_triple_degree h0.1 h1.1,
    resultant_triple_degree h2.1 h3.1] at total_coeff_degree
  omega

end valuation_height_bounds_4
