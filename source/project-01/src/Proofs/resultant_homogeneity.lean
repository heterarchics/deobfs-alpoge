import Proofs.adelic_height_polynomial

noncomputable section
open Matrix MvPolynomial
namespace ideal_saturation_main_theorems.K
namespace polynomial_nor_bound
variable {R S ι σ τ Λ : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] {m : ℕ}
theorem resultant_commutes_with_ring_hom_resultant_homogeneity (φ : R →+* S) (P Q : MvPolynomial σ R) : φ (computable_pair_computable_function_closure_5_2 P Q) = computable_pair_computable_function_closure_5_2 (map φ P) (map φ Q) := by
  rw [computable_pair_computable_function_closure_5_2, computable_pair_computable_function_closure_5_2, map_sum, Finset.sum_subset (support_map_subset φ P) fun α _ n => by rw [notMem_support_iff.1 n, mul_zero, zero_mul]]
  exact Finset.sum_congr rfl fun α _ => by simp [coeff_map, map_finsuppProd]
theorem resultant_const_mul_right (c : R) (P Q : MvPolynomial σ R) : computable_pair_computable_function_closure_5_2 P (C c * Q) = c * computable_pair_computable_function_closure_5_2 P Q := by
  rw [computable_pair_computable_function_closure_5_2, computable_pair_computable_function_closure_5_2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_C_mul]; ring
theorem resultant_const_mul_left (c : R) (P Q : MvPolynomial σ R) : computable_pair_computable_function_closure_5_2 (C c * P) Q = c * computable_pair_computable_function_closure_5_2 P Q := by
  rw [computable_pair_computable_function_closure_5_2, computable_pair_computable_function_closure_5_2, Finset.mul_sum, Finset.sum_subset (s₂ := P.support) (fun α h => mem_support_iff.2 fun z => mem_support_iff.1 h (by rw [coeff_C_mul, z, mul_zero]))
    fun α _ n => by rw [notMem_support_iff.1 n, mul_zero, zero_mul]]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_C_mul]; ring
theorem resultant_sum_right (s : Finset τ) (P : MvPolynomial σ R) (Q : τ → MvPolynomial σ R) : computable_pair_computable_function_closure_5_2 P (∑ t ∈ s, Q t) = ∑ t ∈ s, computable_pair_computable_function_closure_5_2 P (Q t) := by
  simp only [computable_pair_computable_function_closure_5_2, coeff_sum, Finset.mul_sum]
  exact Finset.sum_comm
def H (D : ℕ) (Q : MvPolynomial σ (MvPolynomial τ R)) : Prop := ∀ α, (Q.coeff α).IsHomogeneous D
theorem H.mul {D D' : ℕ} {P Q : MvPolynomial σ (MvPolynomial τ R)} (a : H D P) (b : H D' Q) : H (D + D') (P * Q) := fun α => by
  classical
  rw [coeff_mul]
  exact .sum _ _ _ fun p _ => (a _).mul (b _)
theorem H.map (P : MvPolynomial σ R) : H (τ := τ) 0 (map C P) := fun α => by rw [coeff_map]; exact isHomogeneous_C ..
theorem H.pow {P : MvPolynomial σ (MvPolynomial τ R)} (a : H 1 P) (e : ℕ) : H e (P ^ e) := by
  induction e with
  | zero => simpa using H.map (τ := τ) (1 : MvPolynomial σ R)
  | succ e h => rw [pow_succ]; exact h.mul a
theorem H.prod_2 {υ : Type} (s : Finset υ) {P : υ → MvPolynomial σ (MvPolynomial τ R)} {e : υ → ℕ} (a : ∀ u, H (e u) (P u)) : H (∑ u ∈ s, e u) (∏ u ∈ s, P u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H.map (τ := τ) (1 : MvPolynomial σ R)
  | insert u s n h => rw [Finset.sum_insert n, Finset.prod_insert n]; exact (a u).mul h
theorem H.computable_pair_computable_function_closure_5_2 (P : MvPolynomial σ R) {D : ℕ} {Q : MvPolynomial σ (MvPolynomial τ R)} (a : H D Q) : (computable_pair_computable_function_closure_5_2 (MvPolynomial.map C P) Q).IsHomogeneous D := by
  refine .sum _ _ _ fun α _ => ?_
  have : (α.prod fun _ k => (k.factorial : MvPolynomial τ R)) = C (α.prod fun _ k => (k.factorial : R)) := by simp [map_finsuppProd]
  rw [this, coeff_map, ← C_mul]
  exact (a α).C_mul _
theorem H.H_det_one (g : Matrix ι ι (MvPolynomial σ R)) (I : Fin m → ι) : H 1 (H_det_one (g.map (MvPolynomial.map C)) (C ∘ X) I) := fun α => by
  classical
  rw [K.H_det_one, coeff_sum]
  refine .sum _ _ _ fun J _ => ?_
  simp only [map_apply, ← map_prod]
  refine (H.map _).mul (D' := 1) (fun β => ?_) α
  rw [Function.comp_apply, coeff_C]
  split_ifs
  exacts [isHomogeneous_X .., isHomogeneous_zero ..]
open Classical in
def gen (κ : ι → Λ) (R : Type) [CommRing R] : Matrix ι ι (MvPolynomial (ι × ι) R) := of fun i j => if κ i = κ j then X (i, j) else 0
variable {κ : ι → Λ} {n : ι → ℕ}
omit [Fintype ι] [DecidableEq ι] in
theorem gen_map_ring_hom (φ : R →+* S) : (gen κ R).map (map φ) = gen κ S := Matrix.ext fun i j => by
  simp only [gen, map_apply, of_apply]
  split_ifs <;> simp
omit [Fintype ι] in
theorem gen_eval_diagonal : (gen κ R).map (eval fun p => if p.1 = p.2 then 1 else 0) = 1 := Matrix.ext fun i j => by
  simp only [gen, map_apply, of_apply, one_apply]
  by_cases h : κ i = κ j
  · simp [h]
  · rw [if_neg h, if_neg fun e => h (congrArg κ e), map_zero]
theorem gen_aeval_eq_mul {g : Matrix ι ι R} (b : partition_block κ g) : (gen κ R).map (aeval fun p : ι × ι => ∑ q : ι × ι, C (if p.1 = q.1 then g q.2 p.2 else 0) * X q :
    _ →ₐ[R] MvPolynomial (ι × ι) R).toRingHom = gen κ R * g.map C := Matrix.ext fun i j => by
  simp only [gen, map_apply, of_apply, mul_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  split_ifs with h
  · rw [aeval_X, Fintype.sum_prod_type, Finset.sum_eq_single i (fun a _ c => by simp [c.symm]) (by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [if_pos rfl, mul_comm]
    split_ifs with u
    · rfl
    · rw [b l j fun e => u (h.trans e.symm), map_zero, mul_zero, mul_zero]
  · rw [map_zero]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs with u
    · rw [b l j fun e => h (u.trans e), map_zero, mul_zero]
    · exact zero_mul _
variable (κ n) in
def F (N j : ℕ) (e : (Fin m → ι) → ℕ) (y : (Fin m → ι) → R) : R := computable_pair_computable_function_closure_5_2 (chi_extended n (gen κ R) ^ N) ((∏ I, H_det_one (gen κ R) (C ∘ y) I ^ e I) * chi_extended n (gen κ R) ^ j)
variable (al : weighted_determinant_axioms)
include al
theorem upper_half_digit (φ : R →+* S) (g : Matrix ι ι R) (x : (Fin m → ι) → R) (I : Fin m → ι) : φ (H_det_one g x I) = H_det_one (g.map φ) (φ ∘ x) I :=
  congrFun ((al R ι m 0 0 g g x).2.2.2.2.1 S φ).1 I
theorem relation_compose (φ : R →+* S) (g : Matrix ι ι R) : φ (chi_extended n g) = chi_extended n (g.map φ) := ((al R ι 0 0 n g g 0).2.2.2.2.1 S φ).2
theorem F_map_ring_hom (φ : R →+* S) (N j : ℕ) (e : (Fin m → ι) → ℕ) (y : (Fin m → ι) → R) : φ (F κ n N j e y) = F κ n N j e (φ ∘ y) := by
  have : (map φ : MvPolynomial (ι × ι) R →+* _) ∘ C ∘ y = C ∘ φ ∘ y := _root_.funext fun I => map_C ..
  simp only [F, resultant_commutes_with_ring_hom_resultant_homogeneity, map_mul, map_pow, map_prod, upper_half_digit al, relation_compose al, gen_map_ring_hom, this]
theorem F_isHomogeneous (N j : ℕ) (e : (Fin m → ι) → ℕ) : (F κ n N j e (X : _ → MvPolynomial _ R)).IsHomogeneous (∑ I, e I) := by
  rw [F, ← gen_map_ring_hom (C : R →+* _), ← relation_compose al, ← map_pow, ← map_pow]
  exact H.computable_pair_computable_function_closure_5_2 _ ((H.prod_2 _ fun I => (H.H_det_one _ I).pow _).mul (H.map _))
theorem main_identity_resultant_homogeneity (proper_subgroup_existence : factorial_pairing_symmetry_and_nonvanishing_derivation_valuation_framework_3) (h : ∀ i j, κ i = κ j → n i = n j) (N j : ℕ) (e : (Fin m → ι) → ℕ) (y : (Fin m → ι) → R) {g : Matrix ι ι R} (b : partition_block κ g) :
    chi_extended n g ^ j * F κ n N j e (H_det_one g y) = chi_extended n g ^ N * F κ n N j e y := by
  have ball_norm_equivalence : ∀ {g : Matrix ι ι R}, partition_block κ g → chi_extended n (gen κ R * g.map C) = C (chi_extended n g) * chi_extended n (gen κ R) := fun {g} b => by
    rw [((al _ ι 0 0 n (gen κ R) (g.map C) 0).2.2.2.1 fun i j c => by rw [map_apply, b i j (mt (h i j) c), map_zero]).1, relation_compose al, mul_comm]
  have monomial_eval_polynomial_representation_degree : partition_block κ gᵀ := fun i j c => b j i c.symm
  have := proper_subgroup_existence.1 R (ι × ι) (of fun p q => if p.1 = q.1 then g q.2 p.2 else 0) (chi_extended n (gen κ R) ^ N) ((∏ I, H_det_one (gen κ R) (C ∘ y) I ^ e I) * chi_extended n (gen κ R) ^ j)
  have e1 := gen_aeval_eq_mul b
  have e2 := gen_aeval_eq_mul monomial_eval_polynomial_representation_degree
  simp only [of_apply] at this
  generalize (aeval fun p : ι × ι => ∑ q : ι × ι, C (if p.1 = q.1 then g q.2 p.2 else 0) * X q : _ →ₐ[R] MvPolynomial (ι × ι) R) = T at this e1
  have phi_preserves_sum_condition : (fun p : ι × ι => ∑ q : ι × ι, (C (if q.1 = p.1 then g p.2 q.2 else 0) * X q : MvPolynomial (ι × ι) R)) =
    fun p : ι × ι => ∑ q : ι × ι, C (if p.1 = q.1 then gᵀ q.2 p.2 else 0) * X q := by simp only [eq_comm, transpose_apply]
  rw [phi_preserves_sum_condition] at this
  generalize (aeval fun p : ι × ι => ∑ q : ι × ι, C (if p.1 = q.1 then gᵀ q.2 p.2 else 0) * X q : _ →ₐ[R] MvPolynomial (ι × ι) R) = T' at this e2
  have c1 : T (chi_extended n (gen κ R)) = _ := (relation_compose al T.toRingHom _).trans ((congrArg _ e1).trans (ball_norm_equivalence b))
  have c2 : T' (chi_extended n (gen κ R)) = _ := (relation_compose al T'.toRingHom _).trans ((congrArg _ e2).trans (ball_norm_equivalence monomial_eval_polynomial_representation_degree))
  have matrix_divisibility_implies_subspace_preservation : ∀ I, T (H_det_one (gen κ R) (C ∘ y) I) = H_det_one (gen κ R) (C ∘ H_det_one g y) I := fun I => (upper_half_digit al T.toRingHom _ _ I).trans (by
    rw [e1, (al _ ι m 0 0 _ _ _).1, show T.toRingHom ∘ C ∘ y = C ∘ y from _root_.funext fun I => T.commutes _]
    exact congrArg (H_det_one _ · I) (_root_.funext fun J => (upper_half_digit al C g y J).symm))
  simp only [map_mul, map_pow, map_prod, c1, c2, matrix_divisibility_implies_subspace_preservation] at this
  rw [((al R ι 0 0 n g g 0).2.2.2.1 fun i j c => b i j (mt (h i j) c)).2.1, mul_pow, mul_pow, ← map_pow, ← map_pow, resultant_const_mul_left, mul_left_comm, resultant_const_mul_right] at this
  exact this
theorem gen_nonzero [Nontrivial R] : chi_extended n (gen κ R) ≠ 0 := fun z => by
  have := relation_compose al (n := n) (eval fun p : ι × ι => if p.1 = p.2 then (1 : R) else 0) (gen κ R)
  rw [z, map_zero, gen_eval_diagonal, ← diagonal_one, ((al R ι 0 0 n 0 0 0).2.2.1 _).1] at this
  simp at this
omit al
theorem mem_and_inv_mem_implies_reduction_nonzero {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] (a : τ → K) (h : ∀ O : ValuationSubring K, (∀ c, algebraMap Ω K c ∈ O) → ∃ t, 1 ≤ O.valuation (a t)) :
    ∃ P : MvPolynomial τ Ω, constantCoeff P = 0 ∧ aeval a P = 1 := by
  let ψ := (aeval (R := Ω) a).toRingHom
  by_cases c : (RingHom.ker (constantCoeff : MvPolynomial τ Ω →+* Ω)).map ψ.rangeRestrict = ⊤
  · obtain ⟨P, p, e⟩ := (Ideal.mem_map_iff_of_surjective _ ψ.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 c)
    exact ⟨P, p, congrArg Subtype.val e⟩
  obtain ⟨O, one_le_I1, one_le_two_pow_nat⟩ := Ideal.image_subset_nonunits_valuationSubring _ c
  obtain ⟨t, ht⟩ := h O fun c => one_le_I1 ⟨C c, aeval_C ..⟩
  exact (ht.not_gt (O.mem_nonunits_iff.1 (one_le_two_pow_nat ⟨_, Ideal.mem_map_of_mem _ (show X t ∈ RingHom.ker _ from constantCoeff_X ..), aeval_X ..⟩))).elim
end polynomial_nor_bound
open polynomial_nor_bound in
theorem combining_hypotheses_implies_equivariance_preserving : weighted_determinant_axioms → valuation_bound_on_leading_term → factorial_pairing_symmetry_and_nonvanishing_derivation_valuation_framework_3 → equivariance_preserving := by
  intro al va proper_subgroup_existence Ω ι Λ _ _ _ _ m d n κ x h st
  let R := MvPolynomial (ι × ι) Ω
  let K := FractionRing R
  let j := algebraMap R K
  have left_cancel_J_mul_Jprime : Function.Injective j := IsFractionRing.injective R K
  have c0 : j (chi_extended n (gen κ Ω)) ≠ 0 := (map_ne_zero_iff j left_cancel_J_mul_Jprime).2 (gen_nonzero al)
  obtain ⟨P, p0, p1⟩ := mem_and_inv_mem_implies_reduction_nonzero (Ω := Ω) (fun I => j (H_det_one (gen κ Ω) (C ∘ x) I) ^ d / j (chi_extended n (gen κ Ω))) fun O o => by
    obtain ⟨I, e⟩ := va Ω ι Λ m d n κ x h st K (algebraMap Ω K) O ((gen κ Ω).map j) o (fun a b c => by simp [gen, c]) fun z => by
      have := RingHom.map_det (eval fun p : ι × ι => if p.1 = p.2 then (1 : Ω) else 0) (gen κ Ω)
      rw [left_cancel_J_mul_Jprime ((j.map_det _).trans (z.trans j.map_zero.symm)), map_zero, RingHom.mapMatrix_apply, gen_eval_diagonal, det_one] at this
      exact zero_ne_one this
    refine ⟨I, ?_⟩
    rw [map_div₀, one_le_div₀ (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 c0)), map_pow, upper_half_digit al, relation_compose al]
    exact e
  have e : chi_extended n (gen κ Ω) ^ P.totalDegree = ∑ α ∈ P.support, C (P.coeff α) * ((∏ I, H_det_one (gen κ Ω) (C ∘ x) I ^ (d * α I)) * chi_extended n (gen κ Ω) ^ (P.totalDegree - ∑ I, α I)) := left_cancel_J_mul_Jprime (by
    rw [map_pow, ← one_mul (j _ ^ _), ← p1, aeval_def, eval₂_eq', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α u => ?_
    have l : ∑ I, α I ≤ P.totalDegree := (Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree u)
    simp only [map_mul, map_prod, map_pow, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_mul]
    rw [pow_sub₀ _ c0 l, mul_assoc, div_eq_mul_inv, mul_assoc, mul_comm _⁻¹]
    rfl)
  have n0 : computable_pair_computable_function_closure_5_2 (chi_extended n (gen κ Ω) ^ P.totalDegree) (chi_extended n (gen κ Ω) ^ P.totalDegree) ≠ 0 := by
    rw [← gen_map_ring_hom (algebraMap ℚ Ω), ← relation_compose al, ← map_pow, ← resultant_commutes_with_ring_hom_resultant_homogeneity]
    exact (map_ne_zero _).2 (proper_subgroup_existence.2 _ _ (pow_ne_zero _ (gen_nonzero al)))
  nth_rw 2 [e] at n0
  rw [resultant_sum_right] at n0
  obtain ⟨α, u, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero n0
  rw [resultant_const_mul_right] at v
  have l : ∑ I, α I ≤ P.totalDegree := (Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree u)
  have ev : ∀ (k : Type) [Field k] [CharZero k] (y : (Fin m → ι) → k), aeval y (F κ n P.totalDegree (P.totalDegree - ∑ I, α I) (fun I => d * α I) (X : _ → MvPolynomial _ ℚ)) =
      F κ n P.totalDegree (P.totalDegree - ∑ I, α I) (fun I => d * α I) y := fun k _ _ y =>
    (F_map_ring_hom al (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] k).toRingHom ..).trans (congrArg _ (_root_.funext fun I => aeval_X y I))
  refine ⟨∑ I, α I, _, Nat.pos_of_ne_zero fun z => ?_, ?_, (ev Ω x).trans_ne (right_ne_zero_of_mul v), fun k _ _ g y b g_at_base => ?_⟩
  · rw [show α = 0 from Finsupp.ext fun I => Finset.sum_eq_zero_iff.1 z I (Finset.mem_univ I)] at u
    exact mem_support_iff.1 u p0
  · rw [mul_comm, Finset.mul_sum]
    exact F_isHomogeneous al ..
  · refine mul_left_cancel₀ (pow_ne_zero (P.totalDegree - ∑ I, α I) (((al k ι 0 0 n g g 0).2.2.2.1 fun i j c => b i j (mt (h i j) c)).2.2 (IsUnit.mk0 _ g_at_base)).ne_zero) ?_
    rw [ev, ev, main_identity_resultant_homogeneity al proper_subgroup_existence h _ _ _ _ b, ← mul_assoc, ← pow_add, Nat.sub_add_cancel l]
end ideal_saturation_main_theorems.K
