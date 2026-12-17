module
public import Proofs.multivar_poly_vanishing
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.linear_recurrence_and_polynomial_bounds.primcodable_structure
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Finset
open Fintype (card)

private theorem sum_alg_equiv_total_degree_le {σ τ : Type} (P : MvPolynomial (σ ⊕ τ) ℤ) :
    (sumAlgEquiv ℤ σ τ P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [← support_sum_monomial_coeff P]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [monomial_eq, map_mul, sumAlgEquiv_C_inl, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun v _ => ?_).trans (le_totalDegree hm))
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ ?_).trans (mul_one _).le)
  rcases v with b | t
  · rw [sumAlgEquiv_X_inl, totalDegree_X]
  · rw [sumAlgEquiv_X_inr, totalDegree_C]
    exact zero_le_one

private theorem aeval_sum_alg_equiv_eval2 {σ τ R : Type} [CommRing R] (x : σ → R) (w : τ → R)
    (P : MvPolynomial (σ ⊕ τ) ℤ) :
    aeval (Sum.elim x w) P = (sumAlgEquiv ℤ σ τ P).eval₂ (aeval w).toRingHom x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, sumAlgEquiv_C_inl, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    rcases i with b | t
    · simp [hP, sumAlgEquiv_X_inl]
    · simp [hP, sumAlgEquiv_X_inr]

private theorem matrix_det_top_coeff_and_degree_bound {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (M : Matrix ι ι (Polynomial S)) (K : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ K) :
    M.det.coeff (card ι * K) = (M.map fun p => p.coeff K).det ∧
      M.det.natDegree ≤ card ι * K := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.det_apply, Polynomial.finsetSum_coeff, Units.smul_def,
      Polynomial.coeff_smul, Matrix.map_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [← card_univ, Polynomial.coeff_prod_of_natDegree_le (s := univ) (f := fun i => M (σ i) i)
      (n := K) (h := fun i _ => hM _ _)]
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    rw [Units.smul_def]
    refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    simpa using sum_le_sum fun i (_ : i ∈ univ) => hM (σ i) i

section Reduction

variable {τ β : Type} [Fintype β] (ν : β → Polynomial (MvPolynomial τ ℤ))
  (r : β → ℕ → Polynomial (MvPolynomial τ ℤ))

private abbrev degree_index_type_ball_containment_transcendence : Type := ∀ b, Fin (ν b).natDegree

private def coeff_product_mvarpoly (γ : β → ℕ) (γ' : degree_index_type_ball_containment_transcendence ν) : MvPolynomial τ ℤ :=
  ∏ b, (r b (γ b)).coeff (γ' b)

private def shifted_coeff_sum_mvarpoly (P : MvPolynomial (β ⊕ τ) ℤ) (γ γ' : degree_index_type_ball_containment_transcendence ν) :
    MvPolynomial τ ℤ :=
  ∑ α ∈ (sumAlgEquiv ℤ β τ P).support,
    (sumAlgEquiv ℤ β τ P).coeff α * coeff_product_mvarpoly ν r (fun b => α b + γ b) γ'

private def matrix_from_polynomial_coeffs (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ)) :
    Matrix (degree_index_type_ball_containment_transcendence ν) (degree_index_type_ball_containment_transcendence ν) (Polynomial (MvPolynomial τ ℤ)) :=
  Matrix.of fun γ γ' => ∑ k ∈ range (h.natDegree + 1),
    Polynomial.C (shifted_coeff_sum_mvarpoly ν r (h.coeff k) γ γ') * Polynomial.X ^ k

variable {ν r}

private theorem coeff_of_eval_map_eq_coeff_map (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ))
    (γ γ' : degree_index_type_ball_containment_transcendence ν) (k : ℕ) :
    (matrix_from_polynomial_coeffs ν r h γ γ').coeff k = shifted_coeff_sum_mvarpoly ν r (h.coeff k) γ γ' := by
  simp only [matrix_from_polynomial_coeffs, Matrix.of_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with hk
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [shifted_coeff_sum_mvarpoly]

private theorem natDegree_of_eval_map_le (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ))
    (γ γ' : degree_index_type_ball_containment_transcendence ν) : (matrix_from_polynomial_coeffs ν r h γ γ').natDegree ≤ h.natDegree :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

variable {R : Type} [CommRing R] {E : ℕ}
  (hr : ∀ b j, j ≤ E → ∃ q,
    Polynomial.C (ν b).leadingCoeff ^ E * Polynomial.X ^ j = q * ν b + r b j)
  (total_coeff_degree : ∀ b j, (r b j).natDegree < (ν b).natDegree)
  {w : τ → R} {x : β → R} (hx : ∀ b, eval_multivar_poly_at_point w (x b) (ν b) = 0)
include hr total_coeff_degree hx

omit [Fintype β] in
private theorem aeval_leading_coeff_mul_pow_eq_sum (b : β) {j : ℕ} (hj : j ≤ E) :
    aeval w (ν b).leadingCoeff ^ E * x b ^ j =
      ∑ i : Fin (ν b).natDegree, aeval w ((r b j).coeff i) * x b ^ (i : ℕ) := by
  obtain ⟨q, hq⟩ := hr b j hj
  have := congrArg (Polynomial.eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom (x b)) hq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
    show Polynomial.eval₂ _ (x b) (ν b) = 0 from hx b, mul_zero, zero_add,
    Polynomial.eval₂_eq_sum_range' _ (total_coeff_degree b j)] at this
  rw [Fin.sum_univ_eq_sum_range (fun i => aeval w ((r b j).coeff i) * x b ^ i)]
  simpa [Polynomial.eval₂_pow] using this

variable [DecidableEq β]

private theorem aeval_prod_leading_coeff_mul_prod_pow_eq_sum (γ : β → ℕ) (hγ : ∀ b, γ b ≤ E) :
    aeval w (∏ b, (ν b).leadingCoeff ^ E) * ∏ b, x b ^ γ b =
      ∑ γ' : degree_index_type_ball_containment_transcendence ν, aeval w (coeff_product_mvarpoly ν r γ γ') * ∏ b, x b ^ (γ' b : ℕ) := by
  rw [map_prod, ← prod_mul_distrib]
  simp_rw [map_pow, aeval_leading_coeff_mul_pow_eq_sum hr total_coeff_degree hx _ (hγ _)]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  simp [coeff_product_mvarpoly, map_prod, prod_mul_distrib]

private theorem aeval_main_expansion_identity (P : MvPolynomial (β ⊕ τ) ℤ)
    (hP : ∀ b, P.totalDegree + (ν b).natDegree ≤ E) (γ : degree_index_type_ball_containment_transcendence ν) :
    aeval w (∏ b, (ν b).leadingCoeff ^ E) * aeval (Sum.elim x w) P * ∏ b, x b ^ (γ b : ℕ) =
      ∑ γ', aeval w (shifted_coeff_sum_mvarpoly ν r P γ γ') * ∏ b, x b ^ (γ' b : ℕ) := by
  rw [aeval_sum_alg_equiv_eval2, eval₂_eq', mul_sum, sum_mul]
  simp only [shifted_coeff_sum_mvarpoly, map_sum, map_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun α hα => ?_
  have hle (b : β) : α b + γ b ≤ E := by
    have := (monomial_le_degreeOf b hα).trans ((degreeOf_le_totalDegree _ b).trans
      (sum_alg_equiv_total_degree_le P))
    have := (γ b).2
    have := hP b
    omega
  calc _ = aeval w ((sumAlgEquiv ℤ β τ P).coeff α) *
        (aeval w (∏ b, (ν b).leadingCoeff ^ E) * ∏ b, x b ^ (α b + γ b)) := by
        simp only [pow_add, prod_mul_distrib, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
    _ = _ := by
      rw [aeval_prod_leading_coeff_mul_prod_pow_eq_sum hr total_coeff_degree hx _ hle, mul_sum]
      simp only [mul_assoc]

end Reduction

section approximation_condition_weighted_triple_approximation

variable {σ : Type}

private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P 0).1 h hP

private theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P)
    (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem sum_and_prod {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + #s) (∑ i ∈ s, f i) ∧ bounded_height_number_field_conditions (#s * g) (∏ i ∈ s, f i) :=
  (bounded_poly_closure_properties_holds σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h

private theorem height_matrix_det_bound {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (h : ∀ i j, bounded_height_number_field_conditions g (M i j)) :
    bounded_height_number_field_conditions (card ι * (g + card ι)) M.det :=
  (bounded_poly_closure_properties_holds σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

private theorem sumAlgEquiv_coeff {β : Type} {g : ℕ} {P : MvPolynomial (β ⊕ σ) ℤ}
    (hP : bounded_height_number_field_conditions g P) (α : β →₀ ℕ) : bounded_height_number_field_conditions g ((sumAlgEquiv ℤ β σ P).coeff α) :=
  (bounded_poly_closure_properties_holds β σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP α

private theorem implies_optionEquivLeft {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : bounded_height_number_field_conditions g P) : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ P) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP

private theorem optionEquivLeft_implies {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ P)) : bounded_height_number_field_conditions (2 * g + 1) P :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 P hP

private theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {g g' : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hp : bounded_univariate_poly_of_mv g p) : bounded_univariate_poly_of_mv g' p :=
  ⟨hp.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h (hp.2 k)⟩

end approximation_condition_weighted_triple_approximation

section h_section_10

variable {τ β : Type} [Fintype β] {ν : β → Polynomial (MvPolynomial τ ℤ)}
  {r : β → ℕ → Polynomial (MvPolynomial τ ℤ)}

private theorem coeff_map_bound {c g : ℕ} (hrc : ∀ b j k, bounded_height_number_field_conditions c ((r b j).coeff k))
    {P : MvPolynomial (β ⊕ τ) ℤ} (hP : bounded_height_number_field_conditions g P) (γ γ' : degree_index_type_ball_containment_transcendence ν) :
    bounded_height_number_field_conditions (g + card β * c + (g + 1) ^ card β) (shifted_coeff_sum_mvarpoly ν r P γ γ') := by
  classical
  have hsupp : #(sumAlgEquiv ℤ β τ P).support ≤ (g + 1) ^ card β := by
    refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : β => range (g + 1))
      (fun α : β →₀ ℕ => (α : β → ℕ)) (fun α hα => ?_) DFunLike.coe_injective.injOn).trans
        (by simp)
    refine Fintype.mem_piFinset.mpr fun b => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (monomial_le_degreeOf b (mem_coe.mp hα)).trans ((degreeOf_le_totalDegree _ b).trans
      ((sum_alg_equiv_total_degree_le P).trans hP.1))
  unfold shifted_coeff_sum_mvarpoly coeff_product_mvarpoly
  refine poly_degree_monotone_algebraic_independence_bounding ?_ (sum_and_prod _ _ fun α _ => coeff_bound_mul_coefficient_bound_shift
    (sumAlgEquiv_coeff hP α)
    (sum_and_prod univ _ fun b _ => hrc _ _ _).2).1
  rw [card_univ]
  exact Nat.add_le_add_left hsupp _

end h_section_10

private theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 {G G' : ℕ → ℕ} (hG : Lift G G') {g n c : ℕ} (hc : c ≤ g)
    (hn : n ≤ g ^ c) :
    n * (2 * (g + c * (2 * g * (g + 1)) + (g + 1) ^ c) + 1 + n) ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_forall_i_4, -⟩ := growth_hierarchy_axioms_holds G hG.1
  have up {x i j : ℕ} (hx : x ≤ G^[i] g) (hij : i ≤ j) : x ≤ G^[j] g :=
    hx.trans (hmono i j g g hij le_rfl)
  have add {i x y : ℕ} (hx : x ≤ G^[i] g) (hy : y ≤ G^[i] g) : x + y ≤ G^[i + 1] g :=
    (h_forall_i_4 i g x y hx hy).1
  have mul {i x y : ℕ} (hx : x ≤ G^[i] g) (hy : y ≤ G^[i] g) : x * y ≤ G^[i + 1] g :=
    (h_forall_i_4 i g x y hx hy).2.1
  have pow {i x y : ℕ} (hx : x ≤ G^[i] g) (hy : y ≤ G^[i] g) : x ^ y ≤ G^[i + 1] g :=
    (h_forall_i_4 i g x y hx hy).2.2.1
  have h1 : 1 ≤ G^[1] g := Nat.succ_le_of_lt ((Nat.zero_le g).trans_lt (hlt g))
  have hg : g ≤ G^[1] g := (hlt g).le
  have hc1 : c ≤ G^[1] g := hc.trans hg
  have h2 : 2 ≤ G^[2] g := add h1 h1
  have hg1 : g + 1 ≤ G^[2] g := add hg h1
  have hn2 : n ≤ G^[2] g := hn.trans (pow hg hc1)
  have hp : (g + 1) ^ c ≤ G^[3] g := pow hg1 (up hc1 (by norm_num))
  have h2g : 2 * g ≤ G^[3] g := mul h2 (up hg (by norm_num))
  have hE : 2 * g * (g + 1) ≤ G^[4] g := mul h2g (up hg1 (by norm_num))
  have h_ce_upper : c * (2 * g * (g + 1)) ≤ G^[5] g := mul (up hc1 (by norm_num)) hE
  have hs : g + c * (2 * g * (g + 1)) ≤ G^[6] g := add (up hg (by norm_num)) h_ce_upper
  have hR : g + c * (2 * g * (g + 1)) + (g + 1) ^ c ≤ G^[7] g := add hs (up hp (by norm_num))
  have mul_bound := mul (up h2 (by norm_num : 2 ≤ 7)) hR
  have h_add_bound := add mul_bound (up h1 (by norm_num : 1 ≤ 8))
  have hsum := add h_add_bound (up hn2 (by norm_num : 2 ≤ 9))
  have cubic_diophantine_bound_for_helper_fn := mul (up hn2 (by norm_num : 2 ≤ 10)) hsum
  exact (up cubic_diophantine_bound_for_helper_fn (by norm_num : 10 + 1 ≤ 99)).trans (hG.2 g)

theorem main_result_ball_containment_transcendence_2 : main_implication_chain_two_weighted_degree_support := by
  intro h_closed_ball_prop G G' hG τ β _ g ν h hβ hν hh h_nat_degree_bound_3
  classical
  choose q r hqr using fun b j =>
    h_closed_ball_prop τ g (2 * g) (min j (2 * g)) (ν b) (hν b).1 (hν b).2 (min_le_right _ _)
  have hr (b : β) (j : ℕ) (hj : j ≤ 2 * g) : ∃ q, Polynomial.C (ν b).leadingCoeff ^ (2 * g) *
      Polynomial.X ^ j = q * ν b + r b j :=
    ⟨q b j, by simpa [min_eq_left hj] using (hqr b j).1⟩
  have total_coeff_degree (b : β) (j : ℕ) : (r b j).natDegree < (ν b).natDegree := (hqr b j).2.1
  have ideal_restriction_norm_bound (b : β) (j : ℕ) (hj : j < (ν b).natDegree) :
      r b j = Polynomial.C ((ν b).leadingCoeff ^ (2 * g)) * Polynomial.X ^ j := by
    have h_j_le_e : j ≤ 2 * g := by have := (hν b).1.1; omega
    have h1 := (hqr b j).1
    rw [min_eq_left h_j_le_e, (hqr b j).2.2.2.2 (by rwa [min_eq_left h_j_le_e]), zero_mul, zero_add] at h1
    rw [Polynomial.C_pow]
    exact h1.symm
  set M := matrix_from_polynomial_coeffs ν r h
  set A := ∏ b, (ν b).leadingCoeff ^ (2 * g)
  have hA : A ≠ 0 := prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (hν b).2))
  have hdiag : M.map (fun p => p.coeff h.natDegree) = Matrix.diagonal fun _ => A := by
    ext γ γ' : 1
    rw [Matrix.map_apply, coeff_of_eval_map_eq_coeff_map, h_nat_degree_bound_3.coeff_natDegree, Matrix.diagonal_apply]
    simp only [shifted_coeff_sum_mvarpoly, map_one, support_one, sum_singleton, coeff_one, ↓reduceIte, one_mul,
      Finsupp.coe_zero, Pi.zero_apply, zero_add, coeff_product_mvarpoly, ideal_restriction_norm_bound _ _ (γ _).2,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with hγ
    · simp [hγ, A]
    · obtain ⟨b, hb⟩ := Function.ne_iff.mp hγ
      refine prod_eq_zero (mem_univ b) ?_
      exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext h).symm hb
  obtain ⟨hcoeff, logHeight_nat_bound⟩ := matrix_det_top_coeff_and_degree_bound M h.natDegree
    (natDegree_of_eval_map_le h)
  rw [hdiag, Matrix.det_diagonal, prod_const, card_univ] at hcoeff
  have hnd : M.det.natDegree = card (degree_index_type_ball_containment_transcendence ν) * h.natDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero logHeight_nat_bound (hcoeff ▸ pow_ne_zero _ hA)
  refine ⟨M.det, 2 * g * card (degree_index_type_ball_containment_transcendence ν), ?_, ?_, ?_⟩
  · set seq_E6_toM := g + card β * (2 * g * (g + 1)) + (g + 1) ^ card β
    have h_p_divides (γ γ' : degree_index_type_ball_containment_transcendence ν) : bounded_univariate_poly_of_mv seq_E6_toM (M γ γ') :=
      ⟨(natDegree_of_eval_map_le h γ γ').trans (hh.1.trans (by omega)), fun k => by
        rw [coeff_of_eval_map_eq_coeff_map]
        exact coeff_map_bound (fun b j k => ((hqr b j).2.2.2.1 k).2) (hh.2 k) γ γ'⟩
    set M' := M.map (optionEquivLeft ℤ τ).symm
    have det_bound_divisibility := height_matrix_det_bound M' fun γ γ' =>
      optionEquivLeft_implies (by simpa [M'] using h_p_divides γ γ')
    have hM : optionEquivLeft ℤ τ M'.det = M.det := by
      rw [← AlgEquiv.coe_ringEquiv, ← RingEquiv.coe_toRingHom, RingHom.map_det]
      congr 1
      ext γ γ' : 1
      simp [M']
    have coefficients_realizable_as_mvpolynomials := implies_optionEquivLeft det_bound_divisibility
    rw [hM] at coefficients_realizable_as_mvpolynomials
    exact poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (polynomial_power_inequality_witt_vector_valuation_filtration_3 hG hβ (by simpa using prod_le_pow_card univ _ g fun b _ =>
      (hν b).1.1)) coefficients_realizable_as_mvpolynomials
  · rw [Polynomial.leadingCoeff, hnd, hcoeff, pow_mul, ← prod_pow]
    simp only [prod_pow]
  · intro R _ _ w x z hx hz
    set v : degree_index_type_ball_containment_transcendence ν → R := fun γ => ∏ b, x b ^ (γ b : ℕ)
    have ratio_le_sum_cross : v ≠ 0 := fun h0 => by simpa [v] using congrFun h0 fun b => ⟨0, (hν b).2⟩
    set φ := Polynomial.eval₂RingHom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom z
    have hP (k : ℕ) (b : β) : (h.coeff k).totalDegree + (ν b).natDegree ≤ 2 * g := by
      have := (hh.2 k).1
      have := (hν b).1.1
      omega
    have v_le_bound_expr : Matrix.mulVec (φ.mapMatrix M) v = 0 := by
      funext γ
      have hM (γ' : degree_index_type_ball_containment_transcendence ν) : φ (M γ γ') = ∑ k ∈ range (h.natDegree + 1),
          aeval w (shifted_coeff_sum_mvarpoly ν r (h.coeff k) γ γ') * z ^ k := by
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range'
          _ (Nat.lt_succ_of_le (natDegree_of_eval_map_le h γ γ'))]
        simp [coeff_of_eval_map_eq_coeff_map]
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, hM,
        sum_mul, Pi.zero_apply]
      rw [sum_comm]
      calc _ = ∑ k ∈ range (h.natDegree + 1), (aeval w A * aeval (Sum.elim x w) (h.coeff k) *
            v γ) * z ^ k := by
            refine sum_congr rfl fun k _ => ?_
            rw [aeval_main_expansion_identity hr total_coeff_degree hx _ (hP k), sum_mul]
            exact sum_congr rfl fun γ' _ => by ring
        _ = aeval w A * v γ * eval_multivar_poly_at_point (Sum.elim x w) z h := by
            rw [eval_multivar_poly_at_point, Polynomial.eval₂_eq_sum_range, mul_sum]
            refine sum_congr rfl fun k _ => ?_
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            ring
        _ = 0 := by rw [hz, mul_zero]
    have := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, ratio_le_sum_cross, v_le_bound_expr⟩
    rwa [← RingHom.map_det] at this

end bounded_height_framework_2.linear_recurrence_and_polynomial_bounds.primcodable_structure
