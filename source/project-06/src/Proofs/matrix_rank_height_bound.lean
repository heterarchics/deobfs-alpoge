module

public import Proofs.noether_schwartz_fiber
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.option_elimination_reduction
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace uniform_fiber_transfer

section Linear
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

theorem exists_linear_independent_selection {V : Type} [AddCommGroup V] [Module K V] (v : n → V) {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ s : Fin k → n, LinearIndependent K (v ∘ s) := by
  obtain ⟨κ', a, ha, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' K v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← homogeneous_submodule_as_span, finrank_span_eq_card hli] at hk
  let e : Fin k ↪ κ' := (Fin.castLEEmb hk).trans (Fintype.equivFin κ').symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

omit [Fintype m] in
theorem nonzero_submatrix_det_implies_rank_bound (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (s : Fin k → n)
    (h : (A.submatrix r s).det ≠ 0) : k ≤ A.rank := by
  have := A.rank_submatrix_le r s
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this

theorem rank_implies_nonzero_submatrix (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (r : Fin k → m) (s : Fin k → n), (A.submatrix r s).det ≠ 0 := by
  rw [A.rank_eq_finrank_span_cols] at hk
  obtain ⟨s, hs⟩ := exists_linear_independent_selection A.col hk
  have hB : (A.submatrix id s).rank = k := by
    rw [← Matrix.rank_transpose]
    have : LinearIndependent K (Matrix.transpose (A.submatrix id s)).row := hs
    rw [this.rank_matrix, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hB
  obtain ⟨r, hr⟩ := exists_linear_independent_selection (A.submatrix id s).row hB.ge
  refine ⟨r, s, ?_⟩
  have : LinearIndependent K (A.submatrix r s).row := hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp this)).ne_zero

def alg_hom_lift {R : Type} {p q : Type} (A : Matrix p q R) (e : p → R) : Matrix p (Option q) R :=
  Matrix.of fun i o => o.elim (e i) (A i)

omit [Fintype m] [Fintype n] in
theorem adjoin_column_span_eq_insert (A : Matrix m n K) (e : m → K) :
    Submodule.span K (Set.range (alg_hom_lift A e).col) = Submodule.span K (insert e (Set.range A.col)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Option.exists]
  exact or_congr eq_comm Iff.rfl

theorem adjoin_column_rank_membership (A : Matrix m n K) (e : m → K) :
    e ∈ Submodule.span K (Set.range A.col) ↔ (alg_hom_lift A e).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols (alg_hom_lift A e), adjoin_column_span_eq_insert]
  constructor
  · intro h
    rw [Submodule.span_insert_eq_span h]
  · intro h
    by_contra he
    have hlt : Submodule.span K (Set.range A.col) < Submodule.span K (insert e (Set.range A.col)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun heq => he ?_
      rw [heq]
      exact Submodule.subset_span (Set.mem_insert _ _)
    exact absurd h (not_le.mpr (Submodule.finrank_lt_finrank_of_lt hlt))

end Linear

section nonvanishing_index_type_height_bound_algebraic_independence
variable {γ : Type}

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem submatrix_det_height_bound {g : ℕ} {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ)) (hA : ∀ i j, main_estimates_and_descent g (A i j))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) : main_estimates_and_descent (k * (g + k)) (A.submatrix r s).det := by
  have := (bounded_poly_closure_properties_holds γ (Fin k) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.submatrix r s) fun i j => hA _ _
  simpa using this

theorem aeval_submatrix_det_commute {L : Type} [Field L] (c : γ → L) {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) :
    aeval c (A.submatrix r s).det = ((A.map (aeval c)).submatrix r s).det := by
  rw [Matrix.submatrix_map]
  exact AlgHom.map_det (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L) _

theorem adjoin_column_map_commute {R S p q : Type} (f : R → S) (A : Matrix p q R) (e : p → R) :
    (alg_hom_lift A e).map f = alg_hom_lift (A.map f) fun i => f (e i) := by
  ext i o
  cases o <;> rfl

theorem specialization_rank_criterion {m n : Type} [Fintype m] [Fintype n] (g : ℕ) {Ω : Type} [Field Ω]
    (A : Matrix m n (MvPolynomial γ ℤ)) (e : m → MvPolynomial γ ℤ) (hA : ∀ i j, main_estimates_and_descent g (A i j))
    (he : ∀ i, main_estimates_and_descent g (e i)) (c : γ → Ω) :
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), (∃ k ≤ card m + 1, main_estimates_and_descent (k * (g + k)) μ) ∧
      aeval c μ ≠ 0 ∧ (∀ r ∈ R, (∃ k ≤ card m + 1, main_estimates_and_descent (k * (g + k)) r) ∧ aeval c r = 0) ∧
      ∀ (L : Type) [Field L] (c' : γ → L), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        ((fun i => aeval c' (e i)) ∈ Submodule.span L (Set.range (A.map (aeval c')).col) ↔
          (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)) := by
  classical
  have submatrix_from_rows : ∀ i o, main_estimates_and_descent g (alg_hom_lift A e i o) := fun i o => by cases o <;> simp [alg_hom_lift, he, hA]
  obtain ⟨j, hj⟩ : ∃ j, (A.map (aeval c)).rank = j := ⟨_, rfl⟩
  have hjm : j ≤ card m := hj ▸ Matrix.rank_le_card_height _
  by_cases opaque_X_property_from_group_data : (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)
  · have h_rank_mem := (adjoin_column_rank_membership _ _).mp opaque_X_property_from_group_data
    rw [hj] at h_rank_mem
    obtain ⟨r, s, hrs⟩ := rank_implies_nonzero_submatrix (A.map (aeval c)) hj.ge
    refine ⟨(A.submatrix r s).det, Finset.univ.image fun int_to_zmod_reduction : (Fin (j + 1) → m) × (Fin (j + 1) → Option n) =>
      ((alg_hom_lift A e).submatrix int_to_zmod_reduction.1 int_to_zmod_reduction.2).det, ⟨j, by omega, submatrix_det_height_bound A hA r s⟩,
      by rwa [aeval_submatrix_det_commute], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, submatrix_det_height_bound _ submatrix_from_rows r' s'⟩, ?_⟩
      rw [aeval_submatrix_det_commute, adjoin_column_map_commute]
      by_contra h
      have := nonzero_submatrix_det_implies_rank_bound _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [opaque_X_property_from_group_data, iff_true]
      rw [adjoin_column_rank_membership]
      rw [aeval_submatrix_det_commute] at hμ
      have h1 := nonzero_submatrix_det_implies_rank_bound _ r s hμ
      have h2 : (alg_hom_lift (A.map (aeval c')) fun i => aeval c' (e i)).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := rank_implies_nonzero_submatrix _ (not_lt.mp h)
        apply h'
        rw [← adjoin_column_map_commute, ← aeval_submatrix_det_commute]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
  · have h_rank_mem : j + 1 ≤ (alg_hom_lift (A.map (aeval c)) fun i => aeval c (e i)).rank := by
      rw [adjoin_column_rank_membership, hj] at opaque_X_property_from_group_data
      omega
    obtain ⟨r, s, hrs⟩ := rank_implies_nonzero_submatrix _ h_rank_mem
    refine ⟨((alg_hom_lift A e).submatrix r s).det, Finset.univ.image fun int_to_zmod_reduction : (Fin (j + 1) → m) × (Fin (j + 1) → n) =>
      (A.submatrix int_to_zmod_reduction.1 int_to_zmod_reduction.2).det, ⟨j + 1, by omega, submatrix_det_height_bound _ submatrix_from_rows r s⟩,
      by rwa [aeval_submatrix_det_commute, adjoin_column_map_commute], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, submatrix_det_height_bound _ hA r' s'⟩, ?_⟩
      rw [aeval_submatrix_det_commute]
      by_contra h
      have := nonzero_submatrix_det_implies_rank_bound _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [opaque_X_property_from_group_data, iff_false]
      rw [adjoin_column_rank_membership]
      rw [aeval_submatrix_det_commute, adjoin_column_map_commute] at hμ
      have h1 := nonzero_submatrix_det_implies_rank_bound _ r s hμ
      have h2 : (A.map (aeval c')).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := rank_implies_nonzero_submatrix _ (not_lt.mp h)
        apply h'
        rw [← aeval_submatrix_det_commute]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega

end nonvanishing_index_type_height_bound_algebraic_independence

section section_start_7
variable {ι κ : Type} [Fintype ι]

def fin_to_finsupp_matrix_rank_and_polynomial_reconstruction {b : ℕ} (a : ι → Fin b) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => (a l : ℕ)

@[simp] theorem fin_to_finsupp_apply_matrix_rank_and_polynomial_reconstruction {b : ℕ} (a : ι → Fin b) (l : ι) : fin_to_finsupp_matrix_rank_and_polynomial_reconstruction a l = a l := by
  simp [fin_to_finsupp_matrix_rank_and_polynomial_reconstruction]

theorem fin_to_finsupp_injective_matrix_rank_and_polynomial_reconstruction {b : ℕ} : Function.Injective (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction : (ι → Fin b) → ι →₀ ℕ) := by
  intro a a' h
  funext l
  exact Fin.ext (by simpa using DFunLike.congr_fun h l)

theorem exists_fin_fun_eq_finsupp {b : ℕ} (s : ι →₀ ℕ) (hs : ∀ l, s l < b) : ∃ a : ι → Fin b, fin_to_finsupp_matrix_rank_and_polynomial_reconstruction a = s :=
  ⟨fun l => ⟨s l, hs l⟩, by ext l; simp⟩

def coefficient_matrix_matrix_rank_and_polynomial_reconstruction {S : Type} [CommSemiring S] (N D : ℕ) (P : κ → MvPolynomial ι S) :
    Matrix (ι → Fin (D + 1)) (κ × (ι → Fin (N + 1))) S :=
  Matrix.of fun β ia => (monomial (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction ia.2) 1 * P ia.1).coeff (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction β)

def constant_one_coeff_vector (S : Type) [CommSemiring S] (D : ℕ) : (ι → Fin (D + 1)) → S :=
  fun β => (1 : MvPolynomial ι S).coeff (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction β)

theorem coefficient_matrix_map_ring_hom {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (N D : ℕ)
    (P : κ → MvPolynomial ι S) : (coefficient_matrix_matrix_rank_and_polynomial_reconstruction N D P).map f = coefficient_matrix_matrix_rank_and_polynomial_reconstruction N D fun i => map f (P i) := by
  ext β ia
  rw [Matrix.map_apply, coefficient_matrix_matrix_rank_and_polynomial_reconstruction, coefficient_matrix_matrix_rank_and_polynomial_reconstruction, Matrix.of_apply, Matrix.of_apply, ← coeff_map, map_mul,
    map_monomial, map_one]

theorem constant_one_coeff_map_ring_hom {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (D : ℕ) (β : ι → Fin (D + 1)) :
    f (constant_one_coeff_vector S D β) = constant_one_coeff_vector T D β := by
  rw [constant_one_coeff_vector, constant_one_coeff_vector, ← coeff_map, map_one]

def reconstruct_polynomial [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (x : κ × (ι → Fin (N + 1)) → K) (i : κ) : MvPolynomial ι K :=
  ∑ α, monomial (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction α) (x (i, α))

theorem matrix_mulVec_equals_sum_coeff [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N D : ℕ} (P : κ → MvPolynomial ι K)
    (x : κ × (ι → Fin (N + 1)) → K) (β : ι → Fin (D + 1)) :
    (coefficient_matrix_matrix_rank_and_polynomial_reconstruction N D P).mulVec x β = (∑ i, reconstruct_polynomial x i * P i).coeff (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction β) := by
  simp only [Matrix.mulVec, dotProduct, coefficient_matrix_matrix_rank_and_polynomial_reconstruction, Matrix.of_apply, reconstruct_polynomial, Fintype.sum_prod_type,
    Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> ring

theorem monomial_times_poly_coeff_zero_beyond_degree {K : Type} [CommSemiring K] {N g : ℕ} {P : MvPolynomial ι K}
    (hP : P.totalDegree ≤ g) (α : ι → Fin (N + 1)) (r : K) {s : ι →₀ ℕ} {l : ι} (hl : N + g < s l) :
    (monomial (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction α) r * P).coeff s = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with h
  · have : P.coeff (s - fin_to_finsupp_matrix_rank_and_polynomial_reconstruction α) = 0 := by
      by_contra kernel_nonzero
      have hd := (Finsupp.le_degree l (s - fin_to_finsupp_matrix_rank_and_polynomial_reconstruction α)).trans
        ((le_totalDegree (mem_support_iff.mpr kernel_nonzero)).trans hP)
      have := (α l).isLt
      rw [Finsupp.tsub_apply, fin_to_finsupp_apply_matrix_rank_and_polynomial_reconstruction] at hd
      omega
    rw [this, mul_zero]
  · rfl

theorem matrix_mulVec_one_implies_poly_sum_one [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N g : ℕ} (P : κ → MvPolynomial ι K)
    (hP : ∀ i, (P i).totalDegree ≤ g) (x : κ × (ι → Fin (N + 1)) → K)
    (hx : (coefficient_matrix_matrix_rank_and_polynomial_reconstruction N (N + g) P).mulVec x = constant_one_coeff_vector K (N + g)) : ∑ i, reconstruct_polynomial x i * P i = 1 := by
  ext s
  by_cases hs : ∀ l, s l < N + g + 1
  · obtain ⟨β, rfl⟩ := exists_fin_fun_eq_finsupp s hs
    rw [← matrix_mulVec_equals_sum_coeff, hx]
    rfl
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    have hs0 : (0 : ι →₀ ℕ) ≠ s := by
      rintro rfl
      simp at hl
    rw [coeff_one, ite_eq_right hs0]
    simp only [reconstruct_polynomial, Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => monomial_times_poly_coeff_zero_beyond_degree (N := N) (hP i) α _ (l := l) (by omega)

theorem reconstruct_from_coeff_recovers_original [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (H : κ → MvPolynomial ι K)
    (hH : ∀ i, (H i).totalDegree ≤ N) (i : κ) :
    reconstruct_polynomial (N := N) (fun ia => (H ia.1).coeff (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction ia.2)) i = H i := by
  ext s
  simp only [reconstruct_polynomial, coeff_sum, coeff_monomial]
  by_cases hs : ∀ l, s l < N + 1
  · obtain ⟨α, rfl⟩ := exists_fin_fun_eq_finsupp s hs
    rw [Finset.sum_eq_single α (fun α' _ h => ite_eq_right fun h' => h (fin_to_finsupp_injective_matrix_rank_and_polynomial_reconstruction h'))
      (fun h => absurd (Finset.mem_univ α) h), ite_eq_left rfl]
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    rw [Finset.sum_eq_zero fun α _ => ite_eq_right ?_]
    · by_contra kernel_nonzero
      have hd := (Finsupp.le_degree l s).trans ((le_totalDegree (mem_support_iff.mpr (Ne.symm kernel_nonzero))).trans (hH i))
      omega
    · rintro rfl
      have := (α l).isLt
      rw [fin_to_finsupp_apply_matrix_rank_and_polynomial_reconstruction] at hl
      omega

end section_start_7

section System
variable {γ ι : Type}

def split_vars_polynomial (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial γ ℤ) :=
  sumAlgEquiv ℤ ι γ (rename Sum.swap Q)

def eval_gamma_split_polynomial {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι L :=
  aeval (Sum.elim (fun v => C (c v)) X) Q

theorem split_then_map_eq_partial_eval {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    map (aeval c).toRingHom (split_vars_polynomial Q) = eval_gamma_split_polynomial c Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [split_vars_polynomial, eval_gamma_split_polynomial]
  | add p q hp hq => simp only [split_vars_polynomial, eval_gamma_split_polynomial, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [split_vars_polynomial, eval_gamma_split_polynomial, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem eval_split_polynomial_full_eval {L : Type} [CommRing L] (c : γ → L) (y : ι → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval y (eval_gamma_split_polynomial c Q) = aeval (Sum.elim c y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [eval_gamma_split_polynomial]
  | add p q hp hq => simp only [eval_gamma_split_polynomial, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [eval_gamma_split_polynomial, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem split_polynomial_total_degree_bound {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    (eval_gamma_split_polynomial c Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [eval_gamma_split_polynomial, Q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  calc (s.prod fun v e => Sum.elim (fun v => C (c v)) X v ^ e).totalDegree
      ≤ ∑ v ∈ s.support, (Sum.elim (fun v => C (c v)) (X : ι → MvPolynomial ι L) v ^ s v).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ v ∈ s.support, s v := Finset.sum_le_sum fun v _ => by
        refine (totalDegree_pow _ _).trans ?_
        rcases v with v | v
        · simp
        · rcases subsingleton_or_nontrivial L with hL | hL
          · rw [Subsingleton.elim (Sum.elim (fun v => C (c v)) X (Sum.inr v) : MvPolynomial ι L) 0]
            simp
          · simp
    _ ≤ Q.totalDegree := le_totalDegree hs

end System

section fiber_nonempty_noether_lemma_and_nullstellensatz
variable {γ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
theorem split_coeff_property {g : ℕ} {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : main_estimates_and_descent g Q) (a : ι →₀ ℕ) :
    main_estimates_and_descent g ((split_vars_polynomial Q).coeff a) :=
  (bounded_poly_closure_properties_holds ι γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    ((bounded_poly_closure_properties_holds (γ ⊕ ι) (ι ⊕ γ) g g Q 0).2.2.2.2.2.2.2.2.2.1 hQ Sum.swap) a

theorem auxiliary_natural_bound_monotone_in_M {M M' : ℕ} (h : M ≤ M') (g : ℕ) : auxiliary_natural_bound M g ≤ auxiliary_natural_bound M' g :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem algebraic_independence_criterion_matrix_rank_and_polynomial_reconstruction (h_contradiction : hilbert_nullstellensatz_statement) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {M g : ℕ}
    (hM : card ι ≤ M) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (hY : ∀ i, (Y i).totalDegree ≤ g) (c : γ → Ω) :
    fiber_nonempty_noether_lemma_and_nullstellensatz Y c ↔ (fun β => aeval c (constant_one_coeff_vector (ι := ι) (MvPolynomial γ ℤ) (auxiliary_natural_bound M g + g) β)) ∉
      Submodule.span Ω (Set.range ((coefficient_matrix_matrix_rank_and_polynomial_reconstruction (auxiliary_natural_bound M g) (auxiliary_natural_bound M g + g)
        fun i => split_vars_polynomial (Y i)).map (aeval c)).col) := by
  set N := auxiliary_natural_bound M g
  set P : κ → MvPolynomial ι Ω := fun i => eval_gamma_split_polynomial c (Y i) with h_p_def_2
  have hP : ∀ i, (P i).totalDegree ≤ g := fun i => (split_polynomial_total_degree_bound c (Y i)).trans (hY i)
  have h_matrix_def : (coefficient_matrix_matrix_rank_and_polynomial_reconstruction N (N + g) fun i => split_vars_polynomial (Y i)).map (aeval c) = coefficient_matrix_matrix_rank_and_polynomial_reconstruction N (N + g) P := by
    rw [show (⇑(aeval c) : MvPolynomial γ ℤ → Ω) = ⇑(aeval c).toRingHom from rfl, coefficient_matrix_map_ring_hom]
    simp only [split_then_map_eq_partial_eval, h_p_def_2]
  have discrete_gaussian_lattice : (fun β => aeval c (constant_one_coeff_vector (ι := ι) (MvPolynomial γ ℤ) (N + g) β)) = constant_one_coeff_vector Ω (N + g) :=
    funext fun β => constant_one_coeff_map_ring_hom (aeval c).toRingHom _ β
  rw [h_matrix_def, discrete_gaussian_lattice, ← Matrix.range_mulVecLin, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy⟩ ⟨x, hx⟩
    have h1 := congrArg (eval y) (matrix_mulVec_one_implies_poly_sum_one P hP x hx)
    simp [h_p_def_2, eval_split_polynomial_full_eval, hy] at h1
  · intro hx
    by_contra h_solution_exists
    apply hx
    obtain ⟨H, hH, hsum⟩ := h_contradiction Ω ι κ g P hP (by
      intro y
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply h_solution_exists
      obtain ⟨residual_vector, hy0⟩ : ∃ residual_vector : ι → Ω, algebraMap Ω (AlgebraicClosure Ω) ∘ residual_vector = y := by
        choose residual_vector hy0 using fun l => IsSepClosed.algebraMap_surjective Ω (AlgebraicClosure Ω) (y l)
        exact ⟨residual_vector, funext hy0⟩
      have key : ∀ p : MvPolynomial ι Ω, aeval (algebraMap Ω (AlgebraicClosure Ω) ∘ residual_vector) p =
          algebraMap Ω (AlgebraicClosure Ω) (eval residual_vector p) := fun p => by
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      refine ⟨residual_vector, fun i => ?_⟩
      have h := cubic_diophantine_bound_for_helper_fn i
      rw [← hy0, key, map_eq_zero_iff _ (algebraMap Ω (AlgebraicClosure Ω)).injective, h_p_def_2,
        eval_split_polynomial_full_eval] at h
      exact h)
    refine ⟨fun ia => (H ia.1).coeff (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction ia.2), funext fun β => ?_⟩
    rw [matrix_mulVec_equals_sum_coeff]
    have hc : ∀ i, reconstruct_polynomial (N := N) (fun ia => (H ia.1).coeff (fin_to_finsupp_matrix_rank_and_polynomial_reconstruction ia.2)) i = H i :=
      reconstruct_from_coeff_recovers_original H fun i => (hH i).trans (auxiliary_natural_bound_monotone_in_M hM g)
    simp only [hc, hsum]
    rfl

theorem product_bound_by_exponential_matrix_rank_and_polynomial_reconstruction {M g k : ℕ} (hk : k ≤ (auxiliary_natural_bound M g + g + 1) ^ M + 1) :
    k * (g + k) ≤ aux_bound_exp M g - 1 := by
  unfold aux_bound_exp
  obtain ⟨B, hB⟩ : ∃ B, B = g + M + 3 := ⟨_, rfl⟩
  rw [← hB]
  have house_pow_le_pow_house : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h1 : auxiliary_natural_bound M g + g + 1 ≤ B ^ (M + 4) := by
    have ha : auxiliary_natural_bound M g ≤ B ^ (M + 3) := by
      rw [auxiliary_natural_bound, pow_succ' B (M + 2)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hb : g + 1 ≤ B ^ (M + 3) := (show g + 1 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
    calc auxiliary_natural_bound M g + g + 1 ≤ 2 * B ^ (M + 3) := by omega
      _ ≤ B * B ^ (M + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (M + 4) := (pow_succ' B (M + 3)).symm
  have hS : (auxiliary_natural_bound M g + g + 1) ^ M ≤ B ^ ((M + 4) * M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 M
  have hk' : k ≤ B ^ ((M + 4) * M + 1) := by
    rw [pow_succ]
    have := house_pow_le_pow_house ((M + 4) * M)
    nlinarith
  have hgk : g + k ≤ B ^ ((M + 4) * M + 2) := by
    rw [pow_succ]
    have := house_pow_le_pow_house ((M + 4) * M + 1)
    nlinarith
  have H_product_rule : k * (g + k) ≤ B ^ (2 * ((M + 4) * M) + 3) := by
    calc k * (g + k) ≤ B ^ ((M + 4) * M + 1) * B ^ ((M + 4) * M + 2) := Nat.mul_le_mul hk' hgk
      _ = B ^ (2 * ((M + 4) * M) + 3) := by rw [← pow_add]; ring_nf
  have exp_nilpotent_intertiner : 2 * ((M + 4) * M) + 3 < 4 * (M + 2) ^ 3 := by nlinarith [Nat.zero_le (M ^ 3), Nat.zero_le (M ^ 2)]
  have hlt : B ^ (2 * ((M + 4) * M) + 3) < B ^ (4 * (M + 2) ^ 3) := Nat.pow_lt_pow_right (by omega) exp_nilpotent_intertiner
  omega

end fiber_nonempty_noether_lemma_and_nullstellensatz

end uniform_fiber_transfer

open uniform_fiber_transfer in
theorem nullstellensatz_implies_uniform_fiber_transfer : implication_nullstellensatz_to_transfer := by
  intro h_contradiction γ ι κ Ω _ _ _ _ _ M g Y c hM hY
  classical
  set N := auxiliary_natural_bound M g
  have hA : ∀ β ia, main_estimates_and_descent g ((coefficient_matrix_matrix_rank_and_polynomial_reconstruction N (N + g) fun i => split_vars_polynomial (Y i)) β ia) := by
    intro β ia
    simp only [coefficient_matrix_matrix_rank_and_polynomial_reconstruction, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact split_coeff_property (hY ia.1) _
    · exact (bounded_poly_closure_properties_holds γ γ g g 0 0).2.1
  have he : ∀ β, main_estimates_and_descent g (constant_one_coeff_vector (ι := ι) (MvPolynomial γ ℤ) (N + g) β) := by
    intro β
    simp only [constant_one_coeff_vector, coeff_one]
    split_ifs
    · rw [← C_1]
      exact (bounded_poly_closure_properties_holds γ γ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · exact (bounded_poly_closure_properties_holds γ γ g g 0 0).2.1
  obtain ⟨μ, R, ⟨k, hk, hμB⟩, w_is_integral, hR, h_c_prime⟩ := specialization_rank_criterion g _ _ hA he c
  have hcard : card (ι → Fin (N + g + 1)) + 1 ≤ (N + g + 1) ^ M + 1 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hM) 1
  have h_diff_at_3 : ∀ i, (Y i).totalDegree ≤ g := fun i => (hY i).1
  refine ⟨μ, R, integrality_degree_monotone_polynomial_homogenization_lift (product_bound_by_exponential_matrix_rank_and_polynomial_reconstruction (hk.trans hcard)) hμB, w_is_integral, fun r hr => ?_,
    fun Ω' _ _ _ c' h1 h2 => ?_⟩
  · obtain ⟨⟨k', hk', hB⟩, hrc⟩ := hR r hr
    exact ⟨integrality_degree_monotone_polynomial_homogenization_lift ((product_bound_by_exponential_matrix_rank_and_polynomial_reconstruction (hk'.trans hcard)).trans (Nat.sub_le _ _)) hB, hrc⟩
  · rw [algebraic_independence_criterion_matrix_rank_and_polynomial_reconstruction h_contradiction hM Y h_diff_at_3 c', algebraic_independence_criterion_matrix_rank_and_polynomial_reconstruction h_contradiction hM Y h_diff_at_3 c]
    exact not_congr (h_c_prime Ω' c' h1 h2)

end bounded_height_framework.option_elimination_reduction
