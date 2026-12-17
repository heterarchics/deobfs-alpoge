import Mathlib
import Proofs.deg_lex_monomial_order
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.gram_matrix_null_vector

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.E.multivariate_degree_bounds

open MvPolynomial elliptic_torsion_conjecture.G

noncomputable section

theorem integer_nullspace_bound_multivariate_degree_bounds {ι J : Type} [Fintype J] (h : ℕ) (Ψ : J → ι →₀ ℤ) (k₀ : J)
    (hn : ∀ k, finsupp_l1_norm (Ψ k) ≤ 2 ^ h)
    (hex : ∃ v : J → ℚ, v k₀ ≠ 0 ∧ ∀ x : ι, ∑ k, v k * (Ψ k x : ℚ) = 0) :
    ∃ w : J → ℤ, w k₀ ≠ 0 ∧ (∀ k, |w k| ≤ 2 ^ (Fintype.card J * (2 * h + Fintype.card J))) ∧
      ∀ x : ι, ∑ k, w k * Ψ k x = 0 := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨v, cons_le_sum_pairs, fatou_component⟩ := hex
  obtain ⟨w, hw0, hwb, hw⟩ := elliptic_torsion_conjecture.G.integer_null_vector_existence_main ι (Fintype.card J) h (fun i => Ψ (e.symm i)) (e k₀)
    (fun i => hn _) ⟨fun i => v (e.symm i), by simpa using cons_le_sum_pairs, fun x => by
      show ∑ i, v (e.symm i) * (Ψ (e.symm i) x : ℚ) = 0
      rw [Equiv.sum_comp e.symm (fun k => v k * (Ψ k x : ℚ))]; exact fatou_component x⟩
  refine ⟨fun k => w (e k), hw0, fun k => hwb _, fun x => ?_⟩
  have h2 := Equiv.sum_comp e (fun i => w i * Ψ (e.symm i) x)
  simp only [Equiv.symm_apply_apply] at h2
  rw [h2]; exact hw x

def flatten_polynomial_truncated {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
  Finsupp.onFinset ((Finset.range T).sigma fun i => (P.coeff i).support)
    (fun x => if x.1 < T then (P.coeff x.1).coeff x.2 else 0) (by
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_range]
      split_ifs at hx with h
      · exact ⟨h, mem_support_iff.mpr hx⟩
      · exact absurd rfl hx)

theorem flatten_polynomial_truncated_eval {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ))
    (x : (_ : ℕ) × (Fin n →₀ ℕ)) :
    flatten_polynomial_truncated T P x = if x.1 < T then (P.coeff x.1).coeff x.2 else 0 := by
  unfold flatten_polynomial_truncated; rw [Finsupp.onFinset_apply]

theorem flatten_truncated_height_bound {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    finsupp_l1_norm (flatten_polynomial_truncated T P) ≤ ∑ i ∈ Finset.range T, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff i) := by
  classical
  unfold finsupp_l1_norm mv_polynomial_l1_norm_height_bounds_and_derivations
  calc ∑ x ∈ (flatten_polynomial_truncated T P).support, ((flatten_polynomial_truncated T P) x).natAbs
      ≤ ∑ x ∈ (Finset.range T).sigma (fun i => (P.coeff i).support), ((flatten_polynomial_truncated T P) x).natAbs :=
        Finset.sum_le_sum_of_subset (by unfold flatten_polynomial_truncated; exact Finsupp.support_onFinset_subset)
    _ = ∑ i ∈ Finset.range T, ∑ c ∈ (P.coeff i).support, ((P.coeff i).coeff c).natAbs := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro c _
        rw [flatten_polynomial_truncated_eval, if_pos (Finset.mem_range.mp hi)]

theorem height_of_zero_mvpolynomial {n : ℕ} : mv_polynomial_l1_norm_height_bounds_and_derivations (0 : MvPolynomial (Fin n) ℤ) = 0 := by simp [mv_polynomial_l1_norm_height_bounds_and_derivations]

theorem partial_sum_height_le_full_sum {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∑ i ∈ Finset.range T, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff i) ≤ ∑ i ∈ P.support, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff i) := by
  classical
  calc ∑ i ∈ Finset.range T, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff i)
      ≤ ∑ i ∈ Finset.range T ∪ P.support, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff i) :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ i ∈ P.support, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff i) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        rw [Polynomial.notMem_support_iff.mp hx, height_of_zero_mvpolynomial]

theorem height_constant_polynomial_bound {n : ℕ} (T : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    finsupp_l1_norm (flatten_polynomial_truncated T (Polynomial.C p)) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations p := by
  refine le_trans (flatten_truncated_height_bound T _) (le_trans (partial_sum_height_le_full_sum T _) ?_)
  refine le_trans (Finset.sum_le_sum_of_subset (Polynomial.support_C_subset p)) ?_
  simp

theorem height_monomial_times_poly_bound {n : ℕ} (T i' : ℕ) (s : Fin n →₀ ℕ)
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    finsupp_l1_norm (flatten_polynomial_truncated T (Polynomial.monomial i' (monomial s 1) * P)) ≤
      ∑ k ∈ P.support, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff k) := by
  refine le_trans (flatten_truncated_height_bound T _) ?_
  have log_height_bound : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations ((Polynomial.monomial i' (monomial s 1) * P).coeff i) ≤
      if i' ≤ i then mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff (i - i')) else 0 := by
    intro i
    rw [monomial_mul_coeff]
    split_ifs
    · refine le_trans (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _) ?_
      rw [elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]; simp
    · simp [height_of_zero_mvpolynomial]
  refine le_trans (Finset.sum_le_sum fun i _ => log_height_bound i) ?_
  calc ∑ i ∈ Finset.range T, (if i' ≤ i then mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff (i - i')) else 0)
      ≤ ∑ i ∈ Finset.range (i' + T), (if i' ≤ i then mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff (i - i')) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
    _ = ∑ k ∈ Finset.range T, mv_polynomial_l1_norm_height_bounds_and_derivations (P.coeff k) := by
        rw [Finset.sum_range_add]
        rw [Finset.sum_eq_zero (fun i hi => if_neg (by simp at hi; omega)), zero_add]
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    _ ≤ _ := partial_sum_height_le_full_sum T P

def index_finset_sigma {n : ℕ} (z0 T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) :
    Finset ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) :=
  (fin_ge_suffix (n := n) z0 ×ˢ Finset.range T).sigma supp

def variable_polynomial_from_coefficients {R : Type} [CommRing R] {n : ℕ} (T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ))
    (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R) (j : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
  ∑ i ∈ Finset.range T, Polynomial.monomial i (∑ s ∈ supp (j, i), monomial s (a ⟨(j, i), s⟩))

theorem monomial_coefficient_scalar_factor {R : Type} [CommRing R] {n : ℕ} (i' i : ℕ) (s c : Fin n →₀ ℕ) (r : R)
    (P : Polynomial (MvPolynomial (Fin n) R)) :
    ((Polynomial.monomial i' (monomial s r) * P).coeff i).coeff c =
      r * ((Polynomial.monomial i' (monomial s 1) * P).coeff i).coeff c := by
  rw [monomial_mul_coeff, monomial_mul_coeff]
  split_ifs
  · rw [coeff_monomial_mul', coeff_monomial_mul']; split_ifs <;> simp
  · simp

theorem sum_variable_polys_coefficient_expansion {R : Type} [CommRing R] {n : ℕ} (z0 T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) R)) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((∑ j ∈ fin_ge_suffix (n := n) z0, variable_polynomial_from_coefficients T supp a j * Q j).coeff i).coeff c =
      ∑ t ∈ index_finset_sigma z0 T supp,
        a t * ((Polynomial.monomial t.1.2 (monomial t.2 1) * Q t.1.1).coeff i).coeff c := by
  rw [index_finset_sigma, Finset.sum_sigma, Finset.sum_product]
  simp only [variable_polynomial_from_coefficients, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro s _
  exact monomial_coefficient_scalar_factor _ _ _ _ _ _

theorem variable_poly_coefficient_formula {R : Type} [CommRing R] {n : ℕ} (T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (j : Fin n) (k : ℕ) :
    (variable_polynomial_from_coefficients T supp a j).coeff k =
      if k < T then ∑ s ∈ supp (j, k), monomial s (a ⟨(j, k), s⟩) else 0 := by
  simp [variable_polynomial_from_coefficients, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem sum_monomials_coefficient {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (m : Fin n →₀ ℕ) :
    (∑ s ∈ S, monomial s (b s)).coeff m = if m ∈ S then b m else 0 := by
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

theorem sum_monomial_totalDegree_le {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (B : ℕ) (hS : ∀ s ∈ S, s.degree ≤ B) :
    (∑ s ∈ S, monomial s (b s)).totalDegree ≤ B := by
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  exact le_trans (totalDegree_monomial_le _ _) (hS s hs)

theorem gheight_support_bound {R : Type} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : p.totalDegree ≤ B) : p.support.card ≤ (B + 1) ^ n := by
  classical
  have : (Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).card = (B + 1) ^ n := by simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun s : Fin n →₀ ℕ => (fun k => s k : Fin n → ℕ))
  · intro s hs
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro k; have := support_exponent_leq_total_degree_multivariate_degree_bounds hs k; omega
  · intro s _ t _ hst
    exact Finsupp.ext (fun k => congrFun hst k)

theorem coeff_mul_eq_of_low_coeffs_eq {S : Type} [CommSemiring S] (P Q R : Polynomial S) (i : ℕ)
    (h : ∀ k ≤ i, P.coeff k = Q.coeff k) : (P * R).coeff i = (Q * R).coeff i := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

theorem coeff_C_sum_smul_distributes {R : Type} [CommRing R] {n : ℕ} {I : Type} [Fintype I] (v : I → R)
    (Ψ : I → MvPolynomial (Fin n) R) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((Polynomial.C (∑ ι, v ι • Ψ ι)).coeff i).coeff c =
      ∑ ι, v ι * ((Polynomial.C (Ψ ι)).coeff i).coeff c := by
  simp only [Polynomial.coeff_C]
  split_ifs
  · simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  · simp

theorem axiom_of_baire_class_main (n z0 T' ω norm_quotient_bound h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) ℤ)
    (hL : ∀ j : Fin n, z0 ≤ j.val → is_leading_term_filtered_submodule_leading_term_transcendence j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ norm_quotient_bound)
    (norm_height_bound : ∀ ι, mv_polynomial_l1_norm_height_bounds_and_derivations (Ψ ι) ≤ 2 ^ h)
    (h_integrally_closed : ∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, mv_polynomial_l1_norm_height_bounds_and_derivations ((Rel j).coeff i) ≤ 2 ^ h)
    (hcard : T' * (∏ j ∈ fin_ge_suffix (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (norm_quotient_bound + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ ((Fintype.card I + n * T' * (norm_quotient_bound + ω * T' + 1) ^ n) *
        (2 * h + (Fintype.card I + n * T' * (norm_quotient_bound + ω * T' + 1) ^ n)))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ norm_quotient_bound + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤
          2 ^ ((Fintype.card I + n * T' * (norm_quotient_bound + ω * T' + 1) ^ n) *
            (2 * h + (Fintype.card I + n * T' * (norm_quotient_bound + ω * T' + 1) ^ n)))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ fin_ge_suffix (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have total_degree_preserved : ∀ p : MvPolynomial (Fin n) ℤ, (φ p).totalDegree = p.totalDegree := by
    intro p; unfold MvPolynomial.totalDegree; rw [support_map_of_injective p hinj]
  let mapped_relations : Fin n → Polynomial (MvPolynomial (Fin n) ℚ) := fun j => (Rel j).map φ
  let poly_map : I → MvPolynomial (Fin n) ℚ := fun ι => φ (Ψ ι)
  have h_l_exists_2 : ∀ j : Fin n, z0 ≤ j.val → is_leading_term_filtered_submodule_leading_term_transcendence j ((mapped_relations j).coeff 0) := by
    intro j hj
    obtain ⟨⟨fatou_component, hc⟩, hd⟩ := hL j hj
    simp only [mapped_relations, Polynomial.coeff_map]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [vars_map_of_injective _ hinj]; exact fatou_component
    · rw [total_degree_preserved, coeff_map]; simpa using hc
    · rw [total_degree_preserved]; exact hd
  have h_intro_95 : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((mapped_relations j).coeff i).totalDegree ≤ ω * i := by
    intro j hj i hi; simp only [mapped_relations, Polynomial.coeff_map, total_degree_preserved]; exact hω j hj i hi
  have psi_eval_product : ∀ ι, (poly_map ι).totalDegree ≤ norm_quotient_bound := by intro ι; simp only [poly_map, total_degree_preserved]; exact hΨ ι
  have h_degree_product_bound : T' * (∏ j ∈ fin_ge_suffix (n := n) z0, ((mapped_relations j).coeff 0).totalDegree) *
      (norm_quotient_bound + ω * T' + 1) ^ z0 < Fintype.card I := by
    simp only [mapped_relations, Polynomial.coeff_map, total_degree_preserved]; exact hcard
  obtain ⟨theta_term_vanishing_ideal_cone_geometry, h_vanishing_ideal_cone, trivial_at_other_places, h_vanishing_remainder, h_degree_bound_6⟩ := degree_bound_nonzero_vanishing_combination ℚ n z0 T' ω norm_quotient_bound mapped_relations I poly_map h_l_exists_2 h_intro_95 psi_eval_product h_degree_product_bound
  obtain ⟨ι₀, h_injective_23⟩ := Function.ne_iff.mp h_vanishing_ideal_cone
  let supp : Fin n × ℕ → Finset (Fin n →₀ ℕ) := fun p => ((trivial_at_other_places p.1).coeff p.2).support
  let prefix_filter_set := index_finset_sigma z0 T' supp
  let col : I ⊕ prefix_filter_set → ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
    Sum.elim (fun ι => flatten_polynomial_truncated T' (Polynomial.C (Ψ ι)))
      (fun t => flatten_polynomial_truncated T' (Polynomial.monomial t.1.1.2 (monomial t.1.2 1) * Rel t.1.1.1))
  have h_algebra_map_in_e : ∀ t ∈ prefix_filter_set, z0 ≤ t.1.1.val ∧ t.1.2 < T' ∧ t.2 ∈ supp t.1 := by
    intro t ht
    simp only [prefix_filter_set, index_finset_sigma, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, mem_high_vars_iff] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hn : ∀ k, finsupp_l1_norm (col k) ≤ 2 ^ h := by
    rintro (ι | t)
    · exact le_trans (height_constant_polynomial_bound T' _) (norm_height_bound ι)
    · exact le_trans (height_monomial_times_poly_bound T' _ _ _) (h_integrally_closed _ (h_algebra_map_in_e t.1 t.2).1)
  let val_in_ring_of_int : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℚ := fun t => ((trivial_at_other_places t.1.1).coeff t.1.2).coeff t.2
  let aeval_zero_iff_under_algebraic_independence : I ⊕ prefix_filter_set → ℚ := Sum.elim theta_term_vanishing_ideal_cone_geometry (fun t => -val_in_ring_of_int t.1)
  have hcast : ∀ (P : Polynomial (MvPolynomial (Fin n) ℤ)) (i : ℕ) (c : Fin n →₀ ℕ),
      (((P.coeff i).coeff c : ℤ) : ℚ) = ((P.map φ).coeff i).coeff c := by
    intro P i c; simp [φ, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have mv_poly_bound : ∀ (i' : ℕ) (s : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)),
      (Polynomial.monomial i' (monomial s 1) * P).map φ = Polynomial.monomial i' (monomial s 1) * P.map φ := by
    intro i' s P; simp [φ, Polynomial.map_mul, Polynomial.map_monomial, MvPolynomial.map_monomial]
  have hrel : ∀ x, ∑ k, aeval_zero_iff_under_algebraic_independence k * ((col k x : ℤ) : ℚ) = 0 := by
    rintro ⟨i, c⟩
    rw [Fintype.sum_sum_type]
    simp only [aeval_zero_iff_under_algebraic_independence, col, Sum.elim_inl, Sum.elim_inr, flatten_polynomial_truncated_eval]
    by_cases hi : i < T'
    · simp only [if_pos hi, hcast, mv_poly_bound, Polynomial.map_C]
      rw [Finset.sum_coe_sort prefix_filter_set (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => -val_in_ring_of_int t *
        ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℚ)) * Polynomial.map φ (Rel t.1.1)).coeff i).coeff c)]
      have hA' : ((∑ j ∈ fin_ge_suffix (n := n) z0, variable_polynomial_from_coefficients T' supp val_in_ring_of_int j * mapped_relations j).coeff i) =
          ((∑ j ∈ fin_ge_suffix (n := n) z0, trivial_at_other_places j * mapped_relations j).coeff i) := by
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl; intro j _
        apply coeff_mul_eq_of_low_coeffs_eq; intro k hk
        rw [variable_poly_coefficient_formula, if_pos (by omega)]
        exact support_sum_monomial_coeff _
      have hE := congrArg (fun p => p.coeff c) (h_degree_bound_6 i hi)
      simp only [Polynomial.coeff_sub, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hE
      rw [← hA', sum_variable_polys_coefficient_expansion, coeff_C_sum_smul_distributes] at hE
      simp only [neg_mul, Finset.sum_neg_distrib]
      simpa [poly_map, mapped_relations, prefix_filter_set, sub_eq_add_neg] using hE
    · simp [if_neg hi]
  obtain ⟨w, hw0, hwb, hw⟩ := integer_nullspace_bound_multivariate_degree_bounds h col (Sum.inl ι₀) hn ⟨aeval_zero_iff_under_algebraic_independence, by simpa [aeval_zero_iff_under_algebraic_independence] using h_injective_23, hrel⟩
  let teichmuller_unique_hausdorff : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℤ :=
    fun x => if hx : x ∈ prefix_filter_set then w (Sum.inr ⟨x, hx⟩) else 0
  have teichmuller_eq_w : ∀ t : prefix_filter_set, teichmuller_unique_hausdorff t.1 = w (Sum.inr t) := fun t => by simp [teichmuller_unique_hausdorff, t.2]
  have left_kernel_of_one_minus_eps : Fintype.card (I ⊕ prefix_filter_set) ≤ Fintype.card I + n * T' * (norm_quotient_bound + ω * T' + 1) ^ n := by
    rw [Fintype.card_sum, Fintype.card_coe]
    apply Nat.add_le_add_left
    simp only [prefix_filter_set, index_finset_sigma]
    rw [Finset.card_sigma]
    calc ∑ p ∈ fin_ge_suffix (n := n) z0 ×ˢ Finset.range T', (supp p).card
        ≤ ∑ p ∈ fin_ge_suffix (n := n) z0 ×ˢ Finset.range T', (norm_quotient_bound + ω * T' + 1) ^ n := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_product, Finset.mem_range] at hp
          apply gheight_support_bound
          exact le_trans (h_vanishing_remainder p.1 p.2) (by have := Nat.mul_le_mul_left ω (le_of_lt hp.2); omega)
      _ = (fin_ge_suffix (n := n) z0).card * T' * (norm_quotient_bound + ω * T' + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ n * T' * (norm_quotient_bound + ω * T' + 1) ^ n := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hbound : ∀ k, |w k| ≤ 2 ^ ((Fintype.card I + n * T' * (norm_quotient_bound + ω * T' + 1) ^ n) *
      (2 * h + (Fintype.card I + n * T' * (norm_quotient_bound + ω * T' + 1) ^ n))) := fun k =>
    le_trans (hwb k) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul left_kernel_of_one_minus_eps (by omega)))
  refine ⟨fun ι => w (Sum.inl ι), ?_, fun ι => hbound _,
    variable_polynomial_from_coefficients T' supp (fun x => -teichmuller_unique_hausdorff x), ?_, ?_, ?_⟩
  · intro fatou_component; exact hw0 (by simpa using congrFun fatou_component ι₀)
  · intro j i
    rw [variable_poly_coefficient_formula]
    split_ifs
    · exact sum_monomial_totalDegree_le _ _ _ (fun s hs => le_trans (le_totalDegree hs) (h_vanishing_remainder j i))
    · simp
  · intro j i mon
    rw [variable_poly_coefficient_formula]
    split_ifs
    · rw [sum_monomials_coefficient]
      split_ifs
      · rw [abs_neg]
        by_cases hx : (⟨(j, i), mon⟩ : (_ : Fin n × ℕ) × (Fin n →₀ ℕ)) ∈ prefix_filter_set
        · simp only [teichmuller_unique_hausdorff, dif_pos hx]; exact hbound _
        · simp only [teichmuller_unique_hausdorff, dif_neg hx, abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]; positivity
  · intro i hi
    ext c
    have hG := hw ⟨i, c⟩
    rw [Fintype.sum_sum_type] at hG
    simp only [col, Sum.elim_inl, Sum.elim_inr, flatten_polynomial_truncated_eval, if_pos hi, ← teichmuller_eq_w] at hG
    rw [Finset.sum_coe_sort prefix_filter_set (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => teichmuller_unique_hausdorff t *
      ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℤ)) * Rel t.1.1).coeff i).coeff c)] at hG
    rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C_sum_smul_distributes, sum_variable_polys_coefficient_expansion]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hG

end

end elliptic_torsion_conjecture.E.multivariate_degree_bounds

namespace elliptic_torsion_conjecture.E

theorem axiom_of_baire_class : elliptic_torsion_conjecture.E.integer_linear_dependence := by
  intro n z0 T' ω norm_quotient_bound h Rel I _ Ψ hL hω hΨ norm_height_bound h_integrally_closed hcard
  exact elliptic_torsion_conjecture.E.multivariate_degree_bounds.axiom_of_baire_class_main n z0 T' ω norm_quotient_bound h Rel I Ψ hL hω hΨ norm_height_bound h_integrally_closed hcard

end elliptic_torsion_conjecture.E
