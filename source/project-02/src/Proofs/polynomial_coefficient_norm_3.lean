module
public import Proofs.commuting_derivations_height
public import Proofs.fast_growing_iterate_bounds
public import Proofs.derivation_degree_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval omega_tprod)
open Fintype (card)

private def sum_abs_coeffs_bounded_complexity_framework {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sum_abs_coeffs_over_superset_bounded_complexity_framework {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [sum_abs_coeffs_over_superset_bounded_complexity_framework support_add, sum_abs_coeffs_over_superset_bounded_complexity_framework (P := P) Finset.subset_union_left,
    sum_abs_coeffs_over_superset_bounded_complexity_framework (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    have hc : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [hc]; exact Int.natAbs_add_le _ _

private theorem sum_le_algebraic_independence_bounding {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (by omega)

private theorem nat_abs_sum_monomial_bound {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (monomial a c) ≤ c.natAbs := by
  classical
  rw [sum_abs_coeffs_over_superset_bounded_complexity_framework support_monomial_subset, Finset.sum_singleton]; simp

private theorem height_mul_le_mul_height {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  calc sum_abs_coeffs_bounded_complexity_framework (P * Q)
      = sum_abs_coeffs_bounded_complexity_framework (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          sum_abs_coeffs_bounded_complexity_framework (monomial a (P.coeff a) * monomial b (Q.coeff b)) :=
        (sum_le_algebraic_independence_bounding _ _).trans (Finset.sum_le_sum fun a _ => sum_le_algebraic_independence_bounding _ _)
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [monomial_mul_monomial, ← Int.natAbs_mul]; exact nat_abs_sum_monomial_bound _ _
    _ = sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by rw [sum_abs_coeffs_bounded_complexity_framework, sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul_sum]

private theorem height_finset_prod_le_number_field_approximation_and_witt_vectors {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∏ i ∈ s, f i) ≤ ∏ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [C_1] using nat_abs_sum_monomial_bound (σ := σ) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (height_mul_le_mul_height _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem height_X_pow_le_one {σ : Type} (i : σ) (e : ℕ) :
    sum_abs_coeffs_bounded_complexity_framework (X i ^ e : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]; exact nat_abs_sum_monomial_bound _ _

private theorem coeff_sum_X_le_one {σ : Type} (i : σ) : sum_abs_coeffs_bounded_complexity_framework (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using height_X_pow_le_one i 1

private theorem height_neg_le_height {σ : Type} (P : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (-P) ≤ sum_abs_coeffs_bounded_complexity_framework P := by
  have h : -P = monomial 0 (-1) * P := by rw [← C_apply, C_neg, C_1, neg_one_mul]
  rw [h]
  exact (height_mul_le_mul_height _ _).trans
    (by simpa using Nat.mul_le_mul_right _ (nat_abs_sum_monomial_bound (σ := σ) 0 (-1)))

private theorem coeff_sum_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (rename f P) ≤ sum_abs_coeffs_bounded_complexity_framework P := by
  calc sum_abs_coeffs_bounded_complexity_framework (rename f P) = sum_abs_coeffs_bounded_complexity_framework (∑ a ∈ P.support, rename f (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, sum_abs_coeffs_bounded_complexity_framework (rename f (monomial a (P.coeff a))) := sum_le_algebraic_independence_bounding _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [rename_monomial]; exact nat_abs_sum_monomial_bound _ _
    _ = sum_abs_coeffs_bounded_complexity_framework P := rfl

private theorem height_pderiv_le_totalDegree_mul {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (pderiv i P) ≤ P.totalDegree * sum_abs_coeffs_bounded_complexity_framework P := by
  calc sum_abs_coeffs_bounded_complexity_framework (pderiv i P) = sum_abs_coeffs_bounded_complexity_framework (∑ a ∈ P.support, pderiv i (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, sum_abs_coeffs_bounded_complexity_framework (pderiv i (monomial a (P.coeff a))) := sum_le_algebraic_independence_bounding _ _
    _ ≤ ∑ a ∈ P.support, P.totalDegree * (P.coeff a).natAbs := Finset.sum_le_sum fun a ha => by
        rw [pderiv_monomial]
        refine (nat_abs_sum_monomial_bound _ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul_right _
          ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree _ _))
    _ = P.totalDegree * sum_abs_coeffs_bounded_complexity_framework P := by rw [sum_abs_coeffs_bounded_complexity_framework, Finset.mul_sum]

private theorem pderiv_total_degree_le_sub_one {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  have := Finsupp.degree_mono (tsub_le_self : a - Finsupp.single i 1 ≤ a)
  simpa [Finsupp.degree_apply, Finsupp.sum] using this

private theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (u : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval u P) = ∑ i, aeval u (pderiv i P) * D (u i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : aeval u (C c : MvPolynomial σ ℤ) = algebraMap ℚ K (c : ℚ) := by simp
    rw [h, D.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h : ∀ i, aeval u (pderiv i (p * X j)) * D (u i) =
        aeval u (pderiv i p) * D (u i) * u j + if i = j then aeval u p * D (u j) else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      ← Finset.sum_mul]
    ring

private theorem exists_poly_representing_iterated_derivations {K σ : Type} [Field K] [CharZero K] [Fintype σ] (u : σ → K) {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (Q : Fin r → σ → MvPolynomial σ ℤ)
    (hQ : ∀ a l, aeval u (Q a l) = v a (u l)) (q R : ℕ) (hq : ∀ a l, (Q a l).totalDegree ≤ q)
    (hR : ∀ a l, sum_abs_coeffs_bounded_complexity_framework (Q a l) ≤ R) (P : MvPolynomial σ ℤ) :
    ∀ (m : ℕ) (a : Fin m → Fin r), ∃ P' : MvPolynomial σ ℤ, P'.totalDegree ≤ P.totalDegree + m * q ∧
      sum_abs_coeffs_bounded_complexity_framework P' ≤ sum_abs_coeffs_bounded_complexity_framework P * (card σ * (P.totalDegree + m * q) * R) ^ m ∧
      aeval u P' = product_eval (v ∘ a) (aeval u P) := by
  intro m
  induction m with
  | zero => intro a; exact ⟨P, by simp, by simp, by simp [product_eval]⟩
  | succ m ih =>
    intro a
    obtain ⟨P', total_coeff_degree, hnorm, heq⟩ := ih (a ∘ Fin.succ)
    refine ⟨∑ i, pderiv i P' * Q (a 0) i, ?_, ?_, ?_⟩
    · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
      have := pderiv_total_degree_le_sub_one i P'
      have := hq (a 0) i
      rw [add_mul, one_mul]
      omega
    · have hW : card σ * (P.totalDegree + m * q) * R ≤
          card σ * (P.totalDegree + (m + 1) * q) * R := by
        gcongr; omega
      have h_deriv_degree_le : P'.totalDegree ≤ P.totalDegree + (m + 1) * q := by rw [add_mul]; omega
      calc sum_abs_coeffs_bounded_complexity_framework (∑ i, pderiv i P' * Q (a 0) i)
          ≤ ∑ i : σ, P'.totalDegree * sum_abs_coeffs_bounded_complexity_framework P' * R :=
            (sum_le_algebraic_independence_bounding _ _).trans (Finset.sum_le_sum fun i _ => (height_mul_le_mul_height _ _).trans
              (Nat.mul_le_mul (height_pderiv_le_totalDegree_mul i P') (hR (a 0) i)))
        _ = card σ * (P'.totalDegree * sum_abs_coeffs_bounded_complexity_framework P' * R) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ card σ * ((P.totalDegree + (m + 1) * q) *
              (sum_abs_coeffs_bounded_complexity_framework P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ m) * R) := by
            gcongr
            exact hnorm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW m))
        _ = sum_abs_coeffs_bounded_complexity_framework P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ (m + 1) := by ring
    · rw [map_sum]
      simp only [map_mul, hQ]
      rw [← derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, heq, bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.entropy_structure.iterated_derivation_succ]
      rfl

private theorem height_one_le_one_derivation_lift_properties {σ : Type} : sum_abs_coeffs_bounded_complexity_framework (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1, C_apply]; exact nat_abs_sum_monomial_bound _ _

private theorem height_prod_le_one_of_each_le_one {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) ≤ 1) : sum_abs_coeffs_bounded_complexity_framework (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using height_one_le_one_derivation_lift_properties (σ := σ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (height_mul_le_mul_height _ _).trans ?_
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    calc sum_abs_coeffs_bounded_complexity_framework (f i) * sum_abs_coeffs_bounded_complexity_framework (∏ l ∈ s, f l) ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem bounded_basis_existence (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) (hS : has_nat_size.entropy_admissibility G)
    (hD : axiom_jacobian_criterion G) (cover_data_lift_frame_transfer : reduction_problem_data) (r g : ℕ) (v : Fin r → Derivation ℚ cover_data_lift_frame_transfer.K cover_data_lift_frame_transfer.K)
    (hX : cover_data_lift_frame_transfer.has_nat_size g) (frame_derivative_formula : cover_data_lift_frame_transfer.admissible_data_condition_linear_recurrence_and_polynomial_bounds g v) :
    ∃ (σ : Type) (_ : Fintype σ) (u : σ → cover_data_lift_frame_transfer.K) (j : Fin cover_data_lift_frame_transfer.s → σ)
      (Q : Fin r → σ → MvPolynomial σ ℤ),
      card σ ≤ g + g * g ∧ (∀ l, bounded_dependence_with_constant (G (G (G g))) cover_data_lift_frame_transfer.y (u l)) ∧ (∀ i, u (j i) = cover_data_lift_frame_transfer.T i) ∧
      (∀ a l, aeval u (Q a l) = v a (u l)) ∧ (∀ a l, (Q a l).totalDegree ≤ 2 * G (G g) + 3) ∧
      ∀ a l, sum_abs_coeffs_bounded_complexity_framework (Q a l) ≤ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) := by
  classical
  have hX' : field_extension_data g cover_data_lift_frame_transfer.totranscendence_data_diophantine_approximation_framework_2 cover_data_lift_frame_transfer.y cover_data_lift_frame_transfer.c cover_data_lift_frame_transfer.w := hX
  obtain ⟨hind, -, htop, hcard, hc, hw, hT⟩ := hX'
  let ξ := cover_data_lift_frame_transfer.γ ⊕ cover_data_lift_frame_transfer.ι ⊕ Fin cover_data_lift_frame_transfer.s
  let x : ξ → cover_data_lift_frame_transfer.K := Sum.elim cover_data_lift_frame_transfer.c (Sum.elim cover_data_lift_frame_transfer.w cover_data_lift_frame_transfer.T)
  have h_card_exp_bound : card ξ ≤ g := by
    simp only [ξ, Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hx : ∀ l, bounded_dependence_with_constant g cover_data_lift_frame_transfer.y (x l) := by
    rintro (k | l | i)
    · exact hc k
    · exact hw l
    · exact hT i
  have hgen : ∀ f : cover_data_lift_frame_transfer.K, f ∈ gen x := by
    intro f
    have hle : gen (Sum.elim cover_data_lift_frame_transfer.c cover_data_lift_frame_transfer.w) ≤ gen x := by
      refine IntermediateField.adjoin.mono ℚ _ _ ?_
      rintro _ ⟨k | l, rfl⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr (Sum.inl l), rfl⟩
    exact hle (htop ▸ IntermediateField.mem_top)
  let E : alg_indep_data_algebraic_independence_bounding := { K := cover_data_lift_frame_transfer.K, τ := Fin cover_data_lift_frame_transfer.m ⊕ Fin cover_data_lift_frame_transfer.s, y := cover_data_lift_frame_transfer.y, indep := hind }
  obtain ⟨hr, hvf, -, -⟩ := hD cover_data_lift_frame_transfer g (Fin r) v hX frame_derivative_formula
  rw [Fintype.card_fin] at hr
  have h_g_dominates : g ≤ G g := (hG.lower_tail_sup g).le
  have hgd : g ≤ G (G g) := h_g_dominates.trans (hG.lower_tail_sup _).le
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G g) x := by
    refine ⟨?_, h_card_exp_bound.trans h_g_dominates, fun l => evaluation_divisibility_monotone h_g_dominates (hx l)⟩
    show card (Fin cover_data_lift_frame_transfer.m ⊕ Fin cover_data_lift_frame_transfer.s) ≤ G g
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hquot : ∀ a l, bounded_rational_expression (G (G g)) x (v a (x l)) := fun a l =>
    hS.2.2.2.2.1 E (G g) ξ x (v a (x l)) weighted_monomial_function (hvf a _ (hx l)) (hgen _)
  choose A B hA hB hB0 hAB using hquot
  obtain ⟨d, hd⟩ : ∃ d, d = G (G g) := ⟨_, rfl⟩
  rw [← hd] at hA hB hgd ⊢
  let σ := ξ ⊕ (Fin r × ξ)
  obtain ⟨u, hul, nonvanishing_on_closed_ball⟩ : ∃ u : σ → cover_data_lift_frame_transfer.K, (∀ l, u (Sum.inl l) = x l) ∧
      ∀ p : Fin r × ξ, u (Sum.inr p) = (aeval x (B p.1 p.2))⁻¹ :=
    ⟨Sum.elim x _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨QL, lattice_eq_2⟩ : ∃ QL : Fin r → ξ → MvPolynomial σ ℤ,
      ∀ a l, QL a l = rename Sum.inl (A a l) * X (Sum.inr (a, l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨has_sesquilinear_decomposition, hQR⟩ : ∃ has_sesquilinear_decomposition : Fin r → Fin r × ξ → MvPolynomial σ ℤ, ∀ a p, has_sesquilinear_decomposition a p =
      -(X (Sum.inr p) ^ 2 * ∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxu : ∀ P : MvPolynomial ξ ℤ, aeval u (rename Sum.inl P) = aeval x P := fun P => by
    rw [aeval_rename, show u ∘ Sum.inl = x from funext hul]
  have hvx : ∀ a l, aeval u (QL a l) = v a (x l) := fun a l => by
    rw [lattice_eq_2, map_mul, hxu, aeval_X, nonvanishing_on_closed_ball, ← hAB, mul_right_comm, mul_inv_cancel₀ (hB0 a l), one_mul]
  have coord_i_le_k_sq : ∀ a p, aeval u (has_sesquilinear_decomposition a p) = v a (u (Sum.inr p)) := fun a p => by
    rw [hQR, nonvanishing_on_closed_ball, Derivation.leibniz_inv, derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations]
    simp only [map_neg, map_mul, map_pow, map_sum, hxu, aeval_X, nonvanishing_on_closed_ball, hvx, smul_eq_mul, neg_mul]
  have h_not_in_ball : ∀ p : Fin r × ξ, ∀ l,
      (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ).totalDegree ≤ d ∧
      sum_abs_coeffs_bounded_complexity_framework (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ) ≤ d * 2 ^ d := fun p l =>
    ⟨(totalDegree_rename_le _ _).trans ((pderiv_total_degree_le_sub_one _ _).trans (hB p.1 p.2).1),
      (coeff_sum_rename_le _ _).trans ((height_pderiv_le_totalDegree_mul _ _).trans
        (Nat.mul_le_mul (hB p.1 p.2).1 (hB p.1 p.2).2))⟩
  have h_good_structure_bound : ∀ a l, (QL a l).totalDegree ≤ d + 1 ∧ sum_abs_coeffs_bounded_complexity_framework (QL a l) ≤ 2 ^ d := fun a l => by
    rw [lattice_eq_2]
    refine ⟨(totalDegree_mul _ _).trans ?_, (height_mul_le_mul_height _ _).trans ?_⟩
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : ξ → σ) (A a l)).trans (hA a l).1
      omega
    · have := (coeff_sum_rename_le (Sum.inl : ξ → σ) (A a l)).trans (hA a l).2
      have := coeff_sum_X_le_one (Sum.inr (a, l) : σ)
      calc _ ≤ 2 ^ d * 1 := Nat.mul_le_mul ‹_› ‹_›
        _ = 2 ^ d := mul_one _
  have h4 : (2 : ℕ) ^ d * 2 ^ d = 4 ^ d := by rw [← mul_pow]; norm_num
  have hRb : ∀ a p, (has_sesquilinear_decomposition a p).totalDegree ≤ 2 * d + 3 ∧
      sum_abs_coeffs_bounded_complexity_framework (has_sesquilinear_decomposition a p) ≤ g * (d * 4 ^ d) := fun a p => by
    rw [hQR]
    refine ⟨?_, (height_neg_le_height _).trans ((height_mul_le_mul_height _ _).trans ?_)⟩
    · rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow]
      have : (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l).totalDegree ≤ 2 * d + 1 :=
        totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (by
          have := (h_not_in_ball p l).1; have := (h_good_structure_bound a l).1; omega)
      omega
    · calc sum_abs_coeffs_bounded_complexity_framework (X (Sum.inr p) ^ 2 : MvPolynomial σ ℤ) *
            sum_abs_coeffs_bounded_complexity_framework (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l)
          ≤ 1 * ∑ l : ξ, d * 2 ^ d * 2 ^ d :=
            Nat.mul_le_mul (height_X_pow_le_one _ _) ((sum_le_algebraic_independence_bounding _ _).trans
              (Finset.sum_le_sum fun l _ => (height_mul_le_mul_height _ _).trans
                (Nat.mul_le_mul (h_not_in_ball p l).2 (h_good_structure_bound a l).2)))
        _ = card ξ * (d * 4 ^ d) := by
            rw [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc, h4]
        _ ≤ g * (d * 4 ^ d) := Nat.mul_le_mul_right _ h_card_exp_bound
  refine ⟨σ, inferInstance, u, fun i => Sum.inl (Sum.inr (Sum.inr i)),
    fun a => Sum.elim (QL a) (has_sesquilinear_decomposition a), ?_, ?_, fun i => hul _, ?_, ?_, ?_⟩
  · simp only [σ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add h_card_exp_bound (Nat.mul_le_mul (hr.trans
      (by simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega)) h_card_exp_bound)
  · rintro (l | p)
    · rw [hul]; exact evaluation_divisibility_monotone (hgd.trans (hG.lower_tail_sup _).le) (hx l)
    · rw [nonvanishing_on_closed_ball]
      have hxd : ∀ l, bounded_dependence_with_constant d E.y (x l) := fun l => evaluation_divisibility_monotone hgd (hx l)
      have := (hS.2.1 E d ξ).1 x _ hxd ⟨1, B p.1 p.2,
        ⟨by simp, height_one_le_one_derivation_lift_properties.trans Nat.one_le_two_pow⟩,
        hB p.1 p.2, hB0 p.1 p.2, by rw [map_one, mul_inv_cancel₀ (hB0 p.1 p.2)]⟩
      exact this
  · rintro a (l | p)
    · rw [hul]; exact hvx a l
    · exact coord_i_le_k_sq a p
  · rintro a (l | p)
    · exact (h_good_structure_bound a l).1.trans (by omega)
    · exact (hRb a p).1
  · have hR : 2 ^ d ≤ (g + 1) * (d + 1) * 4 ^ d := by
      calc 2 ^ d ≤ 1 * 1 * 4 ^ d := by
            rw [one_mul, one_mul, ← h4]; exact Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := by gcongr <;> omega
    rintro a (l | p)
    · exact (h_good_structure_bound a l).2.trans hR
    · refine (hRb a p).2.trans ?_
      calc g * (d * 4 ^ d) ≤ (g + 1) * ((d + 1) * 4 ^ d) := by gcongr <;> omega
        _ = _ := by ring

private theorem growth_function_iterate_bounds_derivation_lift_properties {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g b : ℕ} (hgb : g ≤ b) :
    2 * G (G g) + 3 ≤ G^[4] b ∧ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) ≤ G^[5] b ∧
      g + g * g ≤ G^[2] b := by
  have hd : G (G g) ≤ G^[2] b := hG.lift_iterate_monotone (i := 2) le_rfl hgb
  have h_finrank_bound_7 : 1000 ≤ G^[2] b := hG.thousand_le_double_iterate b
  have hg0 : g ≤ G^[0] b := hgb
  have hg2 : g ≤ G^[2] b := hG.up hg0 (by norm_num)
  have h2 : 2 ≤ G^[2] b := le_trans (by norm_num) h_finrank_bound_7
  have h1 : 1 ≤ G^[2] b := le_trans (by norm_num) h_finrank_bound_7
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) h_finrank_bound_7
  refine ⟨hG.c_plus_8_le_C (hG.entropy_subadditive h2 hd) (hG.up (le_trans (by norm_num) h_finrank_bound_7) (by norm_num)), ?_,
    hG.c_plus_8_le_C (hG.up hg0 (by norm_num)) (hG.entropy_subadditive hg0 hg0)⟩
  exact hG.entropy_subadditive (hG.entropy_subadditive (hG.c_plus_8_le_C hg2 h1) (hG.c_plus_8_le_C hd h1))
    (hG.up (hG.two_pow_q_le_C h4 hd) (by norm_num))

theorem lift_preserves_polynomial_bound_derivation_lift_properties : lift_preserves_derivation_lift_properties_3 := by
  intro G G' hL hS hD cover_data_lift_frame_transfer r g v hX frame_derivative_formula
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨σ, _, u, j, Q, hN, hsize, hj, hQ, hq, hR⟩ := bounded_basis_existence G hG hS hD cover_data_lift_frame_transfer r g v hX frame_derivative_formula
  obtain ⟨denominator_exists, -, h_param_bound_5⟩ := growth_function_iterate_bounds_derivation_lift_properties hG (le_refl g)
  let e := Fintype.equivFin σ
  refine ⟨card σ, u ∘ e.symm, hL.le (hN.trans h_param_bound_5) (by norm_num),
    fun l => evaluation_divisibility_monotone ?_ (hsize _), fun n k m i a b => ?_⟩
  · exact hL.le (i := 3) (b := g) le_rfl (by norm_num)
  let P₀ : MvPolynomial σ ℤ := ∏ l, X (j (i l)) ^ (b l : ℕ)
  have hP₀ : aeval u P₀ = omega_tprod (cover_data_lift_frame_transfer.T ∘ i) b := by
    simp only [P₀, omega_tprod, map_prod, map_pow, aeval_X, hj, Function.comp_apply]
  have h_bound_6 : P₀.totalDegree ≤ n * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (X (j (i l)) ^ (b l : ℕ) : MvPolynomial σ ℤ).totalDegree
        ≤ ∑ _l : Fin n, k := Finset.sum_le_sum fun l _ => by
          rw [totalDegree_X_pow]; exact (b l).2.le
      _ = n * k := by simp
  have n_pow_bound : sum_abs_coeffs_bounded_complexity_framework P₀ ≤ 1 := height_prod_le_one_of_each_le_one _ _ fun l _ => height_X_pow_le_one _ _
  obtain ⟨P', total_coeff_degree, hnorm, heq⟩ := exists_poly_representing_iterated_derivations u v Q hQ _ _ hq hR P₀ m a
  set q := 2 * G (G g) + 3
  set R := (g + 1) * (G (G g) + 1) * 4 ^ G (G g)
  set tower_function_growth_tower_construction := g + n + k + m
  obtain ⟨hqb, hRb, h_sc_reaches⟩ := growth_function_iterate_bounds_derivation_lift_properties hG (show g ≤ tower_function_growth_tower_construction by omega)
  have hn : n ≤ G^[0] tower_function_growth_tower_construction := show n ≤ tower_function_growth_tower_construction by omega
  have hk : k ≤ G^[0] tower_function_growth_tower_construction := show k ≤ tower_function_growth_tower_construction by omega
  have hm : m ≤ G^[0] tower_function_growth_tower_construction := show m ≤ tower_function_growth_tower_construction by omega
  have hnk : n * k ≤ G^[1] tower_function_growth_tower_construction := hG.entropy_subadditive hn hk
  have integrality_iff_real_cast : m * q ≤ G^[5] tower_function_growth_tower_construction := hG.entropy_subadditive (hG.up hm (by norm_num)) hqb
  have d6_le_64s : n * k + m * q ≤ G^[6] tower_function_growth_tower_construction := hG.c_plus_8_le_C (hG.up hnk (by norm_num)) integrality_iff_real_cast
  have hW : card σ * (n * k + m * q) * R ≤ G^[8] tower_function_growth_tower_construction :=
    hG.entropy_subadditive (hG.entropy_subadditive (hG.up (hN.trans h_sc_reaches) (by norm_num)) d6_le_64s) (hG.up hRb (by norm_num))
  have h_int_structure : (card σ * (n * k + m * q) * R) ^ m ≤ G^[9] tower_function_growth_tower_construction := hG.two_pow_q_le_C hW (hG.up hm (by norm_num))
  refine ⟨rename e P', ?_, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_rename_le _ _).trans (total_coeff_degree.trans ?_)
    have := hL.le denominator_exists (by norm_num)
    have : m * q ≤ G' g * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ this
    omega
  · refine (totalDegree_rename_le _ _).trans (total_coeff_degree.trans ?_)
    exact (Nat.add_le_add_right h_bound_6 _).trans (hL.le d6_le_64s (by norm_num))
  · show sum_abs_coeffs_bounded_complexity_framework (rename e P') ≤ 2 ^ G' tower_function_growth_tower_construction
    refine (coeff_sum_rename_le _ _).trans (hnorm.trans ?_)
    calc sum_abs_coeffs_bounded_complexity_framework P₀ * (card σ * (P₀.totalDegree + m * q) * R) ^ m
        ≤ 1 * (card σ * (n * k + m * q) * R) ^ m := by gcongr
      _ ≤ G' tower_function_growth_tower_construction := by rw [one_mul]; exact hL.le h_int_structure (by norm_num)
      _ ≤ 2 ^ G' tower_function_growth_tower_construction := (Nat.lt_two_pow_self).le
  · rw [aeval_rename, show (u ∘ e.symm) ∘ e = u from funext fun l => by simp [e], heq, hP₀]

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
