module
public import Proofs.primitive_element_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_3
open MvPolynomial IntermediateField

namespace partial_derivatives_and_valuation_bounds

section Poly
variable {σ : Type}

theorem finsupp_single_le_sum_partial_derivatives_and_valuation_bounds (m : σ →₀ ℕ) (o : σ) : m o ≤ m.sum fun _ e => e := by
  classical
  by_cases h : m o = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem finsupp_sum_add_single_partial_derivatives_and_valuation_bounds (m : σ →₀ ℕ) (o : σ) :
    ((m + Finsupp.single o 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem pderiv_support_coeff_nonzero_partial_derivatives_and_valuation_bounds {o : σ} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ (pderiv o p).support) :
    p.coeff (m + Finsupp.single o 1) ≠ 0 := by
  intro h0
  apply mem_support_iff.1 hm
  rw [coeff_pderiv, h0, zero_mul]

theorem pderiv_eq_zero_iff_no_o_monomials (o : σ) (p : MvPolynomial σ ℤ) : pderiv o p = 0 ↔ ∀ m ∈ p.support, m o = 0 := by
  classical
  constructor
  · intro h m hm
    by_contra hmo
    have hle : Finsupp.single o 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmo)
    have hc : (pderiv o p).coeff (m - Finsupp.single o 1) = (0 : MvPolynomial σ ℤ).coeff (m - Finsupp.single o 1) := by
      rw [h]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
    have hpos : (((m - Finsupp.single o 1 : σ →₀ ℕ) o : ℕ) : ℤ) + 1 ≠ 0 := by positivity
    exact (mem_support_iff.1 hm) ((mul_eq_zero.1 (hc.trans (by simp))).resolve_right hpos)
  · intro h
    ext m
    have hz : p.coeff (m + Finsupp.single o 1) = 0 := by
      by_contra hc
      have h' := h _ (mem_support_iff.2 hc)
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h'
      omega
    rw [coeff_pderiv, hz, zero_mul]
    simp

theorem pderiv_total_degree_strict_bound (o : σ) (p : MvPolynomial σ ℤ) (h : pderiv o p ≠ 0) :
    (pderiv o p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv o p).support
    (Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)) (fun s => s.sum fun _ e => e)
  have hle := le_totalDegree (mem_support_iff.2 (pderiv_support_coeff_nonzero_partial_derivatives_and_valuation_bounds hm))
  rw [finsupp_sum_add_single_partial_derivatives_and_valuation_bounds] at hle
  rw [totalDegree, hmax]
  exact hle

theorem pderiv_total_degree_bound_subst_degree_bounds (o : σ) (p : MvPolynomial σ ℤ) : (pderiv o p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv o p = 0
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · have := pderiv_total_degree_strict_bound o p h
    omega

theorem max_coeff_pderiv_le (o : σ) (p : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (pderiv o p) ≤ p.totalDegree * mv_polynomial_coefficient_sum_abs p := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  calc ∑ m ∈ (pderiv o p).support, ((pderiv o p).coeff m).natAbs
      ≤ ∑ m ∈ (pderiv o p).support, p.totalDegree * (p.coeff (m + Finsupp.single o 1)).natAbs := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle := le_totalDegree (mem_support_iff.2 (pderiv_support_coeff_nonzero_partial_derivatives_and_valuation_bounds hm))
        rw [finsupp_sum_add_single_partial_derivatives_and_valuation_bounds] at hle
        have hmo := finsupp_single_le_sum_partial_derivatives_and_valuation_bounds m o
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        have habs : (((m o : ℕ) : ℤ) + 1).natAbs = m o + 1 := by
          have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ ((m o : ℕ) : ℤ) + 1 by positivity)
          omega
        rw [habs]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = p.totalDegree * ∑ m ∈ (pderiv o p).support, (p.coeff (m + Finsupp.single o 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ p.totalDegree * ∑ m ∈ p.support, (p.coeff m).natAbs := by
        refine Nat.mul_le_mul_left _ ?_
        have is_unit_preserved_under_ring_map := Finset.sum_map (pderiv o p).support (addRightEmbedding (Finsupp.single o 1))
          (fun m => (p.coeff m).natAbs)
        simp only [addRightEmbedding_apply] at is_unit_preserved_under_ring_map
        rw [← is_unit_preserved_under_ring_map]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro m' hm'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
        exact mem_support_iff.2 (pderiv_support_coeff_nonzero_partial_derivatives_and_valuation_bounds hm)

theorem succ_le_pow_two {X : ℕ} (hX : 2 ≤ X) (c : ℕ) : c + 1 ≤ X ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    nlinarith

def iterated_pderiv (l : List σ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := l.foldr (fun o q => pderiv o q) p

theorem iterated_pderiv_degree_and_coeff_bound_partial_derivatives_and_valuation_bounds (l : List σ) (p : MvPolynomial σ ℤ) (h : iterated_pderiv l p ≠ 0) :
    (iterated_pderiv l p).totalDegree + l.length ≤ p.totalDegree ∧
      mv_polynomial_coefficient_sum_abs (iterated_pderiv l p) ≤ p.totalDegree ^ l.length * mv_polynomial_coefficient_sum_abs p := by
  induction l with
  | nil => simp [iterated_pderiv]
  | cons o l ih =>
    have h' : pderiv o (iterated_pderiv l p) ≠ 0 := h
    have hq : iterated_pderiv l p ≠ 0 := by
      intro h0
      apply h'
      rw [h0, map_zero]
    obtain ⟨h1, h2⟩ := ih hq
    have h3 := pderiv_total_degree_strict_bound o _ h'
    have h4 := max_coeff_pderiv_le o (iterated_pderiv l p)
    refine ⟨?_, ?_⟩
    · show (pderiv o (iterated_pderiv l p)).totalDegree + (l.length + 1) ≤ _
      omega
    · show mv_polynomial_coefficient_sum_abs (pderiv o (iterated_pderiv l p)) ≤ p.totalDegree ^ (l.length + 1) * mv_polynomial_coefficient_sum_abs p
      calc mv_polynomial_coefficient_sum_abs (pderiv o (iterated_pderiv l p)) ≤ (iterated_pderiv l p).totalDegree * mv_polynomial_coefficient_sum_abs (iterated_pderiv l p) := h4
        _ ≤ p.totalDegree * (p.totalDegree ^ l.length * mv_polynomial_coefficient_sum_abs p) := Nat.mul_le_mul (by omega) h2
        _ = p.totalDegree ^ (l.length + 1) * mv_polynomial_coefficient_sum_abs p := by ring

theorem iterated_pderiv_height_preservation {X c : ℕ} (hX : 2 ≤ X) {p : MvPolynomial σ ℤ} (hp : choice_admissibility X c p) (l : List σ)
    (h : iterated_pderiv l p ≠ 0) : choice_admissibility X (c * c + c) (iterated_pderiv l p) := by
  obtain ⟨h1, h2⟩ := iterated_pderiv_degree_and_coeff_bound_partial_derivatives_and_valuation_bounds l p h
  obtain ⟨hd, hn⟩ := hp
  have hlen : l.length ≤ c := by omega
  refine ⟨by nlinarith, ?_⟩
  have c_le_x := succ_le_pow_two hX c
  calc mv_polynomial_coefficient_sum_abs (iterated_pderiv l p) ≤ p.totalDegree ^ l.length * mv_polynomial_coefficient_sum_abs p := h2
    _ ≤ (c + 1) ^ c * X ^ c := by
        refine Nat.mul_le_mul ?_ hn
        calc p.totalDegree ^ l.length ≤ (c + 1) ^ l.length := Nat.pow_le_pow_left (by omega) _
          _ ≤ (c + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos c) hlen
    _ ≤ (X ^ c) ^ c * X ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left c_le_x c)
    _ = X ^ (c * c + c) := by rw [← pow_mul, ← pow_add]

theorem iterated_pderiv_preserves_variable_independence (o : σ) (p : MvPolynomial σ ℤ) (hp : ∀ m ∈ p.support, m o = 0)
    (l : List σ) : ∀ m ∈ (iterated_pderiv l p).support, m o = 0 := by
  induction l with
  | nil => exact hp
  | cons o' l ih =>
    intro m hm
    have hm' : m ∈ (pderiv o' (iterated_pderiv l p)).support := hm
    have h := ih _ (mem_support_iff.2 (pderiv_support_coeff_nonzero_partial_derivatives_and_valuation_bounds hm'))
    rw [Finsupp.add_apply] at h
    omega

theorem exists_nonvanishing_iterated_derivative_at_root {R : Type} [CommRing R] (u : σ → R) (p : MvPolynomial σ ℤ) (hp : p ≠ 0)
    (hu : aeval u p = 0) : ∃ l : List σ, iterated_pderiv l p ≠ 0 ∧ aeval u (iterated_pderiv l p) = 0 ∧
      ∀ o, aeval u (pderiv o (iterated_pderiv l p)) = 0 → pderiv o (iterated_pderiv l p) = 0 := by
  classical
  have hex : ∃ n, ∃ l : List σ, iterated_pderiv l p ≠ 0 ∧ aeval u (iterated_pderiv l p) = 0 ∧
      (iterated_pderiv l p).totalDegree = n := ⟨_, [], hp, hu, rfl⟩
  obtain ⟨l, h_last_bound_4, hlu, hln⟩ := Nat.find_spec hex
  refine ⟨l, h_last_bound_4, hlu, fun o ho => ?_⟩
  by_contra kernel_nonzero
  have hlt := pderiv_total_degree_strict_bound o _ kernel_nonzero
  exact Nat.find_min hex (m := (pderiv o (iterated_pderiv l p)).totalDegree) (by omega) ⟨o :: l, kernel_nonzero, ho, rfl⟩

end Poly

section Jacobian

theorem jacobian_det_zero_at_root (cone_element_from_finset : laurent_series_derivative) {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    {s : ℕ} (D : Fin s → Derivation ℤ K K) (u : ι → K) (e : Fin s → ι) (he : Function.Injective e)
    (Q : MvPolynomial ι ℤ) (hQ : Q ≠ 0) (q_rewrite : aeval u Q = 0)
    (hout : ∀ o, o ∉ Set.range e → pderiv o Q = 0) :
    (Matrix.of fun a i => D i (u (e a))).det = 0 := by
  classical
  obtain ⟨l, h_last_bound_4, hlu, exists_orthogonal_nilpotent_element⟩ := exists_nonvanishing_iterated_derivative_at_root u Q hQ q_rewrite
  have h_generic : ∀ o, o ∉ Set.range e → pderiv o (iterated_pderiv l Q) = 0 := fun o ho =>
    (pderiv_eq_zero_iff_no_o_monomials o _).2 (iterated_pderiv_preserves_variable_independence o Q ((pderiv_eq_zero_iff_no_o_monomials o Q).1 (hout o ho)) l)
  have cubic_diophantine_bound_for_helper_fn : ∃ a, aeval u (pderiv (e a) (iterated_pderiv l Q)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hz : ∀ o, pderiv o (iterated_pderiv l Q) = 0 := by
      intro o
      by_cases ho : o ∈ Set.range e
      · obtain ⟨a, rfl⟩ := ho
        exact exists_orthogonal_nilpotent_element _ (hno a)
      · exact h_generic o ho
    have hsupp : ∀ m ∈ (iterated_pderiv l Q).support, m = 0 := fun m hm =>
      Finsupp.ext fun o => (pderiv_eq_zero_iff_no_o_monomials o _).1 (hz o) m hm
    have hR : iterated_pderiv l Q = C ((iterated_pderiv l Q).coeff 0) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      apply Nat.eq_zero_of_le_zero
      rw [totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [hsupp m hm]
      simp
    have hc0 : (iterated_pderiv l Q).coeff 0 ≠ 0 := fun h0 => h_last_bound_4 (by rw [hR, h0, map_zero])
    apply hc0
    have h := hlu
    rw [hR, aeval_C, eq_intCast] at h
    exact_mod_cast h
  obtain ⟨a₀, ha₀⟩ := cubic_diophantine_bound_for_helper_fn
  apply Matrix.exists_vecMul_eq_zero_iff.1
  refine ⟨fun a => aeval u (pderiv (e a) (iterated_pderiv l Q)), fun h => ha₀ (congrFun h a₀), ?_⟩
  funext i
  have h_basis_ext := cone_element_from_finset K ι (D i) u (iterated_pderiv l Q)
  rw [hlu, map_zero] at h_basis_ext
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  calc ∑ a, aeval u (pderiv (e a) (iterated_pderiv l Q)) * D i (u (e a))
      = ∑ o ∈ Finset.univ.image e, aeval u (pderiv o (iterated_pderiv l Q)) * D i (u o) :=
        by rw [Finset.sum_image fun a _ b _ h => he h]
    _ = ∑ o, aeval u (pderiv o (iterated_pderiv l Q)) * D i (u o) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_
        have hno : o ∉ Set.range e := fun ⟨a, ha⟩ => ho (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
        rw [h_generic o hno, map_zero, zero_mul]
    _ = 0 := h_basis_ext.symm

theorem exists_polynomial_nonvanishing_partial_derivatives_at_root (cone_element_from_finset : laurent_series_derivative) {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℤ K K) (v : Option (Fin s) → K) (j : Fin s)
    (h1 : (Matrix.of fun a i => D i (v (some a))).det ≠ 0)
    (h2 : (Matrix.of fun a i => D i (Function.update (fun i => v (some i)) j (v none) a)).det ≠ 0)
    {X c : ℕ} (hX : 2 ≤ X) (P₀ : MvPolynomial (Option (Fin s)) ℤ) (hP₀ : P₀ ≠ 0) (hs : choice_admissibility X c P₀)
    (boolean_component_weight : aeval v P₀ = 0) :
    ∃ P, choice_admissibility X (c * c + c) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0 := by
  classical
  obtain ⟨l, h_last_bound_4, hlv, exists_orthogonal_nilpotent_element⟩ := exists_nonvanishing_iterated_derivative_at_root v P₀ hP₀ boolean_component_weight
  refine ⟨_, iterated_pderiv_height_preservation hX hs l h_last_bound_4, hlv, fun h => h1 ?_, fun h => h2 ?_⟩
  · refine jacobian_det_zero_at_root cone_element_from_finset D v some (Option.some_injective _) _ h_last_bound_4 hlv fun o ho => ?_
    cases o with
    | none => exact exists_orthogonal_nilpotent_element none h
    | some k => exact absurd ⟨k, rfl⟩ ho
  · let e : Fin s → Option (Fin s) := fun k => if k = j then none else some k
    have he : Function.Injective e := by
      intro k k' hk
      simp only [e] at hk
      split_ifs at hk with h₁ h₂ <;> simp_all
    have differentiability_of_matrix_determinant := jacobian_det_zero_at_root cone_element_from_finset D v e he _ h_last_bound_4 hlv fun o ho => by
      cases o with
      | none => exact absurd ⟨j, by simp [e]⟩ ho
      | some k =>
        by_cases hk : k = j
        · subst hk
          exact exists_orthogonal_nilpotent_element _ h
        · exact absurd ⟨k, by simp [e, hk]⟩ ho
    convert differentiability_of_matrix_determinant using 3
    ext a i
    simp only [Matrix.of_apply, Function.update_apply, e]
    split_ifs <;> rfl

end Jacobian

end partial_derivatives_and_valuation_bounds

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_3
