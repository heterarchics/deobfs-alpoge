import Proofs.witt_vector_filtration_4
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Truncated
import Proofs.dvd_pow_total_degree

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V

namespace witt_vector_predicate_closure
open auxiliary_decomposition_data_height_bound_specialization

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem predicate_monotone_real_bound (hL : valuation_axioms_witt_vector_valuation_filtration_2) {c c' : ℝ} {a : WittVector p S} (h : coeff_bound_witt_vector_valuation_filtration_2 p K n x c a)
    (hc : c ≤ c') : coeff_bound_witt_vector_valuation_filtration_2 p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem witt_coefficient_monotonicity (hL : valuation_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a : WittVector p S}
    (h : coeff_bound_witt_vector_valuation_filtration_2 p K n x c a)
    (hc : c ≤ c') : coeff_bound_witt_vector_valuation_filtration_2 p K n x c' a :=
  predicate_monotone_real_bound hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem predicate_holds_at_zero_witt_vector_predicate_closure (c : ℝ) : coeff_bound_witt_vector_valuation_filtration_2 p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem integer_witt_vector_satisfies_condition (hL : valuation_axioms_witt_vector_valuation_filtration_2) (c : ℕ) (m : ℤ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n x c (m : WittVector p S) :=
  predicate_monotone_real_bound hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem predicate_closed_under_addition_witt_vector_predicate_closure (hL : valuation_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a b : WittVector p S} (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n x c a)
    (hb : coeff_bound_witt_vector_valuation_filtration_2 p K n x c b) : coeff_bound_witt_vector_valuation_filtration_2 p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem predicate_closed_under_negation_witt_vector_predicate_closure (hL : valuation_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a : WittVector p S} (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n x c a) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem witt_vector_approximation_mul (hL : valuation_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a b : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n x c a)
    (hb : coeff_bound_witt_vector_valuation_filtration_2 p K n x c' b) : coeff_bound_witt_vector_valuation_filtration_2 p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem witt_vector_approximation_finset_sum (hL : valuation_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, coeff_bound_witt_vector_valuation_filtration_2 p K n x c (f i)) : coeff_bound_witt_vector_valuation_filtration_2 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (coeff_bound_witt_vector_valuation_filtration_2 p K n x c) (fun _ _ => predicate_closed_under_addition_witt_vector_predicate_closure hL) (predicate_holds_at_zero_witt_vector_predicate_closure _) h

private theorem witt_vector_approximation_pow (hL : valuation_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a : WittVector p S} (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n x c a)
    (m : ℕ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using integer_witt_vector_satisfies_condition hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact witt_vector_approximation_mul hL ih ha

end Laws

section Verschiebung
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem witt_verschiebung_coeff (b z : WittVector p R) {n j : ℕ} (hj : j < n) :
    (b + WittVector.verschiebung^[n] z).coeff j = b.coeff j := by
  have h0 : WittVector.truncate n (WittVector.verschiebung^[n] z) = 0 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ i.2,
      TruncatedWittVector.coeff_zero]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩)
    (show WittVector.truncate n (b + WittVector.verschiebung^[n] z) = WittVector.truncate n b by
      rw [map_add, h0, add_zero])
  simpa only [WittVector.coeff_truncate] using h

private theorem verschiebung_factorization_of_vanishing_constant [CharP R p] {d : WittVector p R} (hd : d.coeff 0 = 0)
    (m : ℕ) :
    ∃ z, d ^ m = WittVector.verschiebung^[m] z := by
  have he : d = WittVector.verschiebung^[1] (d.shift 1) :=
    WittVector.eq_iterate_verschiebung fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, by rw [pow_succ, hz, he, WittVector.iterate_verschiebung_mul]⟩

end Verschiebung
end witt_vector_predicate_closure

open witt_vector_predicate_closure in
theorem witt_vector_inverse_approximation_bound (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {c c₀ : ℕ}
    {u a : WittVector p S}
    (hu : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K n x c u) (ha : a.coeff 0 ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p K n x ((c₀ : ℝ) * p / p ^ n))
    (hua : u * a = 1) : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K n x ((n * (c + c₀) : ℕ) : ℝ) a := by
  intro j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (a.coeff j) 0]; exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = WittVector.teichmuller p (a.coeff 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - u * τ := ⟨_, rfl⟩
  have moller_character_formula : d.coeff 0 = 0 := by
    have h0 : d.coeff 0 = WittVector.constantCoeff d := rfl
    rw [h0, hd, map_sub, map_one, map_mul]
    change 1 - u.coeff 0 * τ.coeff 0 = 0
    rw [hτ, WittVector.teichmuller_coeff_zero, ← WittVector.mul_coeff_zero, hua,
        WittVector.one_coeff_zero,
      sub_self]
  have key : a = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by
    have hud : u * τ = 1 - d := by rw [hd]; ring
    calc a = a * ((1 - d) * ∑ i ∈ Finset.range (m + 1), d ^ i) + a * d ^ (m + 1) := by
          rw [mul_neg_geom_sum]; ring
      _ = (u * a) * τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [← hud]; ring
      _ = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [hua]; ring
  obtain ⟨z, hz⟩ := verschiebung_factorization_of_vanishing_constant moller_character_formula (m + 1)
  rw [key, hz, mul_comm a, WittVector.iterate_verschiebung_mul_left,
      witt_verschiebung_coeff _ _ hj]
  have h_tendsto_3 : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) x (c₀ : ℕ) τ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    · rw [hτ, WittVector.teichmuller_coeff_zero]; simpa using ha
    · rw [hτ, WittVector.teichmuller_coeff_pos _ _ _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi]; exact Submodule.zero_mem _
  have hds : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) x (c + c₀ : ℕ) d := by
    have h1 := integer_witt_vector_satisfies_condition hL (K := K) (x := x) (n := m + 1) (c + c₀) 1
    rw [Int.cast_one] at h1
    rw [hd, sub_eq_add_neg]
    exact predicate_closed_under_addition_witt_vector_predicate_closure hL h1 (predicate_closed_under_negation_witt_vector_predicate_closure hL (witt_vector_approximation_mul hL hu h_tendsto_3))
  have hsum : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) x (m * (c + c₀) : ℕ) (∑ i ∈ Finset.range (m + 1), d ^ i) :=
    witt_vector_approximation_finset_sum hL _ _ fun i hi => witt_coefficient_monotonicity hL (witt_vector_approximation_pow hL hds i)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hle : c₀ + m * (c + c₀) ≤ (m + 1) * (c + c₀) := by
    rw [Nat.succ_mul, Nat.add_comm c₀]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  exact witt_coefficient_monotonicity hL (witt_vector_approximation_mul hL h_tendsto_3 hsum) hle j hj

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)

private theorem product_total_degree_bound_witt_vector_valuation_filtration_3 {σ τ F : Type} [Field F]
    (ψ : σ → MvPolynomial τ F) {k : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ k) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, ψ i ^ s i).totalDegree ≤ (s.sum fun _ e => e) * k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hψ i))

private theorem unit_in_localization_divides_power {A : Type} [CommRing A] [IsDomain A]
    {d a : A} (hd : d ≠ 0) (h : IsUnit (algebraMap A (Localization.Away d) a)) :
    ∃ n : ℕ, a ∣ d ^ n := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.surj (Submonoid.powers d) (↑u⁻¹ : Localization.Away d)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨n, r, IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) ?_⟩
  simp only at hrs
  rw [hn, map_mul, ← hrs, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem eval2_ring_hom_commutes {α β τ F T : Type} [Field F] [CommRing T]
    (p : MvPolynomial (α ⊕ β) ℤ) (ψ : α ⊕ β → MvPolynomial τ F) (k : MvPolynomial τ F →+* T) :
    k (eval₂ ((C : F →+* MvPolynomial τ F).comp (Int.castRingHom F)) ψ p) =
      eval_split_vars_hom (fun a => k (ψ (.inl a))) (fun b => k (ψ (.inr b))) p := by
  rw [eval₂_comp_left, eval_split_vars_hom, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> rfl

theorem hilbert_irreducibility_unit_transfer {γ ι ω : Type} [Fintype ι] [Fintype ω] {g : ℕ}
    (den : MvPolynomial (Option γ ⊕ (Option ι ⊕ ω)) ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hden : main_estimates_and_descent g den)
    (hP : main_estimates_and_descent g P)
    (hx₀ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R),
      IsUnit (eval_split_vars_hom c' x den) → IsUnit (x (.inl none)))
    (hunit : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : Option ι ⊕ ω → R)
        (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (eval_split_vars_hom c' x den) → IsUnit (eval_split_vars_hom c t P))
    {F : Type} [Field F] (c' : Option γ → F) (c : γ → F) (hc : ∀ a, c' (some a) = c' none * c a) :
    ∃ (v w : MvPolynomial (Option ι ⊕ ω) F) (m : ℕ), v.totalDegree ≤ g ∧ w.totalDegree ≤
        (g + 2) ^ 3 ∧
      m ≤ (g + 2) ^ 3 ∧ ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S) (e : S),
        eval_split_vars_hom (fun o => algebraMap F S (c' o)) x den * e = 1 →
        x (.inl none) * (aeval x v * e) = 1 ∧
        eval_split_vars_hom (fun a => algebraMap F S (c a)) (fun l => x (.inl (some l)) * (aeval x v * e)) P *
          (aeval x w * e ^ m) = 1 := by
  classical
  set mv_poly_def : Option γ ⊕ (Option ι ⊕ ω) → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun o => C (c' o)) X with h_diff_on_ball
  set d : MvPolynomial (Option ι ⊕ ω) F :=
    eval₂ ((C : F →+* MvPolynomial (Option ι ⊕ ω) F).comp (Int.castRingHom F)) mv_poly_def den with d_finrank
  have h_mv_poly_ring_hom : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T),
      k d = eval_split_vars_hom (fun o => k (C (c' o))) (fun i => k (X i)) den := fun T _ k =>
    eval2_ring_hom_commutes den mv_poly_def k
  have h_sum_in_span : ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S),
      aeval x d = eval_split_vars_hom (fun o => algebraMap F S (c' o)) x den := by
    intro S _ _ x
    rw [show aeval x d = (aeval x).toRingHom d from rfl, h_mv_poly_ring_hom]
    congr 1
    simp
  by_cases moller_character_formula : d = 0
  · refine ⟨0, 0, 0, by simp, by simp, Nat.zero_le _, ?_⟩
    intro S _ _ x e h
    rw [← h_sum_in_span, moller_character_formula, map_zero, zero_mul] at h
    exact absurd h zero_ne_one
  have total_degree_le_g_2 : d.totalDegree ≤ g := by
    rw [d_finrank, eval₂_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [RingHom.comp_apply, totalDegree_C, zero_add]
    refine (product_total_degree_bound_witt_vector_valuation_filtration_3 mv_poly_def (k := 1) ?_ s).trans ?_
    · rintro (o | i) <;> simp [mv_poly_def, totalDegree_C, totalDegree_X]
    · rw [mul_one]
      exact (le_totalDegree hs).trans hden.1
  set R := Localization.Away d
  set k : MvPolynomial (Option ι ⊕ ω) F →+* R := algebraMap _ R with hk
  have factorial_divisibility_preservation : IsUnit (k d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨ε, hε⟩ : ∃ ε, k d * ε = 1 := factorial_divisibility_preservation.exists_right_inv
  have h_is_unit_3 : IsUnit (k (X (.inl none))) :=
    hx₀ R (fun o => k (C (c' o))) (fun i => k (X i)) (by rw [← h_mv_poly_ring_hom]; exact factorial_divisibility_preservation)
  obtain ⟨n0, quadratic_form_real_part_nonnegativity⟩ := unit_in_localization_divides_power moller_character_formula h_is_unit_3
  have h1 := dvd_pow_total_degree moller_character_formula quadratic_form_real_part_nonnegativity
  rw [totalDegree_X, pow_one] at h1
  obtain ⟨v, boolean_component_weight⟩ := h1
  have total_degree_le_g : v.totalDegree ≤ g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ boolean_component_weight.symm) moller_character_formula).trans total_degree_le_g_2
  set alg_closed_lift : γ ⊕ ι → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun a => C (c a) * d) (fun l => X (.inl (some l)) * v) with h_sum_bound_2
  set b : MvPolynomial (Option ι ⊕ ω) F := ∑ s ∈ P.support,
      C ((P.coeff s : ℤ) : F) * (∏ i ∈ s.support, alg_closed_lift i ^ s i) *
        d ^ (P.totalDegree - s.sum fun _ e => e)
    with b_def_2
  have obtain_witness_2_2 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T) (ε : T),
      k d * ε = 1 →
      k b = k d ^ P.totalDegree *
        eval_split_vars_hom (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P := by
    intro T _ k ε hε
    have hψ : ∀ i, Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i =
        k (alg_closed_lift i) * ε := by
      rintro (a | l)
      · simp only [h_sum_bound_2, Sum.elim_inl, map_mul]
        rw [mul_assoc, hε, mul_one]
      · rfl
    rw [eval_split_vars_hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, b_def_2, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have theorem_aux : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have key : k d ^ P.totalDegree * ε ^ (s.sum fun _ e => e) =
        k d ^ (P.totalDegree - s.sum fun _ e => e) := by
      conv_lhs => rw [← Nat.sub_add_cancel theorem_aux, pow_add, mul_assoc, ← mul_pow, hε, one_pow, mul_one]
    have H_product_rule : ∏ i ∈ s.support,
        Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i ^ s i =
        (∏ i ∈ s.support, k (alg_closed_lift i) ^ s i) * ε ^ (s.sum fun _ e => e) := by
      simp only [hψ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [H_product_rule]
    simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
    rw [← key]
    simp only [Finsupp.sum]
    ring
  have h_degree_bound_20 : ∀ i, (alg_closed_lift i).totalDegree ≤ g + 1 := by
    rintro (a | l)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
  have total_degree_bound_4 : b.totalDegree ≤ g * (g + 1) := by
    rw [b_def_2]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    have theorem_aux : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have hdP : P.totalDegree ≤ g := hP.1
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
      (product_total_degree_bound_witt_vector_valuation_filtration_3 alg_closed_lift h_degree_bound_20 s))) ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ total_degree_le_g_2))).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le theorem_aux
    rw [hr, Nat.add_sub_cancel_left]
    nlinarith
  have surj_witness : IsUnit (eval_split_vars_hom (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P) := by
    refine hunit R (fun o => k (C (c' o))) (fun a => k (C (c a))) (fun i => k (X i)) _ ?_ ?_ ?_
    · intro a
      rw [hc, map_mul, map_mul]
    · intro l
      have modular_difference_expression_derivative : k d = k (X (.inl none)) * k v := by
        rw [← map_mul, ← boolean_component_weight]
      have : k (X (.inl none)) * (k (X (.inl (some l)) * v) * ε) =
          k (X (.inl (some l))) * (k d * ε) := by
        rw [modular_difference_expression_derivative, map_mul]
        ring
      rw [this, hε, mul_one]
    · rw [← h_mv_poly_ring_hom]
      exact factorial_divisibility_preservation
  have hbu : IsUnit (k b) := by
    rw [obtain_witness_2_2 R k ε hε]
    exact (factorial_divisibility_preservation.pow _).mul surj_witness
  obtain ⟨N, hN⟩ := unit_in_localization_divides_power moller_character_formula hbu
  obtain ⟨w₀, hw₀⟩ := dvd_pow_total_degree moller_character_formula hN
  have total_degree_bound_3 : w₀.totalDegree ≤ b.totalDegree * g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hw₀.symm) (pow_ne_zero _ moller_character_formula)).trans
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ total_degree_le_g_2))
  have hdP : P.totalDegree ≤ g := hP.1
  refine ⟨v, w₀ * d ^ P.totalDegree, b.totalDegree, total_degree_le_g, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add total_degree_bound_3 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ total_degree_le_g_2))).trans ?_)
    have h1 := Nat.mul_le_mul_right g total_degree_bound_4
    have h2 := Nat.mul_le_mul_right g hdP
    nlinarith
  · nlinarith
  · intro S _ _ x e hde
    have hd' : aeval x d * e = 1 := by
      rw [h_sum_in_span]
      exact hde
    have eval_mul_eq : x (.inl none) * aeval x v = aeval x d := by
      rw [boolean_component_weight, map_mul, aeval_X]
    refine ⟨by rw [← mul_assoc, eval_mul_eq, hd'], ?_⟩
    have hb' := obtain_witness_2_2 S (aeval x).toRingHom e hd'
    have hw : aeval x d ^ b.totalDegree = aeval x b * aeval x w₀ := by
      rw [← map_pow, hw₀, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_mul, aeval_X] at hb'
    rw [map_mul, map_pow]
    calc _ = aeval x b * aeval x w₀ * e ^ b.totalDegree := by
            rw [hb']
            simp only [mul_assoc]
            ring
      _ = 1 := by rw [← hw, ← mul_pow, hd', one_pow]

end bounded_height_framework.witt_vector_valuation_filtration

end
