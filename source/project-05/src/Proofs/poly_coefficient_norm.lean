module
public import Proofs.algebraic_element_closure

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

namespace coefficient_norm_option_reindexing

def sum_abs_coeffs_bounded_complexity_framework {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ u ∈ P.support, (P.coeff u).natAbs

theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  have hP : ∑ u ∈ P.support, (P.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (P.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  have hQ : ∑ u ∈ Q.support, (Q.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (Q.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ u ∈ (P + Q).support, ((P + Q).coeff u).natAbs
      ≤ ∑ u ∈ P.support ∪ Q.support, ((P + Q).coeff u).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun u _ => Int.natAbs_add_le (P.coeff u) (Q.coeff u)

theorem weight_of_monomial_bounded_complexity_framework {σ : Type} (u : σ →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial u c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [sum_abs_coeffs_bounded_complexity_framework, hc]
  · simp [sum_abs_coeffs_bounded_complexity_framework, support_monomial, hc]

theorem weight_sum_le_sum_weight_bounded_complexity_framework {σ ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ S, F i) ≤ ∑ i ∈ S, sum_abs_coeffs_bounded_complexity_framework (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

theorem degree_bound_preserved_under_reindex {σ : Type} {g g' : ℕ} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ)
    (c : (σ →₀ ℕ) → ℤ) (hH : bounded_height_number_field_structure g H) (hg : g ≤ g') (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs)
    (hf : ∀ s ∈ H.support, Finsupp.degree (f s) ≤ g') :
    bounded_height_number_field_structure g' (∑ s ∈ H.support, monomial (f s) (c s)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · exact (totalDegree_monomial_le _ _).trans (hf s hs)
  · calc _ = sum_abs_coeffs_bounded_complexity_framework (∑ s ∈ H.support, monomial (f s) (c s)) := rfl
      _ ≤ ∑ s ∈ H.support, sum_abs_coeffs_bounded_complexity_framework (monomial (f s) (c s)) := weight_sum_le_sum_weight_bounded_complexity_framework _ _
      _ = ∑ s ∈ H.support, (H.coeff s).natAbs := by simp only [weight_of_monomial_bounded_complexity_framework, hc]
      _ ≤ 2 ^ g := hH.2
      _ ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg

theorem reindexed_monomial_sum_ne_zero {σ : Type} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ) (c : (σ →₀ ℕ) → ℤ)
    (hH : H ≠ 0) (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs) (hf : Set.InjOn f H.support) :
    ∑ s ∈ H.support, monomial (f s) (c s) ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := ne_zero_iff.mp hH
  intro hP
  have hcoeff : (∑ s ∈ H.support, monomial (f s) (c s)).coeff (f t) = c t := by
    rw [coeff_sum, Finset.sum_eq_single t]
    · simp [coeff_monomial]
    · intro s hs hst
      rw [coeff_monomial, ite_eq_right_iff]
      intro h
      exact absurd (hf hs (mem_support_iff.mpr ht) h) hst
    · exact fun h => absurd (mem_support_iff.mpr ht) h
  have hct : c t = 0 := by rw [hP] at hcoeff; simpa using hcoeff.symm
  have := hc t
  rw [hct, Int.natAbs_zero] at this
  exact ht (Int.natAbs_eq_zero.mp this.symm)

theorem aeval_int_mvar_eq_sum {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x P = ∑ s ∈ P.support, (P.coeff s : K) * s.prod fun i k => x i ^ k := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast]

theorem erase_none_add_single_none_eq_id {τ : Type} (s : Option τ →₀ ℕ) :
    s.erase none + Finsupp.single none (s none) = s := by
  ext i
  cases i <;> simp [Finsupp.erase_ne]

theorem prod_option_add_single_none {τ K : Type} [CommRing K] (x : Option τ → K) (u : Option τ →₀ ℕ) (k : ℕ) :
    ((u + Finsupp.single none k).prod fun i n => x i ^ n) = (u.prod fun i n => x i ^ n) * x none ^ k := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

theorem prod_option_erase_none_mul_none {τ K : Type} [CommRing K] (x : Option τ → K) (s : Option τ →₀ ℕ) :
    (s.prod fun i n => x i ^ n) = ((s.erase none).prod fun i n => x i ^ n) * x none ^ s none := by
  rw [← prod_option_add_single_none, erase_none_add_single_none_eq_id]

theorem prod_erase_none_depends_only_on_some {τ K : Type} [CommRing K] (x x' : Option τ → K) (h : ∀ i, x (some i) = x' (some i))
    (s : Option τ →₀ ℕ) :
    ((s.erase none).prod fun i n => x i ^ n) = (s.erase none).prod fun i n => x' i ^ n := by
  classical
  refine Finsupp.prod_congr fun i hi => ?_
  cases i with
  | none => simp at hi
  | some j => rw [h]

theorem degree_sum_split {τ : Type} (s : Option τ →₀ ℕ) :
    Finsupp.degree s = Finsupp.degree (s.erase none) + s none := by
  conv_lhs => rw [← erase_none_add_single_none_eq_id s]
  rw [map_add, Finsupp.degree_single]

def pad_none_to_g {τ : Type} (g : ℕ) (s : Option τ →₀ ℕ) : Option τ →₀ ℕ :=
  s.erase none + Finsupp.single none (g - s none)

theorem pad_none_to_g_idempotent {τ : Type} {g : ℕ} {s : Option τ →₀ ℕ} (hs : s none ≤ g) :
    pad_none_to_g g (pad_none_to_g g s) = s := by
  ext i
  cases i <;> simp [pad_none_to_g, Finsupp.erase_ne, Nat.sub_sub_self hs]

theorem degree_le_total_degree {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ} (hH : bounded_height_number_field_structure g H) {s : σ →₀ ℕ}
    (hs : s ∈ H.support) : Finsupp.degree s ≤ g :=
  (le_totalDegree hs).trans hH.1

theorem degree_bound_implies_nontrivial {τ K : Type} [Field K] {y : τ → K} {g : ℕ} {a : K} (h : bounded_dependence_with_constant g y a) : 1 ≤ g := by
  obtain ⟨H, h_alg_indep_apply, hH, h_analytic_on_nhd⟩ := h
  by_contra hg
  have total_coeff_degree : H.totalDegree = 0 := by have := hH.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at total_coeff_degree
  set c := H.coeff 0
  have hc0 : c ≠ 0 := fun hc => h_alg_indep_apply (by rw [total_coeff_degree, hc, map_zero])
  have hnorm : c.natAbs ≤ 1 := by
    have := hH.2
    rw [show (∑ u ∈ H.support, (H.coeff u).natAbs) = sum_abs_coeffs_bounded_complexity_framework H from rfl, total_coeff_degree, C_apply,
      weight_of_monomial_bounded_complexity_framework] at this
    simpa [show g = 0 by omega] using this
  have h1 : c.natAbs = 1 := by have := Int.natAbs_ne_zero.mpr hc0; omega
  have h_alg_map_in_e : (c : K) = 0 := by rw [total_coeff_degree, aeval_C] at h_analytic_on_nhd; simpa using h_analytic_on_nhd
  rcases Int.natAbs_eq c with hc | hc <;> rw [hc, h1] at h_alg_map_in_e <;> simp at h_alg_map_in_e

theorem interpolant_negation {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : bounded_dependence_with_constant g y a) :
    bounded_dependence_with_constant g y (-a) := by
  classical
  obtain ⟨H, h_alg_indep_apply, hH, h_analytic_on_nhd⟩ := h
  have hc : ∀ s, ((-1) ^ s none * H.coeff s).natAbs = (H.coeff s).natAbs := fun s => by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨∑ s ∈ H.support, monomial (id s) ((-1) ^ s none * H.coeff s),
    reindexed_monomial_sum_ne_zero id _ h_alg_indep_apply hc (Set.injOn_id _),
    degree_bound_preserved_under_reindex id _ hH le_rfl hc fun s hs => degree_le_total_degree hH hs, ?_⟩
  refine Eq.trans ?_ h_analytic_on_nhd
  rw [aeval_int_mvar_eq_sum _ H]
  simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, id]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [prod_option_erase_none_mul_none (fun o : Option τ => o.elim (-a) y) s, prod_option_erase_none_mul_none (fun o : Option τ => o.elim a y) s,
    prod_erase_none_depends_only_on_some (fun o : Option τ => o.elim (-a) y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
  simp only [Option.elim_none, neg_pow a, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have bounded_dep_constant : (-1 : K) ^ s none * (-1) ^ s none = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => Option.elim i a y ^ n) * a ^ s none) * bounded_dep_constant

theorem inverse_of_grown_element {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : bounded_dependence_with_constant g y a) :
    bounded_dependence_with_constant (2 * g) y a⁻¹ := by
  classical
  have hg1 := degree_bound_implies_nontrivial h
  by_cases ha : a = 0
  · subst ha
    refine ⟨X none, X_ne_zero _, ⟨(totalDegree_X _).trans_le (by omega), ?_⟩, by simp⟩
    rw [show (∑ u ∈ (X none : MvPolynomial (Option τ) ℤ).support, ((X none : MvPolynomial (Option τ) ℤ).coeff u).natAbs)
      = sum_abs_coeffs_bounded_complexity_framework (monomial (Finsupp.single none 1) (1 : ℤ)) from rfl, weight_of_monomial_bounded_complexity_framework]
    exact Nat.one_le_two_pow
  obtain ⟨H, h_alg_indep_apply, hH, h_analytic_on_nhd⟩ := h
  have hnone : ∀ s ∈ H.support, Finsupp.degree (s.erase none) + s none ≤ g := fun s hs => by
    rw [← degree_sum_split]; exact degree_le_total_degree hH hs
  have hinj : Set.InjOn (pad_none_to_g g) (H.support : Set (Option τ →₀ ℕ)) := by
    intro s hs t ht hst
    rw [← pad_none_to_g_idempotent (by have := hnone s (Finset.mem_coe.mp hs); omega : s none ≤ g),
      ← pad_none_to_g_idempotent (by have := hnone t (Finset.mem_coe.mp ht); omega : t none ≤ g), hst]
  have hc : ∀ s, (H.coeff s).natAbs = (H.coeff s).natAbs := fun _ => rfl
  refine ⟨∑ s ∈ H.support, monomial (pad_none_to_g g s) (H.coeff s), reindexed_monomial_sum_ne_zero _ _ h_alg_indep_apply hc hinj,
    degree_bound_preserved_under_reindex _ _ hH (by omega) hc fun s hs => ?_, ?_⟩
  · have := hnone s hs
    rw [pad_none_to_g, map_add, Finsupp.degree_single]
    omega
  have key : aeval (fun o : Option τ => o.elim a⁻¹ y) (∑ s ∈ H.support, monomial (pad_none_to_g g s) (H.coeff s)) *
      a ^ g = aeval (fun o : Option τ => o.elim a y) H := by
    rw [aeval_int_mvar_eq_sum _ H]
    simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hk : s none ≤ g := by have := hnone s hs; omega
    rw [pad_none_to_g, prod_option_add_single_none, prod_option_erase_none_mul_none (fun o : Option τ => o.elim a y) s,
      prod_erase_none_depends_only_on_some (fun o : Option τ => o.elim a⁻¹ y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
    have house_pow_le_pow_house : a ^ g = a ^ (g - s none) * a ^ s none := by rw [← pow_add, Nat.sub_add_cancel hk]
    have left_cancellation_x : (a ^ (g - s none))⁻¹ * a ^ (g - s none) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
    simp only [Option.elim_none]
    rw [house_pow_le_pow_house, inv_pow]
    linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => (fun o : Option τ => o.elim a y) i ^ n) *
      a ^ s none) * left_cancellation_x
  rw [h_analytic_on_nhd] at key
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ ha)

theorem interpolant_base_case {τ K : Type} [Field K] (y : τ → K) (i : τ) : bounded_dependence_with_constant 1 y (y i) := by
  classical
  have hsplit : (X none - X (some i) : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some i) 1) (-1) := by
    show monomial _ 1 - monomial _ 1 = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - X (some i), fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - X (some i) : MvPolynomial (Option τ) ℤ).support,
        ((X none - X (some i) : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = sum_abs_coeffs_bounded_complexity_framework (X none - X (some i)) from rfl,
      hsplit]
    refine (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans ?_
    rw [weight_of_monomial_bounded_complexity_framework, weight_of_monomial_bounded_complexity_framework]
    norm_num

theorem integer_approximation {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    bounded_dependence_with_constant (g + 1) y (m : K) := by
  classical
  have hsplit : (X none - C m : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial 0 (-m) := by
    show monomial _ 1 - monomial _ m = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - C m, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (m + 1) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - C m : MvPolynomial (Option τ) ℤ).support,
        ((X none - C m : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = sum_abs_coeffs_bounded_complexity_framework (X none - C m) from rfl, hsplit]
    refine (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans ?_
    rw [weight_of_monomial_bounded_complexity_framework, weight_of_monomial_bounded_complexity_framework, Int.natAbs_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    simp only [Int.natAbs_one]
    omega

end coefficient_norm_option_reindexing

theorem main_theorem_wrapper_bounded_complexity_framework : coefficient_norm_option_reindexing := fun y g a =>
  ⟨fun h => ⟨coefficient_norm_option_reindexing.interpolant_negation y g a h, coefficient_norm_option_reindexing.inverse_of_grown_element y g a h⟩,
    coefficient_norm_option_reindexing.interpolant_base_case y, fun m hm => coefficient_norm_option_reindexing.integer_approximation y g m hm⟩

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
