module
public import Auxiliary.rank_bounded_filtration_witt
public import Auxiliary.outer_measure_decomposition
public import Auxiliary.kernel_nonzero_existence

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace finsupp_weight_embedding

def compatible_structure_canonical_family (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def pair_shift {n m : ℕ} (a : spanning_communicator_condition n m) : V n →₀ ℕ :=
  Finsupp.embDomain (compatible_structure_canonical_family n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem section_construction_injective : Function.Injective (pair_shift (n := n) (m := m)) := by
  exact (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective
theorem algebra_map (a : spanning_communicator_condition n m) (v : Fin n × Fin (m + 1)) : pair_shift a (v.1, v.2.val) = a v := by
  change Finsupp.embDomain (compatible_structure_canonical_family n m) (Finsupp.equivFunOnFinite.symm a) (compatible_structure_canonical_family n m v) = a v
  rw [Finsupp.embDomain_apply_self]
  simp
theorem weight_preserved_under_embedding (w : V n → ℕ) (a : spanning_communicator_condition n m) : Finsupp.weight w (pair_shift a) = a.wt w := by
  rw [Finsupp.weight_apply, pair_shift, Finsupp.sum_embDomain,
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [spanning_communicator_condition.wt, compatible_structure_canonical_family, smul_eq_mul]
  rfl
theorem bundle_T_nonzero_surjective {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : spanning_communicator_condition n m, pair_shift a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact algebra_map _ (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · have hr : ((i, j) : V n) ∉ Set.range (compatible_structure_canonical_family n m) := by
      rintro ⟨v, boolean_component_weight⟩
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd boolean_component_weight
      have := v.2.isLt
      omega
    rw [pair_shift, Finsupp.embDomain_of_notMem_range _ _ _ hr]
    by_contra h
    exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
theorem polynomial_support_degree_bounded {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : spanning_communicator_condition n m, pair_shift a = d := by
  refine bundle_T_nonzero_surjective fun v boolean_component_weight => ?_
  exact (mem_supported.1 hQ) (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, boolean_component_weight⟩))
theorem wt_at_zero_degree (a : spanning_communicator_condition n m) (i : Fin n) : a.wt (w_is_grade_zero i) = a (i, 0) := by
  unfold spanning_communicator_condition.wt
  rw [Finset.sum_eq_single (i, 0)]
  · simp [w_is_grade_zero]
  · intro v _ boolean_component_weight
    have kernel_nonzero : ((v.1, v.2.val) : V n) ≠ (i, 0) := fun h => boolean_component_weight (by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext (by simpa using h.2)))
    simp only [w_is_grade_zero, if_neg kernel_nonzero, mul_zero]
  · simp
theorem wt_sum_decomposition_finsupp_weight_embedding (p : ℕ) (a : spanning_communicator_condition n m) : a.wt (weight_value p) = ∑ i, a.wt (weight_value_at p i) := by
  simp only [spanning_communicator_condition.wt, weight_value, weight_value_at]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [mul_ite]
theorem monomial_weight_property {k : Type*} [CommRing k] (w : V n → ℕ) (a : spanning_communicator_condition n m) :
    mv_polynomial_weight_bounded w (a.wt w) (monomial (pair_shift a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), weight_preserved_under_embedding]

private theorem support_second_coord_bounded (a : spanning_communicator_condition n m) {v : V n} (boolean_component_weight : v ∈ (pair_shift a).support) : v.2 ≤ m := by
  by_contra h
  have hr : v ∉ Set.range (compatible_structure_canonical_family n m) := by
    rintro ⟨w, rfl⟩
    exact h (Nat.le_of_lt_succ w.2.isLt)
  exact Finsupp.mem_support_iff.1 boolean_component_weight (Finsupp.embDomain_of_notMem_range _ _ _ hr)
section Poly
variable {k : Type*} [CommRing k]

def poly_eval_comp (u : spanning_communicator_condition n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (pair_shift a) (u a)

theorem coeff_of_mvpoly_from_finsupp (u : spanning_communicator_condition n m →₀ k) (a : spanning_communicator_condition n m) :
    AddMonoidAlgebra.coeff (poly_eval_comp u) (pair_shift a) = u a := by
  classical
  simp [poly_eval_comp, coeff_sum, coeff_monomial, section_construction_injective.eq_iff]
  exact fun h => h.symm
theorem add_monoid_algebra_nonzero_of_nonzero {u : spanning_communicator_condition n m →₀ k} (hu : u ≠ 0) : poly_eval_comp u ≠ 0 := by
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_of_mvpoly_from_finsupp u a, h]
  simp
theorem add_monoid_algebra_supported_on_bounded_degree (u : spanning_communicator_condition n m →₀ k) : poly_eval_comp u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v boolean_component_weight
  obtain ⟨d, hd, h_val_lt_one_6⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 boolean_component_weight)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)] at h_val_lt_one_6
  exact support_second_coord_bounded a h_val_lt_one_6
theorem coeff_alg_hom_monomial_sum (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : spanning_communicator_condition n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (poly_eval_comp u)) d =
      u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (pair_shift a) 1)) d := by
  simp only [poly_eval_comp, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (pair_shift a) (u a) = u a • monomial (pair_shift a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]
end Poly

section weight_partition
variable (p n m l c T : ℕ)

abbrev low_weight_case := Σ i : Fin n, {a : spanning_communicator_condition n m // a.wt (weight_value_at p i) < l * T}
abbrev high_weight_case := Σ i : Fin n, {a : spanning_communicator_condition n m // (l + c) * T < a.wt (weight_value_at p i)}
abbrev mixed_weight_case := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : spanning_communicator_condition n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (rotated_exponential p i0)}
abbrev weight_partition := low_weight_case p n m l T ⊕ high_weight_case p n m l c T ⊕ mixed_weight_case p n m l c T

def tag_of : weight_partition p n m l c T → ℕ
  | .inl x => x.2.1.wt (weight_times_exponent p)
  | .inr (.inl x) => x.2.1.wt (weight_times_exponent p)
  | .inr (.inr x) => x.2.2.1.wt (weight_with_prime_power p)

def of_entries [Fact p.Prime] {k : Type*} [CommRing k] (q_expansion_image_ball : Matrix (Fin n) (Fin n) (WittVector p k)) :
    weight_partition p n m l c T → spanning_communicator_condition n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (multiplicative_action_instance q_expansion_image_ball (teichm_ller_lift p k)) (monomial (pair_shift a') 1)) (pair_shift x.2.1)
  | .inr (.inl x), a' =>
    AddMonoidAlgebra.coeff (ev k (multiplicative_action_instance q_expansion_image_ball (teichm_ller_lift p k)) (monomial (pair_shift a') 1)) (pair_shift x.2.1)
  | .inr (.inr x), a' =>
    AddMonoidAlgebra.coeff
      (ev k (multiplicative_action_instance q_expansion_image_ball (p_adic_lift_bound p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (pair_shift a') 1))
      (pair_shift x.2.2.1)

theorem tsum_weighted_predicate_eq (x : ℝ≥0∞) (w : V n → ℕ) (P : spanning_communicator_condition n m → Prop) :
    ∑' a : {a : spanning_communicator_condition n m // P a}, x ^ a.1.wt w = lift_sum_formula x w P := by
  unfold lift_sum_formula
  refine (tsum_subtype {a : spanning_communicator_condition n m | P a} fun a => x ^ a.wt w).trans (tsum_congr fun a => ?_)
  by_cases h : P a <;> simp [Set.indicator_apply, h]
theorem tsum_decomposition_bound (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × weight_partition p n m l c T, x ^ tag_of p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, lift_sum_formula (m := m) x (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T)
        + ∑ i : Fin n, lift_sum_formula (m := m) x (weight_times_exponent p) (fun a => (l + c) * T < a.wt (weight_value_at p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, lift_sum_formula (m := m) x (weight_with_prime_power p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + c) * T + 2 * T * ∑ i, e i < a.wt (rotated_exponential p i0))) := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
    Summable.tsum_sum ENNReal.summable ENNReal.summable, ← add_assoc]
  simp only [tag_of, ENNReal.tsum_sigma', tsum_fintype, tsum_weighted_predicate_eq]
end weight_partition

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem nonzero_coeff_weight_lower_bound (q_expansion_image_ball : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : weight_partition p n m l c T)
    (a' : spanning_communicator_condition n m) (h : of_entries p n m l c T q_expansion_image_ball cc a' ≠ 0) : tag_of p n m l c T cc ≤ a'.wt (weight_times_exponent p) := by
  have hw := monomial_weight_property (k := k) (weight_times_exponent p) a'
  rcases cc with x | x | x
  · have := evaluation_preserves_degree_bound_valuation_weight_filtration_3 q_expansion_image_ball hw (pair_shift x.2.1) (mem_support_iff.2 h)
    rwa [weight_preserved_under_embedding] at this
  · have := evaluation_preserves_degree_bound_valuation_weight_filtration_3 q_expansion_image_ball hw (pair_shift x.2.1) (mem_support_iff.2 h)
    rwa [weight_preserved_under_embedding] at this
  · have := evaluation_preserves_degree_bound_constructed q_expansion_image_ball x.1 x.2.1 hw (pair_shift x.2.2.1) (mem_support_iff.2 h)
    rwa [weight_preserved_under_embedding] at this
variable {q_expansion_image_ball : Matrix (Fin n) (Fin n) (WittVector p k)} {u : spanning_communicator_condition n m →₀ k}

theorem down_lemma (hu : ∀ cc, (u.sum fun a t => t * of_entries p n m l c T q_expansion_image_ball cc a) = 0) (i : Fin n) :
    mv_polynomial_weight_bounded (weight_value_at p i) ((l + c) * T) (ev k (multiplicative_action_instance q_expansion_image_ball (teichm_ller_lift p k)) (poly_eval_comp u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := polynomial_support_degree_bounded (evaluation_preserves_support (witt_coefficients_in_support m) q_expansion_image_ball (add_monoid_algebra_supported_on_bounded_degree u)) hd
  rw [weight_preserved_under_embedding]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [coeff_alg_hom_monomial_sum]
  exact hu (.inr (.inl ⟨i, a, not_le.1 hlt⟩))
theorem transfer_across_rings (hu : ∀ cc, (u.sum fun a t => t * of_entries p n m l c T q_expansion_image_ball cc a) = 0) (i : Fin n) :
    mv_polynomial_weight_lower_bound (weight_value_at p i) (l * T) (ev k (multiplicative_action_instance q_expansion_image_ball (teichm_ller_lift p k)) (poly_eval_comp u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := polynomial_support_degree_bounded (evaluation_preserves_support (witt_coefficients_in_support m) q_expansion_image_ball (add_monoid_algebra_supported_on_bounded_degree u)) hd
  rw [weight_preserved_under_embedding]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [coeff_alg_hom_monomial_sum]
  exact hu (.inl ⟨i, a, not_le.1 hlt⟩)
theorem mixed_weight_vanishing_implies_divisibility (hu : ∀ cc, (u.sum fun a t => t * of_entries p n m l c T q_expansion_image_ball cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    mv_polynomial_weight_bounded (rotated_exponential p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (multiplicative_action_instance q_expansion_image_ball (p_adic_lift_bound p e i0 (X : V n → MvPolynomial (V n) k))) (poly_eval_comp u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    polynomial_support_degree_bounded (evaluation_preserves_support (coeff_supported_in_bounded_set m e i0) q_expansion_image_ball (add_monoid_algebra_supported_on_bounded_degree u)) hd
  rw [weight_preserved_under_embedding]
  by_contra hlt
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := valuation_transfer_between_evaluations q_expansion_image_ball e i0 i (transfer_across_rings hu i) (pair_shift a) hd
    rwa [weight_preserved_under_embedding, wt_at_zero_degree] at this
  refine mem_support_iff.1 hd ?_
  rw [coeff_alg_hom_monomial_sum]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, not_le.1 hlt⟩))
end Main

end finsupp_weight_embedding

open finsupp_weight_embedding in
theorem existence_witt_vector_property (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, bounded_pole_structure B' m (l * T) ((l + c) * T) T P := by
  obtain ⟨c, hc⟩ := floor_log_theta_inverse_over_f n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : Nat.Prime p).pos T hT
  let M : Option (Fin q) × weight_partition p n m l c T → spanning_communicator_condition n m → k :=
    fun cc a => of_entries p n m l c T (cc.1.elim 1 B') cc.2 a
  obtain ⟨u, hu0, hu⟩ := nonzero_kernel_existence (fun a : spanning_communicator_condition n m => a.wt (weight_times_exponent p))
    (fun cc : Option (Fin q) × weight_partition p n m l c T => tag_of p n m l c T cc.2) hx0 hx1
    (by rw [tsum_decomposition_bound]; convert hx using 1; simp [lift_sum_formula]) M
    (fun cc a h => nonzero_coeff_weight_lower_bound _ cc.2 a h)
  have hB : ∀ (o : Option (Fin q)) (cc : weight_partition p n m l c T),
      (u.sum fun a t => t * of_entries p n m l c T (o.elim 1 B') cc a) = 0 :=
    fun o cc => hu (o, cc)
  refine ⟨poly_eval_comp u, add_monoid_algebra_nonzero_of_nonzero hu0, add_monoid_algebra_supported_on_bounded_degree u, ?_, fun b i => down_lemma (hB (some b)) i,
    fun b e i0 i => valuation_transfer_between_evaluations _ e i0 i (transfer_across_rings (hB (some b)) i),
    fun b e i0 => mixed_weight_vanishing_implies_divisibility (hB (some b)) e i0⟩
  have bound_monotone_exponent : ∀ i, mv_polynomial_weight_bounded (weight_value_at p i) ((l + c) * T) (poly_eval_comp u) := fun i => by
    have := down_lemma (q_expansion_image_ball := 1) (hB none) i
    rwa [gl_rep_one, ev_of_teichmuller] at this
  intro d hd
  obtain ⟨a, rfl⟩ := polynomial_support_degree_bounded (add_monoid_algebra_supported_on_bounded_degree u) hd
  rw [weight_preserved_under_embedding, wt_sum_decomposition_finsupp_weight_embedding]
  calc ∑ i, a.wt (weight_value_at p i) ≤ ∑ _i : Fin n, (l + c) * T :=
        Finset.sum_le_sum fun i _ => by
          have := bound_monotone_exponent i (pair_shift a) hd
          rwa [weight_preserved_under_embedding] at this
    _ = n * ((l + c) * T) := by simp
end valuation_weight_filtration
