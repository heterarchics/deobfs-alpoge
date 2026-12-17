module
public import Auxiliary.rank_bounded_filtration
public import Auxiliary.measure_concentration_bound
public import Auxiliary.geometric_series_orthogonality

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace finsupp_weight_embedding

def fin_prod_embedding (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def pair_shift {n m : ℕ} (a : spanning_communicator_condition n m) : V n →₀ ℕ :=
  Finsupp.embDomain (fin_prod_embedding n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem sigma_map_injective : Function.Injective (pair_shift (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)

theorem algebra_map (a : spanning_communicator_condition n m) (v : Fin n × Fin (m + 1)) : pair_shift a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (fin_prod_embedding n m) _ v).trans (by simp)

theorem finsupp_weight_eq_poly_weight (w : V n → ℕ) (a : spanning_communicator_condition n m) : Finsupp.weight w (pair_shift a) = a.wt w := by
  rw [Finsupp.weight_apply, pair_shift, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [spanning_communicator_condition.wt, smul_eq_mul]
  rfl

theorem pi_T_nonzero_implies_sigma {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : spanning_communicator_condition n m, pair_shift a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact algebra_map (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [pair_shift, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, ratio_le_sum_cross⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd ratio_le_sum_cross
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2

theorem poly_support_bounded_surjective {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : spanning_communicator_condition n m, pair_shift a = d :=
  pi_T_nonzero_implies_sigma fun v ratio_le_sum_cross => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, ratio_le_sum_cross⟩))

theorem wt_at_zero_coord (a : spanning_communicator_condition n m) (i : Fin n) : a.wt (kronecker_delta_index i) = a (i, 0) := by
  rw [spanning_communicator_condition.wt, Fintype.sum_eq_single (i, 0)]
  · simp [kronecker_delta_index]
  · intro v ratio_le_sum_cross
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply ratio_le_sum_cross; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [kronecker_delta_index, this]

theorem wt_decomposition_finsupp_weight_embedding (p : ℕ) (a : spanning_communicator_condition n m) : a.wt (weight_value p) = ∑ i, a.wt (weight_value_at p i) := by
  simp only [spanning_communicator_condition.wt, weight_value, weight_value_at]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem monomial_weight_bounded {k : Type*} [CommRing k] (w : V n → ℕ) (a : spanning_communicator_condition n m) :
    mv_polynomial_weight_bounded w (a.wt w) (monomial (pair_shift a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), finsupp_weight_eq_poly_weight]

section Poly
variable {k : Type*} [CommRing k]

def height_aeval_T (u : spanning_communicator_condition n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (pair_shift a) (u a)

theorem coeff_of_mvpoly_from_finsupp (u : spanning_communicator_condition n m →₀ k) (a : spanning_communicator_condition n m) : AddMonoidAlgebra.coeff (height_aeval_T u) (pair_shift a) = u a := by
  classical
  rw [height_aeval_T, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (sigma_map_injective h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

theorem to_add_monoid_algebra_ne_zero {u : spanning_communicator_condition n m →₀ k} (hu : u ≠ 0) : height_aeval_T u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_of_mvpoly_from_finsupp u a, h]
  simp

theorem to_add_monoid_algebra_support_bound (u : spanning_communicator_condition n m →₀ k) : height_aeval_T u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v ratio_le_sum_cross
  obtain ⟨d, hd, ratio_le_sum_cross⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 ratio_le_sum_cross)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), pair_shift, Finsupp.support_embDomain,
    Finset.mem_map] at ratio_le_sum_cross
  obtain ⟨w, _, rfl⟩ := ratio_le_sum_cross
  exact Nat.le_of_lt_succ w.2.2

theorem coeff_alg_hom_apply (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : spanning_communicator_condition n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (height_aeval_T u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (pair_shift a) 1)) d := by
  rw [height_aeval_T, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (pair_shift a) (u a) = u a • monomial (pair_shift a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]

end Poly

section weight_partition
variable (p n m l c T : ℕ)

abbrev low_weight_case := Σ i : Fin n, {a : spanning_communicator_condition n m // a.wt (weight_value_at p i) < l * T}
abbrev high_weight_case := Σ i : Fin n, {a : spanning_communicator_condition n m // (l + c) * T < a.wt (weight_value_at p i)}
abbrev mixed_weight_case := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : spanning_communicator_condition n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (weight_value_nonzero_at p i0)}
abbrev weight_partition := low_weight_case p n m l T ⊕ high_weight_case p n m l c T ⊕ mixed_weight_case p n m l c T

def tag_of : weight_partition p n m l c T → ℕ
  | .inl x => x.2.1.wt (weight_times_exponent p)
  | .inr (.inl x) => x.2.1.wt (weight_times_exponent p)
  | .inr (.inr x) => x.2.2.1.wt (weight_with_prime_power p)

def matrix_of_D_r_w [Fact p.Prime] {k : Type*} [CommRing k] (q_expansion_image_ball : Matrix (Fin n) (Fin n) (WittVector p k)) :
    weight_partition p n m l c T → spanning_communicator_condition n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (H_det_one q_expansion_image_ball (teichm_ller_lift p k)) (monomial (pair_shift a') 1)) (pair_shift x.2.1)
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (H_det_one q_expansion_image_ball (teichm_ller_lift p k)) (monomial (pair_shift a') 1)) (pair_shift x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (H_det_one q_expansion_image_ball (fin2_decompose p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (pair_shift a') 1)) (pair_shift x.2.2.1)

theorem tsum_weight_subset (x : ℝ≥0∞) (w : V n → ℕ) (P : spanning_communicator_condition n m → Prop) :
    ∑' a : {a : spanning_communicator_condition n m // P a}, x ^ a.1.wt w = top_val x w P := by
  rw [top_val]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)

theorem tsum_weight_partition_identity (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × weight_partition p n m l c T, x ^ tag_of p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, top_val (m := m) x (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T)
        + ∑ i : Fin n, top_val (m := m) x (weight_times_exponent p) (fun a => (l + c) * T < a.wt (weight_value_at p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, top_val (m := m) x (weight_with_prime_power p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (weight_value_nonzero_at p i0))) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => tsum_weight_subset n m x (weight_times_exponent p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => tsum_weight_subset n m x (weight_times_exponent p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => tsum_weight_subset n m x (weight_with_prime_power p) _

end weight_partition

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem case_weight_le_element_weight (q_expansion_image_ball : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : weight_partition p n m l c T)
    (a' : spanning_communicator_condition n m) (h : matrix_of_D_r_w p n m l c T q_expansion_image_ball cc a' ≠ 0) : tag_of p n m l c T cc ≤ a'.wt (weight_times_exponent p) := by
  rcases cc with x | x | x
  · have := evaluation_preserves_degree_bound_valuation_weight_filtration_2 q_expansion_image_ball (monomial_weight_bounded (k := k) (weight_times_exponent p) a') _ (mem_support_iff.2 h)
    rwa [finsupp_weight_eq_poly_weight] at this
  · have := evaluation_preserves_degree_bound_valuation_weight_filtration_2 q_expansion_image_ball (monomial_weight_bounded (k := k) (weight_times_exponent p) a') _ (mem_support_iff.2 h)
    rwa [finsupp_weight_eq_poly_weight] at this
  · have := evaluation_preserves_degree_bound_divided_power q_expansion_image_ball x.1 x.2.1 (monomial_weight_bounded (k := k) (weight_times_exponent p) a') _ (mem_support_iff.2 h)
    rwa [finsupp_weight_eq_poly_weight] at this

variable {q_expansion_image_ball : Matrix (Fin n) (Fin n) (WittVector p k)} {u : spanning_communicator_condition n m →₀ k}

theorem high_weight_vanishing (hu : ∀ cc, (u.sum fun a t => t * matrix_of_D_r_w p n m l c T q_expansion_image_ball cc a) = 0) (i : Fin n) :
    mv_polynomial_weight_bounded (weight_value_at p i) ((l + c) * T) (ev k (H_det_one q_expansion_image_ball (teichm_ller_lift p k)) (height_aeval_T u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := poly_support_bounded_surjective (evaluation_preserves_support_bound (witt_vector_generator_coefficients_supported m) q_expansion_image_ball (to_add_monoid_algebra_support_bound u)) hd
  rw [finsupp_weight_eq_poly_weight]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_alg_hom_apply]
  exact hu (.inr (.inl ⟨i, a, h⟩))

theorem low_weight_vanishing (hu : ∀ cc, (u.sum fun a t => t * matrix_of_D_r_w p n m l c T q_expansion_image_ball cc a) = 0) (i : Fin n) :
    mv_polynomial_weight_lower_bound (weight_value_at p i) (l * T) (ev k (H_det_one q_expansion_image_ball (teichm_ller_lift p k)) (height_aeval_T u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := poly_support_bounded_surjective (evaluation_preserves_support_bound (witt_vector_generator_coefficients_supported m) q_expansion_image_ball (to_add_monoid_algebra_support_bound u)) hd
  rw [finsupp_weight_eq_poly_weight]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_alg_hom_apply]
  exact hu (.inl ⟨i, a, h⟩)

theorem mixed_weight_vanishing (hu : ∀ cc, (u.sum fun a t => t * matrix_of_D_r_w p n m l c T q_expansion_image_ball cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    mv_polynomial_weight_bounded (weight_value_nonzero_at p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (H_det_one q_expansion_image_ball (fin2_decompose p e i0 (X : V n → MvPolynomial (V n) k))) (height_aeval_T u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    poly_support_bounded_surjective (evaluation_preserves_support_bound (divided_power_coefficients_supported m e i0) q_expansion_image_ball (to_add_monoid_algebra_support_bound u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := degree_transfer_between_generators q_expansion_image_ball e i0 i (low_weight_vanishing hu i) _ hd
    rwa [finsupp_weight_eq_poly_weight, wt_at_zero_coord] at this
  rw [finsupp_weight_eq_poly_weight]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_alg_hom_apply]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))

end Main

end finsupp_weight_embedding

open finsupp_weight_embedding in
theorem witt_vector_matrix_bound (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, bounded_pole_structure B' m (l * T) ((l + c) * T) T P := by
  classical
  obtain ⟨c, hc⟩ := fiber_card n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := torsion_fixed_subgroup (A := spanning_communicator_condition n m) (C := Option (Fin q) × weight_partition p n m l c T)
    (k := k) (fun a => a.wt (weight_times_exponent p)) (fun cc => tag_of p n m l c T cc.2) hx0 hx1
    (by rw [tsum_weight_partition_identity]; simpa [top_val] using hx)
    (fun cc a' => matrix_of_D_r_w p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => case_weight_le_element_weight _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * matrix_of_D_r_w p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * matrix_of_D_r_w p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨height_aeval_T u, to_add_monoid_algebra_ne_zero hu0, to_add_monoid_algebra_support_bound u, ?_, fun b i => high_weight_vanishing (hsome b) i,
    fun b e i0 i => degree_transfer_between_generators (B' b) e i0 i (low_weight_vanishing (hsome b) i),
    fun b e i0 => mixed_weight_vanishing (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := poly_support_bounded_surjective (to_add_monoid_algebra_support_bound u) hd
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ i, a.wt (weight_value_at p i) ≤ (l + c) * T := fun i => by
    have := high_weight_vanishing hnone i (pair_shift a) (by rwa [mulVec_one_x, ev_teichmuller_id])
    rwa [finsupp_weight_eq_poly_weight] at this
  rw [finsupp_weight_eq_poly_weight, wt_decomposition_finsupp_weight_embedding]
  calc ∑ i, a.wt (weight_value_at p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => homogeneous_poly_norm_bound_variety_ideal_tools i
    _ = n * ((l + c) * T) := by simp

end valuation_weight_filtration
