import Proofs.witt_vector_filtration_12
import Proofs.witt_vector_truncation_valuation

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.witt_vector_norm_level_sets
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2 valuation_axioms_witt_vector_valuation_filtration_2)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem set_monotone_in_radius_gauss_norm_submodule (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {k k' : ℝ} (h : k ≤ k') :
    witt_vector_weight_submodule p K n w k ≤ witt_vector_weight_submodule p K n w k' :=
  (hL p K n η S w).1 h

theorem level_set_mul (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {a b : ℝ} {y z : S}
    (hy : y ∈ witt_vector_weight_submodule p K n w a) (hz : z ∈ witt_vector_weight_submodule p K n w b) : y * z ∈ witt_vector_weight_submodule p K n w (a + b) :=
  (hL p K n η S w).2.2.1 a b y z hy hz

theorem level_set_pow (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {a : ℝ} {y : S}
    (hy : y ∈ witt_vector_weight_submodule p K n w a) : ∀ k : ℕ, y ^ k ∈ witt_vector_weight_submodule p K n w (k * a)
  | 0 => by simpa using (hL p K n η S w).2.1
  | k + 1 => by
    have e : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact level_set_mul hL w (level_set_pow hL w hy k) hy

theorem norm_bound_under_scaling_witt_vector_norm_level_sets (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {η' : Type}
    (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K n w c (y l)) (k : ℝ) : witt_vector_weight_submodule p K n y k ≤
        witt_vector_weight_submodule p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem predicate_monotone_real_bound (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) : coeff_bound_witt_vector_valuation_filtration_2 p K n w c' a := fun j hj =>
  set_monotone_in_radius_gauss_norm_submodule hL w (by gcongr) (ha j hj)

theorem norm_int_coe (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w c (z : WittVector p S) :=
  predicate_monotone_real_bound hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem predicate_holds_at_zero_witt_vector_predicate_closure (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (c : ℕ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w c (0 : WittVector p S) := by
  simpa using norm_int_coe (K := K) hL w c 0

theorem predicate_holds_for_one (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (c : ℕ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w c (1 : WittVector p S) := by
  simpa using norm_int_coe (K := K) hL w c 1

theorem norm_generator (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (l : η) : coeff_bound_witt_vector_valuation_filtration_2 p K n w 1 (w l) :=
  (hL p K n η S w).2.2.2.1 l

theorem predicate_closed_under_addition_witt_vector_predicate_closure (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) (hb : coeff_bound_witt_vector_valuation_filtration_2 p K n w c b) : coeff_bound_witt_vector_valuation_filtration_2 p K n w c (a + b) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a b ha hb).1

theorem predicate_closed_under_negation_witt_vector_predicate_closure (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) : coeff_bound_witt_vector_valuation_filtration_2 p K n w c (-a) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a a ha ha).2

theorem norm_sub_x (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) (hb : coeff_bound_witt_vector_valuation_filtration_2 p K n w c b) : coeff_bound_witt_vector_valuation_filtration_2 p K n w c (a - b) := by
  rw [sub_eq_add_neg]
  exact predicate_closed_under_addition_witt_vector_predicate_closure hL w ha (predicate_closed_under_negation_witt_vector_predicate_closure hL w hb)

theorem witt_vector_approximation_mul (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) (hb : coeff_bound_witt_vector_valuation_filtration_2 p K n w c' b) : coeff_bound_witt_vector_valuation_filtration_2 p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

theorem witt_vector_approximation_finset_sum (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, coeff_bound_witt_vector_valuation_filtration_2 p K n w c (f i)) :
        coeff_bound_witt_vector_valuation_filtration_2 p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using predicate_holds_at_zero_witt_vector_predicate_closure hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact predicate_closed_under_addition_witt_vector_predicate_closure hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem predicate_product (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, coeff_bound_witt_vector_valuation_filtration_2 p K n w (c i) (f i)) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using predicate_holds_for_one hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_vector_approximation_mul hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_finset_prod_uniform (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, coeff_bound_witt_vector_valuation_filtration_2 p K n w c (f i)) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w (s.card * c : ℕ) (∏ i ∈ s, f i) := by
  have e : s.card * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
  rw [e]
  exact predicate_product hL w s h

theorem witt_vector_approximation_pow (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) : ∀ k : ℕ, coeff_bound_witt_vector_valuation_filtration_2 p K n w (k * c : ℕ) (a ^ k)
  | 0 => by simpa using predicate_holds_for_one hL w 0
  | k + 1 => by
    have e : (k + 1) * c = k * c + c := by ring
    rw [pow_succ, e]
    exact witt_vector_approximation_mul hL w (witt_vector_approximation_pow hL w ha k) ha

theorem witt_congruence_matrix_det (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, coeff_bound_witt_vector_valuation_filtration_2 p K n w c (M i j)) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine witt_vector_approximation_finset_sum hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := witt_vector_approximation_mul hL w (norm_int_coe (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (norm_finset_prod_uniform hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem adjugate_divisibility_bound_witt_vector_norm_level_sets (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, coeff_bound_witt_vector_valuation_filtration_2 p K n w c (M i j)) (i j : ι) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w (Fintype.card ι * c : ℕ) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine witt_congruence_matrix_det hL w _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact predicate_holds_for_one hL w c
    · exact predicate_holds_at_zero_witt_vector_predicate_closure hL w c
  · exact h a b

omit [CharP K p] in
theorem teichmuller_preserves_congruence {w : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) : coeff_bound_witt_vector_valuation_filtration_2 p K n w c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact ha 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]
    exact Submodule.zero_mem _

theorem coeff_zero_in_ideal (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (hn : 0 < n) (l : η) :
    (w l).coeff 0 ∈ witt_vector_weight_submodule p K n w 1 := by
  refine set_monotone_in_radius_gauss_norm_submodule hL w ?_ (norm_generator hL w l 0 hn)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_mul, zero_add, pow_one, div_le_one (by positivity)]
  exact le_self_pow₀ hp (by omega)

theorem coeff_zero_power_in_ideal_witt_vector_norm_level_sets_3 (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (hn : 0 < n) (l : η)
    (k : ℕ) :
    (w l).coeff 0 ^ k ∈ witt_vector_weight_submodule p K n w k := by
  simpa using level_set_pow hL w (coeff_zero_in_ideal hL w hn l) k

theorem unit_inverse_coeff_zero {a a' : WittVector p S} (h : a * a' = 1) :
    a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem divisibility_product_additivity (hL : valuation_axioms_witt_vector_valuation_filtration_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ}
    {a b : WittVector p S}
    (ha : invertible_with_weight_bound p m K w c a) (hb : invertible_with_weight_bound p m K w c' b) :
        invertible_with_weight_bound p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', h_idempotent_5, ha'⟩ := ha
  obtain ⟨hb, b', h_place_height_2, hb'⟩ := hb
  exact ⟨witt_vector_approximation_mul hL w ha hb, a' * b', by rw [mul_mul_mul_comm, h_idempotent_5, h_place_height_2, one_mul],
      witt_vector_approximation_mul hL w ha' hb'⟩

theorem congruence_pow_scales_exponent (hL : valuation_axioms_witt_vector_valuation_filtration_2) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : invertible_with_weight_bound p m K w c a) (k : ℕ) : invertible_with_weight_bound p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', h_idempotent_5, ha'⟩ := ha
  exact ⟨witt_vector_approximation_pow hL w ha k, a' ^ k, by rw [← mul_pow, h_idempotent_5, one_pow], witt_vector_approximation_pow hL w ha' k⟩

theorem divisibility_monotone_increasing (hL : valuation_axioms_witt_vector_valuation_filtration_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : invertible_with_weight_bound p m K w c a) : invertible_with_weight_bound p m K w c' a := by
  obtain ⟨ha, a', h_idempotent_5, ha'⟩ := ha
  exact ⟨predicate_monotone_real_bound hL w (by exact_mod_cast h) ha, a', h_idempotent_5,
      predicate_monotone_real_bound hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem divisibility_implies_unit_coeff {m : ℕ} {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S}
    (ha : invertible_with_weight_bound p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', h_idempotent_5, -⟩ := ha
  have h := unit_inverse_coeff_zero h_idempotent_5
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem matrix_product_divisibility_bound (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ]
    {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S))
    (hA : ∀ i k, coeff_bound_witt_vector_valuation_filtration_2 p K n w c (A i k))
    (hB : ∀ k j, coeff_bound_witt_vector_valuation_filtration_2 p K n w c' (B k j)) (i : ι) (j : μ) :
        coeff_bound_witt_vector_valuation_filtration_2 p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact witt_vector_approximation_finset_sum hL w _ fun k _ => witt_vector_approximation_mul hL w (hA i k) (hB k j)

theorem matrix_invertibility_from_det_bound (hL : valuation_axioms_witt_vector_valuation_filtration_2) {m : ℕ} (w : η → WittVector p S) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S))
    (h : ∀ i j, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (M i j))
    (hd : invertible_with_weight_bound p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', iterated_deriv_eq, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, iterated_deriv_eq, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, iterated_deriv_eq, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact witt_vector_approximation_mul hL w hd' (adjugate_divisibility_bound_witt_vector_norm_level_sets hL w M h i j)

end bounded_height_framework.witt_vector_valuation_filtration.witt_vector_norm_level_sets

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2 valuation_axioms_witt_vector_valuation_filtration_2)
open bounded_height_framework.witt_vector_valuation_filtration.witt_vector_norm_level_sets

namespace main_theorem_part3_statement

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem witt_vector_product_condition {ι : Type} [Fintype ι] (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, invertible_with_weight_bound p m K w c (f i)) :
    invertible_with_weight_bound p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact norm_finset_prod_uniform hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact norm_finset_prod_uniform hL w Finset.univ fun i _ => hf' i

theorem block_triangular_matrix_inverse_existence {N : ℕ} (hL : valuation_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c (a i k)) (hd : ∀ i, invertible_with_weight_bound p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have det_bound_divisibility : invertible_with_weight_bound p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := witt_vector_product_condition hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := matrix_invertibility_from_det_bound hL w a h det_bound_divisibility
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem eta_l_combined_bound {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) =
        2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end main_theorem_part3_statement

open main_theorem_part3_statement in
theorem main_result_37 : main_theorem_part3_statement := by
  intro hL lin lattice_relation_polynomial_family p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB
      I hI total_coeff_degree
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.lattice_invariant_bounds
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, h_good_regime⟩ := hC.structure_property_gamma
  obtain ⟨-, -, h_filter_cond⟩ := h_good_regime f
  obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, hfr, -⟩ := h_filter_cond j
  obtain ⟨⟨-, u', huu', -⟩, ⟨boolean_component_weight, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have h_witt_vector_unit : invertible_with_weight_bound p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', boolean_component_weight⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have h_deformation : ∀ i k, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact predicate_monotone_real_bound hL w (by exact_mod_cast Nat.add_le_add_left
                                                       (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (witt_vector_approximation_mul hL w (hb (i, k)) (witt_vector_approximation_pow hL w hv' (P.σ j k)))
  have hdiag : ∀ i, invertible_with_weight_bound p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact divisibility_monotone_increasing hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (divisibility_product_additivity hL w ((hU j).2 f i) (congruence_pow_scales_exponent hL w h_witt_vector_unit (P.σ j i)))
  have distance_triangle_ineq : a.BlockTriangular id := fun i k hki => by
    rw [ha, house_zero_eq_zero_house_function_and_theta_polynomials (i, k) hki, zero_mul]
  obtain ⟨M, haM, m_eq_n_mul_two_t, hM⟩ := block_triangular_matrix_inverse_existence hL w a distance_triangle_ineq h_deformation hdiag
  have zv_pow_eq_one : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.scaled_matrix_column_entry z j = P.pair_adjoin_ratios z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [elimination_data_witt_vector_valuation_filtration_3.scaled_matrix_column_entry, elimination_data_witt_vector_valuation_filtration_3.pair_adjoin_ratios, Matrix.mul_apply, ha]
    calc z.x l * P.param_matrix z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.param_matrix z j l k) := by
          linear_combination (-(z.x l * P.param_matrix z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.param_matrix z j l k * zv_pow_eq_one (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have eventually_near_zero : P.pair_adjoin_ratios z j f = P.scaled_matrix_column_entry z j * M := by
    rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := lattice_relation_polynomial_family hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.scaled_matrix_column_entry z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => m_eq_n_mul_two_t (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 total_coeff_degree)
  rw [eventually_near_zero]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (set_monotone_in_radius_gauss_norm_submodule hL w ?_) key
  exact_mod_cast eta_l_combined_bound (s := s) (r := r) (by omega) (by omega)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace finsupp_weight_graded_submodule

theorem sum_equals_finsupp_weight_finsupp_weight_graded_submodule {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : grid_index_type dep) :
    ∑ l, level_weight p b l = Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) b := by
  simp only [level_weight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem weight_bounded_by_index {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : grid_index_type fun _ : κ => m + 1) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have boolean_component_weight : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem prod_pow_in_ideal_bound {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have house_pow_le_pow_house : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact hmul _ _ _ _ (house_pow_le_pow_house v (b v)) ih

end finsupp_weight_graded_submodule

open finsupp_weight_graded_submodule in
theorem main_result_4 : finsupp_weight_graded_submodule := by
  intro sl_condition h_local_bound p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := h_local_bound p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := sl_condition p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [homogeneous_form_eval_diophantine_approximation_main_2, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases ht_result : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, boolean_component_weight, hi, hk⟩ := ht_result
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero boolean_component_weight ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp boolean_component_weight]
    simp [hz]
  push Not at ht_result
  obtain ⟨height_bound_bilinear, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i k, i ∉ A → k ∈ A → level_weight p b (i, k) = 0 := by
    intro i k hi hk
    simp only [level_weight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v boolean_component_weight => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (ht_result v boolean_component_weight (h ▸ hi))
    · simp
  have h_bound_33 : Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sum_equals_finsupp_weight_finsupp_weight_graded_submodule, ← sum_equals_finsupp_weight_finsupp_weight_graded_submodule, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have h_weight_bounded_2 := weight_bounded_by_index (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, level_weight p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, level_weight p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← height_bound_bilinear i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => house_zero_eq_zero_house_function_and_theta_polynomials i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, level_weight p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, level_weight p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have H_product_rule := prod_pow_in_ideal_bound (witt_vector_weight_submodule p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ H_product_rule
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) /
            p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤
        θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight
                           (fun v : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end bounded_height_framework.witt_vector_valuation_filtration

end
