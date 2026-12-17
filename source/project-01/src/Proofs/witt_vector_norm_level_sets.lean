import Proofs.witt_vector_filtration_13

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.witt_vector_norm_level_sets
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball witt_filtration_axioms_witt_vector_valuation_filtration_2)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem set_monotone_in_radius_gauss_norm_submodule (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {k k' : ℝ} (h : k ≤ k') :
    witt_filter_submodule p K n w k ≤ witt_filter_submodule p K n w k' :=
  (hL p K n η S w).1 h

theorem level_set_mul (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {a b : ℝ} {y z : S}
    (hy : y ∈ witt_filter_submodule p K n w a) (hz : z ∈ witt_filter_submodule p K n w b) : y * z ∈ witt_filter_submodule p K n w (a + b) :=
  (hL p K n η S w).2.2.1 a b y z hy hz

theorem level_set_pow (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {a : ℝ} {y : S}
    (hy : y ∈ witt_filter_submodule p K n w a) : ∀ k : ℕ, y ^ k ∈ witt_filter_submodule p K n w (k * a)
  | 0 => by simpa using (hL p K n η S w).2.1
  | k + 1 => by
    have e : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact level_set_mul hL w (level_set_pow hL w hy k) hy

theorem norm_mul_le_scaled (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {η' : Type} (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, derivation_in_unit_ball p K n w c (y l)) (k : ℝ) : witt_filter_submodule p K n y k ≤ witt_filter_submodule p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem predicate_monotone_real_bound (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c') {a : WittVector p S}
    (ha : derivation_in_unit_ball p K n w c a) : derivation_in_unit_ball p K n w c' a := fun j hj =>
  set_monotone_in_radius_gauss_norm_submodule hL w (by gcongr) (ha j hj)

theorem norm_int_coe (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    derivation_in_unit_ball p K n w c (z : WittVector p S) :=
  predicate_monotone_real_bound hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem predicate_holds_at_zero_witt_vector_predicate_closure (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (c : ℕ) : derivation_in_unit_ball p K n w c (0 : WittVector p S) := by
  simpa using norm_int_coe (K := K) hL w c 0

theorem norm_one_witt_vector_norm_level_sets (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (c : ℕ) : derivation_in_unit_ball p K n w c (1 : WittVector p S) := by
  simpa using norm_int_coe (K := K) hL w c 1

theorem norm_generator (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (l : η) : derivation_in_unit_ball p K n w 1 (w l) :=
  (hL p K n η S w).2.2.2.1 l

theorem predicate_closed_under_addition_witt_vector_predicate_closure (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : derivation_in_unit_ball p K n w c a) (hb : derivation_in_unit_ball p K n w c b) : derivation_in_unit_ball p K n w c (a + b) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a b ha hb).1

theorem predicate_closed_under_negation_witt_vector_predicate_closure (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : derivation_in_unit_ball p K n w c a) : derivation_in_unit_ball p K n w c (-a) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a a ha ha).2

theorem norm_sub_x (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : derivation_in_unit_ball p K n w c a) (hb : derivation_in_unit_ball p K n w c b) : derivation_in_unit_ball p K n w c (a - b) := by
  rw [sub_eq_add_neg]
  exact predicate_closed_under_addition_witt_vector_predicate_closure hL w ha (predicate_closed_under_negation_witt_vector_predicate_closure hL w hb)

theorem predicate_multiplicative_bound (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : derivation_in_unit_ball p K n w c a) (hb : derivation_in_unit_ball p K n w c' b) : derivation_in_unit_ball p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

theorem predicate_closed_under_finset_sum (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, derivation_in_unit_ball p K n w c (f i)) : derivation_in_unit_ball p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using predicate_holds_at_zero_witt_vector_predicate_closure hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact predicate_closed_under_addition_witt_vector_predicate_closure hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_vector_level_prod (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, derivation_in_unit_ball p K n w (c i) (f i)) :
    derivation_in_unit_ball p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using norm_one_witt_vector_norm_level_sets hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact predicate_multiplicative_bound hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_finset_prod_uniform (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, derivation_in_unit_ball p K n w c (f i)) :
    derivation_in_unit_ball p K n w (s.card * c : ℕ) (∏ i ∈ s, f i) := by
  have e : s.card * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
  rw [e]
  exact witt_vector_level_prod hL w s h

theorem predicate_power_bound (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : derivation_in_unit_ball p K n w c a) : ∀ k : ℕ, derivation_in_unit_ball p K n w (k * c : ℕ) (a ^ k)
  | 0 => by simpa using norm_one_witt_vector_norm_level_sets hL w 0
  | k + 1 => by
    have e : (k + 1) * c = k * c + c := by ring
    rw [pow_succ, e]
    exact predicate_multiplicative_bound hL w (predicate_power_bound hL w ha k) ha

theorem norm_matrix_det (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, derivation_in_unit_ball p K n w c (M i j)) :
    derivation_in_unit_ball p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine predicate_closed_under_finset_sum hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := predicate_multiplicative_bound hL w (norm_int_coe (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (norm_finset_prod_uniform hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem witt_congruence_adjugate (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, derivation_in_unit_ball p K n w c (M i j)) (i j : ι) :
    derivation_in_unit_ball p K n w (Fintype.card ι * c : ℕ) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine norm_matrix_det hL w _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact norm_one_witt_vector_norm_level_sets hL w c
    · exact predicate_holds_at_zero_witt_vector_predicate_closure hL w c
  · exact h a b

omit [CharP K p] in
theorem teichmuller_preserves_congruence {w : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (ha : derivation_in_unit_ball p K n w c a) : derivation_in_unit_ball p K n w c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact ha 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]
    exact Submodule.zero_mem _

theorem coeff_zero_in_ideal (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (hn : 0 < n) (l : η) :
    (w l).coeff 0 ∈ witt_filter_submodule p K n w 1 := by
  refine set_monotone_in_radius_gauss_norm_submodule hL w ?_ (norm_generator hL w l 0 hn)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_mul, zero_add, pow_one, div_le_one (by positivity)]
  exact le_self_pow₀ hp (by omega)

theorem coeff_zero_power_in_ideal_witt_vector_norm_level_sets_2 (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) (hn : 0 < n) (l : η) (k : ℕ) :
    (w l).coeff 0 ^ k ∈ witt_filter_submodule p K n w k := by
  simpa using level_set_pow hL w (coeff_zero_in_ideal hL w hn l) k

theorem unit_witt_implies_unit_coeff_zero {a a' : WittVector p S} (h : a * a' = 1) : a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem congruence_mul_adds_exponent (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : witt_vector_is_unit p m K w c a) (hb : witt_vector_is_unit p m K w c' b) : witt_vector_is_unit p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', h_idempotent_8, ha'⟩ := ha
  obtain ⟨hb, b', h_place_height_2, hb'⟩ := hb
  exact ⟨predicate_multiplicative_bound hL w ha hb, a' * b', by rw [mul_mul_mul_comm, h_idempotent_8, h_place_height_2, one_mul], predicate_multiplicative_bound hL w ha' hb'⟩

theorem congruence_pow_scales_exponent (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : witt_vector_is_unit p m K w c a) (k : ℕ) : witt_vector_is_unit p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', h_idempotent_8, ha'⟩ := ha
  exact ⟨predicate_power_bound hL w ha k, a' ^ k, by rw [← mul_pow, h_idempotent_8, one_pow], predicate_power_bound hL w ha' k⟩

theorem congruence_monotone_exponent (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : witt_vector_is_unit p m K w c a) : witt_vector_is_unit p m K w c' a := by
  obtain ⟨ha, a', h_idempotent_8, ha'⟩ := ha
  exact ⟨predicate_monotone_real_bound hL w (by exact_mod_cast h) ha, a', h_idempotent_8, predicate_monotone_real_bound hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem congruence_implies_unit_coeff {m : ℕ} {w : η → WittVector p S} {c : ℕ} {a : WittVector p S}
    (ha : witt_vector_is_unit p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', h_idempotent_8, -⟩ := ha
  have h := unit_witt_implies_unit_coeff_zero h_idempotent_8
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem matrix_product_congruence_witt_vector_norm_level_sets (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ] {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S)) (hA : ∀ i k, derivation_in_unit_ball p K n w c (A i k))
    (hB : ∀ k j, derivation_in_unit_ball p K n w c' (B k j)) (i : ι) (j : μ) : derivation_in_unit_ball p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact predicate_closed_under_finset_sum hL w _ fun k _ => predicate_multiplicative_bound hL w (hA i k) (hB k j)

theorem matrix_inverse_congruence_bound (hL : witt_filtration_axioms_witt_vector_valuation_filtration_2) {m : ℕ} (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, derivation_in_unit_ball p K (m + 1) w c (M i j))
    (hd : witt_vector_is_unit p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, derivation_in_unit_ball p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', iterated_deriv_eq, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, iterated_deriv_eq, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, iterated_deriv_eq, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact predicate_multiplicative_bound hL w hd' (witt_congruence_adjugate hL w M h i j)

end bounded_height_framework_2.witt_vector_valuation_filtration.witt_vector_norm_level_sets
