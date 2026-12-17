module

public import Proofs.entropy_decomposition_determinant_2

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.subadditive_monotone_functional

open summation_exp_bounds

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def bounded_decomposition_fiber_card_integral_bound (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, bounded_approximation_entropy_decomposition_determinant H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace bounded_decomposition_fiber_card_integral_bound

theorem rational_sum_bound_transfer {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (left_kernel_of_one_minus_eps : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, bounded_approximation_entropy_decomposition_determinant H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : bounded_decomposition_fiber_card_integral_bound J H S T := by
  exact ⟨_, R ∘ (Fintype.equivFin τ).symm, left_kernel_of_one_minus_eps, hS.trans (Equiv.sum_comp _ R).symm, fun i => hR _⟩

theorem mono (h : bounded_decomposition_fiber_card_integral_bound J H S T) (left_kernel_of_one_minus_eps : J ≤ J') (hH : H ≤ H') : bounded_decomposition_fiber_card_integral_bound J' H' S T := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn.trans left_kernel_of_one_minus_eps, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem compose_second_bound (h : bounded_decomposition_fiber_card_integral_bound J H S T) (h' : bounded_approximation_entropy_decomposition_determinant H' T U) : bounded_decomposition_fiber_card_integral_bound J (H * H') S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  refine ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ?_⟩⟩
  exact ((hR t).2 x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans ((hR t).2 x)) h'.lam_ge_1)

theorem target_weakening (h : bounded_decomposition_fiber_card_integral_bound J H S T) (h' : integer_factorizable T U) : bounded_decomposition_fiber_card_integral_bound J H S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn, hS, fun t => ⟨(hR t).1.target_weakening h', (hR t).2⟩⟩

theorem sub_2 (h : bounded_decomposition_fiber_card_integral_bound J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    bounded_decomposition_fiber_card_integral_bound J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => by simp [hS, Finset.sum_apply],
    fun t => ⟨(integer_factorizable.sub' g fun _ => rfl).compose_second_bound (hR t).1, fun x => (hR t).2 _⟩⟩

protected theorem indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (X i v)] [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ}
    {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, bounded_decomposition_fiber_card_integral_bound (J i) (H i) (S i) (T i)) : bounded_decomposition_fiber_card_integral_bound (∏ i, J i) (∏ i, H i) (indexed_mul S) (indexed_mul T) := by
  choose n R hn hS hR using h
  refine rational_sum_bound_transfer (τ := ∀ i, Fin (n i)) (fun f => entropy_decomposition_determinant.indexed_mul fun i => R i (f i)) ?_ ?_
    fun f => ⟨bounded_approximation_entropy_decomposition_determinant.indexed_mul fun i => (hR i (f i)).1, fun z => ?_⟩
  · simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    gcongr
    exact hn _
  · funext z
    simp only [entropy_decomposition_determinant.indexed_mul, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [entropy_decomposition_determinant.indexed_mul, Rat.cast_prod, abs_prod]
    gcongr
    exact (hR _ _).2 _

protected theorem nat_poly_bound_growth_bound_predicates (h : bounded_decomposition_fiber_card_integral_bound J H S T) (n : ℕ) : bounded_decomposition_fiber_card_integral_bound (J ^ n) (H ^ n) (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T) := by
  exact (bounded_decomposition_fiber_card_integral_bound.indexed_mul (ι := Fin n) fun _ => h).mono (by simp) (by simp)

protected theorem proj_second_component {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : bounded_decomposition_fiber_card_integral_bound J H S T) (h' : bounded_decomposition_fiber_card_integral_bound J' H' S' T') :
    bounded_decomposition_fiber_card_integral_bound (J * J') (H * H') (proj_second_component S S') (proj_second_component T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine rational_sum_bound_transfer (τ := Fin n × Fin n') (fun p => entropy_decomposition_determinant.proj_second_component (R p.1) (R' p.2)) ?_ ?_
    fun p => ⟨(hR p.1).1.proj_second_component (hR' p.2).1, fun z => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul hn hn' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hn)
  · funext z
    simp only [entropy_decomposition_determinant.proj_second_component, Finset.sum_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  · simp only [entropy_decomposition_determinant.proj_second_component, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR p.1).2 _) ((hR' p.2).2 _) (abs_nonneg _)
      (zero_le_one.trans (hR p.1).1.lam_ge_1)

variable [Nonempty V]

theorem existence_from_fintype_bound {A : Type} [Fintype A] [DecidableEq A] (h : approximation_data_structure_inner_product_convergence S (proj_second_component (of_finset_x (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ bounded_decomposition_fiber_card_integral_bound (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, h_remainder_bound, hz⟩ := h.relation_existence_entropy_decomposition_determinant
  obtain ⟨R, hR, hRT⟩ := hz.exists_unit_matching_right_action
  have zero_character_bounded_denominator : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, height_one_inv_le_two (R a) := sum_nonneg fun a _ => iterated_sum_nonneg _
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨H + ∑ a, height_one_inv_le_two (R a), by linarith, rational_sum_bound_transfer (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_
    fun a => ⟨⟨q, hq, by linarith, by rw [smul_inv_smul₀ zero_character_bounded_denominator]; exact hRT a⟩, fun x => ?_⟩⟩
  · rw [← Finset.smul_sum, ← hR, inv_smul_smul₀ zero_character_bounded_denominator]
  calc _ ≤ |(R a x : ℝ)| := by
        simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ integral_valued_implies_bounded_denominator)
    _ ≤ height_one_inv_le_two (R a) := single_le_sum (fun y _ => abs_nonneg ((R a y : ℚ) : ℝ)) (mem_univ x)
    _ ≤ ∑ b, height_one_inv_le_two (R b) := single_le_sum (fun b _ => iterated_sum_nonneg (R b)) (mem_univ a)
    _ ≤ _ := by linarith

theorem existence_trivial_bound (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) :
    ∃ H, 1 ≤ H ∧ bounded_decomposition_fiber_card_integral_bound (Fintype.card (∀ v, X v)) H S T := by
  classical
  have h1 := approximation_data_structure_inner_product_convergence.product_equiv_nonzero (X := fun _ => Unit) (fun _ _ => (1 : ℚ)) hT
  have h2 : approximation_data_structure_inner_product_convergence S (of_finset_x (A := ∀ v, X v) univ) := approximation_data_structure_inner_product_convergence.lift_mul_invariance S id fun x _ => ⟨x, rfl⟩
  exact existence_from_fintype_bound ((approximation_data_structure_inner_product_convergence.sub' (fun v x => (x, ())) fun x => by simp [proj_second_component]).trans (h2.proj_second_component h1))

theorem growth_bound_from_subexponential (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m)
    (left_kernel_of_one_minus_eps : (J : ℝ) ≤ Real.exp (η * m))
    (h : approximation_data_structure_inner_product_convergence (nat_poly_bound_growth_bound_predicates m S) (proj_second_component (of_finset_x (A := Fin J) univ) (nat_poly_bound_growth_bound_predicates m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧
      ∀ n : ℕ, bounded_decomposition_fiber_card_integral_bound (K * Real.exp (η * n)) (H ^ n) (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T) := by
  obtain ⟨H₀, h_mem_ideal, h₀⟩ := existence_trivial_bound S hT
  obtain ⟨H₁, hH₁, h₁⟩ := existence_from_fintype_bound h
  refine ⟨((Fintype.card (∀ v, X v) : ℝ) + 1) ^ m, H₀ * H₁, by positivity,
    one_le_mul_of_one_le_of_one_le h_mem_ideal hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := iterated_sum_decomposition l m r S
  refine ((((h₀.nat_poly_bound_growth_bound_predicates r).proj_second_component (h₁.nat_poly_bound_growth_bound_predicates l)).sub_2 (fun v y => (g₀ v y, g₁ v y)) hg).target_weakening
    (by rw [add_comm]; exact ((integer_factorizable.identity_2 _).proj_second_component (group_element_mul T l m).2).trans (add_apply_2 T r _).2)).mono ?_ ?_
  · rw [Fintype.card_fin]
    gcongr ?_ * ?_
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
    · exact (pow_le_pow_left₀ (by positivity) left_kernel_of_one_minus_eps l).trans
        (by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
            nlinarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) r)])
  · rw [mul_pow]
    gcongr ?_ * ?_ <;> apply pow_le_pow_right₀ <;> nlinarith

end bounded_decomposition_fiber_card_integral_bound

end entropy_decomposition_determinant.subadditive_monotone_functional
