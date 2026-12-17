module
public import Proofs.dual_basis_log_derivative
public import Proofs.valuation_ring_homomorphism_7
public import Proofs.finite_place_valuation_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.height_and_valuation_bounds
open NumberField MvPolynomial bounded_height_framework.V

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

open Classical in
def coefficient_finite_set {n : ℕ} (ω : gluing_data_structure_derivation_height_main ρ) (lam : Fin n → Fin ω.g → k) : Finset k :=
  Finset.univ.image (fun p : Fin n × Fin ω.g => lam p.1 p.2) ∪
    Finset.univ.biUnion fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
      (ω.c p.1 p.2.1 p.2.2).support.image fun m => (ω.c p.1 p.2.1 p.2.2).coeff m

open Classical in
def extended_finite_set {n : ℕ} (ω : gluing_data_structure_derivation_height_main ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) : Finset K :=
  Finset.univ.image ξ ∪ Finset.univ.image (fun p : Fin (r + 1) × Fin (r + 1) => ξ p.1 / ξ p.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) => perturbed_ratio ξ p.1 p.2.1 p.2.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin n × Fin (r + 1) =>
      coeff_bi_deg ω lam ξ p.1 p.2.1 p.2.2.1 p.2.2.2)

def bounding_constant_embedding_height_iteration (ω : gluing_data_structure_derivation_height_main ρ) (R : ℕ) : ℝ :=
  1 + 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2

def jacobian_determinant_height_and_valuation_bounds (Φ : ω.good_basis_structure_derivation_height_main o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def main_identity_prop (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, matrix_entry_family ω lam ξ b β (J m) (τ m)) *
      jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m))

private theorem exists_max_with_property (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  classical
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, corollary_Q, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' corollary_Q).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

section integral_generator_norm

open Classical

variable (ω) (ξ) {n : ℕ} (lam : Fin n → Fin ω.g → k)

private theorem xi_l_in_extended_set (l : Fin (r + 1)) : ξ l ∈ extended_finite_set ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem ξ (Finset.mem_univ l))))

private theorem xi_ratio_in_extended_set (l b : Fin (r + 1)) : ξ l / ξ b ∈ extended_finite_set ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(l, b), Finset.mem_univ _, rfl⟩)))

private theorem in_A (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    perturbed_ratio ξ b β l ∈ extended_finite_set ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩))

private theorem elem_in_set_G (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    coeff_bi_deg ω lam ξ b β j l ∈ extended_finite_set ω lam ξ :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, j, l), Finset.mem_univ _, rfl⟩)

private theorem lam_in_set_C (j : Fin n) (a : Fin ω.g) : lam j a ∈ coefficient_finite_set ω lam :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, a), Finset.mem_univ _, rfl⟩)

private theorem coeff_b_i_l_in_A {a : Fin ω.g} {b l : Fin (r + 1)} {m : Fin (r + 1) →₀ ℕ}
    (hm : m ∈ (ω.c a b l).support) :
    (ω.c a b l).coeff m ∈ coefficient_finite_set ω lam :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨(a, b, l), Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)

private theorem trichotomy_height_and_valuation_bounds (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    matrix_entry_family ω lam ξ b β i t = 1 ∨ matrix_entry_family ω lam ξ b β i t = 0 ∨
      ∃ j l, matrix_entry_family ω lam ξ b β i t = coeff_bi_deg ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [matrix_entry_family])
  · exact Or.inr (Or.inl (by simp [matrix_entry_family]))
  · exact Or.inr (Or.inl (by simp [matrix_entry_family]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [matrix_entry_family]⟩)

end integral_generator_norm

section Values

open Classical

variable {n : ℕ} {lam : Fin n → Fin ω.g → k} {F : Type} [Field F] (z : pointed_stalk_hom K F)
  (hG : ∀ g ∈ extended_finite_set ω lam ξ, g ∈ z.A)
include hG

private theorem val_formula {b : Fin (r + 1)} (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (perturbed_ratio ξ b β l) =
      bif β l then 1 + z.val (ξ l) / z.val (ξ b) else z.val (ξ l) / z.val (ξ b) := by
  have hq := valuation_map_respects_division z (hG _ (xi_l_in_extended_set ω ξ lam l)) (hG _ (xi_l_in_extended_set ω ξ lam b)) (hG _ (xi_ratio_in_extended_set ω ξ lam l b)) hb
  unfold perturbed_ratio
  cases β l
  · exact hq
  · rw [cond_true, cond_true, val_additive_on_A_height_and_valuation_bounds z (one_mem _) (hG _ (xi_ratio_in_extended_set ω ξ lam l b)), valuation_preserves_one_algebraic_independence_derivations_2, hq]

private theorem in_ring_A (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    matrix_entry_family ω lam ξ b β i t ∈ z.A := by
  rcases trichotomy_height_and_valuation_bounds ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
  exacts [one_mem _, zero_mem _, hG _ (elem_in_set_G ω ξ lam b β j l)]

private theorem val_expansion_height_and_valuation_bounds (hk : ∀ c : k, algebraMap k K c ∈ z.A) {b : Fin (r + 1)}
    (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    z.val (coeff_bi_deg ω lam ξ b β j l) = ∑ a, ring_hom_of_val z hk (lam j a) *
      eval₂ (ring_hom_of_val z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
        (if l ∈ ω.Λ b then 1 else z.val (perturbed_ratio ξ b β l)) := by
  have hq : ∀ i, ξ i / ξ b ∈ z.A := fun i => hG _ (xi_ratio_in_extended_set ω ξ lam i b)
  have hqv : (fun i => z.val (ξ i / ξ b)) = fun i => z.val (ξ i) / z.val (ξ b) :=
    funext fun i => valuation_map_respects_division z (hG _ (xi_l_in_extended_set ω ξ lam i)) (hG _ (xi_l_in_extended_set ω ξ lam b)) (hq i) hb
  have hL : (if l ∈ ω.Λ b then (1 : K) else perturbed_ratio ξ b β l) ∈ z.A := by
    split_ifs
    exacts [one_mem _, hG _ (in_A ω ξ lam b β l)]
  have h_fderiv_dot : z.val (if l ∈ ω.Λ b then (1 : K) else perturbed_ratio ξ b β l) =
      if l ∈ ω.Λ b then 1 else z.val (perturbed_ratio ξ b β l) := by
    split_ifs
    exacts [valuation_preserves_one_algebraic_independence_derivations_2 z, rfl]
  have hP : ∀ a, aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A := fun a => (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hk _ hq _).1
  unfold coeff_bi_deg
  rw [(val_sum_on_A z _ _ fun a _ => mul_mem (mul_mem (hk _) (hP a)) hL).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [valuation_preserves_multiplication_algebraic_independence_derivations_2 z (mul_mem (hk _) (hP a)) hL, valuation_preserves_multiplication_algebraic_independence_derivations_2 z (hk _) (hP a), (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hk _ hq _).2, ← ring_hom_of_val_apply,
    hqv, h_fderiv_dot]

end Values

private theorem val_q_sum_formula (Φ : ω.good_basis_structure_derivation_height_main o ξ) {lam : Fin Φ.n → Fin ω.g → k} {F : Type} [Field F]
    (z : pointed_stalk_hom K F) {q : K} {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
    (hq : main_identity_prop Φ lam q u₀ J) {b : Fin (r + 1)} (tail_in_ball : ξ b ≠ 0) {β : Fin (r + 1) → Bool}
    (hβ : ∀ l ∈ ω.Λ b, β l = false) (coeff_in_a_2 : ∀ i t, matrix_entry_family ω lam ξ b β i t ∈ z.A)
    (comap_eq_p : ∀ τ : Fin Φ.n → Fin (r + 2), jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)) ∈ z.A) :
    z.val q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, z.val (matrix_entry_family ω lam ξ b β (J m) (τ m))) *
      z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m))) := by
  have H_product_rule : ∀ τ : Fin Φ.n → Fin (r + 2), (∏ m, matrix_entry_family ω lam ξ b β (J m) (τ m)) ∈ z.A ∧
      z.val (∏ m, matrix_entry_family ω lam ξ b β (J m) (τ m)) = ∏ m, z.val (matrix_entry_family ω lam ξ b β (J m) (τ m)) :=
    fun τ => val_mul_prod_mem z _ _ fun m _ => coeff_in_a_2 _ _
  rw [hq b β tail_in_ball hβ, (val_sum_on_A z _ _ fun τ _ => mul_mem (H_product_rule τ).1 (comap_eq_p τ)).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [valuation_preserves_multiplication_algebraic_independence_derivations_2 z (H_product_rule τ).1 (comap_eq_p τ), (H_product_rule τ).2]

section valuation_transfer_main

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_eval_bound {σ : Type} (w : FinitePlace F) (d : F) (f : k →+* F)
    (c : MvPolynomial σ k) (x : σ → F) (hc : ∀ m ∈ c.support, w (d * f (c.coeff m)) ≤ 1)
    (hx : ∀ l, w (x l) ≤ 1) : w (d * eval₂ f x c) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine number_theoretic_property_implies_schwarz_lemma.finite_place_sum_le_bound w _ _ zero_le_one fun m hm => ?_
  rw [← mul_assoc, map_mul]
  have h_nat_degree_bound : w (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hx l)
  exact mul_le_one₀ (hc m hm) (apply_nonneg w _) h_nat_degree_bound

private theorem infinite_place_eval_bound {σ : Type} (v : InfinitePlace F) (f : k →+* F) (c : MvPolynomial σ k)
    (x : σ → F) (hx : ∀ l, v (x l) ≤ 1) : v (eval₂ f x c) ≤ ∑ m ∈ c.support, v (f (c.coeff m)) := by
  rw [MvPolynomial.eval₂_eq]
  refine (AbsoluteValue.sum_le v.1 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← InfinitePlace.coe_apply, map_mul]
  have h_nat_degree_bound : v (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg v _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hx l)
  exact mul_le_of_le_one_right (apply_nonneg v _) h_nat_degree_bound

private theorem infinite_place_sum_bound_height_and_valuation_bounds (v : InfinitePlace F) {α : Type} (s : Finset α) (f : α → F) (c : α → ℝ)
    (h : ∀ a ∈ s, v (f a) ≤ c a) : v (∑ a ∈ s, f a) ≤ ∑ a ∈ s, c a :=
  (AbsoluteValue.sum_le v.1 s f).trans (Finset.sum_le_sum h)

private theorem finite_place_product_bound (w : FinitePlace F) {d a p l : F} (ha : w (d * a) ≤ 1)
    (hp : w (d * p) ≤ 1) (hl : w l ≤ 1) : w (d ^ 2 * (a * p * l)) ≤ 1 := by
  rw [show d ^ 2 * (a * p * l) = d * a * (d * p) * l by ring, map_mul, map_mul]
  exact mul_le_one₀ (mul_le_one₀ ha (apply_nonneg w _) hp) (apply_nonneg w _) hl

end valuation_transfer_main

theorem finite_place_height_bound_place_height_bound (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ extended_finite_set ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ coefficient_finite_set ω lam, ∀ w : FinitePlace F, w ((R : F) * ring_hom_of_val z hk c) ≤ 1)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : main_identity_prop Φ lam q u₀ J) (h_coeff_bounded : q ∈ z.A)
    (comap_eq_p : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * z.val q) ≤ w (z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (perturbed_ratio ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have h_cross_block : w (z.val (ξ o)) = 1 := by rw [Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1, valuation_preserves_one_algebraic_independence_derivations_2, map_one]
  obtain ⟨b, hb, h_max_with_property⟩ := exists_max_with_property (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have one_le_w_val : 1 ≤ w (z.val (ξ b)) := h_cross_block.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at one_le_w_val; linarith
  have tail_in_ball : ξ b ≠ 0 := fun h => hzb (by rw [h, valuation_zero_maps_zero])
  have hx : ∀ l, w (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, h_degree_bound_21⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [h_degree_bound_21]
    exact decide_eq_false fun h => h.1 hl
  have tuple_product_eq : ∀ l, w (z.val (perturbed_ratio ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (perturbed_ratio ξ b β l)) = 1) := by
    intro l
    rw [val_formula z hG hzb β l]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1
    · rw [show β l = true by rw [h_degree_bound_21]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l) / z.val (ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l) / z.val (ξ b)) (-(z.val (ξ l) / z.val (ξ b)))
      rw [show 1 + z.val (ξ l) / z.val (ξ b) + -(z.val (ξ l) / z.val (ξ b)) = 1 by ring, map_one,
        map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [h_degree_bound_21]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  have h_choose_r : w (R : F) ≤ 1 := number_theoretic_property_implies_schwarz_lemma.finite_place_integral_bounded w
    (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
  have group_convolution_form : ∀ j l, w ((R : F) ^ 2 * z.val (coeff_bi_deg ω lam ξ b β j l)) ≤ 1 := by
    intro j l
    rw [val_expansion_height_and_valuation_bounds z hG hk hzb β j l, Finset.mul_sum]
    refine number_theoretic_property_implies_schwarz_lemma.finite_place_sum_le_bound w _ _ zero_le_one fun a _ => ?_
    refine finite_place_product_bound w (hR _ (lam_in_set_C ω lam j a) w)
      (finite_place_eval_bound w _ _ _ _ (fun m hm => hR _ (coeff_b_i_l_in_A ω lam hm) w) hx) ?_
    split_ifs
    · exact (map_one w).le
    · exact (tuple_product_eq l).1
  have height_bound_bilinear : ∀ i t, w ((R : F) ^ 2 * z.val (matrix_entry_family ω lam ξ b β i t)) ≤ 1 := by
    intro i t
    rcases trichotomy_height_and_valuation_bounds ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [valuation_preserves_one_algebraic_independence_derivations_2, mul_one, map_pow]
      exact pow_le_one₀ (apply_nonneg w _) h_choose_r
    · rw [valuation_zero_maps_zero, mul_zero, map_zero]
      exact zero_le_one
    · exact group_convolution_form j l
  have exp_nilpotent_intertiner := val_q_sum_formula Φ z hq tail_in_ball hβ (in_ring_A z hG b β) (comap_eq_p b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (matrix_entry_family ω lam ξ b β (J m) (τ m))) ≤ 1 := by
    intro _ τ
    have hsplit : (R : F) ^ (2 * Φ.n) * ∏ m, z.val (matrix_entry_family ω lam ξ b β (J m) (τ m)) =
        ∏ m, ((R : F) ^ 2 * z.val (matrix_entry_family ω lam ξ b β (J m) (τ m))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [hsplit, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg w _) fun m _ => height_bound_bilinear _ _
  have hf : ∀ _ : Unit, (R : F) ^ (2 * Φ.n) * z.val q = ∑ τ : Fin Φ.n → Fin (r + 2),
      ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (matrix_entry_family ω lam ξ b β (J m) (τ m))) *
        z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m))) := by
    intro _
    rw [exp_nilpotent_intertiner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  obtain ⟨τ, hτ⟩ := number_theoretic_property_implies_schwarz_lemma.finite_place_linear_combination_bound_finite_place_valuation_subrings_and_evaluation_bounds (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) w
    (fun _ => (R : F) ^ (2 * Φ.n) * z.val q)
    (fun _ τ => (R : F) ^ (2 * Φ.n) * ∏ m, z.val (matrix_entry_family ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)))) ha hf
  exact ⟨b, β, τ, hτ (), fun l hl o' ho' => h_max_with_property (fun h0 => hl ((tuple_product_eq l).2 (by simp [h0]))) o' ho'⟩

theorem infinite_place_height_bound_place_height_bound (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ extended_finite_set ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ coefficient_finite_set ω lam, ∀ v : InfinitePlace F, v (ring_hom_of_val z hk c) ≤ R)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : main_identity_prop Φ lam q u₀ J) (h_coeff_bounded : q ∈ z.A)
    (comap_eq_p : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      v (z.val q) ≤ (((r : ℝ) + 2) * bounding_constant_embedding_height_iteration ω R) ^ Φ.n *
        v (z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)))) := by
  classical
  have h_cross_block : v (z.val (ξ o)) = 1 := by rw [Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1, valuation_preserves_one_algebraic_independence_derivations_2, map_one]
  obtain ⟨b, hb, -⟩ := exists_max_with_property (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have one_le_w_val : 1 ≤ v (z.val (ξ b)) := h_cross_block.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at one_le_w_val; linarith
  have tail_in_ball : ξ b ≠ 0 := fun h => hzb (by rw [h, valuation_zero_maps_zero])
  have hx : ∀ l, v (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false with h_degree_bound_21
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  set S : ℝ := ∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have group_convolution_form : ∀ j l, v (z.val (coeff_bi_deg ω lam ξ b β j l)) ≤ bounding_constant_embedding_height_iteration ω R := by
    intro j l
    have log_height_bound : ∀ a, v (ring_hom_of_val z hk (lam j a) *
        eval₂ (ring_hom_of_val z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
          (if l ∈ ω.Λ b then 1 else z.val (perturbed_ratio ξ b β l))) ≤ (R : ℝ) * (S * R) := by
      intro a
      rw [map_mul, map_mul]
      have hA : v (ring_hom_of_val z hk (lam j a)) ≤ R := hR _ (lam_in_set_C ω lam j a) v
      have hP : v (eval₂ (ring_hom_of_val z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) ≤ S * R := by
        refine (infinite_place_eval_bound v _ _ _ hx).trans ?_
        refine (Finset.sum_le_sum fun m hm => hR _ (coeff_b_i_l_in_A ω lam hm) v).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ r_nonneg
        exact Finset.single_le_sum (f := fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
          ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (a, b, l))
      have hL : v (if l ∈ ω.Λ b then 1 else z.val (perturbed_ratio ξ b β l)) ≤ 1 := by
        split_ifs
        · exact (map_one v).le
        · rw [val_formula z hG hzb β l]
          exact hx l
      calc v (ring_hom_of_val z hk (lam j a)) *
            v (eval₂ (ring_hom_of_val z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) *
            v (if l ∈ ω.Λ b then 1 else z.val (perturbed_ratio ξ b β l)) ≤ (R : ℝ) * (S * R) * 1 :=
          mul_le_mul (mul_le_mul hA hP (apply_nonneg v _) r_nonneg) hL (apply_nonneg v _)
            (mul_nonneg r_nonneg (mul_nonneg hS0 r_nonneg))
        _ = (R : ℝ) * (S * R) := mul_one _
    rw [val_expansion_height_and_valuation_bounds z hG hk hzb β j l]
    refine (infinite_place_sum_bound_height_and_valuation_bounds v Finset.univ _ (fun _ => (R : ℝ) * (S * R)) fun a _ => log_height_bound a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : 0 ≤ (ω.g : ℝ) * S * (R : ℝ) ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) (sq_nonneg _)
    have h1 : (ω.g : ℝ) * ((R : ℝ) * (S * R)) = ω.g * S * (R : ℝ) ^ 2 := by ring
    unfold bounding_constant_embedding_height_iteration
    push_cast
    rw [h1, ← hS]
    linarith
  have h1B : 1 ≤ bounding_constant_embedding_height_iteration ω R := by
    unfold bounding_constant_embedding_height_iteration
    push_cast
    rw [← hS]
    have : 0 ≤ 2 * (ω.g : ℝ) * S * (R : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hS0) (sq_nonneg _)
    linarith
  have height_bound_bilinear : ∀ i t, v (z.val (matrix_entry_family ω lam ξ b β i t)) ≤ bounding_constant_embedding_height_iteration ω R := by
    intro i t
    rcases trichotomy_height_and_valuation_bounds ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [valuation_preserves_one_algebraic_independence_derivations_2, map_one]
      exact h1B
    · rw [valuation_zero_maps_zero, map_zero]
      linarith
    · exact group_convolution_form j l
  have exp_nilpotent_intertiner := val_q_sum_formula Φ z hq tail_in_ball hβ (in_ring_A z hG b β) (comap_eq_p b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      v (∏ m, z.val (matrix_entry_family ω lam ξ b β (J m) (τ m))) ≤ bounding_constant_embedding_height_iteration ω R ^ Φ.n := by
    intro _ τ
    rw [map_prod]
    calc ∏ m, v (z.val (matrix_entry_family ω lam ξ b β (J m) (τ m))) ≤ ∏ _m : Fin Φ.n, bounding_constant_embedding_height_iteration ω R :=
          Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => height_bound_bilinear _ _
      _ = bounding_constant_embedding_height_iteration ω R ^ Φ.n := by simp
  obtain ⟨τ, hτ⟩ := number_theoretic_property_implies_schwarz_lemma.infinite_place_linear_combination_bound (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (matrix_entry_family ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)))) (bounding_constant_embedding_height_iteration ω R ^ Φ.n) ha
    (fun _ => exp_nilpotent_intertiner)
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, mul_pow]

end valuation_height_bounds_4.derivation_height_main.height_and_valuation_bounds
