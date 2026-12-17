module
public import Proofs.jacobian_recursive_id
public import Proofs.valuation_ring_homomorphism_7
public import Proofs.finite_place_valuation_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
open NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding height_and_valuation_bounds

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def max_one_abs_val_prod {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) : ℝ :=
  ∏ j, max 1 (w (c j))

theorem max_one_abs_val_prod_ge_one {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    1 ≤ max_one_abs_val_prod w c :=
  calc (1 : ℝ) = ∏ _j : γ, (1 : ℝ) := by simp
    _ ≤ max_one_abs_val_prod w c := by
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => le_max_left _ _

section Helpers

private theorem exists_max_with_property (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, corollary_Q, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' corollary_Q).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

private theorem aeval_composition_sum_elim_iterated_approximation_valuations {γ : Type} {c : γ → k} (x : Fin (r + 1) → K)
    (p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) p) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem valuation_ring_aeval_property {F : Type} [Field F] (z : pointed_stalk_hom K F) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (p : MvPolynomial σ ℤ) : aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun i => z.val (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : ℤ) : K) ∈ z.A := intCast_mem z.A a
    simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    refine ⟨ha, ?_⟩
    rw [valuation_agrees_with_phi z ha]
    have h : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [h, map_intCast]
  | add p q hp hq =>
    rw [map_add, map_add, val_additive_on_A_height_and_valuation_bounds z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, valuation_preserves_multiplication_algebraic_independence_derivations_2 z hp.1 (hx i), hp.2]
    exact ⟨mul_mem hp.1 (hx i), rfl⟩

private theorem abs_val_monomial_bound_valuation_aeval_commutes {F γ σ : Type} [Field F] [Fintype γ] [Fintype σ] (w : AbsoluteValue F ℝ)
    (y : γ ⊕ σ → F) (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (d : γ ⊕ σ →₀ ℕ)
    (hd : (d.sum fun _ e => e) ≤ g) :
    w (∏ i, y i ^ d i) ≤ max_one_abs_val_prod w (fun j => y (Sum.inl j)) ^ g := by
  have hdi : ∀ i, d i ≤ g := fun i => by
    by_cases hi : d i = 0
    · rw [hi]
      exact Nat.zero_le _
    · exact (Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)).trans hd
  let M : γ ⊕ σ → ℝ := Sum.elim (fun j => max 1 (w (y (Sum.inl j)))) fun _ => 1
  have hM1 : ∀ i, 1 ≤ M i := by
    rintro (j | l)
    · exact le_max_left _ _
    · exact le_rfl
  have is_step_fn : ∀ i, w (y i) ≤ M i := by
    rintro (j | l)
    · exact le_max_right _ _
    · exact hy l
  have H_product_rule : ∏ i, M i = max_one_abs_val_prod w (fun j => y (Sum.inl j)) := by
    rw [Fintype.prod_sum_type]
    simp [M, max_one_abs_val_prod]
  rw [map_prod, ← H_product_rule, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow]
  exact (pow_le_pow_left₀ (apply_nonneg w _) (is_step_fn i) _).trans (pow_le_pow_right₀ (hM1 i) (hdi i))

variable {F : Type} [Field F] [NumberField F]

private theorem finite_place_poly_eval_bound {γ σ : Type} [Fintype γ] [Fintype σ] (w : FinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : bounded_height_number_field_structure g p) :
    w (aeval y p) ≤ max_one_abs_val_prod w.1 (fun j => y (Sum.inl j)) ^ g := by
  rw [aeval_def, eval₂_eq']
  refine number_theoretic_property_implies_schwarz_lemma.finite_place_sum_le_bound w _ _
    (pow_nonneg (zero_le_one.trans (max_one_abs_val_prod_ge_one _ _)) _) fun d hd => ?_
  rw [map_mul]
  have hc : w (algebraMap ℤ F (p.coeff d)) ≤ 1 :=
    number_theoretic_property_implies_schwarz_lemma.finite_place_integral_bounded w isIntegral_algebraMap
  calc w (algebraMap ℤ F (p.coeff d)) * w (∏ i, y i ^ d i)
        ≤ 1 * max_one_abs_val_prod w.1 (fun j => y (Sum.inl j)) ^ g :=
      mul_le_mul hc (abs_val_monomial_bound_valuation_aeval_commutes w.1 y hy d ((le_totalDegree hd).trans hp.1)) (apply_nonneg w _) zero_le_one
    _ = max_one_abs_val_prod w.1 (fun j => y (Sum.inl j)) ^ g := one_mul _

private theorem infinite_place_aeval_bound {γ σ : Type} [Fintype γ] [Fintype σ] (v : InfinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, v (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : bounded_height_number_field_structure g p) :
    v (aeval y p) ≤ 2 ^ g * max_one_abs_val_prod v.1 (fun j => y (Sum.inl j)) ^ g := by
  have hν : 0 ≤ max_one_abs_val_prod v.1 (fun j => y (Sum.inl j)) ^ g :=
    pow_nonneg (zero_le_one.trans (max_one_abs_val_prod_ge_one _ _)) _
  rw [aeval_def, eval₂_eq']
  refine (AbsoluteValue.sum_le v.1 _ _).trans ?_
  calc ∑ d ∈ p.support, v.1 (algebraMap ℤ F (p.coeff d) * ∏ i, y i ^ d i)
        ≤ ∑ d ∈ p.support, ((p.coeff d).natAbs : ℝ) * max_one_abs_val_prod v.1 (fun j => y (Sum.inl j)) ^ g := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (abs_val_monomial_bound_valuation_aeval_commutes v.1 y hy d ((le_totalDegree hd).trans hp.1))
          (apply_nonneg _ _) (Nat.cast_nonneg _)
        change v (algebraMap ℤ F (p.coeff d)) = _
        rw [algebraMap_int_eq, eq_intCast, ← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast,
          Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ g * max_one_abs_val_prod v.1 (fun j => y (Sum.inl j)) ^ g := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2) hν

end Helpers

section Values

variable {F : Type} [Field F]

private theorem eval_c_formula {n : ℕ} (s : Fin n → Fin ω.g) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (j : Fin n) (l : Fin (r + 1)) :
    coeff_bi_deg ω (indicator_one s) ξ b β j l =
      aeval (fun i => ξ i / ξ b) (ω.c (s j) b l) * if l ∈ ω.Λ b then 1 else perturbed_ratio ξ b β l := by
  unfold coeff_bi_deg indicator_one
  rw [Finset.sum_eq_single (s j) (fun a _ ha => by simp [ha]) fun h => absurd (Finset.mem_univ _) h]
  simp

private theorem trichotomy_height_and_valuation_bounds {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (i : Fin (n + 1)) (t : Fin (r + 2)) :
    matrix_entry_family ω lam ξ b β i t = 1 ∨ matrix_entry_family ω lam ξ b β i t = 0 ∨
      ∃ j l, matrix_entry_family ω lam ξ b β i t = coeff_bi_deg ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [matrix_entry_family])
  · exact Or.inr (Or.inl (by simp [matrix_entry_family]))
  · exact Or.inr (Or.inl (by simp [matrix_entry_family]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [matrix_entry_family]⟩)

private theorem valuation_ring_membership_iterated_approximation_valuations (z : pointed_stalk_hom K F) {b : Fin (r + 1)} (r_le_a_prime : ∀ l, ξ l / ξ b ∈ z.A)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    perturbed_ratio ξ b β l ∈ z.A ∧
      z.val (perturbed_ratio ξ b β l) = bif β l then 1 + z.val (ξ l / ξ b) else z.val (ξ l / ξ b) := by
  unfold perturbed_ratio
  cases β l
  · exact ⟨r_le_a_prime l, rfl⟩
  · exact ⟨add_mem (one_mem _) (r_le_a_prime l), by rw [cond_true, cond_true, val_additive_on_A_height_and_valuation_bounds z (one_mem _) (r_le_a_prime l), valuation_preserves_one_algebraic_independence_derivations_2]⟩

private theorem aeval_c_in_valuation_ring {γ : Type} {c : γ → k} {g : ℕ} (hc : ∀ a b l, integer_lift_property g c (ω.c a b l))
    (z : pointed_stalk_hom K F) (hermitian_matrix_eq : ∀ j, algebraMap k K (c j) ∈ z.A) {b : Fin (r + 1)} (r_le_a_prime : ∀ l, ξ l / ξ b ∈ z.A)
    (a : Fin ω.g) (l : Fin (r + 1)) :
    ∃ p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, bounded_height_number_field_structure g p ∧ aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A ∧
      z.val (aeval (fun i => ξ i / ξ b) (ω.c a b l)) =
        aeval (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) p := by
  obtain ⟨p, hp, hpe⟩ := hc a b l
  have hx : ∀ i, Sum.elim (fun j => algebraMap k K (c j)) (fun i => ξ i / ξ b) i ∈ z.A := by
    rintro (j | i)
    exacts [hermitian_matrix_eq j, r_le_a_prime i]
  obtain ⟨h1, h2⟩ := valuation_ring_aeval_property z _ hx p
  rw [← hpe, aeval_composition_sum_elim_iterated_approximation_valuations]
  refine ⟨p, hp, h1, h2.trans ?_⟩
  congr 2
  funext i
  cases i <;> rfl

private theorem val_q_sum_formula (Φ : ω.good_basis_structure_derivation_height_main o ξ) {lam : Fin Φ.n → Fin ω.g → k} (z : pointed_stalk_hom K F) {q : K}
    {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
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

private theorem finite_place_linear_combination_bound_iterated_approximation_valuations {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ : Type}
    [Fintype Θ] [Nonempty Θ] {f : F} (a L : Θ → F) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ θ, w (a θ) ≤ B)
    (hf : f = ∑ θ, a θ * L θ) : ∃ θ, w f ≤ B * w (L θ) := by
  obtain ⟨lattice_height_bound_2, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨lattice_height_bound_2, ?_⟩
  rw [hf]
  refine number_theoretic_property_implies_schwarz_lemma.finite_place_sum_le_bound w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

end Values

theorem finite_place_height_bound_place_height_bound (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, integer_lift_property g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (hermitian_matrix_eq : ∀ j, algebraMap k K (c j) ∈ z.A)
    (h_in_or_inv : ∀ l, ξ l ∈ z.A) (r_le_a_prime : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : main_identity_prop Φ (indicator_one s) q u₀ J) (h_coeff_bounded : q ∈ z.A)
    (comap_eq_p : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      w (z.val q) ≤ max_one_abs_val_prod w.1 (fun j => z.val (algebraMap k K (c j))) ^ (g * Φ.n) *
        w (z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (perturbed_ratio ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have h_cross_block : w (z.val (ξ o)) = 1 := by rw [Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1, valuation_preserves_one_algebraic_independence_derivations_2, map_one]
  obtain ⟨b, hb, h_max_with_property⟩ := exists_max_with_property (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have one_le_w_val : 1 ≤ w (z.val (ξ b)) := h_cross_block.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at one_le_w_val; linarith
  have tail_in_ball : ξ b ≠ 0 := fun h => hzb (by rw [h, valuation_zero_maps_zero])
  have computable_bound_existence_established : ∀ l, ξ l / ξ b ∈ z.A := fun l => r_le_a_prime b l tail_in_ball
  have hx : ∀ l, w (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [valuation_map_respects_division z (h_in_or_inv l) (h_in_or_inv b) (computable_bound_existence_established l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, h_degree_bound_21⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [h_degree_bound_21]
    exact decide_eq_false fun h => h.1 hl
  have tuple_product_eq : ∀ l, w (z.val (perturbed_ratio ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (perturbed_ratio ξ b β l)) = 1) := by
    intro l
    rw [(valuation_ring_membership_iterated_approximation_valuations z computable_bound_existence_established β l).2]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1
    · rw [show β l = true by rw [h_degree_bound_21]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l / ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l / ξ b)) (-z.val (ξ l / ξ b))
      rw [show 1 + z.val (ξ l / ξ b) + -z.val (ξ l / ξ b) = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [h_degree_bound_21]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  set ν := max_one_abs_val_prod w.1 (fun j => z.val (algebraMap k K (c j)))
  have h_one_le_nu : 1 ≤ ν ^ g := one_le_pow₀ (max_one_abs_val_prod_ge_one _ _)
  have group_convolution_form : ∀ j l, coeff_bi_deg ω (indicator_one s) ξ b β j l ∈ z.A ∧
      w (z.val (coeff_bi_deg ω (indicator_one s) ξ b β j l)) ≤ ν ^ g := by
    intro j l
    obtain ⟨p, hp, shift_span_pair_third, h_matrix_identity⟩ := aeval_c_in_valuation_ring hc z hermitian_matrix_eq computable_bound_existence_established (s j) l
    have h_witness_49 : (if l ∈ ω.Λ b then (1 : K) else perturbed_ratio ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (valuation_ring_membership_iterated_approximation_valuations z computable_bound_existence_established β l).1]
    have hL : w (z.val (if l ∈ ω.Λ b then (1 : K) else perturbed_ratio ξ b β l)) ≤ 1 := by
      split_ifs
      exacts [by rw [valuation_preserves_one_algebraic_independence_derivations_2, map_one], (tuple_product_eq l).1]
    rw [eval_c_formula]
    refine ⟨mul_mem shift_span_pair_third h_witness_49, ?_⟩
    rw [valuation_preserves_multiplication_algebraic_independence_derivations_2 z shift_span_pair_third h_witness_49, map_mul, h_matrix_identity]
    have hP := finite_place_poly_eval_bound w (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b))
      hx p hp
    calc _ ≤ ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg w _) (zero_le_one.trans h_one_le_nu)
      _ = ν ^ g := mul_one _
  have height_bound_bilinear : ∀ i t, matrix_entry_family ω (indicator_one s) ξ b β i t ∈ z.A ∧
      w (z.val (matrix_entry_family ω (indicator_one s) ξ b β i t)) ≤ ν ^ g := by
    intro i t
    rcases trichotomy_height_and_valuation_bounds (ξ := ξ) (indicator_one s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [valuation_preserves_one_algebraic_independence_derivations_2, map_one]; exact h_one_le_nu⟩
    · exact ⟨zero_mem _, by rw [valuation_zero_maps_zero, map_zero]; exact zero_le_one.trans h_one_le_nu⟩
    · exact group_convolution_form j l
  have exp_nilpotent_intertiner := val_q_sum_formula Φ z hq tail_in_ball hβ (fun i t => (height_bound_bilinear i t).1) fun τ => comap_eq_p b β τ tail_in_ball
  have h_nonneg_6 : 0 ≤ ν := zero_le_one.trans (max_one_abs_val_prod_ge_one _ _)
  obtain ⟨τ, hτ⟩ := finite_place_linear_combination_bound_iterated_approximation_valuations w (fun τ : Fin Φ.n → Fin (r + 2) =>
      ∏ m, z.val (matrix_entry_family ω (indicator_one s) ξ b β (J m) (τ m)))
    (fun τ => z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)))) (B := ν ^ (g * Φ.n))
    (pow_nonneg h_nonneg_6 _) (fun τ => by
      rw [map_prod, pow_mul]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg w _) fun m _ => (height_bound_bilinear _ _).2).trans (le_of_eq ?_)
      simp) exp_nilpotent_intertiner
  exact ⟨b, β, τ, tail_in_ball, hτ, fun l hl o' ho' => h_max_with_property (fun h0 => hl ((tuple_product_eq l).2 (by simp [h0]))) o' ho'⟩

theorem infinite_place_height_bound_place_height_bound (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, integer_lift_property g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (hermitian_matrix_eq : ∀ j, algebraMap k K (c j) ∈ z.A)
    (h_in_or_inv : ∀ l, ξ l ∈ z.A) (r_le_a_prime : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : main_identity_prop Φ (indicator_one s) q u₀ J) (h_coeff_bounded : q ∈ z.A)
    (comap_eq_p : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * max_one_abs_val_prod v.1 (fun j => z.val (algebraMap k K (c j))) ^ g) ^ Φ.n *
        v (z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)))) := by
  classical
  have h_cross_block : v (z.val (ξ o)) = 1 := by rw [Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1, valuation_preserves_one_algebraic_independence_derivations_2, map_one]
  obtain ⟨b, hb, -⟩ := exists_max_with_property (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have one_le_w_val : 1 ≤ v (z.val (ξ b)) := h_cross_block.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at one_le_w_val; linarith
  have tail_in_ball : ξ b ≠ 0 := fun h => hzb (by rw [h, valuation_zero_maps_zero])
  have computable_bound_existence_established : ∀ l, ξ l / ξ b ∈ z.A := fun l => r_le_a_prime b l tail_in_ball
  have hx : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [valuation_map_respects_division z (h_in_or_inv l) (h_in_or_inv b) (computable_bound_existence_established l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  set ν := max_one_abs_val_prod v.1 (fun j => z.val (algebraMap k K (c j)))
  have h_one_le_nu : 1 ≤ 2 ^ g * ν ^ g := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_pow₀ (max_one_abs_val_prod_ge_one _ _))
  have group_convolution_form : ∀ j l, coeff_bi_deg ω (indicator_one s) ξ b β j l ∈ z.A ∧
      v (z.val (coeff_bi_deg ω (indicator_one s) ξ b β j l)) ≤ 2 ^ g * ν ^ g := by
    intro j l
    obtain ⟨p, hp, shift_span_pair_third, h_matrix_identity⟩ := aeval_c_in_valuation_ring hc z hermitian_matrix_eq computable_bound_existence_established (s j) l
    have h_witness_49 : (if l ∈ ω.Λ b then (1 : K) else perturbed_ratio ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (valuation_ring_membership_iterated_approximation_valuations z computable_bound_existence_established β l).1]
    have hL : v (z.val (if l ∈ ω.Λ b then (1 : K) else perturbed_ratio ξ b β l)) ≤ 1 := by
      split_ifs
      · rw [valuation_preserves_one_algebraic_independence_derivations_2, map_one]
      · rw [(valuation_ring_membership_iterated_approximation_valuations z computable_bound_existence_established β l).2]
        exact hx l
    rw [eval_c_formula]
    refine ⟨mul_mem shift_span_pair_third h_witness_49, ?_⟩
    rw [valuation_preserves_multiplication_algebraic_independence_derivations_2 z shift_span_pair_third h_witness_49, map_mul, h_matrix_identity]
    have hP := infinite_place_aeval_bound v
      (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) hx p hp
    calc _ ≤ 2 ^ g * ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg v _) (zero_le_one.trans h_one_le_nu)
      _ = 2 ^ g * ν ^ g := mul_one _
  have height_bound_bilinear : ∀ i t, matrix_entry_family ω (indicator_one s) ξ b β i t ∈ z.A ∧
      v (z.val (matrix_entry_family ω (indicator_one s) ξ b β i t)) ≤ 2 ^ g * ν ^ g := by
    intro i t
    rcases trichotomy_height_and_valuation_bounds (ξ := ξ) (indicator_one s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [valuation_preserves_one_algebraic_independence_derivations_2, map_one]; exact h_one_le_nu⟩
    · exact ⟨zero_mem _, by rw [valuation_zero_maps_zero, map_zero]; exact zero_le_one.trans h_one_le_nu⟩
    · exact group_convolution_form j l
  have exp_nilpotent_intertiner := val_q_sum_formula Φ z hq tail_in_ball hβ (fun i t => (height_bound_bilinear i t).1) fun τ => comap_eq_p b β τ tail_in_ball
  obtain ⟨τ, hτ⟩ := number_theoretic_property_implies_schwarz_lemma.infinite_place_linear_combination_bound (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (matrix_entry_family ω (indicator_one s) ξ b β (J m) (τ m)))
    (fun τ => z.val (jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m)))) ((2 ^ g * ν ^ g) ^ Φ.n)
    (fun _ τ => by
      rw [map_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => (height_bound_bilinear _ _).2).trans (le_of_eq ?_)
      simp) fun _ => exp_nilpotent_intertiner
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, tail_in_ball, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, ← mul_pow, ← mul_assoc]

end valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
