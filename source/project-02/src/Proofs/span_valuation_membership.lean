import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

namespace span_membership_valuation_bounds

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem additive_homomorphism_preserves_span {A B : Set F} (f : F → F) (bound_add_diophantine_approximation_bounds_7 : ∀ a a', f (a + a') = f a + f a')
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : Ω) a, f (c • a) = c • f a) (hf : ∀ a ∈ A, f a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) B) {a : F}
    (h : a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A) : f a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) B :=
  linear_map_preserves_span_localization_main_results (b := b) { toFun := f, map_add' := bound_add_diophantine_approximation_bounds_7, map_smul' := aeval_scaling_homogeneous_norm_and_integral_dependence } hf h

theorem derivation_commutator_span (D : Derivation Ω F F) {ι ι' : Type} (e : ι → F) (e' : ι' → F) (T : Set F)
    (hT : ∀ i i' l, (e i * D (e i') - e i' * D (e i)) * e' l ∈ T) {x y z : F}
    (hx : x ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (.range e)) (hy : y ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (.range e))
    (hz : z ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (.range e')) : (x * D y - y * D x) * z ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) T := by
  refine additive_homomorphism_preserves_span (fun x => (x * D y - y * D x) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hx
  rintro _ ⟨i, rfl⟩
  refine additive_homomorphism_preserves_span (fun y => (e i * D y - y * D (e i)) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hy
  rintro _ ⟨i', rfl⟩
  refine additive_homomorphism_preserves_span (fun z => (e i * D (e i') - e i' * D (e i)) * z)
    (fun a a' => mul_add _ a a') (fun c a => mul_smul_comm c _ a) ?_ hz
  rintro _ ⟨l, rfl⟩
  exact element_in_span_localization_main_results (hT i i' l)

theorem product_in_squared_level {ι : Type} (c : F) (e : ι → F) (T : Set F) (hT : ∀ l, c * e l ∈ T) {y : F}
    (hy : y ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (.range e)) : c * y ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) T := by
  refine additive_homomorphism_preserves_span (fun y => c * y) (fun a a' => mul_add c a a')
    (fun t a => mul_smul_comm t c a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact element_in_span_localization_main_results (hT l)

theorem scalar_closure_of_R {ι : Type} (q : Ω) (e : ι → F) (T : Set F) (hT : ∀ l, q • e l ∈ T) {y : F}
    (hy : y ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) (.range e)) : q • y ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) T := by
  refine additive_homomorphism_preserves_span (fun y => q • y) (fun a a' => smul_add q a a')
    (fun t a => smul_comm q t a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact element_in_span_localization_main_results (hT l)

theorem entry_le_one {x y : Ω} (hx : b x ≤ 1) (hy : b y ≤ 1) : b (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem two_pow_q_le_C {x : Ω} (hx : b x ≤ 1) (n : ℕ) : b (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' hx n

end span_membership_valuation_bounds

open span_membership_valuation_bounds in
theorem local_ring_instance : span_membership_valuation_bounds := by
  intro Ω F _ _ _ X b g ν G q q' κ μ φ hκ hμ hq hG H_product_rule hφ h_intro_28
  have h2 := hG 2 (by simp)
  have h7 := hG 7 (by simp)
  have apply_bound_lemma := hG 17 (by simp)
  have t_pow_bound := hG 30 (by simp)
  have h32 := hG 32 (by simp)
  have h_nu_bound : b (κ ^ 3) ≤ 1 := two_pow_q_le_C hκ 3
  unfold special_element_set_scheme_height_bounds_2
  refine ⟨?_, fun j => ?_⟩
  · have e : (μ * κ ^ 4) • φ = (μ * κ ^ 3) • (κ • φ) := by rw [smul_smul]; ring_nf
    rw [e]
    exact negative_part_smul (entry_le_one hμ h_nu_bound) (h2.2 φ hφ)
  · have e : (μ * κ ^ 4) • φ * G 30 j = κ ^ 3 • (μ • (φ * (κ • G 30 j))) := by
      simp only [Algebra.smul_def, map_mul, map_pow]; ring
    have H := h_intro_28 _ (t_pow_bound.1 j)
    change (μ * κ ^ 4) • φ * G 30 j ∈ _
    rw [e]
    refine additive_homomorphism_preserves_span (fun x => κ ^ 3 • x) (fun a a' => smul_add _ a a') (fun t a => smul_comm _ t a) ?_ H
    rintro _ (⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, h, hh, rfl⟩ | ⟨_, ⟨i, rfl⟩, h, hh, rfl⟩)
    · have e' : κ ^ 3 • ((a₁ * X.D a₂ - a₂ * X.D a₁) * h) =
          ((κ • a₁) * X.D (κ • a₂) - (κ • a₂) * X.D (κ • a₁)) * (κ • h) := by
        simp only [Derivation.map_smul]; simp only [Algebra.smul_def, map_pow]; ring
      simp only [e']
      exact derivation_commutator_span X.D (G 7) (G 17) _ (fun i i' l => Or.inl (Or.inl ⟨i, i', l, rfl⟩))
        (h7.2 _ ha₁) (h7.2 _ ha₂) (apply_bound_lemma.2 _ hh)
    · by_cases hi : ν ≤ (i : ℕ)
      · have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else q' * κ) • G 2 i * h) =
            κ ^ 3 • (G 2 i * (κ • h)) := by
          simp only [hi, ↓reduceIte, Algebra.smul_def]; ring
        simp only [e']
        exact negative_part_smul h_nu_bound (product_in_squared_level (G 2 i) (G 30) _
          (fun l => Or.inl (Or.inr ⟨i, l, hi, rfl⟩)) (t_pow_bound.2 _ hh))
      · by_cases zero_character_bounded_denominator : q = 0
        · have hq' : q' = 0 := by
            rw [zero_character_bounded_denominator, map_zero] at hq
            exact (Valuation.zero_iff b).mp (le_antisymm hq zero_le)
          simp only [hi, ↓reduceIte, hq', zero_mul, zero_smul, smul_zero]
          exact zero_in_span
        · obtain ⟨t, ht, rfl⟩ : ∃ t, b t ≤ 1 ∧ q' = t * q := by
            refine ⟨q' / q, ?_, (div_mul_cancel₀ q' zero_character_bounded_denominator).symm⟩
            rw [map_div₀]
            exact div_le_one_of_le₀ hq zero_le
          have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else t * q * κ) • G 2 i * h) =
              (t * κ ^ 2) • (q • (κ • ((κ • G 2 i) * h))) := by
            simp only [hi, ↓reduceIte, Algebra.smul_def, map_mul, map_pow]; ring
          simp only [e']
          have hp : (κ • G 2 i) * h ∈ bounded_degree_set X b 32 := H_product_rule ⟨_, h2.1 i, h, hh, rfl⟩
          exact negative_part_smul (entry_le_one ht (two_pow_q_le_C hκ 2)) (scalar_closure_of_R q (G 32) _
            (fun l => Or.inr ⟨l, rfl⟩) (h32.2 _ hp))

end bounded_height_framework.scheme_height_bounds.Loc
