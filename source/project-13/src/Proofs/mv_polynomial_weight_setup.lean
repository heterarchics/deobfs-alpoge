import Proofs.schmidt_cscheme_reduction

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system

abbrev triple_sum_type (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev pair_sum_type (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def triple_sum_elim (z : ι → R) (U V : Fin s → R) : triple_sum_type ι s → R := Sum.elim z (Sum.elim U V)

def mv_polynomial_substitution_map (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : pair_sum_type κ s →
    MvPolynomial (triple_sum_type ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def variable_index_map_filtration_height_bounds (u : ℕ → ι) (s : ℕ) : ℕ → triple_sum_type ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def weight_function_triple (τ : ι → ℝ) : triple_sum_type ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def degree_bound_sq_filtration_height_bounds (k : ℕ) : ℕ := 8 * k ^ 2

def number_field_height_bound_filtration_height_bounds (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)

def bounded_by_height {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, number_field_height_bound_filtration_height_bounds F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * number_field_height_bound_filtration_height_bounds F * c

def free_algebra_rename_map (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    computable_with_exp_bound K (fun _ : ι => n) →ₐ[K] computable_with_exp_bound K (fun _ : ι' => n) :=
  rename fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule (fun _ : ι' => n))

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system

def fractional_ideal_element_existence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F)
      (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, number_field_height_bound_filtration_height_bounds F * N w ≤ w u ∧ w u ≤ 3 * number_field_height_bound_filtration_height_bounds F * N w

def exists_nonzero_product_with_log_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ bounded_by_height (u * v) (Real.exp (normalized_norm u))

def house_and_log_bound_property : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ number_field_height_bound_filtration_height_bounds F * c →
      bounded_by_height x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * number_field_height_bound_filtration_height_bounds F * c ∧
    Real.log (number_field_height_bound_filtration_height_bounds F * c) ≤ normalized_norm x ∧ normalized_norm x ≤ Real.log (3 * number_field_height_bound_filtration_height_bounds F * c)

def factorization_with_height_control : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ normalized_norm u ≤ normalized_norm U ∧
    log_house U ≤ log_house u + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧ log_house V ≤ log_house u + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧
    log_house M ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ∧ normalized_norm M ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2)

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def null_space_monotonicity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : computable_with_exp_bound K (fun _ : ν => n) →ₐ[K] computable_with_exp_bound K (fun _ : ν' => n)) (r : tree_lift_data p κ (computable_with_exp_bound K fun _ : ν => n))
    (r' : tree_lift_data p κ' (computable_with_exp_bound K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → computable_with_exp_bound K fun _ : ν => n) (U' : ℕ → φ → computable_with_exp_bound K fun _ : ν' => n),
    (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν' => n) K 1 k' ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν' => n) K τ' (γ' j)) →
    (evaluation_submodule_bounded_height_framework p K n k r).map ψ.toLinearMap ≤ evaluation_submodule_bounded_height_framework p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ evaluation_submodule_bounded_height_framework p K n k' r') * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def witt_vector_inequality_under_map_filtration_height_bounds_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
      (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ).map (free_algebra_rename_map K n f).toLinearMap ≤
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι' => n) K ω' (c * γ) ∧
    (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ).map (free_algebra_rename_map K n f).toLinearMap ≤
        weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι' => n) K ω' (c * γ)

def evaluation_compatibility_under_map_filtration_height_bounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S]
      (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : tree_lift_data p ι' S) (G : computable_with_exp_bound K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (free_algebra_rename_map K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def variable_map_preserves_X : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    free_algebra_rename_map K n f (map_stab p (fun _ : ι => n) K (X l)) = map_stab p (fun _ : ι' => n) K (X (f l))

def eval2_rename_witt_vector_compatibility_filtration_height_bounds_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (witt_vector_over_Zp p)),
    eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι' => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (rename f P) =
      WittVector.map (free_algebra_rename_map (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n f).toRingHom
        (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) P)

def witt_vector_eval_commute : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι')
      (e : κ → κ')
    (r : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => n)) (r' : tree_lift_data p κ' (computable_with_exp_bound K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (free_algebra_rename_map K n f).toRingHom (r i)) →
    (evaluation_submodule_bounded_height_framework p K n k r).map (free_algebra_rename_map K n f).toLinearMap ≤ evaluation_submodule_bounded_height_framework p K n k' r'

def witt_poly_ghost_components : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ)
      (r : tree_lift_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ν => n)) (i : κ)
    (m : witt_vector_over_Zp p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (C m * X a - X b * X c) →
    Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X a) ^ g} *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ≤
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X b) ^ g} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' r) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k'

def lifting_property_witt_polynomial_filtration_height_bounds_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → witt_vector_over_Zp p)
      (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → witt_vector_over_Zp p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    p_adic_vanishing_condition p n s k' (triple_sum_elim z U V) (mv_polynomial_substitution_map ρ u m) (variable_index_map_filtration_height_bounds u s) g (weight_function_triple τ)
        (fun j => γ j / 2) →
    p_adic_vanishing_condition p n s k z ρ u g τ γ

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system

def archimedean_bound_under_construction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * number_field_height_bound_filtration_height_bounds F) ≤ J / 4 →
    (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, log_house (U j) ≤ log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧
      log_house (V j) ≤ log_house (z (u j)) + Real.log (9 * number_field_height_bound_filtration_height_bounds F)) →
    ∀ l, log_house (triple_sum_elim z U V l) ≤ weight_function_triple τ l * (2 * J) ∧ weight_function_triple τ l ≤ 1 / 4

def auxiliary_polynomial_construction_filtration_height_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_3 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * log_house (m j) ≤ 2 * J) →
    ∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_3 (degree_bound_sq_filtration_height_bounds k) Q' (2 * J) (mv_polynomial_substitution_map ρ u m i) ∧ eval (triple_sum_elim z U V) (mv_polynomial_substitution_map ρ u m i) = 0

def combined_height_and_nonvanishing_property : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normalized_norm (z (u j)) / J)) →
    M ≠ 0 → normalized_norm M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      normalized_norm (z (u j)) ≤ normalized_norm (U j) ∧ normalized_norm (m j) ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2)) →
    (∀ j < s, g j ≤ degree_bound_sq_filtration_height_bounds k ∧
      (∀ φ : F →+* ℂ, house ((triple_sum_elim z U V (variable_index_map_filtration_height_bounds u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((triple_sum_elim z U V (variable_index_map_filtration_height_bounds u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (degree_bound_sq_filtration_height_bounds k : ℝ) ≤
          g j * (normalized_norm (triple_sum_elim z U V (variable_index_map_filtration_height_bounds u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ normalized_norm (M * ∏ j, m j) ≤ (degree_bound_sq_filtration_height_bounds k : ℝ) * (2 * J)

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant NumberField height_bound_monomial_system

namespace discriminant_norm_lemmas

lemma discriminant_number_field_positive (F : Type) [Field F] [NumberField F] : 0 < number_field_height_bound_filtration_height_bounds F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold number_field_height_bound_filtration_height_bounds
  positivity

lemma abs_norm_bounded_by_product {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (normalized_norm u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, normalized_norm, mul_div_cancel₀ _ hd.ne', negation_vector,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end discriminant_norm_lemmas

theorem fractional_ideal_product_log_bound : ∀ (_ : fractional_ideal_element_existence), exists_nonzero_product_with_log_bound := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F))
      (fun _ => Real.exp (normalized_norm u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _)
        (discriminant_norm_lemmas.abs_norm_bounded_by_product u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (discriminant_norm_lemmas.discriminant_number_field_positive F) (Real.exp_pos _)))

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open NumberField

private lemma house_bound_by_embeddings {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma norm_product_infinite_places {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma norm_bounds_from_height {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ)
    (hc : 1 ≤ number_field_height_bound_filtration_height_bounds F * c)
    (hx : bounded_by_height x c) :
    (number_field_height_bound_filtration_height_bounds F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * number_field_height_bound_filtration_height_bounds F * c) ^ Module.finrank ℚ F := by
  rw [norm_product_infinite_places, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem house_and_log_bound_from_predicate_filtration_height_bounds_3 : house_and_log_bound_property := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * number_field_height_bound_filtration_height_bounds F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * number_field_height_bound_filtration_height_bounds F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have h_coeff_bound : house (x : F) ≤ 3 * number_field_height_bound_filtration_height_bounds F * c := house_bound_by_embeddings _ hB hconj
  obtain ⟨hlo, hhi⟩ := norm_bounds_from_height x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have ring_equiv_mul_div_identity : bounded_height_framework.negation_vector (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [bounded_height_framework.negation_vector, max_eq_right hN1]
  refine ⟨fun φ => ?_, h_coeff_bound, ?_, ?_⟩
  · refine h_coeff_bound.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [bounded_height_framework.algebraic_number_theory_minkowski.normalized_norm, ring_equiv_mul_div_identity, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [bounded_height_framework.algebraic_number_theory_minkowski.normalized_norm, ring_equiv_mul_div_identity, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open NumberField Module
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

namespace geometric_height_bound_statements

theorem log_discriminant_number_field_identity (F : Type) [Field F] [NumberField F] :
    Real.log (number_field_height_bound_filtration_height_bounds F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold number_field_height_bound_filtration_height_bounds
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem discriminant_number_field_positive (F : Type) [Field F] [NumberField F] : 0 < number_field_height_bound_filtration_height_bounds F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold number_field_height_bound_filtration_height_bounds
  positivity

end geometric_height_bound_statements

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem null_space_monotonicity_under_isomorphism : null_space_monotonicity := by
  intro p _ K _ ν ν' κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup, Submodule.sup_mul,
          Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply]
        have hA := hU j hjs f
        have hS : Submodule.span K {U' j f} ⊔ evaluation_submodule_bounded_height_framework p K n k' r' ≤
            Submodule.span K {U' j f} ⊔ evaluation_submodule_bounded_height_framework p K n k' r' ⊔ null p K n k' r' τ' γ' U' j :=
                le_sup_left
        exact hA.trans (mul_le_mul' hS le_rfl)
      · exact (mul_le_mul' h0 hD).trans (mul_le_mul' (le_sup_right.trans le_sup_left) le_rfl)
      · exact (mul_le_mul' ih' hD).trans (mul_le_mul' le_sup_right le_rfl)
  exact key s le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem evaluation_index_map_compatibility_filtration_height_bounds_2 : evaluation_compatibility_under_map_filtration_height_bounds := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5.filtration_height_bounds

end
