import Proofs.hypothesis_implication_chain_2
import Proofs.poly_coefficient_norms

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting

variable {g n N : ℕ} {co : Fin N → index_type_resolution_approximation_system n}

private def inverse_of_injective_co (co_intertwining : Function.Injective co) (q : index_type_resolution_approximation_system n) (hq : q ∈ Set.range co) : Fin N :=
  (Equiv.ofInjective co co_intertwining).symm ⟨q, hq⟩

private theorem inverse_of_injective_co_left_inv (co_intertwining : Function.Injective co) (q : index_type_resolution_approximation_system n) (hq : q ∈ Set.range co) :
    co (inverse_of_injective_co co_intertwining q hq) = q :=
  Equiv.apply_ofInjective_symm co_intertwining ⟨q, hq⟩

private def enumerate_finite_set (g : ℕ) (k : Fin (integral_covering_and_lifting.full_index_range g).card) : ℕ × ℤ := ((integral_covering_and_lifting.full_index_range g).equivFin.symm k).1

private theorem enumerate_finite_set_injective (g : ℕ) : Function.Injective (enumerate_finite_set g) :=
  Subtype.val_injective.comp (integral_covering_and_lifting.full_index_range g).equivFin.symm.injective

private theorem enumerate_finite_set_range (g : ℕ) : Set.range (enumerate_finite_set g) = integral_covering_and_lifting.full_index_range g := by
  ext q
  refine ⟨fun ⟨k, hk⟩ => hk ▸ ((integral_covering_and_lifting.full_index_range g).equivFin.symm k).2, fun hq => ⟨(integral_covering_and_lifting.full_index_range g).equivFin ⟨q, hq⟩, ?_⟩⟩
  simp [enumerate_finite_set]

private theorem inl_enumerate_in_range_co (hrange : Set.range co = full_index_range g n) (k : Fin (integral_covering_and_lifting.full_index_range g).card) :
    Sum.inl (enumerate_finite_set g k) ∈ Set.range co := by
  rw [hrange, full_index_range, Finset.mem_coe, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← enumerate_finite_set_range]
  exact ⟨k, rfl⟩

private def compose_inverse_enumeration (co_intertwining : Function.Injective co) (hrange : Set.range co = full_index_range g n)
    (k : Fin (integral_covering_and_lifting.full_index_range g).card) : Fin N :=
  inverse_of_injective_co co_intertwining _ (inl_enumerate_in_range_co hrange k)

private def eval_coeff_hahn_series_coefficients_and_embeddings {A : Type} [CommRing A] (co_intertwining : Function.Injective co) (z : Fin N → A) (i : Fin n) (j : ℕ) : A :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : index_type_resolution_approximation_system n) ∈ Set.range co then z (inverse_of_injective_co co_intertwining _ h) else 0

private def mv_poly_coeff_hahn_series_coefficients_and_embeddings {τ : Type} (co_intertwining : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    MvPolynomial τ ℤ :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : index_type_resolution_approximation_system n) ∈ Set.range co then X (v (inverse_of_injective_co co_intertwining _ h)) else 0

private theorem aeval_mv_poly_coeff {τ A : Type} [CommRing A] (co_intertwining : Function.Injective co) (v : Fin N → τ) (x : τ → A)
    (i : Fin n) (j : ℕ) : aeval x (mv_poly_coeff_hahn_series_coefficients_and_embeddings co_intertwining v i j) = eval_coeff_hahn_series_coefficients_and_embeddings co_intertwining (x ∘ v) i j := by
  unfold mv_poly_coeff_hahn_series_coefficients_and_embeddings eval_coeff_hahn_series_coefficients_and_embeddings
  split_ifs <;> simp

private abbrev variable_index_type_hahn_series_coefficients_and_embeddings (g N : ℕ) : Type := Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)

private def index_map_full (co_intertwining : Function.Injective co) (hrange : Set.range co = full_index_range g n) :
    Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (2 * g + 3) → variable_index_type_hahn_series_coefficients_and_embeddings g N :=
  Sum.map (compose_inverse_enumeration co_intertwining hrange) (Sum.map (compose_inverse_enumeration co_intertwining hrange) id)

private def index_map_reduced (co_intertwining : Function.Injective co) (hrange : Set.range co = full_index_range g n) :
    Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (2 * g) → variable_index_type_hahn_series_coefficients_and_embeddings g N :=
  Sum.elim (fun k => Sum.inl (compose_inverse_enumeration co_intertwining hrange k)) fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))

private def equation_def (co_intertwining : Function.Injective co) (hrange : Set.range co = full_index_range g n) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (2 * g)) ℤ) (i : Fin n) (l : ℕ) :
    MvPolynomial (variable_index_type_hahn_series_coefficients_and_embeddings g N) ℤ :=
  C ((small g ^ e : ℕ) : ℤ) * mv_poly_coeff_hahn_series_coefficients_and_embeddings co_intertwining Sum.inl i l -
    ∑ j ∈ Finset.range (4 * g + 2), rename (index_map_reduced co_intertwining hrange) (T l j) * mv_poly_coeff_hahn_series_coefficients_and_embeddings co_intertwining (Sum.inr ∘ Sum.inl) i j

private def eqns (co_intertwining : Function.Injective co) (hrange : Set.range co = full_index_range g n) (S : Finset ℕ)
    (P₁ : Fin (tower_exponential_bound_integral_covering_and_lifting g) → MvPolynomial (Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (2 * g)) ℤ) :
    Fin (tower_exponential_bound_integral_covering_and_lifting g) ⊕ (Fin n × Fin (4 * g + 2)) ⊕ (Fin n × Fin (4 * g + 2)) → MvPolynomial (variable_index_type_hahn_series_coefficients_and_embeddings g N) ℤ :=
  Sum.elim (fun i => rename (index_map_full co_intertwining hrange) (P₁ i)) (Sum.elim (fun a => equation_def co_intertwining hrange e T a.1 a.2)
    fun a => if (a.2 : ℕ) ∈ S then mv_poly_coeff_hahn_series_coefficients_and_embeddings co_intertwining (Sum.inr ∘ Sum.inl) a.1 a.2 else 0)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure s p) (hst : s ≤ t) :
    bounded_height_number_field_structure t p :=
  (bounded_poly_closure_properties_holds σ σ s t p p).1 hst h

private theorem ex_strictly_greater (x : ℕ) : x < ex x := by
  unfold ex
  calc x < x + 2 := by omega
    _ = (x + 2) ^ 1 := (pow_one _).symm
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem ex_lower_bound_hahn_series_coefficients_and_embeddings (x : ℕ) : (x + 2) ^ 2 ≤ ex x :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem tower_exponent_is_monotone : Monotone ex := fun a b h => by
  unfold ex
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem ex_iterate_ge_identity (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (ex_strictly_greater _).le

private theorem ex_iterate_monotone_hahn_series_coefficient_bounds {k k' x x' : ℕ} (hk : k ≤ k') (hx : x ≤ x') : ex^[k] x ≤ ex^[k'] x' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact tower_exponent_is_monotone.iterate k (hx.trans (ex_iterate_ge_identity d x'))

private theorem flat_one_base_result_holds : Monotone tower_exponential_bound_integral_covering_and_lifting := fun a b h => by
  unfold tower_exponential_bound_integral_covering_and_lifting
  exact ex_iterate_monotone_hahn_series_coefficient_bounds (ex_iterate_monotone_hahn_series_coefficient_bounds le_rfl h) h

private theorem lower_bounds_hahn_series_coefficients_and_embeddings (g n : ℕ) :
    tower_exponential_bound_integral_covering_and_lifting g + n * (4 * g + 2) + n * (4 * g + 2) ≤ iterated_exponential_bound_resolution_approximation_system g n ∧ tower_exponential_bound_integral_covering_and_lifting g + (4 * g + 4) ≤ iterated_exponential_bound_resolution_approximation_system g n := by
  set H := tower_exponential_bound_integral_covering_and_lifting (g + n)
  have h₁ : tower_exponential_bound_integral_covering_and_lifting g ≤ H := flat_one_base_result_holds (by omega)
  have h₂ : g + n ≤ H := ex_iterate_ge_identity _ _
  have h₃ : (H + 2) ^ 2 ≤ ex H := ex_lower_bound_hahn_series_coefficients_and_embeddings H
  have h₄ : (ex H + 2) ^ 2 ≤ ex (ex H) := ex_lower_bound_hahn_series_coefficients_and_embeddings _
  have h₅ : ex (ex H) ≤ iterated_exponential_bound_resolution_approximation_system g n := by
    show ex (ex H) ≤ ex (ex (ex H))
    exact (ex_strictly_greater _).le
  have h₆ : (H + 2) ^ 4 ≤ ex (ex H) := by
    calc (H + 2) ^ 4 = ((H + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex H + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex H) := h₄
  have hg : g ≤ H := by omega
  have hn : n ≤ H := by omega
  have h₇ : n * (4 * g + 2) ≤ H * (4 * H + 2) := Nat.mul_le_mul hn (by omega)
  constructor
  · nlinarith
  · nlinarith

private theorem zero_polynomial_satisfies_property {σ : Type} (s : ℕ) : bounded_height_number_field_structure s (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ s s 0 0).2.1

private theorem degree_of_variable {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 i

private theorem height_constant_number_field_approximation_and_witt_vectors {σ : Type} (s : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ s) : bounded_height_number_field_structure s (C m : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ s s 0 0).2.2.2.1 m hm

private theorem valuation_neg_ball_containment_transcendence {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure s P) : bounded_height_number_field_structure s (-P) :=
  (bounded_poly_closure_properties_holds σ σ s s P P).2.2.2.2.1 h

private theorem height_bound_addition_bound_increases {σ : Type} {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure s P) (hQ : bounded_height_number_field_structure s Q) :
    bounded_height_number_field_structure (s + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds σ σ s s P Q).2.2.2.2.2.1 hP hQ

private theorem valuation_mul_ball_containment_transcendence {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure s P) (hQ : bounded_height_number_field_structure t Q) :
    bounded_height_number_field_structure (s + t) (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ s t P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure s P) (f : σ → τ) :
    bounded_height_number_field_structure s (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ s s P P).2.2.2.2.2.2.2.2.2.1 h f

private theorem height_finset_sum_number_field_approximation_and_witt_vectors {σ τ : Type} {s : ℕ} (t : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ t, bounded_height_number_field_structure s (f i)) : bounded_height_number_field_structure (s + t.card) (∑ i ∈ t, f i) :=
  ((bounded_poly_closure_properties_holds σ τ s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f h).1

private theorem small_height {τ : Type} (co_intertwining : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    bounded_height_number_field_structure 1 (mv_poly_coeff_hahn_series_coefficients_and_embeddings co_intertwining v i j) := by
  unfold mv_poly_coeff_hahn_series_coefficients_and_embeddings
  split_ifs
  · simpa using height_constant_number_field_approximation_and_witt_vectors (σ := τ) 1 1 (by norm_num)
  · exact degree_of_variable _
  · exact zero_polynomial_satisfies_property 1

private theorem small_height_reindex {ι σ : Type} [Fintype ι] {m B : ℕ} (hm : Fintype.card ι ≤ m)
    (Q : ι → MvPolynomial σ ℤ) (hQ : ∀ a, bounded_height_number_field_structure B (Q a)) :
    ∃ P : Fin m → MvPolynomial σ ℤ, (∀ k, bounded_height_number_field_structure B (P k)) ∧
      ∀ {A : Type} [CommRing A] (x : σ → A), (∀ k, aeval x (P k) = 0) ↔ ∀ a, aeval x (Q a) = 0 := by
  classical
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨Function.extend f Q 0, fun k => ?_, fun x => ⟨fun h a => ?_, fun h k => ?_⟩⟩
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact hQ a
    · rw [Function.extend_apply' _ _ _ hk]
      exact zero_polynomial_satisfies_property B
  · have := h (f a)
    rwa [f.injective.extend_apply] at this
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact h a
    · rw [Function.extend_apply' _ _ _ hk]
      simp

private theorem small_height_eqns (co_intertwining : Function.Injective co) (hrange : Set.range co = full_index_range g n) (S : Finset ℕ)
    (P₁ : Fin (tower_exponential_bound_integral_covering_and_lifting g) → MvPolynomial (Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (2 * g + 3)) ℤ)
    (hP₁ : ∀ i, bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g) (P₁ i)) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (2 * g)) ℤ) (he : small g ^ e ≤ 2 ^ tower_exponential_bound_integral_covering_and_lifting g)
    (hT : ∀ l j, bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g) (T l j)) (a) : bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g + (4 * g + 4)) (eqns co_intertwining hrange S P₁ e T a) := by
  rcases a with i | a | a
  · exact poly_degree_monotone_algebraic_independence_bounding (height_rename_injective_number_field_approximation_and_witt_vectors (hP₁ i) _) (by omega)
  · have h₁ : bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g + 1) (C ((small g ^ e : ℕ) : ℤ) * mv_poly_coeff_hahn_series_coefficients_and_embeddings co_intertwining (Sum.inl : Fin N → variable_index_type_hahn_series_coefficients_and_embeddings g N) a.1 a.2) :=
      valuation_mul_ball_containment_transcendence (height_constant_number_field_approximation_and_witt_vectors _ _ (by simpa using he)) (small_height co_intertwining _ _ _)
    have h₂ := height_finset_sum_number_field_approximation_and_witt_vectors (Finset.range (4 * g + 2))
      (fun j => rename (index_map_reduced co_intertwining hrange) (T a.2 j) * mv_poly_coeff_hahn_series_coefficients_and_embeddings co_intertwining (Sum.inr ∘ Sum.inl : Fin N → variable_index_type_hahn_series_coefficients_and_embeddings g N) a.1 j)
      fun j _ => valuation_mul_ball_containment_transcendence (height_rename_injective_number_field_approximation_and_witt_vectors (hT _ _) _) (small_height co_intertwining _ _ _)
    rw [Finset.card_range] at h₂
    have := height_bound_addition_bound_increases (poly_degree_monotone_algebraic_independence_bounding h₁ (by omega : tower_exponential_bound_integral_covering_and_lifting g + 1 ≤ tower_exponential_bound_integral_covering_and_lifting g + 1 + (4 * g + 2))) (valuation_neg_ball_containment_transcendence h₂)
    rw [← sub_eq_add_neg] at this
    exact poly_degree_monotone_algebraic_independence_bounding this (by omega)
  · show bounded_height_number_field_structure _ (if (a.2 : ℕ) ∈ S then _ else _)
    split_ifs
    · exact poly_degree_monotone_algebraic_independence_bounding (small_height co_intertwining _ _ _) (by omega)
    · exact zero_polynomial_satisfies_property _

private theorem map_coeff_composition {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (D : extended_curve_data A g n) (q : index_type_resolution_approximation_system n) :
    (D.map ρ).indicator_map q = ρ (D.indicator_map q) := by
  rcases q with q | q <;> simp [extended_curve_data.indicator_map, extended_curve_data.map, step_function_structure_matrix_step_filtration_foundations.map, step_function_structure_matrix_step_filtration_foundations.c]

private theorem range_contains_inr_pair (hrange : Set.range co = full_index_range g n) (i : Fin n) {j : ℕ} (sieve_bound : j ≠ 0)
    (hj : j < 4 * g + 2) : (Sum.inr (i, j) : index_type_resolution_approximation_system n) ∈ Set.range co := by
  rw [hrange, full_index_range, Finset.mem_coe, Finset.inr_mem_disjSum]
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  omega

private theorem recovers_val (co_intertwining : Function.Injective co) (hrange : Set.range co = full_index_range g n) {A : Type} [CommRing A]
    (D : extended_curve_data A g n) (i : Fin n) (hD : D.val i 0 = 1) {j : ℕ} (hj : j < 4 * g + 2) :
    eval_coeff_hahn_series_coefficients_and_embeddings co_intertwining (D.indicator_map ∘ co) i j = D.val i j := by
  unfold eval_coeff_hahn_series_coefficients_and_embeddings
  split_ifs with h₀ h
  · rw [h₀, hD]
  · simp [inverse_of_injective_co_left_inv, extended_curve_data.indicator_map]
  · exact absurd (range_contains_inr_pair hrange i h₀ hj) h

private theorem derivation_action_expansion {A : Type} [CommRing A] (p : ℕ → A) (y : A⸨X⸩) (K : ℕ)
    (hy : ∀ j, K ≤ j → y.coeff (-(j : ℤ)) = 0) :
    gen_element_of_index_schanuel_main_existence p y = ∑ j ∈ Finset.range K, y.coeff (-(j : ℤ)) * p j := by
  unfold gen_element_of_index_schanuel_main_existence
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (show y.coeff (-(j : ℤ)) * p j = 0 by rw [hy j (by omega), zero_mul])

private theorem map_f_high_coeff_vanishes {L R : Type} [CommRing L] [CommRing R] (ρ : L →+* R) (C : step_function_structure_matrix_step_filtration_foundations L g)
    (hC : C.global_zeta_properties) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : graded_automorphism 1 Φ) {l : ℕ} (hl : l < 4 * g + 2) (j : ℕ)
    (hj : 4 * g + 2 ≤ j) : (Φ ((C.map ρ).f l)).coeff (-(j : ℤ)) = 0 := by
  refine (hΦ (-(l : ℤ)) _ fun m hm => ?_).1 _ (by omega)
  have := hC l (m + l) (by omega)
  simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at this
  simp [step_function_structure_matrix_step_filtration_foundations.map, this]

private theorem eqns_solution_equivalence (co_intertwining : Function.Injective co) (hrange : Set.range co = full_index_range g n) (S : Finset ℕ)
    (P₁ : Fin (tower_exponential_bound_integral_covering_and_lifting g) → MvPolynomial (Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (integral_covering_and_lifting.full_index_range g).card ⊕ Fin (2 * g)) ℤ) {L R : Type} [CommRing L]
    [CommRing R] (ρ : L →+* R) (M : extended_curve_data L g n) (hM : ∀ i, M.val i 0 = 1) (z : Fin N → R) (b : Fin (2 * g) → R)
    (u : Fin 3 → R) :
    (∀ a, aeval (Sum.elim (ρ ∘ M.indicator_map ∘ co) (Sum.elim z (Fin.append b u))) (eqns co_intertwining hrange S P₁ e T a) = 0) ↔
      (∀ k, aeval (Sum.elim (ρ ∘ M.tostep_function_structure_matrix_step_filtration_foundations.pad_with_one (enumerate_finite_set g))
        (Sum.elim (z ∘ compose_inverse_enumeration co_intertwining hrange) (Fin.append b u))) (P₁ k) = 0) ∧
      (∀ (i : Fin n) (l : Fin (4 * g + 2)), (small g : R) ^ e * ρ (M.val i l) =
        ∑ j ∈ Finset.range (4 * g + 2),
          aeval (Sum.elim (ρ ∘ M.tostep_function_structure_matrix_step_filtration_foundations.pad_with_one (enumerate_finite_set g)) b) (T l j) * eval_coeff_hahn_series_coefficients_and_embeddings co_intertwining z i j) ∧
      (∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ∈ S → eval_coeff_hahn_series_coefficients_and_embeddings co_intertwining z i j = 0) := by
  have h₁ : Sum.elim (ρ ∘ M.indicator_map ∘ co) (Sum.elim z (Fin.append b u)) ∘ index_map_full co_intertwining hrange =
      Sum.elim (ρ ∘ M.tostep_function_structure_matrix_step_filtration_foundations.pad_with_one (enumerate_finite_set g)) (Sum.elim (z ∘ compose_inverse_enumeration co_intertwining hrange) (Fin.append b u)) := by
    funext v
    rcases v with k | k | k <;> simp [index_map_full, compose_inverse_enumeration, inverse_of_injective_co_left_inv, extended_curve_data.indicator_map, step_function_structure_matrix_step_filtration_foundations.pad_with_one]
  have h₂ : Sum.elim (ρ ∘ M.indicator_map ∘ co) (Sum.elim z (Fin.append b u)) ∘ index_map_reduced co_intertwining hrange =
      Sum.elim (ρ ∘ M.tostep_function_structure_matrix_step_filtration_foundations.pad_with_one (enumerate_finite_set g)) b := by
    funext v
    rcases v with k | k <;> simp [index_map_reduced, compose_inverse_enumeration, inverse_of_injective_co_left_inv, extended_curve_data.indicator_map, step_function_structure_matrix_step_filtration_foundations.pad_with_one]
  have h₃ : Sum.elim (ρ ∘ M.indicator_map ∘ co) (Sum.elim z (Fin.append b u)) ∘ Sum.inl = (M.map ρ).indicator_map ∘ co := by
    funext p
    simp [map_coeff_composition]
  have h₄ : Sum.elim (ρ ∘ M.indicator_map ∘ co) (Sum.elim z (Fin.append b u)) ∘ (Sum.inr ∘ Sum.inl) = z := by
    funext p
    simp
  simp only [Sum.forall, eqns, Sum.elim_inl, Sum.elim_inr, aeval_rename, h₁, Prod.forall, equation_def, map_sub, map_mul,
    map_sum, aeval_C, aeval_mv_poly_coeff, h₂, h₃, h₄, sub_eq_zero, apply_ite (aeval _), map_zero, ite_eq_right_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => forall_congr' fun l => ?_) Iff.rfl)
  rw [recovers_val co_intertwining hrange (M.map ρ) i (by simp [extended_curve_data.map, hM]) l.2]
  simp [extended_curve_data.map]

theorem inter_section_result_holds : implication_main_hypotheses_to_transcendence := by
  intro main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties linear implication_a_b_to_e_2 transfer g n N S₀ co hg h_regulator_bound co_intertwining hrange S hS
  obtain ⟨P₁, h_poly_exists_8, hP₁⟩ :=
    main_hypothesis_bundle_assembled.form g _ S₀ (enumerate_finite_set g) hg h_regulator_bound (enumerate_finite_set_injective g) (enumerate_finite_set_range g) S hS
  obtain ⟨e, T, he, h_t_upper, hT⟩ := transfer g _ S₀ (enumerate_finite_set g) hg h_regulator_bound (enumerate_finite_set_injective g) (enumerate_finite_set_range g)
  obtain ⟨P, hPb, hP⟩ := small_height_reindex (m := iterated_exponential_bound_resolution_approximation_system g n) (B := iterated_exponential_bound_resolution_approximation_system g n)
    (by have := (lower_bounds_hahn_series_coefficients_and_embeddings g n).1; simp; omega) (eqns co_intertwining hrange S P₁ e T)
    fun a => poly_degree_monotone_algebraic_independence_bounding (small_height_eqns co_intertwining hrange S P₁ h_poly_exists_8 e T he h_t_upper a) (lower_bounds_hahn_series_coefficients_and_embeddings g n).2
  refine ⟨P, hPb, fun L R _ _ _ ρ M hM z b => ?_⟩
  have omega1_relation : ∀ i, M.val i 0 = 1 := fun i => (hM.2.2 i).1
  simp only [hP, eqns_solution_equivalence co_intertwining hrange S P₁ e T ρ M omega1_relation]
  obtain ⟨hiff, hsub⟩ := hP₁ L R ρ M.tostep_function_structure_matrix_step_filtration_foundations hM.1 (z ∘ compose_inverse_enumeration co_intertwining hrange) b
  have hunit : IsUnit ((small g : R) ^ e) := by
    have h₀ : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simpa using ((isUnit_iff_ne_zero.mpr h₀).map ρ).pow e
  have complex_sign_to_zmod2 : ∀ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, graded_automorphism 1 Φ →
      Φ ((M.tostep_function_structure_matrix_step_filtration_foundations.map ρ).snd_via_image b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ (p : ℕ → R) (l : ℕ), l < 4 * g + 2 →
      ∑ j ∈ Finset.range (4 * g + 2), aeval (Sum.elim (ρ ∘ M.tostep_function_structure_matrix_step_filtration_foundations.pad_with_one (enumerate_finite_set g)) b) (T l j) * p j =
        (small g : R) ^ e * gen_element_of_index_schanuel_main_existence p (Φ ((M.tostep_function_structure_matrix_step_filtration_foundations.map ρ).f l)) := by
    intro Φ hΦ hn p l hl
    rw [derivation_action_expansion p _ (4 * g + 2) (map_f_high_coeff_vanishes ρ M.tostep_function_structure_matrix_step_filtration_foundations hM.1.2.1 Φ hΦ hl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT L R ρ M.tostep_function_structure_matrix_step_filtration_foundations b Φ hM.1 hΦ hn l (by omega) j]
    ring
  refine ⟨⟨?_, ?_⟩, fun u hu u' hu' => hsub hu.1 hu'.1⟩
  · rintro ⟨D, ⟨hcs, h_etale_chart_2, Φ, ⟨hiso, h_eval_sum_in_a⟩, hn⟩, rfl⟩
    obtain ⟨u, hu⟩ := hiff.1 ⟨D.tostep_function_structure_matrix_step_filtration_foundations, hcs, by
      funext k
      simp [compose_inverse_enumeration, inverse_of_injective_co_left_inv, extended_curve_data.indicator_map, step_function_structure_matrix_step_filtration_foundations.pad_with_one]⟩
    refine ⟨u, hu, fun i l => ?_, fun i j hj => ?_⟩
    · have h_eventually_2 : D.val i 0 = 1 := (h_etale_chart_2.2 i).1
      rw [complex_sign_to_zmod2 Φ hiso.1 hn _ l l.2]
      congr 1
      have h₁ := h_eval_sum_in_a i l
      simp only [extended_curve_data.map, Function.comp_apply] at h₁
      rw [h₁, derivation_action_expansion _ _ (4 * g + 2) (map_f_high_coeff_vanishes ρ M.tostep_function_structure_matrix_step_filtration_foundations hM.1.2.1 Φ hiso.1 l.2),
        derivation_action_expansion _ _ (4 * g + 2) (map_f_high_coeff_vanishes ρ M.tostep_function_structure_matrix_step_filtration_foundations hM.1.2.1 Φ hiso.1 l.2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [recovers_val co_intertwining hrange D i h_eventually_2 (Finset.mem_range.1 hj)]
    · rw [recovers_val co_intertwining hrange D i (h_etale_chart_2.2 i).1 j.2]
      refine (h_etale_chart_2.2 i).2.1 j ?_
      rw [show D.cardinality_delta_norm_bounds = S from hcs.1.2.2.1]
      exact hj
  · rintro ⟨u, hu, hV, hG⟩
    obtain ⟨D', hcs, h_validity⟩ := hiff.2 ⟨u, hu⟩
    have h_scaling_3 : D'.good_hypotheses := hcs.1.2.1
    have hr_intro : D'.cardinality_delta_norm_bounds = S := hcs.1.2.2.1
    obtain ⟨Φ, hiso, hn⟩ := hcs.1.2.2.2
    have is_unit_preserved_under_ring_map := ((implication_a_b_to_e_2 L g n M hg hM.2).2.2.2.2.2.2 R ρ).1
    have orbit_separation_bound : (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ).good_hypotheses := is_unit_preserved_under_ring_map.1
    have hex := fun i => ((embedding_structure_valuation_independence_properties R g _ orbit_separation_bound).2 _ (is_unit_preserved_under_ring_map.2 i)).2.2.2.2.2 D' 1 Φ h_scaling_3 hiso
    choose p' hp' using fun i => (hex i).1.exists
    refine ⟨⟨D', p'⟩, ⟨hcs, ⟨h_scaling_3, fun i => (hp' i).1⟩, Φ, ⟨hiso, fun i j => (hp' i).2 j⟩, hn⟩, ?_⟩
    funext p
    obtain ⟨q, hq⟩ : ∃ q, co p = q := ⟨_, rfl⟩
    have hmem : q ∈ full_index_range g n := by rw [← hq, ← Finset.mem_coe, ← hrange]; exact ⟨p, rfl⟩
    show extended_curve_data.indicator_map _ (co p) = z p
    rw [hq]
    rcases q with q | ⟨i, j⟩
    · rw [full_index_range, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← enumerate_finite_set_range] at hmem
      obtain ⟨k, rfl⟩ := hmem
      have hk : compose_inverse_enumeration co_intertwining hrange k = p := co_intertwining ((inverse_of_injective_co_left_inv co_intertwining _ _).trans hq.symm)
      have h₁ := congrFun h_validity k
      simp only [step_function_structure_matrix_step_filtration_foundations.pad_with_one, Function.comp_apply, hk] at h₁
      simpa [extended_curve_data.indicator_map] using h₁
    · rw [full_index_range, Finset.inr_mem_disjSum] at hmem
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hmem
      have hz : eval_coeff_hahn_series_coefficients_and_embeddings co_intertwining z i j = z p := by
        unfold eval_coeff_hahn_series_coefficients_and_embeddings
        split_ifs with h₀ h₁
        · omega
        · exact congrArg z (co_intertwining ((inverse_of_injective_co_left_inv co_intertwining _ _).trans hq.symm))
        · exact absurd ⟨p, hq⟩ h₁
      show p' i j = z p
      rw [← hz]
      refine (linear R g D' (p' i) hg h_scaling_3).2 (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ) 1 Φ (eval_coeff_hahn_series_coefficients_and_embeddings co_intertwining z i) orbit_separation_bound hiso
        (fun j hj => ⟨(hp' i).1.2.1 j hj, ?_⟩) (fun l hl => ?_) j (by omega)
      · rw [hr_intro] at hj
        have := (hS.2 j hj).2
        exact hG i ⟨j, by omega⟩ hj
      · apply hunit.mul_left_cancel
        rw [← (hp' i).2 l, ← complex_sign_to_zmod2 Φ hiso.1 hn _ l (by omega)]
        exact hV i ⟨l, by omega⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
