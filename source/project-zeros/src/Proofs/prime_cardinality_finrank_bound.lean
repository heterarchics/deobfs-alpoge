module
public import Proofs.extended_index_valuation_weight
public import Proofs.embeddings_frobenius_kernel

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA exponential_map_definition : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, product_finite_type → vec_mod_q w.D (q α)} {V : ∀ α, product_finite_type → Θ α} {Ps : Finset (place_type_measure_minkowski_constructions L)}
  {s : κ → place_type_measure_minkowski_constructions L → ℝ}

theorem primes_above_bound_finrank (Ps : Finset (place_type_measure_minkowski_constructions L)) (P : Nat.Primes) (hP : good_function_structure_probabilistic_independence_bounds L P) :
    (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcard : Nat.card (𝓞 L →+* algebraic_closure_zmod P) = Module.finrank ℚ L :=
    card_all_embeddings_equals_degree (L := L) (P : ℕ) hP
  haveI : Finite (𝓞 L →+* algebraic_closure_zmod P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  let F : (Ps.filter fun p => p.1.P = P) → (𝓞 L →+* algebraic_closure_zmod P) := fun x =>
    cast (congrArg (fun Q => 𝓞 L →+* algebraic_closure_zmod Q) (Finset.mem_filter.1 x.2).2) x.1.1.ι
  have hF : Function.Injective F := by
    rintro ⟨⟨⟨valuation_subring_matrix_transfer, division_algebra_bound⟩, g1⟩, m1⟩ ⟨⟨⟨lie_adjoint_and_bilinear_forms, ι2⟩, g2⟩, double_poly_map⟩ he
    have h1 : valuation_subring_matrix_transfer = P := (Finset.mem_filter.1 m1).2
    have h2 : lie_adjoint_and_bilinear_forms = P := (Finset.mem_filter.1 double_poly_map).2
    subst h1
    subst h2
    have hι : division_algebra_bound = ι2 := (cast_inj _).1 he
    subst hι
    rfl
  calc (Ps.filter fun p => p.1.P = P).card = Nat.card (Ps.filter fun p => p.1.P = P) :=
        (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (𝓞 L →+* algebraic_closure_zmod P) := Nat.card_le_card_of_injective F hF
    _ = Module.finrank ℚ L := hcard

theorem primes_sum_bound_finrank (Ps : Finset (place_type_measure_minkowski_constructions L)) (T : ℝ) (valuation_subring_integral : 0 ≤ T) (hT : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ T) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * T := by
  classical
  have last_component_7 : ∀ P ∈ Ps.image (fun p : place_type_measure_minkowski_constructions L => p.1.P),
      (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
    intro P hP
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 hP
    exact primes_above_bound_finrank Ps p0.1.P p0.2
  have h1 := Finset.card_le_mul_card_image (f := fun p : place_type_measure_minkowski_constructions L => p.1.P) Ps (Module.finrank ℚ L) last_component_7
  have h2 : (Ps.image fun p : place_type_measure_minkowski_constructions L => p.1.P).card ≤ ⌊T⌋₊ := by
    calc (Ps.image fun p : place_type_measure_minkowski_constructions L => p.1.P).card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
          · intro P hP
            have hP' : P ∈ Ps.image (fun p : place_type_measure_minkowski_constructions L => p.1.P) := hP
            obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hP'
            show ((p0.1.P : ℕ)) ∈ Finset.Icc 1 ⌊T⌋₊
            exact Finset.mem_Icc.2 ⟨p0.1.P.2.one_lt.le, Nat.le_floor (hT p0 hp0)⟩
          · intro a _ b _ hab
            exact Subtype.ext hab
      _ = ⌊T⌋₊ := by simp
  have h3 : ((Ps.image fun p : place_type_measure_minkowski_constructions L => p.1.P).card : ℝ) ≤ T :=
    (Nat.cast_le.2 h2).trans (Nat.floor_le valuation_subring_integral)
  calc (Ps.card : ℝ) ≤ ((Module.finrank ℚ L * (Ps.image fun p : place_type_measure_minkowski_constructions L => p.1.P).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = Module.finrank ℚ L * ((Ps.image fun p : place_type_measure_minkowski_constructions L => p.1.P).card : ℝ) := by push_cast; ring
    _ ≤ Module.finrank ℚ L * T := by gcongr

theorem tiling_data_structure.prime_norm_leq_threshold (h : tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s) : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T := by
  intro p hp
  obtain ⟨-, -, house_pow_le_pow_house, -⟩ := h.prime_factors_finset_eisenstein_lattice_construction p hp
  have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  haveI : Nonempty w.D := w.b.index_nonempty
  exact (le_self_pow₀ h1 Fintype.card_ne_zero).trans house_pow_le_pow_house

theorem tiling_data_structure.cardinality_leq_finrank_times_threshold (h : tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * sc.T := by
  exact primes_sum_bound_finrank Ps sc.T ((Nat.cast_nonneg _).trans h.card) h.prime_norm_leq_threshold

theorem cardinality_of_extended_index_type_main_existence_theorem (κ : Type) [Fintype κ] (Ps : Finset (place_type_measure_minkowski_constructions L)) (n : ℕ) :
    Fintype.card (extended_index_type_main_existence_theorem κ Ps n) = Fintype.card κ + Ps.card * (Fintype.card κ * (2 * n + 1)) := by
  simp only [extended_index_type_main_existence_theorem, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

theorem tiling_data_structure.card_construction_leq_t_pow_four (h : tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := zero_le_one.trans analytic_approx
  have moller_character_formula : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h_finrank_bound_2 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
    have eval_sum_result : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ moller_character_formula hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have one_le_pow_eighteen : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h_sub_ne_zero : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) one_le_pow_eighteen 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h_sub_ne_zero moller_character_formula
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  rw [cardinality_of_extended_index_type_main_existence_theorem]
  push_cast
  have hk := h.card
  have transition_matrix_existence : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hm' : (Ps.card : ℝ) ≤ sc.T / 100 * sc.T := h.cardinality_leq_finrank_times_threshold.trans (mul_le_mul_of_nonneg_right h_finrank_bound_2 valuation_subring_integral)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hA : (Fintype.card κ : ℝ) * (2 * sc.n + 1) ≤ sc.T * (2 * sc.T + 1) :=
    mul_le_mul hk (by linarith) (by positivity) valuation_subring_integral
  have hB : (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * sc.n + 1)) ≤
      (sc.T / 100 * sc.T) * (sc.T * (2 * sc.T + 1)) :=
    mul_le_mul hm' hA (by positivity) (by positivity)
  have iterated_tower_bounds_2 : (10 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have implies_chain_step : 10 * sc.T ^ 3 ≤ sc.T ^ 4 := by
    have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right iterated_tower_bounds_2 (by positivity)
  have cumulative_implication : 10 * sc.T ≤ sc.T ^ 4 := by
    have h_g3_fixed : sc.T ≤ sc.T ^ 3 := le_self_pow₀ analytic_approx (by norm_num)
    linarith
  nlinarith

theorem tiling_data_structure.finrank_times_card_leq_t_pow_five (h : tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Module.finrank ℚ L : ℝ) * Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) ≤ sc.T ^ 5 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := zero_le_one.trans analytic_approx
  have moller_character_formula : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h_finrank_bound_2 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
    have eval_sum_result : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ moller_character_formula hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have one_le_pow_eighteen : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h_sub_ne_zero : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) one_le_pow_eighteen 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h_sub_ne_zero moller_character_formula
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  have hN := h.card_construction_leq_t_pow_four hT hd hn
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
  calc (Module.finrank ℚ L : ℝ) * Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) ≤ (sc.T / 100) * (sc.T ^ 4 / 2) :=
        mul_le_mul h_finrank_bound_2 hN valuation_bound_submodule_2 (by positivity)
    _ = sc.T ^ 5 / 200 := by ring
    _ ≤ sc.T ^ 5 := by linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
