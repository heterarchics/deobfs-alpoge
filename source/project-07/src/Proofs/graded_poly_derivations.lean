module
public import Proofs.derivation_matrix_heights
import Proofs.height_valuation_bounds_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler.height_valuation_derivations

private abbrev variable_index_type_heights_valuations_kahler (g : ℕ) (φ S : Type) : Type :=
  (Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1) × Fin (g + 1)) ⊕ (φ × Fin (g + 1)) ⊕ S

private abbrev graded_piece_type_heights_valuations_kahler (M φ U : Type) : Type := Option (M ⊕ (M × φ) ⊕ U)

private def graded_piece_rank {M φ U : Type} : graded_piece_type_heights_valuations_kahler M φ U → ℕ
  | none => 0
  | some (.inl _) => 0
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => 2

open MvPolynomial in
private def graded_polynomial_map (g : ℕ) {M φ S U : Type} (val_in_ring_of_int geometric_sum_def : U → MvPolynomial (M × φ) ℤ) :
    graded_piece_type_heights_valuations_kahler M φ U → MvPolynomial (variable_index_type_heights_valuations_kahler g φ S ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ U) ℤ
  | none => X (.inr (.inr none))
  | some (.inl i) => ∑ index_map_fin2_to_fin7 : Fin (g + 1) × Fin (g + 1),
      X (.inl (.inl index_map_fin2_to_fin7)) * X (.inr (.inl i)) ^ (index_map_fin2_to_fin7.2 : ℕ) *
        X (.inr (.inr (some (.inl i)))) ^ (index_map_fin2_to_fin7.1 : ℕ)
  | some (.inr (.inl (i, f))) => (∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) *
      X (.inr (.inl i)) ^ (b : ℕ)) * X (.inr (.inr (some (.inr (.inl (i, f)))))) -
      ∑ index_map_fin2_to_fin7 : Fin (g + 1) × Fin (g + 1), X (.inl (.inr (.inl (f, index_map_fin2_to_fin7.1, index_map_fin2_to_fin7.2)))) *
        X (.inr (.inl i)) ^ (index_map_fin2_to_fin7.2 : ℕ) * X (.inr (.inr (some (.inl i)))) ^ (index_map_fin2_to_fin7.1 : ℕ)
  | some (.inr (.inr u)) => rename (fun p => .inr (.inr (some (.inr (.inl p))))) (geometric_sum_def u) *
      X (.inr (.inr (some (.inr (.inr u))))) -
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (val_in_ring_of_int u)

open MvPolynomial in
private theorem pderiv_zero_for_unmapped_variable {σ τ : Type} (f : σ → τ) (j : τ) (hf : ∀ a, f a ≠ j)
    (p : MvPolynomial σ ℤ) : MvPolynomial.pderiv j (MvPolynomial.rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp [Derivation.leibniz, hp, MvPolynomial.pderiv_X, hf a]

open MvPolynomial in
private theorem pderiv_off_diagonal_zero (g : ℕ) {M φ S U : Type}
    (val_in_ring_of_int geometric_sum_def : U → MvPolynomial (M × φ) ℤ) (r j : graded_piece_type_heights_valuations_kahler M φ U) (iterated_ratio_eq_g : j ≠ r)
    (hrk : graded_piece_rank r ≤ graded_piece_rank j) :
    pderiv (.inr (.inr j)) (graded_polynomial_map (S := S) g val_in_ring_of_int geometric_sum_def r) = 0 := by
  classical
  rcases r with _ | (i | ⟨i, f⟩ | u) <;> rcases j with _ | (j | ⟨j, f'⟩ | u') <;>
    simp_all [graded_polynomial_map, graded_piece_rank, map_sum, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_zero_for_unmapped_variable]

open MvPolynomial in
private theorem pderiv_diagonal_values (g : ℕ) {M φ S U : Type}
    (val_in_ring_of_int geometric_sum_def : U → MvPolynomial (M × φ) ℤ) :
    pderiv (.inr (.inr none)) (graded_polynomial_map (S := S) g val_in_ring_of_int geometric_sum_def none) = 1 ∧
    (∀ i, pderiv (.inr (.inr (some (.inl i)))) (graded_polynomial_map (S := S) g val_in_ring_of_int geometric_sum_def (some (.inl i))) =
      ∑ index_map_fin2_to_fin7 : Fin (g + 1) × Fin (g + 1), X (.inl (.inl index_map_fin2_to_fin7)) * X (.inr (.inl i)) ^ (index_map_fin2_to_fin7.2 : ℕ) *
        (((index_map_fin2_to_fin7.1 : ℕ) : MvPolynomial (variable_index_type_heights_valuations_kahler g φ S ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ U) ℤ) *
          X (.inr (.inr (some (.inl i)))) ^ ((index_map_fin2_to_fin7.1 : ℕ) - 1))) ∧
    (∀ i f, pderiv (.inr (.inr (some (.inr (.inl (i, f))))))
        (graded_polynomial_map (S := S) g val_in_ring_of_int geometric_sum_def (some (.inr (.inl (i, f))))) =
      ∑ b : Fin (g + 1), X (.inl (.inr (.inr (.inl (f, b))))) * X (.inr (.inl i)) ^ (b : ℕ)) ∧
    ∀ u, pderiv (.inr (.inr (some (.inr (.inr u)))))
        (graded_polynomial_map (S := S) g val_in_ring_of_int geometric_sum_def (some (.inr (.inr u)))) =
      rename (fun p => .inr (.inr (some (.inr (.inl p))))) (geometric_sum_def u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [graded_polynomial_map]
  · intro i
    simp [graded_polynomial_map, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro i f
    simp [graded_polynomial_map, map_sum, Derivation.leibniz, Derivation.leibniz_pow]
  · intro u
    have h0 : ∀ w : MvPolynomial (M × φ) ℤ,
        pderiv (Sum.inr (Sum.inr (some (Sum.inr (Sum.inr u)))) :
            variable_index_type_heights_valuations_kahler g φ S ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ U)
          (rename (fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
            variable_index_type_heights_valuations_kahler g φ S ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ U)) w) = 0 :=
      fun w => pderiv_zero_for_unmapped_variable _ _ (fun p => by simp) w
    simp [graded_polynomial_map, Derivation.leibniz, h0]

private theorem graded_poly_degree_bound (h_l1_norm_height : polynomial_l1_norm_height) (g : ℕ) {M φ S U : Type}
    (val_in_ring_of_int geometric_sum_def : U → MvPolynomial (M × φ) ℤ) (ha : ∀ u, main_estimates_and_descent g (val_in_ring_of_int u)) (hb : ∀ u, main_estimates_and_descent g (geometric_sum_def u))
    (r : graded_piece_type_heights_valuations_kahler M φ U) : main_estimates_and_descent (3 * (g + 2) ^ 2) (graded_polynomial_map (S := S) g val_in_ring_of_int geometric_sum_def r) := by
  classical
  set V := variable_index_type_heights_valuations_kahler g φ S ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ U
  have mono : ∀ {a b : ℕ} {P : MvPolynomial V ℤ}, a ≤ b → main_estimates_and_descent a P → main_estimates_and_descent b P :=
    fun {a b P} h hP => (h_l1_norm_height V V a b P P).1 h hP
  have hX : ∀ v : V, main_estimates_and_descent 1 (MvPolynomial.X v : MvPolynomial V ℤ) :=
    fun v => (h_l1_norm_height V V 0 0 0 0).2.2.1 v
  have hneg : ∀ {a : ℕ} {P : MvPolynomial V ℤ}, main_estimates_and_descent a P → main_estimates_and_descent a (-P) :=
    fun {a P} hP => (h_l1_norm_height V V a 0 P P).2.2.2.2.1 hP
  have bound_add_diophantine_approximation_bounds_7 : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, main_estimates_and_descent a P → main_estimates_and_descent a Q →
      main_estimates_and_descent (a + 1) (P + Q) :=
    fun {a P Q} hP hQ => (h_l1_norm_height V V a 0 P Q).2.2.2.2.2.1 hP hQ
  have hmul : ∀ {a b : ℕ} {P Q : MvPolynomial V ℤ}, main_estimates_and_descent a P → main_estimates_and_descent b Q →
      main_estimates_and_descent (a + b) (P * Q) :=
    fun {a b P Q} hP hQ => (h_l1_norm_height V V a b P Q).2.2.2.2.2.2.1 hP hQ
  have house_pow_le_pow_house : ∀ {a : ℕ} {P : MvPolynomial V ℤ} (k : ℕ), main_estimates_and_descent a P → main_estimates_and_descent (k * a) (P ^ k) :=
    fun {a P} k hP => (h_l1_norm_height V V a 0 P P).2.2.2.2.2.2.2.1 hP k
  have h_aeval_eq_6 : ∀ {a : ℕ} {P : MvPolynomial (M × φ) ℤ} (f : M × φ → V), main_estimates_and_descent a P →
      main_estimates_and_descent a (MvPolynomial.rename f P) :=
    fun {a P} f hP => (h_l1_norm_height (M × φ) V a 0 P P).2.2.2.2.2.2.2.2.2.1 hP f
  have hsum : ∀ {ι : Type} {a : ℕ} (s : Finset ι) (f : ι → MvPolynomial V ℤ),
      (∀ i ∈ s, main_estimates_and_descent a (f i)) → main_estimates_and_descent (a + s.card) (∑ i ∈ s, f i) :=
    fun {ι a} s f hf => ((h_l1_norm_height V ι a 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
  have hsub : ∀ {a : ℕ} {P Q : MvPolynomial V ℤ}, main_estimates_and_descent a P → main_estimates_and_descent a Q →
      main_estimates_and_descent (a + 1) (P - Q) :=
    fun hP hQ => by rw [sub_eq_add_neg]; exact bound_add_diophantine_approximation_bounds_7 hP (hneg hQ)
  have log_height_bound_2 : ∀ (c t y : V) (a b : ℕ), a ≤ g → b ≤ g →
      main_estimates_and_descent (2 * g + 1)
        (MvPolynomial.X c * MvPolynomial.X t ^ b * MvPolynomial.X y ^ a : MvPolynomial V ℤ) := by
    intro c t y a b ha hb
    exact mono (by nlinarith) (hmul (hmul (hX c) (house_pow_le_pow_house b (hX t))) (house_pow_le_pow_house a (hX y)))
  have hP : ∀ (c : Fin (g + 1) × Fin (g + 1) → V) (t y : V),
      main_estimates_and_descent (2 * g + 1 + (g + 1) ^ 2) (∑ index_map_fin2_to_fin7 : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (c index_map_fin2_to_fin7) *
        MvPolynomial.X t ^ (index_map_fin2_to_fin7.2 : ℕ) * MvPolynomial.X y ^ (index_map_fin2_to_fin7.1 : ℕ) : MvPolynomial V ℤ) := by
    intro c t y
    have h := hsum (Finset.univ : Finset (Fin (g + 1) × Fin (g + 1))) _
      (fun index_map_fin2_to_fin7 _ => log_height_bound_2 (c index_map_fin2_to_fin7) t y index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2 (Nat.lt_succ_iff.mp index_map_fin2_to_fin7.1.2)
        (Nat.lt_succ_iff.mp index_map_fin2_to_fin7.2.2))
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using h
  have hB : ∀ (c : Fin (g + 1) → V) (t : V),
      main_estimates_and_descent (2 * g + 2) (∑ b : Fin (g + 1), MvPolynomial.X (c b) * MvPolynomial.X t ^ (b : ℕ) :
        MvPolynomial V ℤ) := by
    intro c t
    have h := hsum (Finset.univ : Finset (Fin (g + 1))) _
      (fun b _ => mono (a := 1 + (b : ℕ) * 1) (b := g + 1) (by have := b.2; omega)
        (hmul (hX (c b)) (house_pow_le_pow_house b (hX t))))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact mono (by omega) h
  rcases r with _ | i | ⟨i, f⟩ | u
  · exact mono (Nat.one_le_iff_ne_zero.mpr (by positivity)) (hX _)
  · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := 2 * g + 3 + (g + 1) ^ 2 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact mono (by nlinarith) (hmul (hB _ _) (hX _))
    · exact mono (by nlinarith) (hP _ _ _)
  · refine mono (a := g + 1 + 1) (by nlinarith) (hsub ?_ ?_)
    · exact hmul (h_aeval_eq_6 _ (hb u)) (hX _)
    · exact mono (by omega) (h_aeval_eq_6 _ (ha u))

private def evaluation_map_heights_valuations_kahler {L M φ U : Type} [Zero L] (eval_option_sum image_of_X_in_quotient : M → L) (w_map : M × φ → L) (exp_to_GL : U → L) :
    M ⊕ graded_piece_type_heights_valuations_kahler M φ U → L
  | .inl i => eval_option_sum i
  | .inr none => 0
  | .inr (some (.inl i)) => image_of_X_in_quotient i
  | .inr (some (.inr (.inl p))) => w_map p
  | .inr (some (.inr (.inr u))) => exp_to_GL u

private def variable_coefficient_map {F : Type} (g : ℕ) {φ S : Type} (c₀ : Fin (g + 1) × Fin (g + 1) → F)
    (combined_param : φ × Fin (g + 1) × Fin (g + 1) → F) (tower_height_base : φ × Fin (g + 1) → F) (cS : S → F) :
    variable_index_type_heights_valuations_kahler g φ S → F
  | .inl index_map_fin2_to_fin7 => c₀ index_map_fin2_to_fin7
  | .inr (.inl p) => combined_param p
  | .inr (.inr (.inl p)) => tower_height_base p
  | .inr (.inr (.inr s)) => cS s

open MvPolynomial in
theorem main_growth_bound_theorem_heights_valuations_kahler : main_theorem_part_one_heights_valuations_kahler := by
  intro hV h_alg_indep_basis h_l1_norm_height hE G hG hR F K _ _ _ _ P₀ t y D g H A M φ _ _ _ _ _ P q Φ 𝒰 S infimum_related_value h_diff_det_2 total_coeff_degree h_approx_bound_10
    hcard hrep h𝒰 hS
  classical
  obtain ⟨hVr, -⟩ := hV F K
  obtain ⟨ht_result, hr_applied⟩ := hR F K P₀ t y D g H infimum_related_value h_diff_det_2 total_coeff_degree h_approx_bound_10
  have hH : 0 ≤ H := (nonneg_approximation_height_valuation P₀).trans h_approx_bound_10
  obtain ⟨h_cutoff_estimate, subordinate_pair_2, h_t_sq_ge_9, h_growth_bound_6⟩ := iterate_growth_bounds_height_valuation_derivations_3 h_alg_indep_basis hG g
  obtain ⟨hN1, hN2, h_scaled_bound_6, ideal_power_membership_2, prime_ideal_div_tools, n_le_iterate, field_extension_transfer⟩ := height_bound_chain_height_valuation_derivations_3 g (G g) (G^[3] g) (Fintype.card M)
    (Fintype.card φ) 𝒰.card S.card (G^[40] g) hcard h_cutoff_estimate subordinate_pair_2 h_t_sq_ge_9 h_growth_bound_6
  have cons_le_sum_pairs : ∀ O : upper_range_set F K, valuation_apply_x O 0 = 0 := fun O => by
    obtain ⟨ψ, hψ, -⟩ := hVr O
    simpa using (hψ 0).symm
  have eventually_nhdd := hrep
  choose Af algebraic_dependence_decomposition h_b_stable auxiliary_result h_choice_2 h_height_bound_24 choose_extra h_rep_property using hrep
  have hq : ∀ u : {u // u ∈ 𝒰}, ∃ a b : MvPolynomial (M × φ) ℤ, main_estimates_and_descent g a ∧ main_estimates_and_descent g b ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b ≠ 0 ∧
      aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) b * (u : P.L) =
        aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) a :=
    fun u => (h𝒰 u u.2).2
  choose val_in_ring_of_int geometric_sum_def term_sejcpr h_bounded_height_3n b_ne_zero_x hab using hq
  have hane : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (val_in_ring_of_int u) ≠ 0 := by
    intro u h
    rw [← hab u] at h
    exact (h𝒰 u u.2).1 ((mul_eq_zero.mp h).resolve_left (b_ne_zero_x u))
  set forcing_index_type : K := (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y with h_diag
  have h_forcing_ne_zero : forcing_index_type ≠ 0 := derivative_nonvanishing_at_separable_root infimum_related_value
  obtain ⟨h_total_degree_bound_3, h_deriv_degree_bound⟩ := derivative_degree_bound_coefficient P₀ g total_coeff_degree
  have h_eval_membership_2 : homogeneous_eval_membership_relation F t y g (H + g + 1) forcing_index_type := by
    refine ⟨derivative P₀, 1, one_ne_zero, h_total_degree_bound_3, by simp, fun i j => ?_, fun j => ?_,
      by simp [h_diag]⟩
    · rw [h_deriv_degree_bound]
      by_cases hi : i + 1 ≤ g
      · rw [mul_comm]
        refine (height_nat_mul_le _ _).trans ?_
        have := coeff_height_le_bound P₀ (i + 1) j
        have : ((i + 1 : ℕ) : ℝ) ≤ g := by exact_mod_cast hi
        linarith
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := P₀) (by have := total_coeff_degree.1; omega),
          Polynomial.coeff_zero, zero_mul, (height_zero_one).1]
        positivity
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp only [(height_zero_one).1, (height_zero_one).2] <;> positivity
  obtain ⟨-, h_sum_inverse⟩ := hR F K P₀ t y D g (H + g + 1) infimum_related_value h_diff_det_2 total_coeff_degree (by linarith)
  have h_nested_sum_nonneg : ∀ f, aeval t (algebraic_dependence_decomposition f) ≠ 0 := fun f h => infimum_related_value.transcendental ⟨algebraic_dependence_decomposition f, h_b_stable f, h⟩
  have h_eval_membership_3 : ∀ f, homogeneous_eval_membership_relation F t y g H (aeval t (algebraic_dependence_decomposition f)) := by
    intro f
    refine ⟨Polynomial.C (algebraic_dependence_decomposition f), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
      fun j => ?_, by simp⟩
    · rw [Polynomial.coeff_C]; split_ifs
      · exact h_choice_2 f
      · simp
    · rw [Polynomial.coeff_C]; split_ifs
      · exact choose_extra f j
      · simp [(height_zero_one).1, hH]
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [(height_zero_one).1, (height_zero_one).2, hH]
  let f_upper_range : K → Set (upper_range_set F K) := fun a =>
    {O | (G g : ℝ) * (1 + H + ht (valuation_apply_x O t) + ht (valuation_apply_x O y)) < ht (valuation_apply_x O a)}
  let B : Set (upper_range_set F K) := {O | ¬(t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ∪
    {O | valuation_apply_x O forcing_index_type = 0} ∪ ⋃ f, ({O | valuation_apply_x O (aeval t (algebraic_dependence_decomposition f)) = 0} ∪ f_upper_range (Φ f))
  have h_extra_27 : ∀ f, (f_upper_range (Φ f)).encard ≤ G g := by
    intro f
    by_cases hf : Φ f = 0
    · have : f_upper_range (Φ f) = ∅ := by
        ext O
        simp only [f_upper_range, hf, cons_le_sum_pairs, (height_zero_one).1, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_lt]
        have := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O t); have := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O y)
        positivity
      rw [this, Set.encard_empty]; simp
    · exact (Set.encard_le_encard fun O hO => Or.inr hO).trans
        ((hr_applied _ _ (eventually_nhdd f) (eventually_nhdd f)).2.1 hf)
  have card_b_le_g : B.encard ≤ (G^[40] g : ℕ) := by
    have h1 : ({O : upper_range_set F K | valuation_apply_x O forcing_index_type = 0}).encard ≤ G g :=
      (Set.encard_le_encard fun O hO => Or.inl hO).trans ((h_sum_inverse _ _ h_eval_membership_2 h_eval_membership_2).2.1 h_forcing_ne_zero)
    have h2 : ∀ f, ({O : upper_range_set F K | valuation_apply_x O (aeval t (algebraic_dependence_decomposition f)) = 0} ∪ f_upper_range (Φ f)).encard ≤
        (G g + G g : ℕ) :=
      fun f => (Set.encard_union_le _ _).trans (by
        push_cast
        exact add_le_add ((Set.encard_le_encard fun O hO => Or.inl hO).trans
          ((hr_applied _ _ (h_eval_membership_3 f) (h_eval_membership_3 f)).2.1 (h_nested_sum_nonneg f))) (h_extra_27 f))
    refine (Set.encard_union_le _ _).trans ((add_le_add
      ((Set.encard_union_le _ _).trans (add_le_add ht_result h1)) (encard_union_bound_height_valuation_derivations_3 _ _ h2)).trans ?_)
    exact_mod_cast h_scaled_bound_6
  have h_bivariate_bound_2 : ∀ O : upper_range_set F K, t ∈ O.1 → y ∈ O.1 → ∀ Q : F[X][X], bounded_bivariate_polynomial Q g →
      Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
    intro O ht hy Q hQ
    rw [← bivariate_poly_eval2_sum Q g hQ t y]
    exact sum_mem fun index_map_fin2_to_fin7 _ => mul_mem (mul_mem (O.2.1 _) (pow_mem ht _)) (pow_mem hy _)
  have h_aeval_in_open : ∀ O : upper_range_set F K, t ∈ O.1 → ∀ Q : F[X], Q.natDegree ≤ g → aeval t Q ∈ O.1 := by
    intro O ht Q hQ
    rw [← aeval_univ_poly_sum_repeat Q g hQ t]
    exact sum_mem fun b _ => mul_mem (O.2.1 _) (pow_mem ht _)
  have cone_satisfaction : ∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f ∈ O.1, D f ∈ O.1) ∧ valuation_apply_x O forcing_index_type ≠ 0 ∧
      (∀ f, valuation_apply_x O (aeval t (algebraic_dependence_decomposition f)) ≠ 0) ∧
      (∀ f, ht (valuation_apply_x O (Φ f)) ≤ G g * (1 + H + ht (valuation_apply_x O t) + ht (valuation_apply_x O y))) := by
    intro O hO
    simp only [B, f_upper_range, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not, not_lt] at hO
    exact ⟨hO.1.1.1, hO.1.1.2.1, hO.1.1.2.2, hO.1.2, fun f => (hO.2 f).1, fun f => (hO.2 f).2⟩
  have h_iff_membership : ∀ O, O ∉ B → ∀ f, Φ f ∈ O.1 := by
    intro O hO f
    obtain ⟨ht, hy, -, -, h_special_eigvec, -⟩ := cone_satisfaction O hO
    obtain ⟨ψ, -, -, hinv⟩ := hVr O
    have : Φ f = (aeval t (algebraic_dependence_decomposition f))⁻¹ * (Af f).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← h_rep_property f, inv_mul_cancel_left₀ (h_nested_sum_nonneg f)]
    rw [this]
    exact mul_mem (hinv _ (h_special_eigvec f)) (h_bivariate_bound_2 O ht hy _ (auxiliary_result f))
  let c : variable_index_type_heights_valuations_kahler g φ {c // c ∈ S} → F := variable_coefficient_map g (fun index_map_fin2_to_fin7 => (P₀.coeff index_map_fin2_to_fin7.1).coeff index_map_fin2_to_fin7.2)
    (fun p => ((Af p.1).coeff p.2.1).coeff p.2.2) (fun p => (algebraic_dependence_decomposition p.1).coeff p.2) fun s => s.1
  let co : P.L → graded_piece_type_heights_valuations_kahler M φ {u // u ∈ 𝒰} := fun u =>
    if h : u ∈ 𝒰 then some (.inr (.inr ⟨u, h⟩)) else none
  let 𝒲 : Finset (MvPolynomial (M × φ) F) :=
    Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (val_in_ring_of_int u)) ∪
      Finset.univ.image (fun u : {u // u ∈ 𝒰} => map (Int.castRingHom F) (geometric_sum_def u))
  have mv_poly_property : ∀ (w : M × φ → P.L) (Q : MvPolynomial (M × φ) ℤ),
      aeval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have h_poly_claim : ∀ (w : M × φ → F) (Q : MvPolynomial (M × φ) ℤ),
      eval w (map (Int.castRingHom F) Q) = aeval w Q := by
    intro w Q
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]
  refine ⟨variable_index_type_heights_valuations_kahler g φ {c // c ∈ S}, graded_piece_type_heights_valuations_kahler M φ {u // u ∈ 𝒰}, inferInstance, inferInstance,
    inferInstance, graded_polynomial_map (S := {c // c ∈ S}) g val_in_ring_of_int geometric_sum_def, c, co, 𝒲, B, ?_, fun r => ?_, ?_, ?_,
    ?_, ?_, card_b_le_g, ?_, ?_⟩
  · calc Fintype.card (variable_index_type_heights_valuations_kahler g φ {c // c ∈ S} ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ {u // u ∈ 𝒰})
        = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
          S.card + Fintype.card M +
            (Fintype.card M + Fintype.card M * Fintype.card φ + 𝒰.card + 1) := by
          simp [variable_index_type_heights_valuations_kahler, graded_piece_type_heights_valuations_kahler, Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
          ring
      _ ≤ _ := hN1
  · exact (h_l1_norm_height _ Unit (3 * (g + 2) ^ 2) (G^[40] g) _ 0).1 hN2
      (graded_poly_degree_bound h_l1_norm_height g val_in_ring_of_int geometric_sum_def term_sejcpr h_bounded_height_3n r)
  · intro b hb
    exact ⟨.inr (.inr (.inr ⟨b, hb⟩)), rfl⟩
  · have hcj : ∀ j, ht (c j) ≤ H := by
      rintro (index_map_fin2_to_fin7 | p | p | s)
      · exact (coeff_height_le_bound P₀ _ _).trans h_approx_bound_10
      · exact h_height_bound_24 _ _ _
      · exact choose_extra _ _
      · exact (hS s.1 s.2).2
    have morphism_evaluation_at_points : Fintype.card (variable_index_type_heights_valuations_kahler g φ {c // c ∈ S}) ≤ G^[40] g := by
      calc Fintype.card (variable_index_type_heights_valuations_kahler g φ {c // c ∈ S})
          = (g + 1) * (g + 1) + Fintype.card φ * ((g + 1) * (g + 1)) + Fintype.card φ * (g + 1) +
            S.card := by
            simp [variable_index_type_heights_valuations_kahler, Fintype.card_sum, Fintype.card_prod]
            ring
        _ ≤ _ := field_extension_transfer
    calc ∑ j, ht (c j) ≤ ∑ _j : variable_index_type_heights_valuations_kahler g φ {c // c ∈ S}, (1 + H) :=
          Finset.sum_le_sum fun j _ => by linarith [hcj j]
      _ = (Fintype.card (variable_index_type_heights_valuations_kahler g φ {c // c ∈ S}) : ℝ) * (1 + H) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (G^[40] g : ℝ) * (1 + H) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast morphism_evaluation_at_points) (by linarith)
  · refine (Finset.card_union_le _ _).trans (le_trans
      (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
      ideal_power_membership_2)
  · intro h hh
    simp only [𝒲, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨((map_total_degree_leq _ _).trans (term_sejcpr u).1).trans prime_ideal_div_tools,
        by rw [mv_poly_property]; exact hane u⟩
    · exact ⟨((map_total_degree_leq _ _).trans (h_bounded_height_3n u).1).trans prime_ideal_div_tools,
        by rw [mv_poly_property]; exact b_ne_zero_x u⟩
  · intro O hO
    obtain ⟨ht, hy, hD, -⟩ := cone_satisfaction O hO
    exact ⟨ht, hy, h_iff_membership O hO, hD⟩
  · intro x z hx hz h_5
    have hxg := fun i => cone_satisfaction (x i) (hx i)
    have hmem : ∀ i, ∀ f ∈ (x i).1,
        P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = valuation_apply_x (x i) f :=
      fun i f hf => by simpa using hz.mem (.inr i) f hf
    have section_bundle_quotient_2 : ∀ p : M × φ, P.x (.inr p.1) (Φ p.2) ∈ z.A :=
      fun p => (hmem p.1 (Φ p.2) (h_iff_membership _ (hx p.1) p.2)).1
    have orthogonality_sum : (fun p : M × φ => z.val (P.x (.inr p.1) (Φ p.2))) =
        fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2) :=
      funext fun p => (hmem p.1 (Φ p.2) (h_iff_membership _ (hx p.1) p.2)).2
    have lex_value_group : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (val_in_ring_of_int u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (val_in_ring_of_int u)) =
          aeval (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) (val_in_ring_of_int u) := by
      intro u; rw [← orthogonality_sum]; exact val_aeval_on_A z _ section_bundle_quotient_2 (val_in_ring_of_int u)
    have h_bounded_3 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (geometric_sum_def u) ∈ z.A ∧
        z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (geometric_sum_def u)) =
          aeval (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) (geometric_sum_def u) := by
      intro u; rw [← orthogonality_sum]; exact val_aeval_on_A z _ section_bundle_quotient_2 (geometric_sum_def u)
    have applied : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) (val_in_ring_of_int u) ≠ 0 := by
      intro u
      have := h_5 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [h_poly_claim] at this
    have h_bound_60 : ∀ u : {u // u ∈ 𝒰}, aeval (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) (geometric_sum_def u) ≠ 0 := by
      intro u
      have := h_5 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      rwa [h_poly_claim] at this
    have h_u_leq_abs_a : ∀ u : {u // u ∈ 𝒰}, (u : P.L) ∈ z.A ∧
        z.val (u : P.L) * z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (geometric_sum_def u)) =
          z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (val_in_ring_of_int u)) := by
      intro u
      have corollary_Q : z.val (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (geometric_sum_def u)) ≠ 0 := by
        rw [(h_bounded_3 u).2]; exact h_bound_60 u
      have hinv := hz.inv _ (h_bounded_3 u).1 corollary_Q
      have hu : (u : P.L) = (aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (geometric_sum_def u))⁻¹ *
          aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) (val_in_ring_of_int u) := by
        rw [← hab u, inv_mul_cancel_left₀ (b_ne_zero_x u)]
      have h_u_leq_abs_a : (u : P.L) ∈ z.A := by rw [hu]; exact z.A.mul_mem hinv (lex_value_group u).1
      refine ⟨h_u_leq_abs_a, ?_⟩
      rw [← val_mul_on_A_heights_valuations_kahler z h_u_leq_abs_a (h_bounded_3 u).1, mul_comm, hab u]
    let W : M ⊕ graded_piece_type_heights_valuations_kahler M φ {u // u ∈ 𝒰} → P.L := evaluation_map_heights_valuations_kahler (fun i => P.x (.inr i) t)
      (fun i => P.x (.inr i) y) (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) fun u => (u : P.L)
    have h_complexity_bound : ∀ l, W l ∈ z.A := by
      rintro (i | _ | i | p | u)
      · exact (hmem i t (hxg i).1).1
      · exact z.A.zero_mem
      · exact (hmem i y (hxg i).2.1).1
      · exact section_bundle_quotient_2 p
      · exact (h_u_leq_abs_a u).1
    have h_generic : ∀ s t', P.pd (.inr s) (W (.inl t')) = if s = t' then 1 else 0 := by
      intro s t'
      simp only [W, evaluation_map_heights_valuations_kahler, P.pd_diagonal, h_diff_det_2, map_one, Sum.inr.injEq]
    have heq : ∀ r, aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
        (graded_polynomial_map (S := {c // c ∈ S}) g val_in_ring_of_int geometric_sum_def r) = 0 := by
      rintro (_ | i | ⟨i, f⟩ | u)
      · simp [graded_polynomial_map, W, evaluation_map_heights_valuations_kahler]
      · refine (?_ : _ = P.x (.inr i) (P₀.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)).trans
          (by rw [infimum_related_value.root, map_zero])
        rw [← bivariate_poly_eval2_sum P₀ g total_coeff_degree t y]
        simp [graded_polynomial_map, W, evaluation_map_heights_valuations_kahler, c, variable_coefficient_map, map_sum, map_mul, map_pow, AlgHom.commutes]
      · have hK : (∑ b : Fin (g + 1), algebraMap F K ((algebraic_dependence_decomposition f).coeff b) * t ^ (b : ℕ)) * Φ f -
            ∑ index_map_fin2_to_fin7 : Fin (g + 1) × Fin (g + 1), algebraMap F K (((Af f).coeff index_map_fin2_to_fin7.1).coeff index_map_fin2_to_fin7.2) *
              t ^ (index_map_fin2_to_fin7.2 : ℕ) * y ^ (index_map_fin2_to_fin7.1 : ℕ) = 0 := by
          rw [aeval_univ_poly_sum_repeat (algebraic_dependence_decomposition f) g (h_choice_2 f) t, bivariate_poly_eval2_sum (Af f) g (auxiliary_result f) t y, h_rep_property f,
            sub_self]
        have := congrArg (P.x (.inr i)) hK
        simp only [map_sub, map_mul, map_sum, map_pow, AlgHom.commutes, map_zero] at this
        rw [← this]
        simp [graded_polynomial_map, W, evaluation_map_heights_valuations_kahler, c, variable_coefficient_map]
      · have := hab u
        simp [graded_polynomial_map, W, evaluation_map_heights_valuations_kahler, MvPolynomial.aeval_rename, Function.comp_def, this]
    have h_w_ne_zero : ∀ k, Sum.elim (fun j => algebraMap F P.L (c j)) W k ∈ z.A := by
      rintro (j | l)
      · exact (hz.const _).1
      · exact h_complexity_bound l
    have hwv : (fun k => z.val (Sum.elim (fun j => algebraMap F P.L (c j)) W k)) =
        Sum.elim c fun l => z.val (W l) := by
      funext k; rcases k with j | l
      · exact (hz.const _).2
      · rfl
    have h_valuation_filtration : ∀ Q : MvPolynomial
        (variable_index_type_heights_valuations_kahler g φ {c // c ∈ S} ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ {u // u ∈ 𝒰}) ℤ,
        aeval (Sum.elim c fun l => z.val (W l)) Q =
          z.val (aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W) Q) := by
      intro Q; rw [← hwv]; exact (val_aeval_on_A z _ h_w_ne_zero Q).2.symm
    have det_bound_divisibility : (Matrix.of fun i j => aeval (Sum.elim c fun l => z.val (W l))
        (pderiv (.inr (.inr j)) (graded_polynomial_map (S := {c // c ∈ S}) g val_in_ring_of_int geometric_sum_def i))).det ≠ 0 := by
      obtain ⟨d0, vanishing_on_invertible_R_matrices, fderiv_phi_at_identity, du⟩ := pderiv_diagonal_values (S := {c // c ∈ S}) g val_in_ring_of_int geometric_sum_def
      refine matrix_determinant_nonzero_via_rank_condition _ graded_piece_rank (fun r j iterated_ratio_eq_g hrk => ?_) (fun r => ?_)
      · simp only [Matrix.of_apply, pderiv_off_diagonal_zero g val_in_ring_of_int geometric_sum_def r j iterated_ratio_eq_g hrk, map_zero]
      · rcases r with _ | i | ⟨i, f⟩ | u
        · simp [Matrix.of_apply, d0]
        · rw [Matrix.of_apply, vanishing_on_invertible_R_matrices, h_valuation_filtration]
          have hK := congrArg (P.x (.inr i)) (derivative_bivariate_eval2_sum P₀ g total_coeff_degree t y)
          rw [← h_diag] at hK
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ index_map_fin2_to_fin7 : Fin (g + 1) × Fin (g + 1), MvPolynomial.X (.inl (.inl index_map_fin2_to_fin7)) *
                MvPolynomial.X (.inr (.inl i)) ^ (index_map_fin2_to_fin7.2 : ℕ) *
                (((index_map_fin2_to_fin7.1 : ℕ) : MvPolynomial
                  (variable_index_type_heights_valuations_kahler g φ {c // c ∈ S} ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ {u // u ∈ 𝒰}) ℤ) *
                  MvPolynomial.X (.inr (.inr (some (.inl i)))) ^ ((index_map_fin2_to_fin7.1 : ℕ) - 1))) =
                P.x (.inr i) forcing_index_type := by
            rw [← hK]
            simp [W, evaluation_map_heights_valuations_kahler, c, variable_coefficient_map, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i forcing_index_type (h_bivariate_bound_2 _ (hxg i).1 (hxg i).2.1 _ h_total_degree_bound_3)).2]
          exact (hxg i).2.2.2.1
        · rw [Matrix.of_apply, fderiv_phi_at_identity, h_valuation_filtration]
          have e : MvPolynomial.aeval (Sum.elim (fun j => algebraMap F P.L (c j)) W)
              (∑ b : Fin (g + 1), MvPolynomial.X (.inl (.inr (.inr (.inl (f, b))))) *
                MvPolynomial.X (.inr (.inl i)) ^ (b : ℕ) :
                MvPolynomial (variable_index_type_heights_valuations_kahler g φ {c // c ∈ S} ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ {u // u ∈ 𝒰}) ℤ) =
                P.x (.inr i) (Polynomial.aeval t (algebraic_dependence_decomposition f)) := by
            rw [← aeval_univ_poly_sum_repeat (algebraic_dependence_decomposition f) g (h_choice_2 f) t]
            simp [W, evaluation_map_heights_valuations_kahler, c, variable_coefficient_map, map_sum, map_mul, map_pow, AlgHom.commutes]
          rw [e, (hmem i _ (h_aeval_in_open _ (hxg i).1 _ (h_choice_2 f))).2]
          exact (hxg i).2.2.2.2.1 f
        · rw [Matrix.of_apply, du, h_valuation_filtration, MvPolynomial.aeval_rename]
          have e : (Sum.elim (fun j => algebraMap F P.L (c j)) W ∘
              fun p : M × φ => (Sum.inr (Sum.inr (some (Sum.inr (Sum.inl p)))) :
                variable_index_type_heights_valuations_kahler g φ {c // c ∈ S} ⊕ M ⊕ graded_piece_type_heights_valuations_kahler M φ {u // u ∈ 𝒰})) =
              fun p : M × φ => P.x (.inr p.1) (Φ p.2) := rfl
          rw [e, (h_bounded_3 u).2]
          exact h_bound_60 u
    have h_dual_result_2 := implicit_function_jacobian_criterion z (graded_polynomial_map (S := {c // c ∈ S}) g val_in_ring_of_int geometric_sum_def) c W
      (fun s => P.pd (.inr s)) (fun j => hz.const _) h_complexity_bound (fun s l => hz.upper_range_set_is_closed _ _ (h_complexity_bound l)) h_generic
      heq det_bound_divisibility
    refine ⟨fun u hu => ⟨(h_u_leq_abs_a ⟨u, hu⟩).1, fun h0 => ?_⟩, fun l => z.val (W l),
      fun s l => z.val (P.pd (.inr s) (W l)), h_dual_result_2, fun i => (hmem i t (hxg i).1).2,
      fun u hu => ?_, ?_⟩
    · have := (h_u_leq_abs_a ⟨u, hu⟩).2
      rw [h0, zero_mul, (lex_value_group ⟨u, hu⟩).2] at this
      exact applied ⟨u, hu⟩ this.symm
    · simp only [co, hu, ↓reduceDIte]
      exact ⟨rfl, fun s => rfl⟩
    · have ht' : ∀ i, z.val (P.x (.inr i) t) = valuation_apply_x (x i) t := fun i => (hmem i t (hxg i).1).2
      have hy' : ∀ i, z.val (P.x (.inr i) y) = valuation_apply_x (x i) y := fun i => (hmem i y (hxg i).2.1).2
      have diagonalize_cover_result : ∀ p : M × φ, z.val (P.x (.inr p.1) (Φ p.2)) = valuation_apply_x (x p.1) (Φ p.2) :=
        fun p => congrFun orthogonality_sum p
      have hsum : ∑ l, ht (z.val (W l)) = ∑ i, ht (valuation_apply_x (x i) t) + (0 + (∑ i, ht (valuation_apply_x (x i) y) +
          (∑ p : M × φ, ht (valuation_apply_x (x p.1) (Φ p.2)) +
            ∑ u : {u // u ∈ 𝒰}, ht (z.val (u : P.L))))) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_option, W, evaluation_map_heights_valuations_kahler, ht', hy', diagonalize_cover_result,
          (val_preserves_zero_one z).1, (height_zero_one).1]
      rw [hsum]
      have hM : Fintype.card M ≤ g := by omega
      have hφ : Fintype.card φ ≤ g := by omega
      have hU : Fintype.card {u // u ∈ 𝒰} ≤ g := by simp; omega
      refine (sum_bound_by_product g (G g) H hM hφ hU hH (fun i => ht (valuation_apply_x (x i) t))
        (fun i => ht (valuation_apply_x (x i) y)) (fun p => ht (valuation_apply_x (x p.1) (Φ p.2)))
        (fun u => ht (z.val (u : P.L))) (fun _ => ht_nonneg_heights_valuations_kahler_3 _) (fun _ => ht_nonneg_heights_valuations_kahler_3 _)
        (fun p => ?_) (fun u => ?_)).trans ?_
      · have := (hxg p.1).2.2.2.2.2 p.2
        have e : (1 + H + ht (valuation_apply_x (x p.1) t) + ht (valuation_apply_x (x p.1) y)) =
            1 + H + (ht (valuation_apply_x (x p.1) t) + ht (valuation_apply_x (x p.1) y)) := by ring
        rw [e] at this; exact this
      · have corollary_Q := h_bound_60 u
        have hq : z.val (u : P.L) = aeval (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) (val_in_ring_of_int u) *
            (aeval (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) (geometric_sum_def u))⁻¹ := by
          rw [← (lex_value_group u).2, ← (h_u_leq_abs_a u).2, (h_bounded_3 u).2, mul_inv_cancel_right₀ corollary_Q]
        rw [hq]
        refine (ht_mul_le_valuation_height_bounds_5 _ _).trans ?_
        rw [height_inv_eq_height_valuation_derivations_3]
        have h1 := hE F (M × φ) g (val_in_ring_of_int u) (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) (term_sejcpr u)
        have h2 := hE F (M × φ) g (geometric_sum_def u) (fun p : M × φ => valuation_apply_x (x p.1) (Φ p.2)) (h_bounded_height_3n u)
        linarith
      · refine mul_le_mul_of_nonneg_right (by exact_mod_cast n_le_iterate) ?_
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          add_nonneg (ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x (x i) t)) (ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x (x i) y))
        linarith

end valuation_height_bounds_4.heights_valuations_kahler
