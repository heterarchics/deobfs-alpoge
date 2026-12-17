module
public import Proofs.diophantine_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
open NumberField Height Real Module Polynomial IntermediateField bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_conjectures valuation_height_bounds_4.heights_valuations_kahler

def bounded_height_rational_points (P : ℚ[X][X]) (J : ℝ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J ∧ P.evalEval z.1 z.2 = 0

def counting_bound_property_monic_lift_counting_bound (Q : ℚ[X][X] → Prop) (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (K : Type) [Field K] [Algebra ℚ K]
  (P : ℚ[X][X]) (x y : K) (T : Finset (ℚ × ℚ)), 0 ≤ J → transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K → 1 ≤ kaehler_differential_rank ℚ K → entropy_axioms_full P x y → bounded_bivariate_polynomial P n →
    P.IsPrimitive → Q P → bounded_height_rational_points P J T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

def field_extension_evaluation_tools (G : ℕ → ℕ) : Prop := counting_bound_property_monic_lift_counting_bound (fun _ => True) G

def square_factorization_property {k : Type} [Field k] (S : k → Prop) (d n : ℕ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℚ), bounded_degree_poly_pair S d n A B ∧ bounded_degree_poly_pair S d n A' B ∧
    (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z.1 ∉ E →
      B.eval (z.1 : k) ≠ 0 ∧ (A'.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)) ^ 2 =
        ∏ a, (A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k) - e a)

def transcendence_degree_zero_condition : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (s : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K → ℚ⟮s⟯ = ⊤ → kaehler_differential_rank ℚ K = 0

def valuation_submodule_rank_bound : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (n : ℕ) (J : ℝ)
  (T : Finset (ℚ × ℚ)), P.Monic → entropy_axioms_full P x y → kaehler_differential_rank ℚ K = 1 → bounded_bivariate_polynomial P n → P.evalEval x₀ y₀ = 0 →
    (derivative P).evalEval x₀ y₀ ≠ 0 → bounded_height_rational_points P J T →
      square_factorization_property (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def vanishing_weight_condition (G : ℕ → ℕ) : Prop := ∀ (d n : ℕ) (J : ℝ) (T : Finset (ℚ × ℚ)), d ≤ n → 1 ≤ J →
  (∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J) → square_factorization_property (k := AlgebraicClosure ℚ) (fun _ => True) d n T →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), number_field_bounded_rank_discriminant (G n) (G n * J) F ∧
      square_factorization_property (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def common_zeros_bound : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → bounded_bivariate_polynomial P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0}.encard ≤ (16 * n ^ 3 : ℕ)

def height_and_cardinality_bounds (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (ℚ × ℚ)) (F : Type) [Field F]
  [NumberField F], 1 ≤ J → P.Monic → Irreducible P → bounded_bivariate_polynomial P n → bounded_height_rational_points P J T → number_field_bounded_rank_discriminant n J F →
    square_factorization_property (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure lift_structure_monic_lift_counting_bound : Prop where
  line : valuation_submodule_rank_formula_heights_valuations_kahler → transcendence_degree_zero_condition
  model : power_series_hahn_embedding → valuation_submodule_existence → order_ge_submodule → integral_dependence_and_valuation → transcendence_degree_zero_condition → valuation_submodule_rank_bound
  uniformly_bounded_implies_bounded_on_product : ∀ G G', Lift G G' → height_aeval_bounds G → vanishing_weight_condition G'
  common : common_zeros_bound
  lift_preserves_zero_set_cardinality_bound_monic_lift_counting_bound : common_zeros_bound → cardinality_bound_conjecture_height_bound_conjectures_2 → ∀ G G', Lift G G' → line_counting_bound G → height_and_cardinality_bounds G'
  monic : valuation_submodule_rank_bound → common_zeros_bound → ∀ G G', Lift G G' → zero_set_cardinality_bound_heights_valuations_kahler G → vanishing_weight_condition G → height_and_cardinality_bounds G →
    counting_bound_property_monic_lift_counting_bound Monic G'
  eval_succ_poly : ∀ G G', Lift G G' → counting_bound_property_monic_lift_counting_bound Monic G → field_extension_evaluation_tools G'

theorem lift_structure_monic_lift_counting_bound.lift_iterate_property (s : lift_structure_monic_lift_counting_bound) (degree_plus_one_le_val_plus_bound : valuation_submodule_rank_formula_heights_valuations_kahler) (branch : power_series_hahn_embedding) (submodule_order_ge : valuation_submodule_existence)
    (elliptic_curve_set : order_ge_submodule) (fraction : integral_dependence_and_valuation) (meet : cardinality_bound_conjecture_height_bound_conjectures_2) {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (zero : height_aeval_bounds G)
    (count : line_counting_bound G) (high : lift_chain_structure G zero_set_cardinality_bound_heights_valuations_kahler) : lift_chain_structure (iterated_99_composition^[3] G) field_extension_evaluation_tools := by
  have up : ∀ i {G'}, (∀ b, iterated_99_composition^[i + 1] G b ≤ G' b) → Lift (iterated_99_composition^[i] G) G' := fun i _ hG => level_relation.lift (i := 0)
    ⟨h.iterate_f_omega_is_fast_growing i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' iterated_99_composition]; exact hG b⟩
  have u₁ := up 0 (h.iterate_f_omega_monotone 1 0)
  exact fun _ hG => s.eval_succ_poly _ _ (up 2 hG) (s.monic (s.model branch submodule_order_ge elliptic_curve_set fraction (s.line degree_plus_one_le_val_plus_bound))
    s.common _ _ (up 1 (h.iterate_f_omega_monotone 2 0)) (high _ (h.iterate_f_omega_monotone 0 1)) (s.uniformly_bounded_implies_bounded_on_product _ _ u₁ zero)
      (s.lift_preserves_zero_set_cardinality_bound_monic_lift_counting_bound s.common meet _ _ u₁ count))

end valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
