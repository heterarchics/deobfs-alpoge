module
public import Proofs.implicit_height_bound
public import Proofs.height_valuation_conjectures
public import Proofs.splitting_field_poly_factorization
public import Proofs.rational_points_bound
public import Proofs.pairwise_sum_squares_bound

@[expose] public section

namespace valuation_height_bounds_4.elliptic_curve_height_bounds
open NumberField Height Real Module Polynomial bounded_height_framework.height_bound_conjectures valuation_height_bounds_4.matrix_filtration_data

def poly_k (k : ℕ) : ℕ := 2 * (k + 3) ^ 2 * (k + 4) * (6 * k + 11)

def bound_expr_3 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (k e Λ : ℕ) : ℕ :=
  G (poly_k k) + B e ((2 * k + 8) * (G (poly_k k + e) * (1 + Λ) + e))

def total_bound_elliptic_curve_height_bounds_2 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N s e Λ : ℕ) : ℕ :=
  N * (bound_expr_3 G B (s - 2) e Λ + bound_expr_3 G B (s - 3) e Λ) + s

def base_case_bound_elliptic_curve_height_bounds_2 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ := bound_expr_3 G B 3 1 0 + 5

def bounded_log_height_count (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def nth_power_residue_condition {L : Type} [Field L] {k : ℕ} (N : ℕ) (ρ : Fin (k + 1) → L) (c : L) (X : Finset L) : Prop :=
  ∀ x ∈ X, prod_x_minus_elements ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * prod_x_minus_elements ρ x

def height_bound_from_growth_elliptic_curve_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, main_multivariable_approximation N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), good_tuple_condition_height_bound_conjectures_2 ρ →
    ∀ (c : L) (X : Finset L), nth_power_residue_condition N ρ c X → G (poly_k k) < X.card → ∃ x ∈ X,
      log_height_of_inverses ρ x + finrank ℚ L ≤
        (2 * k + 8) * (G (poly_k k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def sum_height_bound_from_growth (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, main_multivariable_approximation N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), good_tuple_condition_height_bound_conjectures_2 ρ →
    ∀ (c : L) (X : Finset L), nth_power_residue_condition N ρ c X → G (poly_k k) < X.card → sum_log_heights ρ ≤
      3 * (k + 1) * (2 * k + 8) * (G (poly_k k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def bounded_solution_set_size (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k Λ : ℕ, main_multivariable_approximation N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], log |(discr L : ℝ)| ≤ Λ →
    ∀ ρ : Fin (k + 1) → L, good_tuple_condition_height_bound_conjectures_2 ρ → ∀ (c : L) (X : Finset L), nth_power_residue_condition N ρ c X → X.card ≤ S k (finrank ℚ L) Λ

def bounded_squarefree_root_count (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s Λ : ℕ, adjusted_density_condition N s → ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤ Λ →
    ∀ f : F[X], Squarefree f → f.natDegree = s → Multiset.card f.roots = s →
      (nth_power_locus N f).encard ≤ B N s (finrank ℚ F) Λ

def bounded_rational_square_product (B : ℕ) : Prop := ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
  {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def combined_rational_square_bounds (B : ℕ) : Prop :=
  (∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ (B + 5 : ℕ)) ∧
  (∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) → A'.encard ≤ B) ∧
  (∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ (B + 5 : ℕ)) ∧
  (∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), B + 4 ≤ D → Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)) ∧
  ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) → {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def vojta_inequality_for_field (L : Type) [Field L] [NumberField L] (k R t : ℕ) (E : ℝ) : Prop :=
  ∀ ρ : Fin (k + 1) → L, good_tuple_condition_height_bound_conjectures_2 ρ → ∀ (x₀ : L) (X : Finset L), prod_x_minus_elements ρ x₀ ≠ 0 → (∀ x ∈ X, prod_x_minus_elements ρ x ≠ 0) →
    R < X.card → ∃ x ∈ X, log_height_of_inverses ρ x ≤ sum_of_weights_over_set (nonvanishing_set_of_rho ρ x \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀)) +
      (logHeight₁ x + logHeight₁ x₀ + sum_log_heights ρ + finrank ℚ L) / t + E

def log_height_product_formula : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (β : Fin (r + 1) → L), (∀ i, β i ≠ 0) →
  ∃ (a : InfinitePlace L → Fin (r + 1)) (b : FinitePlace L → Fin (r + 1)),
    logHeight β = ∑ w : InfinitePlace L, w.mult * log (w (β (a w))) + ∑ᶠ w : FinitePlace L, log (w (β (b w)))

def pairwise_height_sum_bound_elliptic_curve_height_bounds_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ : L),
  ∑ a, ∑ b, logHeight₁ (cons_zero_extend ρ a - cons_zero_extend ρ b) + ∑ b, logHeight₁ (x₀ - cons_zero_extend ρ b) +
      (logHeight₁ x + ∑ b, logHeight₁ (x - cons_zero_extend ρ b)) ≤
    (k + 3) ^ 2 * (logHeight₁ x + logHeight₁ x₀ + sum_log_heights ρ + finrank ℚ L)

def height_bound_framework_elliptic_curve_height_bounds_2 : Prop := log_height_product_formula → pairwise_height_sum_bound_elliptic_curve_height_bounds_2 →
  ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), general_height_bound_framework N Q err → ∀ k t g : ℕ, 0 < t →
    (k + 3) ^ 2 * t ≤ g → ∀ (L : Type) [Field L] [NumberField L], Q g (finrank ℚ L) →
      vojta_inequality_for_field L k (N g) t (err g (finrank ℚ L) (log |(discr L : ℝ)|))

def growth_implies_height_bound : Prop := height_one_bound_conjecture → cardinality_bound_conjecture_height_bound_conjectures_2 → ∀ G : ℕ → ℕ,
  (∀ (k : ℕ) (L : Type) [Field L] [NumberField L], vojta_inequality_for_field L k (G (poly_k k)) (2 * (k + 4) * (6 * k + 11))
    (G (poly_k k + finrank ℚ L) * (1 + log |(discr L : ℝ)|))) → height_bound_from_growth_elliptic_curve_height_bounds_2 G

def height_bound_implies_sum_and_size : Prop := height_one_bound_conjecture → ∀ G : ℕ → ℕ, height_bound_from_growth_elliptic_curve_height_bounds_2 G →
  sum_height_bound_from_growth G ∧ ∀ B, bounded_log_height_count B → bounded_solution_set_size (bound_expr_3 G B)

def size_bound_implies_squarefree_bound : Prop := polynomial_factorization_via_roots → polynomial_inversion_identity → ∀ G B, bounded_solution_set_size (bound_expr_3 G B) →
  bounded_squarefree_root_count (total_bound_elliptic_curve_height_bounds_2 G B)

def size_bound_implies_rational_square_bound : Prop := polynomial_factorization_via_roots → ∀ G B, bounded_solution_set_size (bound_expr_3 G B) → bounded_rational_square_product (base_case_bound_elliptic_curve_height_bounds_2 G B)

def implies_b_property : Prop := ∀ B, bounded_rational_square_product B → combined_rational_square_bounds B

def computable_composite_function : Prop := ∀ G B, Computable G → Computable₂ B →
  Computable fun p : ℕ × ℕ × ℕ × ℕ => total_bound_elliptic_curve_height_bounds_2 G B p.1 p.2.1 p.2.2.1 p.2.2.2

theorem implies_height_bound_framework_3_3 (h₁ : log_height_product_formula) (h₂ : pairwise_height_sum_bound_elliptic_curve_height_bounds_2) (h₃ : height_bound_framework_elliptic_curve_height_bounds_2) (h₄ : growth_implies_height_bound)
    (h₅ : height_bound_implies_sum_and_size) (h₆ : size_bound_implies_squarefree_bound) (h₇ : size_bound_implies_rational_square_bound) (h₈ : implies_b_property)
    (config : height_one_bound_conjecture) (meet : cardinality_bound_conjecture_height_bound_conjectures_2) (affine : polynomial_factorization_via_roots) (drop : polynomial_inversion_identity)
    {G : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (fibre : unconditional_height_bound_implicit_height_bound_framework G) (count : bounded_log_height_count B) :
    height_bound_from_growth_elliptic_curve_height_bounds_2 G ∧ sum_height_bound_from_growth G ∧ bounded_squarefree_root_count (total_bound_elliptic_curve_height_bounds_2 G B) ∧ bounded_rational_square_product (base_case_bound_elliptic_curve_height_bounds_2 G B) ∧
      combined_rational_square_bounds (base_case_bound_elliptic_curve_height_bounds_2 G B) := by
  have lower_bound_on_true_count : height_bound_from_growth_elliptic_curve_height_bounds_2 G := h₄ config meet G fun k L _ _ =>
    h₃ h₁ h₂ _ _ _ fibre k _ (poly_k k) (by positivity) (le_of_eq (by unfold poly_k; ring)) L trivial
  have twist := (h₅ config G lower_bound_on_true_count).2 B count
  exact ⟨lower_bound_on_true_count, (h₅ config G lower_bound_on_true_count).1, h₆ affine drop G B twist, h₇ affine G B twist, h₈ _ (h₇ affine G B twist)⟩

theorem bounded_squarefree_root_count.degree_bound_implies_property_elliptic_curve_height_bounds_2 {B : ℕ → ℕ → ℕ → ℕ → ℕ} (h : bounded_squarefree_root_count B) : bounded_rational_points_split := by
  intro F _ _ n hn
  refine ⟨B 2 n (finrank ℚ F) ⌈log |(discr F : ℝ)|⌉₊, fun f hd hs hr => h 2 n _ ?_ F (Nat.le_ceil _) f hs hd hr⟩
  unfold adjusted_density_condition main_multivariable_approximation
  split_ifs with h2
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : (n - 1) % 2 = 1))).gcd_eq_one]
    omega
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : n % 2 = 1))).gcd_eq_one]
    omega

theorem height_spectrum_properties {B : ℕ} (q : bounded_rational_square_product B) (h : combined_rational_square_bounds B) :
    diophantine_square_bounded_propositions.bounded_squares_product_roots ∧ diophantine_square_bounded_propositions.bounded_pairwise_square_sum ∧ diophantine_square_bounded_propositions.cross_pair_sum_squares_bounded ∧
      diophantine_square_bounded_propositions.pairwise_sum_squares_bounded ∧ diophantine_square_bounded_propositions.subset_sum_non_square_bound ∧ diophantine_square_bounded_propositions.consecutive_product_solutions_bounded :=
  ⟨⟨_, q⟩, ⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2.1⟩, ⟨_, h.2.2.2.2⟩⟩

end valuation_height_bounds_4.elliptic_curve_height_bounds
