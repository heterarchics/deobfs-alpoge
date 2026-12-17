module
public import Proofs.discriminant_height_bound_2
public import Proofs.valuation_ax_schanuel
public import Proofs.valuation_heights_kahler
public import Proofs.ramification_kahler_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

open Classical in
def valuation_apply_2 (O : upper_range_set F K) (f : K) : F := if h : f ∈ O.1 then (O.2.2 f h).choose else 0

def homogeneous_eval_membership_relation (F : Type) [Field F] [NumberField F] [Algebra F K] (t y : K) (g : ℕ) (H : ℝ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ bounded_bivariate_polynomial A g ∧ B.natDegree ≤ g ∧ (∀ i j, ht ((A.coeff i).coeff j) ≤ H) ∧
    (∀ j, ht (B.coeff j) ≤ H) ∧ aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

structure basis_structure (𝓑 : witt_polynomial_data F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ) : Prop where
  to_multilinear_map : transcendental_degree_one_with_rational_algebraic F K
  model : entropy_axioms_full P 𝓑.t y
  degree : bounded_bivariate_polynomial P g
  height_le : sum_of_heights_heights_valuations_kahler P ≤ H
  smooth : 𝓑.frame_coefficient_field_solution
  integral : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l
  integral_inv : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)
  card_le : Fintype.card 𝓑.witt_eval2_map_commute ≤ g
  degree_index_bound : ∀ l, 𝓑.d l ≤ g
  basis : ∀ l, homogeneous_eval_membership_relation F 𝓑.t y g H (𝓑.ω l) ∧ homogeneous_eval_membership_relation F 𝓑.t y g H (𝓑.dual l)
  table : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H

def witt_vector_construction (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ) (O : upper_range_set F K) : Prop := (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (valuation_apply_2 O 𝓑.t) ≠ 0 ∧
  ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1 ∧ ht (valuation_apply_2 O f) ≤ H

def separating_valuations_heights_valuations_kahler (𝓑 : witt_polynomial_data F K) (q : 𝓑.witt_eval2_map_commute → upper_range_set F K) : Prop :=
  Function.Injective (fun j => valuation_apply_2 (q j) 𝓑.t) ∧ (∀ j, ∀ e ≤ Fintype.card 𝓑.witt_eval2_map_commute, valuation_apply_2 (q j) 𝓑.t ≠ (e : ℕ)) ∧
    (Matrix.of fun j b => valuation_apply_2 (q j) (𝓑.s b)).det ≠ 0

structure derivation_valuation_ring {D : Derivation F K K} {ι : Type} [DecidableEq ι] (P : derivation_extension_data D ι) (z : valuation_data_diophantine_approximation_framework_2 P.L F)
    (O : ι → upper_range_set F K) : Prop where
  mem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ z.A ∧ z.val (P.x i f) = valuation_apply_2 (O i) f
  const : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c
  upper_range_set_is_closed : ∀ i, ∀ a ∈ z.A, P.pd i a ∈ z.A
  inv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A

def one_point_to_dual {L A : Type} [Field L] (z : valuation_data_diophantine_approximation_framework_2 L F) (H : MvPolynomial A L) : MvPolynomial A F :=
  ∑ β ∈ H.support, MvPolynomial.monomial β (z.val (H.coeff β))

structure derivation_bound_structure_heights_valuations_kahler (𝓑 : witt_polynomial_data F K) (q : 𝓑.witt_eval2_map_commute → upper_range_set F K) {M : Type} [DecidableEq M] (x : M → upper_range_set F K)
    (Γ : Finset K) {L : ℕ} (S : subadditive_monotone_functional F M L) : Prop where
  deriv : ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ ∀ j : ℕ, j ≤ L → valuation_apply_2 (x i) (𝓑.D^[j] f) ∈ S.V (Pi.single i (j : ℤ)) 1 0
  diff : ∀ i (c : F), (∃ l ≠ i, c = valuation_apply_2 (x l) 𝓑.t) ∨ (∃ j, c = valuation_apply_2 (q j) 𝓑.t) ∨
    (∃ e ≤ Fintype.card 𝓑.witt_eval2_map_commute, c = (e : ℕ)) → valuation_apply_2 (x i) 𝓑.t ≠ c ∧ (valuation_apply_2 (x i) 𝓑.t - c)⁻¹ ∈ S.V (Pi.single i 1) 0 0
end Defs

variable (G : ℕ → ℕ)

def g_cubed_times_twelve (g : ℕ) : ℕ := 12 * g ^ 3

def bounded_valuation_extensions_property : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K)
  (D : Derivation F K K) (g : ℕ) (H : ℝ), entropy_axioms_full P t y → D t = 1 → bounded_bivariate_polynomial P g → sum_of_heights_heights_valuations_kahler P ≤ H →
    {O : upper_range_set F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G g ∧
    ∀ a b, homogeneous_eval_membership_relation F t y g H a → homogeneous_eval_membership_relation F t y g H b →
      (∀ f, f = a + b ∨ f = a * b ∨ f = a⁻¹ ∨ f = D a → homogeneous_eval_membership_relation F t y (G g) (G g * (1 + H)) f) ∧
      (a ≠ 0 → {O : upper_range_set F K | valuation_apply_2 O a = 0 ∨
        G g * (1 + H + ht (valuation_apply_2 O t) + ht (valuation_apply_2 O y)) < ht (valuation_apply_2 O a)}.encard ≤ G g) ∧
      (D a ≠ 0 → {O : upper_range_set F K | G g * (1 + H + ht (valuation_apply_2 O a)) < ht (valuation_apply_2 O b)}.encard ≤ G g) ∧
      ∀ O : upper_range_set F K, t ∈ O.1 → ht (valuation_apply_2 O a) ≤ G g * (1 + H + ht (valuation_apply_2 O t))

def basis_existence_statement_heights_valuations_kahler_2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K)
  (g : ℕ) (H : ℝ), transcendental_degree_one_with_rational_algebraic F K → entropy_axioms_full P₀ t₀ y₀ → bounded_bivariate_polynomial P₀ g → sum_of_heights_heights_valuations_kahler P₀ ≤ H →
    ∃ (𝓑 : witt_polynomial_data F K) (P : F[X][X]) (y : K), basis_structure 𝓑 P y (G g) (G g * (1 + H)) ∧
      homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) t₀ ∧ homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) y₀

def valuation_inequality_statement : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), basis_structure 𝓑 P y g H → ∃ (Ξ : Finset K) (S : Finset F), Ξ.card + S.card ≤ G g ∧
    (∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) u) ∧ (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G g * (1 + H)) ∧
    ∀ (O : upper_range_set F K) (H' : ℝ), witt_vector_construction 𝓑 y H' O → (∀ u ∈ Ξ, valuation_apply_2 O u ≠ 0) → ∀ w : AbsoluteValue F ℝ,
      (∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ u ∈ Ξ, ∀ a,
        absolute_value_bound_heights_valuations_kahler w (G g) (valuation_apply_2 O (𝓑.s a)) (ν ^ G g * w (valuation_apply_2 O (𝓑.D u / u)))) ∧
      (IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ u ∈ Ξ, w (valuation_apply_2 O u) = 1 ∧ ∀ a b,
        w (valuation_apply_2 O (𝓑.s a)) ≤ w (valuation_apply_2 O (𝓑.D u)) ∧
          w (valuation_apply_2 O (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a))) ≤ w (valuation_apply_2 O (𝓑.D u)) ^ 3)

def derivation_subring_existence_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (D : Derivation F K K)
  (ι : Type) [Fintype ι] [DecidableEq ι] (P : derivation_extension_data D ι) (O : ι → upper_range_set F K), (∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) →
    ∃ z, derivation_valuation_ring P z O

def nonvanishing_statement : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.witt_eval2_map_commute → upper_range_set F K) (P : derivation_extension_data 𝓑.D (𝓑.witt_eval2_map_commute ⊕ Empty))
  (z : valuation_data_diophantine_approximation_framework_2 P.L F), basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q → derivation_valuation_ring P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.witt_eval2_map_commute → AlgebraicClosure F, (∀ e ≤ Fintype.card 𝓑.witt_eval2_map_commute, ∀ D, D₀ ≤ D → D ≤ G (g + D₀) →
      MvPolynomial.aeval v (one_point_to_dual z (normalized_derivation_polynomial P e D)) = 0) → v = 0

def coefficient_height_bound_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.witt_eval2_map_commute → upper_range_set F K) (P : derivation_extension_data 𝓑.D (𝓑.witt_eval2_map_commute ⊕ Empty))
  (z : valuation_data_diophantine_approximation_framework_2 P.L F), basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q → derivation_valuation_ring P z (Sum.elim q Empty.elim) →
    ∀ e ≤ Fintype.card 𝓑.witt_eval2_map_commute, ∀ D β, ht ((one_point_to_dual z (normalized_derivation_polynomial P e D)).coeff β) ≤ G (g + D) * (1 + H)

def derivative_coefficient_bound_heights_valuations_kahler : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.witt_eval2_map_commute → upper_range_set F K) (P : derivation_extension_data 𝓑.D (𝓑.witt_eval2_map_commute ⊕ Empty))
  (z : valuation_data_diophantine_approximation_framework_2 P.L F), basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q → derivation_valuation_ring P z (Sum.elim q Empty.elim) →
    ∃ Γ : Finset K, Γ.card ≤ G g ∧ (∀ f ∈ Γ, homogeneous_eval_membership_relation F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → upper_range_set F K) (k D L : ℕ) (S : subadditive_monotone_functional F M L),
        Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D → 4 * D ≤ L → derivation_bound_structure_heights_valuations_kahler 𝓑 q x Γ S →
          ∀ e ≤ Fintype.card 𝓑.witt_eval2_map_commute, ∀ β : M →₀ ℕ,
            (edge_point (fun i a => valuation_apply_2 (x i) (𝓑.s a)) (one_point_to_dual z (normalized_derivation_polynomial P e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D))

def main_parametric_statement_heights_valuations_kahler : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), general_height_bound_framework N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t y : K) (D : Derivation F K K)
    (g g' : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M] [Fintype φ] [DecidableEq A] [DecidableEq M]
    (P : derivation_extension_data D (A ⊕ M)) (q : A → upper_range_set F K) (Φ : φ → K) (𝒰 : Finset P.L) (S : Finset F) (T : Set (upper_range_set F K)),
    entropy_axioms_full P₀ t y → D t = 1 → bounded_bivariate_polynomial P₀ g → sum_of_heights_heights_valuations_kahler P₀ ≤ H → (∀ j, ∀ f ∈ (q j).1, D f ∈ (q j).1) →
    Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, homogeneous_eval_membership_relation F t y g H (Φ f)) →
    (∀ u ∈ 𝒰, u ≠ 0 ∧ bounded_rational_expression g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    G g ≤ g' → Q g' (finrank ℚ F) → G (g + N g') < T.encard →
      ∃ (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F), (∀ i, x i ∈ T ∧ (∀ f, Φ f ∈ (x i).1) ∧ ∀ f ∈ (x i).1, D f ∈ (x i).1) ∧
        derivation_valuation_ring P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, z.val u ≠ 0) ∧ ∀ Ξ : M → Finset P.L, triangularizable_derivations (P.pd ∘ Sum.inr) Ξ →
          (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) →
            choice_admissibility (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ
              (G g * (1 + H + ∑ i, (ht (valuation_apply_2 (x i) t) + ht (valuation_apply_2 (x i) y))) / (g' + 1) +
                max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)))

def auxiliary_parametric_statement : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.witt_eval2_map_commute → upper_range_set F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_eval2_map_commute ⊕ M)) (j : 𝓑.witt_eval2_map_commute ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_eval2_map_commute), basis_structure 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, witt_vector_construction 𝓑 y H (q b)) → separating_valuations_heights_valuations_kahler 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ h_dense_subspace : M → Finset P.L) (B : Set (upper_range_set F K)),
      n + 𝒰.card + S.card ≤ G (g + k) ∧ (∀ f, homogeneous_eval_membership_relation F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ bounded_rational_expression (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G (g + k) * (1 + H)) ∧ triangularizable_derivations (P.pd ∘ Sum.inr) Ξ ∧ triangularizable_derivations (P.pd ∘ Sum.inr) h_dense_subspace ∧
      (∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ h_dense_subspace i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) ∧ B.encard ≤ G g ∧
      ∀ (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F) (E : ℝ), 0 ≤ E → (∀ i, x i ∉ B ∧ witt_vector_construction 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        derivation_valuation_ring P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        choice_admissibility (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E →
        choice_admissibility (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) h_dense_subspace E →
          (∀ i, ht (valuation_apply_2 (x i) 𝓑.t) ≤ G g * (1 + H₀ + E + H / (k + 1)) + G (g + k)) ∧
          (Matrix.of fun b c => valuation_apply_2 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (matrix_vector_product_heights_valuations_kahler P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) ≠ 0 ∧ z.val (ratio_mod_p P j o a₀ a₁ i) ≠ 0 ∧
            (∀ a, ht (z.val (ratio_def P j o a₀ a i)) ≤ G g * (E + H / (k + 1)) + G (g + k)) ∧
            ∀ i' ∉ insert o (Set.range j), (i ≠ i' → z.val (ratio_def P j o a₀ a₁ i) ≠ z.val (ratio_def P j o a₀ a₁ i')) ∧
              ht (z.val (ratio_mod_p P j o a₀ a₁ i) / z.val (ratio_mod_p P j o a₀ a₁ i')) ≤ G g * (E + H / (k + 1)) + G (g + k)

def reduction_step_statement : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K) (y : K)
  (H B : ℝ) (q : 𝓑.witt_eval2_map_commute → upper_range_set F K) (M : Type) [Fintype M] [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_eval2_map_commute ⊕ M))
  (j : 𝓑.witt_eval2_map_commute ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_eval2_map_commute) (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F), transcendental_degree_one_with_rational_algebraic F K → 𝓑.frame_coefficient_field_solution →
    o ∉ Set.range j → kaehler_differential_rank F K + 2 * g_cubed_times_twelve (kaehler_differential_rank F K) ^ 2 + 2 ≤ Fintype.card M → (∀ i, witt_vector_construction 𝓑 y H (x i)) →
    derivation_valuation_ring P z (Sum.elim q x) → (Matrix.of fun b c => valuation_apply_2 (x (j c)) (𝓑.s b)).det ≠ 0 →
    (∀ a, z.val (matrix_vector_product_heights_valuations_kahler P j a o) ≠ 0) →
    (∀ i ∉ insert o (Set.range j), z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) ≠ 0 ∧ z.val (ratio_mod_p P j o a₀ a₁ i) ≠ 0 ∧
      (∀ a, ht (z.val (ratio_def P j o a₀ a i)) ≤ B) ∧ ∀ i' ∉ insert o (Set.range j),
        (i ≠ i' → z.val (ratio_def P j o a₀ a₁ i) ≠ z.val (ratio_def P j o a₀ a₁ i')) ∧
          ht (z.val (ratio_mod_p P j o a₀ a₁ i) / z.val (ratio_mod_p P j o a₀ a₁ i')) ≤ B) →
      ∃ (P' : F[X][X]) (t' y' : K), entropy_axioms_full P' t' y' ∧ bounded_bivariate_polynomial P' (g_cubed_times_twelve (kaehler_differential_rank F K)) ∧
        sum_of_heights_heights_valuations_kahler P' ≤ G (kaehler_differential_rank F K) * (1 + B)

def cardinality_bound_statement : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), general_height_bound_framework N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g g' : ℕ), transcendental_degree_one_with_rational_algebraic F K →
    2 ≤ kaehler_differential_rank F K → entropy_axioms_full P t y → bounded_bivariate_polynomial P g → G g ≤ g' → Q g' (finrank ℚ F) →
      {O : upper_range_set F K | G g * (1 + sum_of_heights_heights_valuations_kahler P + max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|))) <
        ht (valuation_apply_2 O t) + ht (valuation_apply_2 O y)}.encard ≤ G (g + N g')

def combined_bound_statement : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), general_height_bound_framework N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g k g' : ℕ) (H E : ℝ)
    (T : Set (upper_range_set F K)), transcendental_degree_one_with_rational_algebraic F K → 2 ≤ kaehler_differential_rank F K → entropy_axioms_full P t y → bounded_bivariate_polynomial P g → sum_of_heights_heights_valuations_kahler P ≤ H →
    (∀ O ∈ T, ht (valuation_apply_2 O t) ≤ H) → G (g + k) ≤ g' → Q g' (finrank ℚ F) → G (g + k + N g') < T.encard →
    H / (k + 1) + G g * max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + G (g + k) ≤ E →
      (∃ (P' : F[X][X]) (t' y' : K), entropy_axioms_full P' t' y' ∧ bounded_bivariate_polynomial P' (g_cubed_times_twelve (kaehler_differential_rank F K)) ∧ sum_of_heights_heights_valuations_kahler P' ≤ E) ∧
        ∃ O ∈ T, ht (valuation_apply_2 O t) + ht (valuation_apply_2 O y) ≤ G g * sum_of_heights_heights_valuations_kahler P + E

end valuation_height_bounds_4.heights_valuations_kahler
