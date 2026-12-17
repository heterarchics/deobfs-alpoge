module
public import Proofs.liouville_height_bounds
public import Proofs.derivation_height_basis
public import Proofs.transcendence_setup

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial derivations_and_power_series_independence bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

def integer_lift_property (g : ℕ) {γ k : Type} [Field k] (c : γ → k) {r : ℕ} (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, bounded_height_number_field_structure g q ∧ aeval (Sum.elim (fun j => C (c j)) X) q = p

def vars_avoiding_subgroup {γ k K : Type} [Field k] [Field K] [Algebra k K] (c : γ → k) (U : Finset γ) {r : ℕ}
    (ξ : Fin (r + 1) → K) (T : Finset (Fin (r + 1))) : U ⊕ T → K :=
  Sum.elim (fun j => algebraMap k K (c j)) fun t => ξ t

def gluing_data_structure_derivation_height_main.good_basis_structure_derivation_height_main.setup_satisfies_conditions {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.good_basis_structure_derivation_height_main o ξ) (g : ℕ) (c : γ → k) (U : Finset γ)
    (T : Finset (Fin (r + 1))) : Prop :=
  gen c = ⊤ ∧ Fintype.card γ + r + ω.g + 1 ≤ g ∧ (∀ a b l, integer_lift_property g c (ω.c a b l)) ∧
    (∃ a : Fin Φ.n → Fin ω.g, ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
    AlgebraicIndependent ℚ (vars_avoiding_subgroup c U ξ T) ∧ (∀ j, bounded_dependence_with_constant g (fun j : U => c j) (c j)) ∧
    ∀ l, bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (ξ l) ∧ ∀ i, bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (Φ.D i (ξ l))

def has_basis_decomposition (g : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : bounded_height_framework.V.pointed_stalk_hom K F) : Prop :=
  ∀ a, bounded_dependence_with_constant g y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

variable (G G' : ℕ → ℕ)

def valuation_extension_existence_derivation_height_main : Prop :=
  ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g w → gen w = ⊤ →
    ∃ h : MvPolynomial ι ℤ, bounded_height_number_field_structure (G g) h ∧ aeval w h ≠ 0 ∧ ∀ (F : Type) [Field F] (w' : ι → F), structure_equivalence_under_substitution w w' →
      aeval w' h ≠ 0 → ∃ z : bounded_height_framework.V.pointed_stalk_hom E.K F, has_basis_decomposition g E.y z ∧ ∀ l, z.val (w l) = w' l

def algebraic_dependence_transfer_derivation_height_main : Prop :=
  ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g w → ∀ (L : Type) [Field L] [CharZero L]
    (x : ι → L), (∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure (G g) h → aeval w h = 0 → aeval x h = 0) → structure_equivalence_under_substitution w x

def tower_double_exp_ackermann_bound : Prop :=
  ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (f : E.K), E.good_tuple_structure_truncated_gauge_approximation g c →
    E.good_tuple_structure_truncated_gauge_approximation g y → bounded_dependence_with_constant g E.y f → (∀ O : ValuationSubring E.K, (∀ a ∈ gen c, a ∈ O) → (∀ i, y i ∈ O) → f ∈ O) →
    ∀ (F : Type) [Field F] (z : bounded_height_framework.V.pointed_stalk_hom E.K F), has_basis_decomposition (G g) E.y z →
      ∀ (w : AbsoluteValue F ℝ) (μ ν : ℝ), 1 ≤ μ → 1 ≤ ν → (∀ i, w (z.val (y i)) ≤ μ) →
        (∀ a, bounded_rational_expression (G g) c a → a ∈ z.A → w (z.val a) ≤ ν) →
        w (z.val f) ≤ G g * ν * μ ^ G g ∧ (IsNonarchimedean w → w (z.val f) ≤ ν * μ ^ G g)

def gluing_data_structure_derivation_height_main.auxiliary_height_bound_derivation_height_main {γ k F : Type} [Fintype γ] [Field k] [Field F] [NumberField F] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ) (G : ℕ → ℕ) (g : ℕ) (c : γ → F) (x : Fin (r + 1) → F) : ℝ :=
  (1 / (g + 1) : ℝ) * logHeight x + G g * (ω.restricted_log_height_good_points_derivations x + ∑ j, logHeight₁ (c j)) +
    G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def main_existence_property_derivation_height_main : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (_ : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → bounded_complexity_condition_derivation_height_main g θ ρ ω → ∀ (K : Type) [Field K] [CharZero K] [Algebra k K] (o : Fin (r + 1))
      (ξ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ξ →
      ∃ (Φ : ω.good_basis_structure_derivation_height_main o ξ) (T : Finset (Fin (r + 1))), Φ.setup_satisfies_conditions (G g) (fun _ : Unit => θ) ∅ T

def valuation_inequality_property : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.setup_satisfies_conditions g c U T →
    ∀ (F : Type) [Field F] [NumberField F] (z : bounded_height_framework.V.pointed_stalk_hom K F), has_basis_decomposition (G g) (vars_avoiding_subgroup c U ξ T) z → ∀ a b,
      height_sum_diophantine_approximation_framework_2_2 (B := Option {β : K × Fin Φ.n // bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0})
        (fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1)
        a b ≤ ω.auxiliary_height_bound_derivation_height_main G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def valuation_subring_existence_statement : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.setup_satisfies_conditions g c U T → ω.derivation_ratio_condition o ξ →
    ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), (∀ i, integer_lift_property g c (σ i)) → ω.derivation_valuation_condition_good_points_derivations o ξ σ →
    ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ a, algebraMap k K a ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1) →
      ∃ u i, bounded_dependence_with_constant (G g) (vars_avoiding_subgroup c U ξ T) u ∧ Φ.D i u / u ∉ O

def unit_valuation_nonvanishing : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.setup_satisfies_conditions g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), def_specialization k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) →
      ∃ u i, bounded_dependence_with_constant (G g) (vars_avoiding_subgroup c U ξ T) u ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ Φ.D i u ∉ O

def homogeneous_sum_bound : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.setup_satisfies_conditions g c U T → ω.derivation_ratio_condition o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, integer_lift_property g c (σ i)) → ω.derivation_valuation_condition_good_points_derivations o ξ σ →
    ∀ (F : Type) [Field F] [NumberField F] (z : bounded_height_framework.V.pointed_stalk_hom K F), has_basis_decomposition (G g) (vars_avoiding_subgroup c U ξ T) z → ∀ V : Finset (FinitePlace F),
      normalized_sum_split_places e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
        G g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          ω.auxiliary_height_bound_derivation_height_main G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def sup_log_sum_bound : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.setup_satisfies_conditions g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), def_specialization k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ (F : Type) [Field F] [NumberField F] (z : bounded_height_framework.V.pointed_stalk_hom K F), has_basis_decomposition (G g) (vars_avoiding_subgroup c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
        ω.auxiliary_height_bound_derivation_height_main G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def radical_ideal_sum_bound : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.setup_satisfies_conditions g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ s : MvPolynomial (Fin (r + 1)) k, integer_lift_property g c s → aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ∀ (F : Type) [Field F] [NumberField F] (z : bounded_height_framework.V.pointed_stalk_hom K F), has_basis_decomposition (G g) (vars_avoiding_subgroup c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
        ω.auxiliary_height_bound_derivation_height_main G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def derivation_expansion_property_derivation_height_main : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
    ∀ (ω : gluing_data_structure_derivation_height_main ρ) (_ : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation → ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1))
      (ζ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ζ → ∀ b, ω.Λ b = ∅ →
      ∃ d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L]
        (x : Fin (r + 1) → L), ω.base_point_condition b x → ∀ (D : Derivation k L L) l,
          D (x l) = ∑ a, ω.gen_element_of_index_schanuel_main_existence a b x D * aeval x (d a l)

def bounded_degree_root_sets : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → valuation_extension_existence_derivation_height_main G'
def bounded_height_integral_dependence : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → size_bound_class.submodule_power_decomposition G → algebraic_dependence_transfer_derivation_height_main G'
def growing_function_iteration_bounds : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → tower_double_exp_ackermann_bound G'
def growth_derivations_and_transcendence : Prop := basis_existence_statement_derivation_height_main → ∀ G G', good_function_structure_probabilistic_independence_bounds G → derivation_height_bounds G → algebraic_independence_and_fast_growing_iterates G G' → main_existence_property_derivation_height_main G'
def iterated_approximation_valuations : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → valuation_inequality_property G'
def double_step_derivation_height_main_2 : Prop := ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G → algebraic_dependence_transfer_derivation_height_main G → algebraic_independence_and_fast_growing_iterates G G' → valuation_subring_existence_statement G''
def minor_nonvanishing_approximation : Prop := ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G → algebraic_dependence_transfer_derivation_height_main G → algebraic_independence_and_fast_growing_iterates G G' → unit_valuation_nonvanishing G''
def iterate_growth_bounds : Prop :=
  ∀ G G', level_relation 1 G G' → derivation_height_bounds G → tower_double_exp_ackermann_bound G → valuation_inequality_property G → valuation_subring_existence_statement G → homogeneous_sum_bound G'
def growth_iteration_valuation : Prop :=
  ∀ G G', level_relation 1 G G' → derivation_height_bounds G → tower_double_exp_ackermann_bound G → valuation_inequality_property G → unit_valuation_nonvanishing G → sup_log_sum_bound G'
def conclusion_c_from_conditions : Prop :=
  ∀ G G', level_relation 1 G G' → derivation_height_bounds G → valuation_inequality_property G → sup_log_sum_bound G → radical_ideal_sum_bound G'
def homogenization_height_bounds : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → valuation_extension_existence_derivation_height_main G → main_existence_property_derivation_height_main G → homogeneous_sum_bound G →
  sup_log_sum_bound G → radical_ideal_sum_bound G → height_bound_with_group_statement G (shifted_bound_function_algebraic_independence_bounding G) →
  single_poly_height_bound G' (shifted_bound_function_algebraic_independence_bounding G') ∧ multi_poly_height_bound G' (shifted_bound_function_algebraic_independence_bounding G')
def implication_chain_ab : Prop := divisibility_closure_condition → basis_existence_statement_derivation_height_main → derivation_expansion_property_derivation_height_main
def valuation_goodness_bounds : Prop := derivation_expansion_property_derivation_height_main → ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G →
  algebraic_independence_and_fast_growing_iterates G G' → existence_of_good_extension G → intermediate_field_existence_derivation_height_main G → valuation_ring_witness G → schwarz_lemma_auxiliary_bound G → valuation_extension_existence_derivation_height_main G →
  homogeneous_sum_bound G → place_sum_height_bound G'' (shifted_bound_function_algebraic_independence_bounding G'')
def derivation_frame_decomposition : Prop := basis_existence_statement_derivation_height_main → multivariate_polynomial_bound_prop

end valuation_height_bounds_4.derivation_height_main
