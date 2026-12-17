import Mathlib
import Proofs.roth_type_s_unit_equation
import Proofs.derivation_extension_norms
import Proofs.germ_transcendence_foundation
import Proofs.multivariate_system_framework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace roth_type_height_bounds

open Filter NumberField IsDedekindDomain ideal_geometry_conjectures.Z abc_analytic_foundation elliptic_torsion_conjecture

noncomputable section

def basis_product {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

theorem monomial_product_equals_zeta_expansion {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : monomial_two_var a x = basis_product a x := rfl

def nat_poly_bound_growth_bound_predicates {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => basis_product (b l) x

def nonvanishing_on_set_homogeneous_polynomial_nonvanishing {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def transfer_structure_linear_algebra_transfer {F ι : Type} [Field F] [Fintype ι] (x : ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | basis_product a x = 1}

def annihilator_submodule_over_extension (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∃ c : C, algebraMap C F c = basis_product a x}

def eventually_zero_module {F ι : Type} [Field F] [Fintype ι] (x : ℕ → ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, basis_product a (x m) = 1}

def eventually_algebraic_module (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ℕ → ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = basis_product a (x m)}

abbrev submodule_rank_roth_type_height_bounds {ι : Type} (L : Submodule ℤ (ι → ℤ)) : ℕ := Module.finrank ℤ L

def extension_of_scalars_roth_type_height_bounds (C : Type) [Field C] {ι : Type} (L : Submodule ℤ (ι → ℤ)) : Submodule C (ι → C) :=
  Submodule.span C ((fun (a : ι → ℤ) (i : ι) => ((a i : ℤ) : C)) '' (L : Set (ι → ℤ)))

def height_of_evaluation (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (ideal_geometry_conjectures.rank_in_subset C (Set.range x)).toNat

def approx_star {F ι : Type} (x : ℕ → ι → F) : ι → ideal_geometry_conjectures.Z.germ_abbrev F := fun i => Germ.ofFun fun m => x m i

instance germ_field_char_zero (F : Type) [Field F] [CharZero F] : CharZero (ideal_geometry_conjectures.Z.germ_abbrev F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* ideal_geometry_conjectures.Z.germ_abbrev F))

abbrev germ_algebra_roth_type_height_bounds (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (ideal_geometry_conjectures.Z.germ_abbrev C) (ideal_geometry_conjectures.Z.germ_abbrev F) :=
  (germ_ring_hom_map (algebraMap C F)).toAlgebra

def germ_transcendence_degree_roth_type_height_bounds (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := germ_algebra_roth_type_height_bounds C F
  height_of_evaluation (ideal_geometry_conjectures.Z.germ_abbrev C) (approx_star x)

def nondegenerate_pairing {F ι : Type} [Field F] [Fintype ι] (x : ι → F) (L : ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ (L : ℤ)) → (∀ a ∈ transfer_structure_linear_algebra_transfer x, a ⬝ᵥ e = 0) → e = 0

def mackey_prime_characteristic {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, weighted_sum_sieve_parameters_and_approximation (x i)

abbrev atom_collection : Type := algebraic_closure_Q_in_C ≃ₐ[ℚ] algebraic_closure_Q_in_C

def matrix_conjugate {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def digit_weighted_with_piecewise_gamma {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def is_bounded_element_bounded_integer_matrix_constructions {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_in_C) (m : ℕ) : ℕ := digit_weighted_with_piecewise_gamma (x m) + 2

def main_theorem_statement_general (n : ℕ) : Prop :=
  ∀ x : ℕ → Fin n → algebraic_closure_Q_in_C, (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (x m)) → eventually_zero_module x = ⊥ → ∀ᶠ m in hyp, submodule_rank_roth_type_height_bounds (transfer_structure_linear_algebra_transfer (x m)) ≤ height_of_evaluation ℚ (approx_star x)

def linear_independent_height_growth {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_in_C) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Fin n → ℤ), k < n → LinearIndependent ℤ b →
    ∀ᶠ m in hyp, height_of_evaluation ℚ (approx_star x) + k <
      height_of_evaluation ℚ (approx_star fun m => nat_poly_bound_growth_bound_predicates b (x m)) + submodule_rank_roth_type_height_bounds (Submodule.span ℤ (Set.range b) ⊔ transfer_structure_linear_algebra_transfer (x m))

def germ_valuation_axioms : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [Algebra C F] [Fintype ι],
    (∀ x : ι → F, nonvanishing_on_set_homogeneous_polynomial_nonvanishing x → ∀ a b : ι → ℤ, basis_product (a + b) x = basis_product a x * basis_product b x ∧ basis_product a x ≠ 0 ∧
      (∀ r : ℤ, basis_product (r • a) x = basis_product a x ^ r) ∧ (a ∈ transfer_structure_linear_algebra_transfer x ↔ basis_product a x = 1) ∧
      (a ∈ annihilator_submodule_over_extension C x ↔ ∃ c : C, algebraMap C F c = basis_product a x)) ∧
    ∀ x : ℕ → ι → F, (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (x m)) →
      (∀ a, a ∈ eventually_zero_module x ↔ ∀ᶠ m in hyp, basis_product a (x m) = 1) ∧
      (∀ a, a ∈ eventually_algebraic_module C x ↔ ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = basis_product a (x m)) ∧
      (∀ᶠ m in hyp, eventually_zero_module x ≤ transfer_structure_linear_algebra_transfer (x m)) ∧ (∀ᶠ m in hyp, eventually_algebraic_module C x ≤ annihilator_submodule_over_extension C (x m)) ∧
      nonvanishing_on_set_homogeneous_polynomial_nonvanishing (approx_star x) ∧ ∀ a, basis_product a (approx_star x) = Germ.ofFun fun m => basis_product a (x m)

def etale_lifting : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule ℤ (ι → ℤ)),
    submodule_rank_roth_type_height_bounds (B ⊔ L) + submodule_rank_roth_type_height_bounds (B ⊓ L) = submodule_rank_roth_type_height_bounds B + submodule_rank_roth_type_height_bounds L ∧
    (∃ b : Fin (submodule_rank_roth_type_height_bounds B) → ι → ℤ, LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B) ∧
    (∃ J : Finset ι, J.card + submodule_rank_roth_type_height_bounds B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ submodule_rank_roth_type_height_bounds B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → ℤ, (r : ℤ) • a ∈ B) ∧
    (∀ q : ℤ, q ≠ 0 → (∀ a ∈ L, q • a ∈ B) → submodule_rank_roth_type_height_bounds L ≤ submodule_rank_roth_type_height_bounds B) ∧
    ∀ (κ : Type) [Fintype κ] (a : κ → ι → ℤ),
      (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      ∃ T : Finset κ, submodule_rank_roth_type_height_bounds (B ⊔ L) ≤ T.card + submodule_rank_roth_type_height_bounds B ∧ ∀ (C : Type) [Field C] [CharZero C] (lam : κ → C),
        (∑ l ∈ T, lam l • fun i => ((a l i : ℤ) : C)) ∈ extension_of_scalars_roth_type_height_bounds C B → ∀ l ∈ T, lam l = 0

def general_block_matrix : Prop :=
  ∀ (α : Type) (O : ℕ → Set α) (P : ℕ → ℕ → α → Prop), (∀ m, (O m).Nonempty) →
    (∀ s : ℕ → α, (∀ m, s m ∈ O m) → ∃ t, ∀ᶠ m in hyp, P t m (s m)) →
      ∃ t0, ∀ᶠ m in hyp, ∀ s ∈ O m, ∃ t ≤ t0, P t m s

def galois_sum_bound_prop : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → height_of_evaluation C y ≤ height_of_evaluation C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), nonvanishing_on_set_homogeneous_polynomial_nonvanishing x → nonvanishing_on_set_homogeneous_polynomial_nonvanishing y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      height_of_evaluation ℚ (nat_poly_bound_growth_bound_predicates b x) = height_of_evaluation ℚ (nat_poly_bound_growth_bound_predicates b y) ∧ height_of_evaluation ℚ x = height_of_evaluation ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, nat_poly_bound_growth_bound_predicates b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      height_of_evaluation C (Sum.elim p y) + height_of_evaluation ℚ (nat_poly_bound_growth_bound_predicates b y) ≤ height_of_evaluation C p + height_of_evaluation ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = height_of_evaluation C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def completion_graph_closure : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F],
    (∀ u v : F, 0 ≤ weighted_sum_sieve_parameters_and_approximation u ∧ weighted_sum_sieve_parameters_and_approximation (u * v) ≤ weighted_sum_sieve_parameters_and_approximation u + weighted_sum_sieve_parameters_and_approximation v ∧ weighted_sum_sieve_parameters_and_approximation (u / v) ≤ weighted_sum_sieve_parameters_and_approximation u + weighted_sum_sieve_parameters_and_approximation v ∧
      weighted_sum_sieve_parameters_and_approximation (u - 1) ≤ weighted_sum_sieve_parameters_and_approximation u + 1 ∧ ∀ r : ℤ, weighted_sum_sieve_parameters_and_approximation (u ^ r) = |(r : ℝ)| * weighted_sum_sieve_parameters_and_approximation u) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (G : MvPolynomial ι ℤ),
      weighted_sum_sieve_parameters_and_approximation (MvPolynomial.aeval y G) ≤ G.totalDegree * mackey_prime_characteristic y + elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations G) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (a : ι → ℤ) (T : ℝ), (∀ i, |(a i : ℝ)| ≤ T) →
      weighted_sum_sieve_parameters_and_approximation (basis_product a y) ≤ T * mackey_prime_characteristic y) ∧
    ∀ (n : ℕ) (y : Fin n → F) (a : Fin n → ℤ) (H : ℝ) (Q : ℕ), nonvanishing_on_set_homogeneous_polynomial_nonvanishing y → (∀ i, weighted_sum_sieve_parameters_and_approximation (y i) ≤ H) → a ≠ 0 →
      basis_product a y = 1 → 1 ≤ Q →
      (∃ b : Fin n → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ n) ∧ (∀ j, a j = 0 → b j = 0) ∧
        weighted_sum_sieve_parameters_and_approximation (basis_product b y) ≤ n * H / Q) ∧
      (50 * (n : ℝ) * H * (digit_weighted_with_piecewise_gamma y : ℝ) ^ 3 < Q → ∃ c : Fin n → ℤ, c ≠ 0 ∧ basis_product c y = 1 ∧
        (∀ j, |c j| ≤ 2 * (digit_weighted_with_piecewise_gamma y : ℤ) ^ 2 * (Q : ℤ) ^ n) ∧ ∀ j, a j = 0 → c j = 0)

def polynomial_structure_invariance : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Fin n → ℤ)) (T : ℕ), 1 ≤ T →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ ∀ j, |b j| ≤ (T : ℤ)) →
    (∃ b : Fin n → Fin n → ℤ, (∀ l, b l ∈ L) ∧ (∀ l j, |b l j| ≤ (T : ℤ)) ∧
      ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) ∧
    (submodule_rank_roth_type_height_bounds L < n → ∃ e : Fin n → ℤ, e ≠ 0 ∧ (∀ j, |e j| ≤ (T : ℤ) ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

def p_adic_quotient_completion : Prop :=
  ∀ (n : ℕ) (x : Fin n → algebraic_closure_Q_in_C), (Set.range fun σ : atom_collection => matrix_conjugate σ x).Finite ∧
    (Set.range fun σ : atom_collection => matrix_conjugate σ x).ncard = digit_weighted_with_piecewise_gamma x ∧ 1 ≤ digit_weighted_with_piecewise_gamma x ∧
    ∀ σ : atom_collection, transfer_structure_linear_algebra_transfer (matrix_conjugate σ x) = transfer_structure_linear_algebra_transfer x ∧ digit_weighted_with_piecewise_gamma (matrix_conjugate σ x) = digit_weighted_with_piecewise_gamma x ∧ (∀ i, weighted_sum_sieve_parameters_and_approximation (matrix_conjugate σ x i) = weighted_sum_sieve_parameters_and_approximation (x i)) ∧
      ∀ a, basis_product a (matrix_conjugate σ x) = σ (basis_product a x)

def algebra_extension_step : Prop :=
  ∀ (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F),
    AlgebraicIndependent C y → ∀ v : κ → F, ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k

def lift_property_through_extension : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ι → F) (γ : ι → C) (w : F), nonvanishing_on_set_homogeneous_polynomial_nonvanishing η →
    (∀ δ : Derivation C F F, δ w = ∑ i, γ i • (δ (η i) / η i)) → γ ∈ extension_of_scalars_roth_type_height_bounds C (annihilator_submodule_over_extension C η)

def transcendence_degree_lower_bound_roth_type_height_bounds : Prop :=
  ∀ (C F ι L Z : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    [Fintype L] [Fintype Z] (Δ : Set (Derivation C F F)) (η : ι → F) (c : L → ι → C) (w : L → F)
    (D : Z → Derivation C F F) (fintype_index : Z → ι), nonvanishing_on_set_homogeneous_polynomial_nonvanishing η →
    (∀ f : F, (∀ δ ∈ Δ, δ f = 0) → ∃ a : C, algebraMap C F a = f) →
    (∀ lam : L → C, (∑ l, lam l • c l) ∈ extension_of_scalars_roth_type_height_bounds C (annihilator_submodule_over_extension C η) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, c l i • (δ (η i) / η i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (η (fintype_index k')) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ height_of_evaluation C (Sum.elim η w)

def separation_implies_finiteness : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ℕ → ι → F), (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (η m)) →
      ∀ᶠ m in hyp, submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension C (η m)) + height_of_evaluation C (η m) ≤ submodule_rank_roth_type_height_bounds (eventually_algebraic_module C η) + germ_transcendence_degree_roth_type_height_bounds C η

def implication_chain_one_roth_type_height_bounds : Prop := germ_valuation_axioms → galois_sum_bound_prop → algebra_extension_step → lift_property_through_extension
def implication_chain_two_roth_type_height_bounds : Prop := galois_sum_bound_prop → lift_property_through_extension → transcendence_degree_lower_bound_roth_type_height_bounds
def implication_chain_three_roth_type_height_bounds : Prop := germ_valuation_axioms → etale_lifting → galois_sum_bound_prop → algebra_extension_step → transcendence_degree_lower_bound_roth_type_height_bounds → separation_implies_finiteness

def diophantine_triple_conditions {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_in_C) : Prop := 0 < n ∧ (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (x m)) ∧ eventually_zero_module x = ⊥ ∧ linear_independent_height_growth x

def good_point_struct : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C), (∀ k < n, main_theorem_statement_general k) → (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (x m)) → eventually_zero_module x = ⊥ →
    (∀ᶠ m in hyp, height_of_evaluation ℚ (approx_star x) < submodule_rank_roth_type_height_bounds (transfer_structure_linear_algebra_transfer (x m))) → diophantine_triple_conditions x

def int_2x2_matrix : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C), diophantine_triple_conditions x → (∀ σ : ℕ → atom_collection, diophantine_triple_conditions fun m => matrix_conjugate (σ m) (x m)) ∧
    ∀ L : ℕ, ∀ᶠ m in hyp, nondegenerate_pairing (x m) L

def block_matrix_type : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C), diophantine_triple_conditions x → ∀ B : Submodule ℤ (Fin n → ℤ), submodule_rank_roth_type_height_bounds B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin k) ℤ), (∀ l, b l ∈ B) ∧ (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (nat_poly_bound_growth_bound_predicates b (x m)) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (nat_poly_bound_growth_bound_predicates b (x m)) (g i) * basis_product (α i) (x m) = 0

def intermediate_implication_1 : Prop := germ_valuation_axioms → etale_lifting → good_point_struct
def intermediate_implication_2 : Prop := germ_valuation_axioms → etale_lifting → galois_sum_bound_prop → p_adic_quotient_completion → int_2x2_matrix
def intermediate_implication_3 : Prop := germ_valuation_axioms → etale_lifting → galois_sum_bound_prop → block_matrix_type

abbrev combined_map_def : Type := FractionRing (PowerSeries ℂ)

def embed_power_series_into_fraction_ring {ι : Type} (f : ι → PowerSeries ℂ) : ι → combined_map_def := fun i => algebraMap (PowerSeries ℂ) combined_map_def (f i)

def derivative_linear_dependence_condition {k c : ℕ} (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) : Prop :=
  (∀ j, PowerSeries.derivative (R := ℂ) (η j) = PowerSeries.derivative (R := ℂ) (W j) * η j) ∧
    (∃ j, PowerSeries.derivative (R := ℂ) (W j) ≠ 0) ∧
    ∀ l l', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      MvPolynomial.aeval ![∑ j, a l j • W j, ∑ j, a l' j • W j] H = 0

def zero_sum_existence : Prop :=
  ∀ (k c : ℕ) (pr : Fin 0 → Fin 0 × Fin 0) (quadratic_form_bound_span : Finset (MvPolynomial (ideal_geometry_conjectures.multivariate_system_framework.sum_index_type 0 k) ℂ))
    (a : Fin c → Fin k → ℤ) (p : ideal_geometry_conjectures.multivariate_system_framework.sum_index_type 0 k → ℂ), ideal_geometry_conjectures.multivariate_system_framework.analytic_degeneration_multivariate_system_framework pr quadratic_form_bound_span a p →
      ∃ η W : Fin k → PowerSeries ℂ, derivative_linear_dependence_condition a η W ∧
        (∀ j, PowerSeries.constantCoeff (η j) = ideal_geometry_conjectures.F.exp_decay_factor (p (Sum.inr j))) ∧
        ∀ G ∈ quadratic_form_bound_span, MvPolynomial.aeval (Sum.elim Fin.elim0 η) G = 0

def rank_and_span_condition {k : ℕ} (L : Submodule ℤ (Fin k → ℤ)) (y : Fin k → ℂ) (η : Fin k → combined_map_def) : Prop :=
  submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension ℂ η) < k ∧ submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension ℂ η ⊔ L) ≤ submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension ℂ η) + height_of_evaluation ℂ η ∧
    ∀ b ∈ annihilator_submodule_over_extension ℂ η, basis_product b η = algebraMap ℂ combined_map_def (basis_product b y)

def main_rank_bound : Prop :=
  ∀ (k c : ℕ) (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) (L : Submodule ℤ (Fin k → ℤ)),
    derivative_linear_dependence_condition a η W → (∀ j, PowerSeries.constantCoeff (η j) ≠ 0) →
    (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      rank_and_span_condition L (fun j => PowerSeries.constantCoeff (η j)) (embed_power_series_into_fraction_ring η)

def cell_complex_analytic_continuation {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_in_C) : Prop :=
  ∃ (σ : ℕ → atom_collection) (η : ℕ → Fin n → combined_map_def), (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (η m)) ∧
    (∀ G : MvPolynomial (Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (η m) G = 0) ∧
    ∀ᶠ m in hyp, rank_and_span_condition (transfer_structure_linear_algebra_transfer (x m)) (fun j => ((matrix_conjugate (σ m) (x m) j : algebraic_closure_Q_in_C) : ℂ)) (η m)

def ring_hom_commutes : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C), diophantine_triple_conditions x → (∃ j : ℕ, ∀ᶠ m in hyp, mackey_prime_characteristic (x m) ≤ (is_bounded_element_bounded_integer_matrix_constructions x m : ℝ) ^ j) → cell_complex_analytic_continuation x

def m_def_11 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C), diophantine_triple_conditions x → cell_complex_analytic_continuation x → False

def lemma_chain_one : Prop := germ_valuation_axioms → etale_lifting → galois_sum_bound_prop → transcendence_degree_lower_bound_roth_type_height_bounds → main_rank_bound
def lemma_chain_two : Prop := germ_valuation_axioms → completion_graph_closure → polynomial_structure_invariance → p_adic_quotient_completion → zero_sum_existence → main_rank_bound → ideal_geometry_conjectures.multivariate_system_framework.pigeonhole_analytic_degeneration → ring_hom_commutes
def lemma_chain_three : Prop := germ_valuation_axioms → etale_lifting → galois_sum_bound_prop → p_adic_quotient_completion → separation_implies_finiteness → m_def_11

def height_bound_for_family (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def galois_descent_condition_roth_type_height_bounds {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, matrix_conjugate σ u ≠ u → ∃ b : Fin n → ℤ, basis_product b (matrix_conjugate σ u / u) ≠ 1 ∧ weighted_sum_sieve_parameters_and_approximation (basis_product b (matrix_conjugate σ u / u)) ≤ θ

def poly_q : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n Q : ℕ) (u : Fin n → F), nonvanishing_on_set_homogeneous_polynomial_nonvanishing u → 1 ≤ Q →
    nondegenerate_pairing u (Q ^ (n * n)) → galois_descent_condition_roth_type_height_bounds u (2 * n * mackey_prime_characteristic u / Q)

def lie_adjoint_and_bilinear_forms : Prop :=
  ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (y : ι → F), nonvanishing_on_set_homogeneous_polynomial_nonvanishing y →
    height_bound_for_family F y (2 * mackey_prime_characteristic y) ∧ (∀ L : ℕ, 1 ≤ L → nondegenerate_pairing y L → height_bound_for_family F y (2 * mackey_prime_characteristic y / L)) ∧
    0 ≤ normalized_log_height_roth_type_height_bounds F y ∧ 0 ≤ normalized_log_discriminant_elliptic_torsion_conjecture F ∧
    (∀ (κ : Type) [Fintype κ] (f : κ → ι), normalized_log_height_roth_type_height_bounds F (y ∘ f) ≤ normalized_log_height_roth_type_height_bounds F y) ∧
    ∀ (κ κ' : Type) (z : κ → F) (z' : κ' → F) (θ θ' : ℝ), height_bound_for_family F z θ → height_bound_for_family F z' θ' →
      (∀ v : HeightOneSpectrum (𝓞 F), (∀ i, v.valuation F (z i) = 1) → (∀ i, v.valuation F (z' i) = 1) →
        ∀ i, v.valuation F (y i) = 1) → normalized_log_height_roth_type_height_bounds F y ≤ θ + θ'

def up {saturation_set : Type} [Field saturation_set] [Algebra ℚ saturation_set] {F : IntermediateField ℚ saturation_set} {n : ℕ} (u : Fin n → F) :
    Fin n → saturation_set := fun i => (u i : saturation_set)

def gaussian_sum_period_domain : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [NumberField saturation_set] [IsGalois ℚ saturation_set] (F : IntermediateField ℚ saturation_set) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (saturation_set ≃ₐ[ℚ] saturation_set)), nonvanishing_on_set_homogeneous_polynomial_nonvanishing u → 0 ≤ θ → height_bound_for_family F u θ → galois_descent_condition_roth_type_height_bounds (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => matrix_conjugate σ (up u)) '' (H : Set (saturation_set ≃ₐ[ℚ] saturation_set))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 saturation_set), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (saturation_set ≃ₐ[ℚ] saturation_set) w.asIdeal ∧ matrix_conjugate σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def least_value_vanishing : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [NumberField saturation_set] [IsGalois ℚ saturation_set] (F : IntermediateField ℚ saturation_set) (n D : ℕ)
    (u : Fin n → F) (θ : ℝ), nonvanishing_on_set_homogeneous_polynomial_nonvanishing u → 0 ≤ θ → height_bound_for_family F u θ → galois_descent_condition_roth_type_height_bounds (up u) θ → Module.finrank ℚ F ≤ D →
    ∀ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 saturation_set), (p : 𝓞 saturation_set) ∈ w.asIdeal ∧
        ∃ σ ∈ Ideal.inertia (saturation_set ≃ₐ[ℚ] saturation_set) w.asIdeal, matrix_conjugate σ (up u) ≠ up u) →
      ∑ p ∈ Ps, Real.log p ≤ 3 * (D : ℝ) ^ 3 * (θ + 1)

def almost_finite_zeros : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [NumberField saturation_set] [IsGalois ℚ saturation_set] (K : IntermediateField ℚ saturation_set) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (saturation_set ≃ₐ[ℚ] saturation_set)) (Ps : Finset ℕ), nonvanishing_on_set_homogeneous_polynomial_nonvanishing s → 0 ≤ θ → height_bound_for_family K s θ →
    galois_descent_condition_roth_type_height_bounds (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => matrix_conjugate σ (up s)) '' (H : Set (saturation_set ≃ₐ[ℚ] saturation_set))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 saturation_set),
      (p : 𝓞 saturation_set) ∈ w.asIdeal → Ideal.inertia (saturation_set ≃ₐ[ℚ] saturation_set) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      normalized_log_discriminant_elliptic_torsion_conjecture K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      normalized_log_discriminant_elliptic_torsion_conjecture K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def stabilizer_of_coloring {n : ℕ} (s u : Fin n → algebraic_closure_Q_in_C) (Y : ℝ) : Set atom_collection :=
  {σ | (∀ (τ : atom_collection) (i : Fin n), σ (τ (u i)) = τ (u i)) ∧ ∀ τ τ' : atom_collection,
    (∀ k, weighted_sum_sieve_parameters_and_approximation (τ (s k) / τ' (s k)) ≤ Y) → ∀ l, σ (τ (s l) / τ' (s l)) = τ (s l) / τ' (s l)}

def weight_lattice_closure {n : ℕ} (s u : Fin n → algebraic_closure_Q_in_C) (Y : ℝ) : Set (Fin n → algebraic_closure_Q_in_C) := (fun σ => matrix_conjugate σ s) '' stabilizer_of_coloring s u Y

def vector_field_and_frame_conditions {n : ℕ} (s : Fin n → algebraic_closure_Q_in_C) (μ : ℕ) (A_succ2_E1 E θ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* algebraic_closure_Q_in_C) (s' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (s' i) = s i) ∧ Module.finrank ℚ K = digit_weighted_with_piecewise_gamma s ∧
      Module.finrank K1 K ≤ μ ∧ normalized_log_discriminant_elliptic_torsion_conjecture K1 ≤ A_succ2_E1 ∧ normalized_log_discriminant_elliptic_torsion_conjecture K ≤ E ∧ height_bound_for_family K s' θ

def main_quantitative_result : Prop :=
  ∀ (n μ bad_prime_condition matrix_auxiliary_linear_relation_existence : ℕ) (s : Fin n → algebraic_closure_Q_in_C) (A : Fin n → Fin n → ℤ) (Y : ℝ), 0 < n → nonvanishing_on_set_homogeneous_polynomial_nonvanishing s → 1 ≤ bad_prime_condition → 1 ≤ matrix_auxiliary_linear_relation_existence →
    0 ≤ Y → nondegenerate_pairing s (bad_prime_condition ^ (n * n)) → nondegenerate_pairing (nat_poly_bound_growth_bound_predicates A s) (matrix_auxiliary_linear_relation_existence ^ (n * n)) → (weight_lattice_closure s (nat_poly_bound_growth_bound_predicates A s) Y).ncard ≤ μ →
      vector_field_and_frame_conditions s μ (10 * n * (digit_weighted_with_piecewise_gamma s : ℝ) ^ 9 * (Y + 2 * n * mackey_prime_characteristic (nat_poly_bound_growth_bound_predicates A s) / matrix_auxiliary_linear_relation_existence + 1))
        (10 * n * (digit_weighted_with_piecewise_gamma s : ℝ) ^ 9 * (Y + 2 * n * mackey_prime_characteristic (nat_poly_bound_growth_bound_predicates A s) / matrix_auxiliary_linear_relation_existence + 1) +
          μ * (2 * n * mackey_prime_characteristic s / bad_prime_condition + 2 * (μ : ℝ) ^ 2 * (2 * n * mackey_prime_characteristic s / bad_prime_condition + 1))) (2 * n * mackey_prime_characteristic s / bad_prime_condition)

def Proj {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_in_C) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) : Prop :=
  ∃ ring_int_embedding : ℕ, ∀ᶠ m in hyp, (∀ l i, |A m l i| ≤ (X m : ℤ) ^ ring_int_embedding) ∧
    ∃ q : ℤ, q ≠ 0 ∧ ∀ a ∈ transfer_structure_linear_algebra_transfer (x m), ∑ l, a l • A m l = q • a

def base_vectors_list : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C) (X : ℕ → ℕ), (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (x m)) → (∀ m, 2 ≤ X m) →
    ∃ A : ℕ → Fin n → Fin n → ℤ, Proj x X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, nondegenerate_pairing (nat_poly_bound_growth_bound_predicates (A m) (x m)) (X m ^ j)

def theorem_chain_1_roth_type_height_bounds : Prop := germ_valuation_axioms → etale_lifting → completion_graph_closure → polynomial_structure_invariance → poly_q
def symmetry_implies_galois_height_bound : Prop := germ_valuation_axioms → lie_adjoint_and_bilinear_forms
def theorem_chain_3_roth_type_height_bounds : Prop := germ_valuation_axioms → completion_graph_closure → lie_adjoint_and_bilinear_forms → gaussian_sum_period_domain
def galois_bound_implies_prime_bound : Prop := gaussian_sum_period_domain → least_value_vanishing
def galois_bound_implies_decomposition : Prop := gaussian_sum_period_domain → almost_finite_zeros
def main_theorem_implication_roth_type_height_bounds : Prop := germ_valuation_axioms → completion_graph_closure → p_adic_quotient_completion → poly_q → lie_adjoint_and_bilinear_forms → least_value_vanishing → almost_finite_zeros → main_quantitative_result
def axiom_extension_to_specialization : Prop := germ_valuation_axioms → base_vectors_list

def bounded_degree_coefficients {I : Type} (m : Polynomial (MvPolynomial I ℤ)) (δ : ℕ) : Prop :=
  m.natDegree ≤ δ ∧ ∀ i, elliptic_torsion_conjecture.G.bound_predicate (m.coeff i) δ

def eval_mod_p {I F : Type} [Field F] (t : I → F) (u : F) (m : Polynomial (MvPolynomial I ℤ)) : F :=
  Polynomial.eval₂ (MvPolynomial.aeval t : MvPolynomial I ℤ →ₐ[ℤ] F).toRingHom u m

def bad_reduction_condition : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (I F : Type) [Field F] (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I ℤ)) (G : MvPolynomial ι ℤ) (δ : ℕ), 2 ≤ δ →
    (∀ j, 1 ≤ (m j).natDegree ∧ bounded_degree_coefficients (m j) δ ∧ eval_mod_p t (η j) (m j) = 0) → elliptic_torsion_conjecture.G.bound_predicate G δ →
      ∃ R : Polynomial (MvPolynomial I ℤ), R ≠ 0 ∧ bounded_degree_coefficients R (δ ^ c) ∧ eval_mod_p t (MvPolynomial.aeval η G) R = 0

def galois_root_adjoin : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

def valuation_bounded_by_prime_power : Prop :=
  ∀ (I ι : Type) [Fintype ι] (t z : I → ℂ) (y : ι → ℂ) (m : ι → Polynomial (MvPolynomial I ℤ)),
    AlgebraicIndependent ℚ t → (∀ j, MvPolynomial.aeval z (m j).leadingCoeff ≠ 0 ∧ eval_mod_p z (y j) (m j) = 0) →
      ∃ η : ι → ℂ, (∀ j, eval_mod_p t (η j) (m j) = 0) ∧ ∀ G : MvPolynomial (I ⊕ ι) ℤ,
        MvPolynomial.aeval (Sum.elim t η) G = 0 → MvPolynomial.aeval (Sum.elim z y) G = 0

def asymptotic_height_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℤ, elliptic_torsion_conjecture.G.bound_predicate G (X m ^ j) →
      (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G) → weighted_sum_sieve_parameters_and_approximation (MvPolynomial.aeval (y m) G) ≤ (X m : ℝ) ^ j')

def asymptotic_height_bound_integral : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → algebraic_closure_Q_in_C) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (y m)) →
    ∃ η : ℕ → ι → ℂ, (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (η m)) ∧
      (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval (approx_star η) G = 0 ↔ MvPolynomial.aeval (approx_star y) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → ℤ, (∀ i, |a i| ≤ (X m : ℤ) ^ j) →
        (basis_product a (y m) = 1 → basis_product a (η m) = 1) ∧ (a ∈ annihilator_submodule_over_extension algebraic_closure_Q_in_C (η m) → weighted_sum_sieve_parameters_and_approximation (basis_product a (y m)) ≤ (X m : ℝ) ^ j')

def fromBlocks_2 {k n : ℕ} (i : Fin k) (L : Submodule ℤ (Fin k × Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {a | ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)}

def slice_height_bound : Prop :=
  ∀ k n : ℕ, (∀ L : Submodule ℤ (Fin k × Fin n → ℤ), submodule_rank_roth_type_height_bounds L = ∑ i, submodule_rank_roth_type_height_bounds (fromBlocks_2 i L) ∧ ∀ i a, a ∈ fromBlocks_2 i L ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
    ∀ (C E : Type) [Field C] [Field E] [Algebra C E] (y : Fin k × Fin n → E) (e : Fin k → ℕ),
      (∀ i, height_of_evaluation C (Sum.elim (fun p : {p : Fin k × Fin n // p.1 < i} => y p) fun l => y (i, l)) ≤
        height_of_evaluation C (fun p : {p : Fin k × Fin n // p.1 < i} => y p) + e i) → height_of_evaluation C y ≤ ∑ i, e i

def ratio_height_bound_roth_type_height_bounds {n : ℕ} (X : ℕ → ℕ) (s : ℕ → ℕ → Fin n → algebraic_closure_Q_in_C) (i : ℕ) (r : ℕ) (φ : Fin n → Fin i → Fin n → ℤ)
    (j m : ℕ) (s' : Fin n → algebraic_closure_Q_in_C) : Prop :=
  0 < r ∧ ∀ l, weighted_sum_sieve_parameters_and_approximation (s' l ^ r / ∏ k : Fin i, basis_product (φ l k) (s k m)) ≤ (X m : ℝ) ^ j

def exists_linear_dependence_approximation : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) (σ : ℕ → ℕ → atom_collection), diophantine_triple_conditions x →
    (∀ m, 2 ≤ X m) → Proj x X A → (∀ k m, nat_poly_bound_growth_bound_predicates (A m) (matrix_conjugate (σ k m) (x m)) = nat_poly_bound_growth_bound_predicates (A m) (x m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        ratio_height_bound_roth_type_height_bounds X (fun k m => matrix_conjugate (σ k m) (x m)) i r φ j m (matrix_conjugate (σ i m) (x m))

def ratio_bound_step : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), diophantine_triple_conditions x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : atom_collection → Fin (t0 + 1), ∀ σ τ : atom_collection,
      nat_poly_bound_growth_bound_predicates (A m) (matrix_conjugate σ (x m)) = nat_poly_bound_growth_bound_predicates (A m) (x m) → nat_poly_bound_growth_bound_predicates (A m) (matrix_conjugate τ (x m)) = nat_poly_bound_growth_bound_predicates (A m) (x m) → cl σ = cl τ →
        ∀ l, weighted_sum_sieve_parameters_and_approximation (σ (x m l) / τ (x m l)) ≤ (X m : ℝ) ^ j

def bounded_cardinality : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), diophantine_triple_conditions x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (weight_lattice_closure (x m) (nat_poly_bound_growth_bound_predicates (A m) (x m)) ((X m : ℝ) ^ j)).ncard ≤ μ

def axiom_ring_hom_implies_specialization : Prop := galois_root_adjoin → valuation_bounded_by_prime_power
def axiom_specialization_implies_height : Prop := bad_reduction_condition → valuation_bounded_by_prime_power → asymptotic_height_bound
def theorem_hypotheses_variant_a : Prop := germ_valuation_axioms → asymptotic_height_bound → asymptotic_height_bound_integral
def prop_multi_hypothesis_chain_six : Prop := germ_valuation_axioms → etale_lifting → galois_sum_bound_prop → p_adic_quotient_completion → separation_implies_finiteness → int_2x2_matrix → asymptotic_height_bound_integral → slice_height_bound → exists_linear_dependence_approximation
def theorem_hypotheses_variant_c : Prop := germ_valuation_axioms → general_block_matrix → completion_graph_closure → exists_linear_dependence_approximation → ratio_bound_step
def theorem_hypotheses_variant_d : Prop := germ_valuation_axioms → etale_lifting → p_adic_quotient_completion → block_matrix_type → ratio_bound_step → bounded_cardinality

def good_state_structure {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_in_C) : Prop := ∀ j : ℕ, ∀ᶠ m in hyp, (is_bounded_element_bounded_integer_matrix_constructions x m : ℝ) ^ j < mackey_prime_characteristic (x m)

def frame_prop_condition {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_in_C) : Prop :=
  ∃ μ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    vector_field_and_frame_conditions (x m) μ (mackey_prime_characteristic (x m) / (is_bounded_element_bounded_integer_matrix_constructions x m : ℝ) ^ j) (ε * mackey_prime_characteristic (x m)) (ε * mackey_prime_characteristic (x m))

def A_succ2_E1 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C), diophantine_triple_conditions x → good_state_structure x → frame_prop_condition x
def grid_pair : Prop := relative_Roth_type_statement → ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_in_C), diophantine_triple_conditions x → good_state_structure x → frame_prop_condition x → False
def growth_approximation_route : Prop := completion_graph_closure → p_adic_quotient_completion → int_2x2_matrix → main_quantitative_result → base_vectors_list → bounded_cardinality → A_succ2_E1
def approximation_contradiction_route : Prop := germ_valuation_axioms → etale_lifting → completion_graph_closure → p_adic_quotient_completion → block_matrix_type → lie_adjoint_and_bilinear_forms → grid_pair

theorem conclusion_from_routes (m1 : good_point_struct) (abs_le_one_cases : ring_hom_commutes) (main_result_step_three : m_def_11) (e1 : A_succ2_E1) (e2 : grid_pair) (h : relative_Roth_type_statement) (n : ℕ) : main_theorem_statement_general n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h0
    by_contra hc
    have hb : diophantine_triple_conditions x := m1 n x ih hx h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, mackey_prime_characteristic (x m) ≤ (is_bounded_element_bounded_integer_matrix_constructions x m : ℝ) ^ j
    · exact main_result_step_three n x hb (abs_le_one_cases n x hb hs)
    · have hl : good_state_structure x := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h n x hb hl (e1 n x hb hl)

def eventual_rank_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ℕ → ι → algebraic_closure_Q_in_C), (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (x m)) →
    ∀ᶠ m in hyp, submodule_rank_roth_type_height_bounds (transfer_structure_linear_algebra_transfer (x m)) ≤ submodule_rank_roth_type_height_bounds (eventually_zero_module x) + height_of_evaluation ℚ (approx_star x)

def iterated_tower_bounds : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (t : κ → ℂ) (f : MvPolynomial (ι ⊕ κ) ℤ),
    AlgebraicIndependent ℚ t → MvPolynomial.aeval (Sum.elim x t) f ≠ 0 →
      ∃ (z : ι ⊕ κ → algebraic_closure_Q_in_C) (r : ℕ), 0 < r ∧ (∀ k, z (Sum.inr k) ^ r = 1) ∧ MvPolynomial.aeval z f ≠ 0 ∧
        ∀ G : MvPolynomial (ι ⊕ κ) ℤ, MvPolynomial.aeval (Sum.elim x t) G = 0 → MvPolynomial.aeval z G = 0

def irreducible_triple_structure : Prop :=
  ∀ (E ι κ : Type) [Field E] [CharZero E] [Fintype ι] [Fintype κ] (x : ι → E) (T : κ → E), nonvanishing_on_set_homogeneous_polynomial_nonvanishing x →
    AlgebraicIndependent ℚ T → ∃ k : ℕ, ∀ (a : ι → ℤ) (c : κ → ℤ),
      basis_product a x * basis_product c (fun i => T i + (k : E)) = 1 → c = 0

def eventual_rank_lower_bound : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ℕ → ι → ℂ) (T : ℕ → κ → ℂ), (∀ m, nonvanishing_on_set_homogeneous_polynomial_nonvanishing (x m)) →
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      submodule_rank_roth_type_height_bounds (transfer_structure_linear_algebra_transfer (x m)) + Fintype.card κ ≤ submodule_rank_roth_type_height_bounds (eventually_zero_module x) + height_of_evaluation ℚ (Sum.elim (approx_star x) (approx_star T))

def is_special_vector_id : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), toroidal_decomposition_data p → ∃ S : Finset (Fin n → ℤ),
    (∀ a ∈ S, ∃ x ∈ param_growth p, monomial_two_var a x ≠ 1) ∧ ∀ q, toroidal_decomposition_data q → p ≤ q → codimension_irreducible_component_dimension_3 q < codimension_irreducible_component_dimension_3 p →
      ∃ a ∈ S, ∀ x ∈ param_growth q, monomial_two_var a x = 1

def prop_a_symmetry_to_eventual_rank_bound : Prop := germ_valuation_axioms → etale_lifting → galois_sum_bound_prop → (∀ n, main_theorem_statement_general n) → eventual_rank_bound
def prop_b_perturbation_to_analytic_bound : Prop := galois_sum_bound_prop → galois_root_adjoin → iterated_tower_bounds
def prop_c_symmetry_to_coefficient_vanishing : Prop := germ_valuation_axioms → irreducible_triple_structure
def prop_d_full_chain_to_rank_lower_bound : Prop := germ_valuation_axioms → etale_lifting → galois_sum_bound_prop → iterated_tower_bounds → irreducible_triple_structure → eventual_rank_bound → eventual_rank_lower_bound
def finite_witness_route : Prop := germ_valuation_axioms → etale_lifting → galois_sum_bound_prop → eventual_rank_lower_bound → is_special_vector_id
def prop_f_finite_basis_existence : Prop := germ_valuation_axioms → (relative_Roth_type_statement → is_special_vector_id) → s_cofinal_finite_cover
def finite_basis_implies_minimal_chain_finiteness : Prop := s_cofinal_finite_cover → minimal_prime_finite
def combined_hypothesis_for_finiteness : Prop := germ_valuation_axioms → etale_lifting → (relative_Roth_type_statement → is_special_vector_id) → s_finiteness_of_unit_exponents
def unit_equation_or_alternative_implies_main : Prop := lie_adjoint_and_bilinear_forms → s_unit_eq_implies_main ∧ s_alt_implies_main

theorem main_theorem_from_bundle_zero_count_main (bound_iterated : germ_valuation_axioms) (k_leq_R_bound : etale_lifting) (card_le_two_pow_T : general_block_matrix) (block_matrix_assembly : galois_sum_bound_prop) (le_two_pow_T : completion_graph_closure) (poly_struct_invariance : polynomial_structure_invariance) (p_adic_quotient_comp : p_adic_quotient_completion) (ext : algebra_extension_step)
    (res : implication_chain_one_roth_type_height_bounds) (embed_single_coord : implication_chain_two_roth_type_height_bounds) (wz : implication_chain_three_roth_type_height_bounds) (m1 : intermediate_implication_1) (double_poly_map : intermediate_implication_2) (ad_J_is_idempotent_cubed : intermediate_implication_3) (c1 : zero_sum_existence) (c2 : lemma_chain_one)
    (abs_le_one_cases : lemma_chain_two) (main_result_step_three : lemma_chain_three) (h_pigeonhole : ideal_geometry_conjectures.multivariate_system_framework.pigeonhole_analytic_degeneration) (p1 : theorem_chain_1_roth_type_height_bounds) (p2 : symmetry_implies_galois_height_bound) (two_pow_le_ack_three : theorem_chain_3_roth_type_height_bounds) (pow_four_le_two_pow : galois_bound_implies_prime_bound)
    (ad_H_is_diagonalizable : galois_bound_implies_decomposition) (hecke_Hv_satisfies_condition : main_theorem_implication_roth_type_height_bounds) (prime_bound_3 : axiom_extension_to_specialization) (r1 : bad_reduction_condition) (r2 : galois_root_adjoin) (minimum_exponential_sum_implies_zero_derivative : axiom_ring_hom_implies_specialization) (fin24_to_fin4_integer_table : axiom_specialization_implies_height) (h_height_bound_31 : theorem_hypotheses_variant_a)
    (etale_lifting_2 : slice_height_bound) (invariant_poly_extension : prop_multi_hypothesis_chain_six) (valuation_growth_bound : theorem_hypotheses_variant_c) (jacobian_wronskian_descent : theorem_hypotheses_variant_d) (e1 : growth_approximation_route) (e2 : approximation_contradiction_route) (kappa_injective : prop_a_symmetry_to_eventual_rank_bound) (t2 : prop_b_perturbation_to_analytic_bound)
    (sum_bounded_by_next_growth : prop_c_symmetry_to_coefficient_vanishing) (derivation_vanishes_on_k0 : prop_d_full_chain_to_rank_lower_bound) (one_le_I_one : finite_witness_route) (cofinal_cover_imp : prop_f_finite_basis_existence) (opt : finite_basis_implies_minimal_chain_finiteness) (h_combined_finiteness : combined_hypothesis_for_finiteness) (rel : unit_equation_or_alternative_implies_main) :
    s_finiteness_of_unit_exponents ∧ s_cofinal_finite_cover ∧ minimal_prime_finite ∧ s_unit_eq_implies_main ∧ s_alt_implies_main := by
  have h_mul_le_9 := embed_single_coord block_matrix_assembly (res bound_iterated block_matrix_assembly ext)
  have sep_implies_finite := wz bound_iterated k_leq_R_bound block_matrix_assembly ext h_mul_le_9
  have hM2 := double_poly_map bound_iterated k_leq_R_bound block_matrix_assembly p_adic_quotient_comp
  have hM3 := ad_J_is_idempotent_cubed bound_iterated k_leq_R_bound block_matrix_assembly
  have hP2 := p2 bound_iterated
  have h_theta_2 := two_pow_le_ack_three bound_iterated le_two_pow_T hP2
  have hypothesis_ref_2 := hecke_Hv_satisfies_condition bound_iterated le_two_pow_T p_adic_quotient_comp (p1 bound_iterated k_leq_R_bound le_two_pow_T poly_struct_invariance) hP2 (pow_four_le_two_pow h_theta_2) (ad_H_is_diagonalizable h_theta_2)
  have h_r_le_8d := jacobian_wronskian_descent bound_iterated k_leq_R_bound p_adic_quotient_comp hM3 (valuation_growth_bound bound_iterated card_le_two_pow_T le_two_pow_T (invariant_poly_extension bound_iterated k_leq_R_bound block_matrix_assembly p_adic_quotient_comp sep_implies_finite hM2 (h_height_bound_31 bound_iterated (fin24_to_fin4_integer_table r1 (minimum_exponential_sum_implies_zero_derivative r2))) etale_lifting_2))
  have hO : relative_Roth_type_statement → is_special_vector_id := fun h => one_le_I_one bound_iterated k_leq_R_bound block_matrix_assembly (derivation_vanishes_on_k0 bound_iterated k_leq_R_bound block_matrix_assembly (t2 block_matrix_assembly r2) (sum_bounded_by_next_growth bound_iterated) (kappa_injective bound_iterated k_leq_R_bound block_matrix_assembly
    (conclusion_from_routes (m1 bound_iterated k_leq_R_bound) (abs_le_one_cases bound_iterated le_two_pow_T poly_struct_invariance p_adic_quotient_comp c1 (c2 bound_iterated k_leq_R_bound block_matrix_assembly h_mul_le_9) h_pigeonhole) (main_result_step_three bound_iterated k_leq_R_bound block_matrix_assembly p_adic_quotient_comp sep_implies_finite)
      (e1 le_two_pow_T p_adic_quotient_comp hM2 hypothesis_ref_2 (prime_bound_3 bound_iterated) h_r_le_8d) (e2 bound_iterated k_leq_R_bound le_two_pow_T p_adic_quotient_comp hM3 hP2) h)))
  exact ⟨h_combined_finiteness bound_iterated k_leq_R_bound hO, cofinal_cover_imp bound_iterated hO, opt (cofinal_cover_imp bound_iterated hO), rel hP2⟩

end

end roth_type_height_bounds
