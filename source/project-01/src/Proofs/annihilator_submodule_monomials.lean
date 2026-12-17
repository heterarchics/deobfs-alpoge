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

def extended_model {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

theorem monomial_product_equals_zeta_expansion {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : product_powers a x = extended_model a x := rfl

def power_sum_product_bound {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => extended_model (b l) x

def injective_family_def {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def relation_module {F ι : Type} [Field F] [Fintype ι] (x : ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | extended_model a x = 1}

def annihilator_submodule_over_extension (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∃ c : C, algebraMap C F c = extended_model a x}

def eventually_zero_module {F ι : Type} [Field F] [Fintype ι] (x : ℕ → ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, extended_model a (x m) = 1}

def eventually_algebraic_module (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ℕ → ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = extended_model a (x m)}

abbrev submodule_rank_roth_type_height_bounds {ι : Type} (L : Submodule ℤ (ι → ℤ)) : ℕ := Module.finrank ℤ L

def extension_of_scalars_roth_type_height_bounds (C : Type) [Field C] {ι : Type} (L : Submodule ℤ (ι → ℤ)) : Submodule C (ι → C) :=
  Submodule.span C ((fun (a : ι → ℤ) (i : ι) => ((a i : ℤ) : C)) '' (L : Set (ι → ℤ)))

def specialized_dimension (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (ideal_geometry_conjectures.rank_in_subset C (Set.range x)).toNat

def succ_from_bound {F ι : Type} (x : ℕ → ι → F) : ι → ideal_geometry_conjectures.Z.germ_abbrev F := fun i => Germ.ofFun fun m => x m i

instance germ_field_char_zero (F : Type) [Field F] [CharZero F] : CharZero (ideal_geometry_conjectures.Z.germ_abbrev F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* ideal_geometry_conjectures.Z.germ_abbrev F))

abbrev germ_algebra_roth_type_height_bounds (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (ideal_geometry_conjectures.Z.germ_abbrev C) (ideal_geometry_conjectures.Z.germ_abbrev F) :=
  (germ_ring_hom_map (algebraMap C F)).toAlgebra

def germ_transcendence_degree_roth_type_height_bounds (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := germ_algebra_roth_type_height_bounds C F
  specialized_dimension (ideal_geometry_conjectures.Z.germ_abbrev C) (succ_from_bound x)

def nondegenerate_pairing {F ι : Type} [Field F] [Fintype ι] (x : ι → F) (L : ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ (L : ℤ)) → (∀ a ∈ relation_module x, a ⬝ᵥ e = 0) → e = 0

def mackey_prime_characteristic {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, weighted_sum_sieve_parameters_and_approximation (x i)

abbrev atom_collection : Type := algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic

def conjugate_clm {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def bound_sum_involving_T6 {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def degree_plus_two {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (m : ℕ) : ℕ := bound_sum_involving_T6 (x m) + 2

def main_theorem_statement_general (n : ℕ) : Prop :=
  ∀ x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ m, injective_family_def (x m)) → eventually_zero_module x = ⊥ → ∀ᶠ m in hyp, submodule_rank_roth_type_height_bounds (relation_module (x m)) ≤ specialized_dimension ℚ (succ_from_bound x)

def linear_independent_height_growth {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Fin n → ℤ), k < n → LinearIndependent ℤ b →
    ∀ᶠ m in hyp, specialized_dimension ℚ (succ_from_bound x) + k <
      specialized_dimension ℚ (succ_from_bound fun m => power_sum_product_bound b (x m)) + submodule_rank_roth_type_height_bounds (Submodule.span ℤ (Set.range b) ⊔ relation_module (x m))

def symmetry_condition : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [Algebra C F] [Fintype ι],
    (∀ x : ι → F, injective_family_def x → ∀ a b : ι → ℤ, extended_model (a + b) x = extended_model a x * extended_model b x ∧ extended_model a x ≠ 0 ∧
      (∀ r : ℤ, extended_model (r • a) x = extended_model a x ^ r) ∧ (a ∈ relation_module x ↔ extended_model a x = 1) ∧
      (a ∈ annihilator_submodule_over_extension C x ↔ ∃ c : C, algebraMap C F c = extended_model a x)) ∧
    ∀ x : ℕ → ι → F, (∀ m, injective_family_def (x m)) →
      (∀ a, a ∈ eventually_zero_module x ↔ ∀ᶠ m in hyp, extended_model a (x m) = 1) ∧
      (∀ a, a ∈ eventually_algebraic_module C x ↔ ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = extended_model a (x m)) ∧
      (∀ᶠ m in hyp, eventually_zero_module x ≤ relation_module (x m)) ∧ (∀ᶠ m in hyp, eventually_algebraic_module C x ≤ annihilator_submodule_over_extension C (x m)) ∧
      injective_family_def (succ_from_bound x) ∧ ∀ a, extended_model a (succ_from_bound x) = Germ.ofFun fun m => extended_model a (x m)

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

def uniform_bounded_choice : Prop :=
  ∀ (α : Type) (O : ℕ → Set α) (P : ℕ → ℕ → α → Prop), (∀ m, (O m).Nonempty) →
    (∀ s : ℕ → α, (∀ m, s m ∈ O m) → ∃ t, ∀ᶠ m in hyp, P t m (s m)) →
      ∃ t0, ∀ᶠ m in hyp, ∀ s ∈ O m, ∃ t ≤ t0, P t m s

def galois_sum_bound_prop : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → specialized_dimension C y ≤ specialized_dimension C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), injective_family_def x → injective_family_def y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      specialized_dimension ℚ (power_sum_product_bound b x) = specialized_dimension ℚ (power_sum_product_bound b y) ∧ specialized_dimension ℚ x = specialized_dimension ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, power_sum_product_bound b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      specialized_dimension C (Sum.elim p y) + specialized_dimension ℚ (power_sum_product_bound b y) ≤ specialized_dimension C p + specialized_dimension ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = specialized_dimension C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def completion_graph_closure : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F],
    (∀ u v : F, 0 ≤ weighted_sum_sieve_parameters_and_approximation u ∧ weighted_sum_sieve_parameters_and_approximation (u * v) ≤ weighted_sum_sieve_parameters_and_approximation u + weighted_sum_sieve_parameters_and_approximation v ∧ weighted_sum_sieve_parameters_and_approximation (u / v) ≤ weighted_sum_sieve_parameters_and_approximation u + weighted_sum_sieve_parameters_and_approximation v ∧
      weighted_sum_sieve_parameters_and_approximation (u - 1) ≤ weighted_sum_sieve_parameters_and_approximation u + 1 ∧ ∀ r : ℤ, weighted_sum_sieve_parameters_and_approximation (u ^ r) = |(r : ℝ)| * weighted_sum_sieve_parameters_and_approximation u) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (G : MvPolynomial ι ℤ),
      weighted_sum_sieve_parameters_and_approximation (MvPolynomial.aeval y G) ≤ G.totalDegree * mackey_prime_characteristic y + elliptic_torsion_conjecture.G.mv_coeff_sum G) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (a : ι → ℤ) (T : ℝ), (∀ i, |(a i : ℝ)| ≤ T) →
      weighted_sum_sieve_parameters_and_approximation (extended_model a y) ≤ T * mackey_prime_characteristic y) ∧
    ∀ (n : ℕ) (y : Fin n → F) (a : Fin n → ℤ) (H : ℝ) (Q : ℕ), injective_family_def y → (∀ i, weighted_sum_sieve_parameters_and_approximation (y i) ≤ H) → a ≠ 0 →
      extended_model a y = 1 → 1 ≤ Q →
      (∃ b : Fin n → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ n) ∧ (∀ j, a j = 0 → b j = 0) ∧
        weighted_sum_sieve_parameters_and_approximation (extended_model b y) ≤ n * H / Q) ∧
      (50 * (n : ℝ) * H * (bound_sum_involving_T6 y : ℝ) ^ 3 < Q → ∃ c : Fin n → ℤ, c ≠ 0 ∧ extended_model c y = 1 ∧
        (∀ j, |c j| ≤ 2 * (bound_sum_involving_T6 y : ℤ) ^ 2 * (Q : ℤ) ^ n) ∧ ∀ j, a j = 0 → c j = 0)

def polynomial_structure_invariance : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Fin n → ℤ)) (T : ℕ), 1 ≤ T →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ ∀ j, |b j| ≤ (T : ℤ)) →
    (∃ b : Fin n → Fin n → ℤ, (∀ l, b l ∈ L) ∧ (∀ l j, |b l j| ≤ (T : ℤ)) ∧
      ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) ∧
    (submodule_rank_roth_type_height_bounds L < n → ∃ e : Fin n → ℤ, e ≠ 0 ∧ (∀ j, |e j| ≤ (T : ℤ) ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

def p_adic_quotient_completion : Prop :=
  ∀ (n : ℕ) (x : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), (Set.range fun σ : atom_collection => conjugate_clm σ x).Finite ∧
    (Set.range fun σ : atom_collection => conjugate_clm σ x).ncard = bound_sum_involving_T6 x ∧ 1 ≤ bound_sum_involving_T6 x ∧
    ∀ σ : atom_collection, relation_module (conjugate_clm σ x) = relation_module x ∧ bound_sum_involving_T6 (conjugate_clm σ x) = bound_sum_involving_T6 x ∧ (∀ i, weighted_sum_sieve_parameters_and_approximation (conjugate_clm σ x i) = weighted_sum_sieve_parameters_and_approximation (x i)) ∧
      ∀ a, extended_model a (conjugate_clm σ x) = σ (extended_model a x)

def field_extension_lift_root_data : Prop :=
  ∀ (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F),
    AlgebraicIndependent C y → ∀ v : κ → F, ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k

def all_embeddings_extend : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ι → F) (γ : ι → C) (w : F), injective_family_def η →
    (∀ δ : Derivation C F F, δ w = ∑ i, γ i • (δ (η i) / η i)) → γ ∈ extension_of_scalars_roth_type_height_bounds C (annihilator_submodule_over_extension C η)

def transcendence_degree_lower_bound_roth_type_height_bounds : Prop :=
  ∀ (C F ι L Z : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    [Fintype L] [Fintype Z] (Δ : Set (Derivation C F F)) (η : ι → F) (c : L → ι → C) (w : L → F)
    (D : Z → Derivation C F F) (index_reindexing_map : Z → ι), injective_family_def η →
    (∀ f : F, (∀ δ ∈ Δ, δ f = 0) → ∃ a : C, algebraMap C F a = f) →
    (∀ lam : L → C, (∑ l, lam l • c l) ∈ extension_of_scalars_roth_type_height_bounds C (annihilator_submodule_over_extension C η) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, c l i • (δ (η i) / η i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (η (index_reindexing_map k')) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ specialized_dimension C (Sum.elim η w)

def separation_implies_finiteness : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ℕ → ι → F), (∀ m, injective_family_def (η m)) →
      ∀ᶠ m in hyp, submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension C (η m)) + specialized_dimension C (η m) ≤ submodule_rank_roth_type_height_bounds (eventually_algebraic_module C η) + germ_transcendence_degree_roth_type_height_bounds C η

def implication_chain_one_roth_type_height_bounds : Prop := symmetry_condition → galois_sum_bound_prop → field_extension_lift_root_data → all_embeddings_extend
def implication_chain_two_roth_type_height_bounds : Prop := galois_sum_bound_prop → all_embeddings_extend → transcendence_degree_lower_bound_roth_type_height_bounds
def implication_chain_three_roth_type_height_bounds : Prop := symmetry_condition → etale_lifting → galois_sum_bound_prop → field_extension_lift_root_data → transcendence_degree_lower_bound_roth_type_height_bounds → separation_implies_finiteness

def bad_set_complement {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop := 0 < n ∧ (∀ m, injective_family_def (x m)) ∧ eventually_zero_module x = ⊥ ∧ linear_independent_height_growth x

def exp_half_product : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ k < n, main_theorem_statement_general k) → (∀ m, injective_family_def (x m)) → eventually_zero_module x = ⊥ →
    (∀ᶠ m in hyp, specialized_dimension ℚ (succ_from_bound x) < submodule_rank_roth_type_height_bounds (relation_module (x m))) → bad_set_complement x

def int_2x2_matrix : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), bad_set_complement x → (∀ σ : ℕ → atom_collection, bad_set_complement fun m => conjugate_clm (σ m) (x m)) ∧
    ∀ L : ℕ, ∀ᶠ m in hyp, nondegenerate_pairing (x m) L

def limit_height_properties : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), bad_set_complement x → ∀ B : Submodule ℤ (Fin n → ℤ), submodule_rank_roth_type_height_bounds B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin k) ℤ), (∀ l, b l ∈ B) ∧ (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (power_sum_product_bound b (x m)) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (power_sum_product_bound b (x m)) (g i) * extended_model (α i) (x m) = 0

def intermediate_implication_1 : Prop := symmetry_condition → etale_lifting → exp_half_product
def intermediate_implication_2 : Prop := symmetry_condition → etale_lifting → galois_sum_bound_prop → p_adic_quotient_completion → int_2x2_matrix
def intermediate_implication_3 : Prop := symmetry_condition → etale_lifting → galois_sum_bound_prop → limit_height_properties

abbrev power_series_fraction_ring : Type := FractionRing (PowerSeries ℂ)

def embed_power_series_into_fraction_ring {ι : Type} (f : ι → PowerSeries ℂ) : ι → power_series_fraction_ring := fun i => algebraMap (PowerSeries ℂ) power_series_fraction_ring (f i)

def derivative_linear_dependence_condition {k c : ℕ} (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) : Prop :=
  (∀ j, PowerSeries.derivative (R := ℂ) (η j) = PowerSeries.derivative (R := ℂ) (W j) * η j) ∧
    (∃ j, PowerSeries.derivative (R := ℂ) (W j) ≠ 0) ∧
    ∀ l l', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      MvPolynomial.aeval ![∑ j, a l j • W j, ∑ j, a l' j • W j] H = 0

def zero_sum_existence : Prop :=
  ∀ (k c : ℕ) (pr : Fin 0 → Fin 0 × Fin 0) (ValuationDivisibilityCondition : Finset (MvPolynomial (ideal_geometry_conjectures.multivariate_system_framework.sum_index_type 0 k) ℂ))
    (a : Fin c → Fin k → ℤ) (p : ideal_geometry_conjectures.multivariate_system_framework.sum_index_type 0 k → ℂ), ideal_geometry_conjectures.multivariate_system_framework.analytic_degeneration_multivariate_system_framework pr ValuationDivisibilityCondition a p →
      ∃ η W : Fin k → PowerSeries ℂ, derivative_linear_dependence_condition a η W ∧
        (∀ j, PowerSeries.constantCoeff (η j) = ideal_geometry_conjectures.F.e_anticommutation (p (Sum.inr j))) ∧
        ∀ G ∈ ValuationDivisibilityCondition, MvPolynomial.aeval (Sum.elim Fin.elim0 η) G = 0

def rank_and_span_condition {k : ℕ} (L : Submodule ℤ (Fin k → ℤ)) (y : Fin k → ℂ) (η : Fin k → power_series_fraction_ring) : Prop :=
  submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension ℂ η) < k ∧ submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension ℂ η ⊔ L) ≤ submodule_rank_roth_type_height_bounds (annihilator_submodule_over_extension ℂ η) + specialized_dimension ℂ η ∧
    ∀ b ∈ annihilator_submodule_over_extension ℂ η, extended_model b η = algebraMap ℂ power_series_fraction_ring (extended_model b y)

def main_rank_bound : Prop :=
  ∀ (k c : ℕ) (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) (L : Submodule ℤ (Fin k → ℤ)),
    derivative_linear_dependence_condition a η W → (∀ j, PowerSeries.constantCoeff (η j) ≠ 0) →
    (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      rank_and_span_condition L (fun j => PowerSeries.constantCoeff (η j)) (embed_power_series_into_fraction_ring η)

def cell_complex_analytic_continuation {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∃ (σ : ℕ → atom_collection) (η : ℕ → Fin n → power_series_fraction_ring), (∀ m, injective_family_def (η m)) ∧
    (∀ G : MvPolynomial (Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (η m) G = 0) ∧
    ∀ᶠ m in hyp, rank_and_span_condition (relation_module (x m)) (fun j => ((conjugate_clm (σ m) (x m) j : algebraic_closure_Q_galois_stabilizer_arithmetic) : ℂ)) (η m)

def ring_hom_commutes : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), bad_set_complement x → (∃ j : ℕ, ∀ᶠ m in hyp, mackey_prime_characteristic (x m) ≤ (degree_plus_two x m : ℝ) ^ j) → cell_complex_analytic_continuation x

def small_height_null_vector : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), bad_set_complement x → cell_complex_analytic_continuation x → False

def lemma_chain_one : Prop := symmetry_condition → etale_lifting → galois_sum_bound_prop → transcendence_degree_lower_bound_roth_type_height_bounds → main_rank_bound
def lemma_chain_two : Prop := symmetry_condition → completion_graph_closure → polynomial_structure_invariance → p_adic_quotient_completion → zero_sum_existence → main_rank_bound → ideal_geometry_conjectures.multivariate_system_framework.pigeonhole_analytic_degeneration → ring_hom_commutes
def lemma_chain_three : Prop := symmetry_condition → etale_lifting → galois_sum_bound_prop → p_adic_quotient_completion → separation_implies_finiteness → small_height_null_vector

def height_bound_for_family (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def galois_descent_condition_roth_type_height_bounds {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, conjugate_clm σ u ≠ u → ∃ b : Fin n → ℤ, extended_model b (conjugate_clm σ u / u) ≠ 1 ∧ weighted_sum_sieve_parameters_and_approximation (extended_model b (conjugate_clm σ u / u)) ≤ θ

def poly_q : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n Q : ℕ) (u : Fin n → F), injective_family_def u → 1 ≤ Q →
    nondegenerate_pairing u (Q ^ (n * n)) → galois_descent_condition_roth_type_height_bounds u (2 * n * mackey_prime_characteristic u / Q)

def lie_adjoint_and_bilinear_forms : Prop :=
  ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (y : ι → F), injective_family_def y →
    height_bound_for_family F y (2 * mackey_prime_characteristic y) ∧ (∀ L : ℕ, 1 ≤ L → nondegenerate_pairing y L → height_bound_for_family F y (2 * mackey_prime_characteristic y / L)) ∧
    0 ≤ normalized_log_height_roth_type_height_bounds F y ∧ 0 ≤ normalized_log_discriminant_elliptic_torsion_conjecture F ∧
    (∀ (κ : Type) [Fintype κ] (f : κ → ι), normalized_log_height_roth_type_height_bounds F (y ∘ f) ≤ normalized_log_height_roth_type_height_bounds F y) ∧
    ∀ (κ κ' : Type) (z : κ → F) (z' : κ' → F) (θ θ' : ℝ), height_bound_for_family F z θ → height_bound_for_family F z' θ' →
      (∀ v : HeightOneSpectrum (𝓞 F), (∀ i, v.valuation F (z i) = 1) → (∀ i, v.valuation F (z' i) = 1) →
        ∀ i, v.valuation F (y i) = 1) → normalized_log_height_roth_type_height_bounds F y ≤ θ + θ'

def up {product_finite_type : Type} [Field product_finite_type] [Algebra ℚ product_finite_type] {F : IntermediateField ℚ product_finite_type} {n : ℕ} (u : Fin n → F) :
    Fin n → product_finite_type := fun i => (u i : product_finite_type)

def matrix_bound_from_data : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [NumberField product_finite_type] [IsGalois ℚ product_finite_type] (F : IntermediateField ℚ product_finite_type) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (product_finite_type ≃ₐ[ℚ] product_finite_type)), injective_family_def u → 0 ≤ θ → height_bound_for_family F u θ → galois_descent_condition_roth_type_height_bounds (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => conjugate_clm σ (up u)) '' (H : Set (product_finite_type ≃ₐ[ℚ] product_finite_type))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 product_finite_type), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (product_finite_type ≃ₐ[ℚ] product_finite_type) w.asIdeal ∧ conjugate_clm σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def least_value_vanishing : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [NumberField product_finite_type] [IsGalois ℚ product_finite_type] (F : IntermediateField ℚ product_finite_type) (n D : ℕ)
    (u : Fin n → F) (θ : ℝ), injective_family_def u → 0 ≤ θ → height_bound_for_family F u θ → galois_descent_condition_roth_type_height_bounds (up u) θ → Module.finrank ℚ F ≤ D →
    ∀ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 product_finite_type), (p : 𝓞 product_finite_type) ∈ w.asIdeal ∧
        ∃ σ ∈ Ideal.inertia (product_finite_type ≃ₐ[ℚ] product_finite_type) w.asIdeal, conjugate_clm σ (up u) ≠ up u) →
      ∑ p ∈ Ps, Real.log p ≤ 3 * (D : ℝ) ^ 3 * (θ + 1)

def almost_finite_zeros : Prop :=
  ∀ (product_finite_type : Type) [Field product_finite_type] [NumberField product_finite_type] [IsGalois ℚ product_finite_type] (K : IntermediateField ℚ product_finite_type) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (product_finite_type ≃ₐ[ℚ] product_finite_type)) (Ps : Finset ℕ), injective_family_def s → 0 ≤ θ → height_bound_for_family K s θ →
    galois_descent_condition_roth_type_height_bounds (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => conjugate_clm σ (up s)) '' (H : Set (product_finite_type ≃ₐ[ℚ] product_finite_type))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 product_finite_type),
      (p : 𝓞 product_finite_type) ∈ w.asIdeal → Ideal.inertia (product_finite_type ≃ₐ[ℚ] product_finite_type) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      normalized_log_discriminant_elliptic_torsion_conjecture K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      normalized_log_discriminant_elliptic_torsion_conjecture K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def stabilizer_of_fixed_point {n : ℕ} (s u : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (Y : ℝ) : Set atom_collection :=
  {σ | (∀ (τ : atom_collection) (i : Fin n), σ (τ (u i)) = τ (u i)) ∧ ∀ τ τ' : atom_collection,
    (∀ k, weighted_sum_sieve_parameters_and_approximation (τ (s k) / τ' (s k)) ≤ Y) → ∀ l, σ (τ (s l) / τ' (s l)) = τ (s l) / τ' (s l)}

def weight_lattice_closure {n : ℕ} (s u : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (Y : ℝ) : Set (Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) := (fun σ => conjugate_clm σ s) '' stabilizer_of_fixed_point s u Y

def field_structure_def {n : ℕ} (s : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (μ : ℕ) (weighted_finsupp_sum_def E θ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (s' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (s' i) = s i) ∧ Module.finrank ℚ K = bound_sum_involving_T6 s ∧
      Module.finrank K1 K ≤ μ ∧ normalized_log_discriminant_elliptic_torsion_conjecture K1 ≤ weighted_finsupp_sum_def ∧ normalized_log_discriminant_elliptic_torsion_conjecture K ≤ E ∧ height_bound_for_family K s' θ

def main_quantitative_result : Prop :=
  ∀ (n μ product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence : ℕ) (s : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (A : Fin n → Fin n → ℤ) (Y : ℝ), 0 < n → injective_family_def s → 1 ≤ product_manifold_block_decomposition → 1 ≤ matrix_auxiliary_linear_relation_existence →
    0 ≤ Y → nondegenerate_pairing s (product_manifold_block_decomposition ^ (n * n)) → nondegenerate_pairing (power_sum_product_bound A s) (matrix_auxiliary_linear_relation_existence ^ (n * n)) → (weight_lattice_closure s (power_sum_product_bound A s) Y).ncard ≤ μ →
      field_structure_def s μ (10 * n * (bound_sum_involving_T6 s : ℝ) ^ 9 * (Y + 2 * n * mackey_prime_characteristic (power_sum_product_bound A s) / matrix_auxiliary_linear_relation_existence + 1))
        (10 * n * (bound_sum_involving_T6 s : ℝ) ^ 9 * (Y + 2 * n * mackey_prime_characteristic (power_sum_product_bound A s) / matrix_auxiliary_linear_relation_existence + 1) +
          μ * (2 * n * mackey_prime_characteristic s / product_manifold_block_decomposition + 2 * (μ : ℝ) ^ 2 * (2 * n * mackey_prime_characteristic s / product_manifold_block_decomposition + 1))) (2 * n * mackey_prime_characteristic s / product_manifold_block_decomposition)

def Proj {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) : Prop :=
  ∃ ring_int_embedding : ℕ, ∀ᶠ m in hyp, (∀ l i, |A m l i| ≤ (X m : ℤ) ^ ring_int_embedding) ∧
    ∃ q : ℤ, q ≠ 0 ∧ ∀ a ∈ relation_module (x m), ∑ l, a l • A m l = q • a

def discriminant_log_bound_local_ring_discriminant : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (X : ℕ → ℕ), (∀ m, injective_family_def (x m)) → (∀ m, 2 ≤ X m) →
    ∃ A : ℕ → Fin n → Fin n → ℤ, Proj x X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, nondegenerate_pairing (power_sum_product_bound (A m) (x m)) (X m ^ j)

def theorem_chain_1_roth_type_height_bounds : Prop := symmetry_condition → etale_lifting → completion_graph_closure → polynomial_structure_invariance → poly_q
def symmetry_implies_galois_height_bound : Prop := symmetry_condition → lie_adjoint_and_bilinear_forms
def theorem_chain_3_roth_type_height_bounds : Prop := symmetry_condition → completion_graph_closure → lie_adjoint_and_bilinear_forms → matrix_bound_from_data
def galois_bound_implies_prime_bound : Prop := matrix_bound_from_data → least_value_vanishing
def galois_bound_implies_decomposition : Prop := matrix_bound_from_data → almost_finite_zeros
def main_theorem_implication_roth_type_height_bounds : Prop := symmetry_condition → completion_graph_closure → p_adic_quotient_completion → poly_q → lie_adjoint_and_bilinear_forms → least_value_vanishing → almost_finite_zeros → main_quantitative_result
def axiom_extension_to_specialization : Prop := symmetry_condition → discriminant_log_bound_local_ring_discriminant

def bounded_degree_coefficients {I : Type} (m : Polynomial (MvPolynomial I ℤ)) (δ : ℕ) : Prop :=
  m.natDegree ≤ δ ∧ ∀ i, elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 (m.coeff i) δ

def eval_mod_p {I F : Type} [Field F] (t : I → F) (u : F) (m : Polynomial (MvPolynomial I ℤ)) : F :=
  Polynomial.eval₂ (MvPolynomial.aeval t : MvPolynomial I ℤ →ₐ[ℤ] F).toRingHom u m

def good_pair_condition_algebraic_independence_heights_3 : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (I F : Type) [Field F] (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I ℤ)) (G : MvPolynomial ι ℤ) (δ : ℕ), 2 ≤ δ →
    (∀ j, 1 ≤ (m j).natDegree ∧ bounded_degree_coefficients (m j) δ ∧ eval_mod_p t (η j) (m j) = 0) → elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 G δ →
      ∃ R : Polynomial (MvPolynomial I ℤ), R ≠ 0 ∧ bounded_degree_coefficients R (δ ^ c) ∧ eval_mod_p t (MvPolynomial.aeval η G) R = 0

def galois_root_adjoin : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

def hilbert_irreducibility_degree3 : Prop :=
  ∀ (I ι : Type) [Fintype ι] (t z : I → ℂ) (y : ι → ℂ) (m : ι → Polynomial (MvPolynomial I ℤ)),
    AlgebraicIndependent ℚ t → (∀ j, MvPolynomial.aeval z (m j).leadingCoeff ≠ 0 ∧ eval_mod_p z (y j) (m j) = 0) →
      ∃ η : ι → ℂ, (∀ j, eval_mod_p t (η j) (m j) = 0) ∧ ∀ G : MvPolynomial (I ⊕ ι) ℤ,
        MvPolynomial.aeval (Sum.elim t η) G = 0 → MvPolynomial.aeval (Sum.elim z y) G = 0

def asymptotic_height_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℤ, elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 G (X m ^ j) →
      (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G) → weighted_sum_sieve_parameters_and_approximation (MvPolynomial.aeval (y m) G) ≤ (X m : ℝ) ^ j')

def asymptotic_height_bound_integral : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → algebraic_closure_Q_galois_stabilizer_arithmetic) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m, injective_family_def (y m)) →
    ∃ η : ℕ → ι → ℂ, (∀ m, injective_family_def (η m)) ∧
      (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval (succ_from_bound η) G = 0 ↔ MvPolynomial.aeval (succ_from_bound y) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → ℤ, (∀ i, |a i| ≤ (X m : ℤ) ^ j) →
        (extended_model a (y m) = 1 → extended_model a (η m) = 1) ∧ (a ∈ annihilator_submodule_over_extension algebraic_closure_Q_galois_stabilizer_arithmetic (η m) → weighted_sum_sieve_parameters_and_approximation (extended_model a (y m)) ≤ (X m : ℝ) ^ j')

def main_existence_theorem_homogeneous_approximation_4 {k n : ℕ} (i : Fin k) (L : Submodule ℤ (Fin k × Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {a | ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)}

def slice_height_bound : Prop :=
  ∀ k n : ℕ, (∀ L : Submodule ℤ (Fin k × Fin n → ℤ), submodule_rank_roth_type_height_bounds L = ∑ i, submodule_rank_roth_type_height_bounds (main_existence_theorem_homogeneous_approximation_4 i L) ∧ ∀ i a, a ∈ main_existence_theorem_homogeneous_approximation_4 i L ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
    ∀ (C E : Type) [Field C] [Field E] [Algebra C E] (y : Fin k × Fin n → E) (e : Fin k → ℕ),
      (∀ i, specialized_dimension C (Sum.elim (fun p : {p : Fin k × Fin n // p.1 < i} => y p) fun l => y (i, l)) ≤
        specialized_dimension C (fun p : {p : Fin k × Fin n // p.1 < i} => y p) + e i) → specialized_dimension C y ≤ ∑ i, e i

def ratio_height_bound_roth_type_height_bounds {n : ℕ} (X : ℕ → ℕ) (s : ℕ → ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (i : ℕ) (r : ℕ) (φ : Fin n → Fin i → Fin n → ℤ)
    (j m : ℕ) (s' : Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  0 < r ∧ ∀ l, weighted_sum_sieve_parameters_and_approximation (s' l ^ r / ∏ k : Fin i, extended_model (φ l k) (s k m)) ≤ (X m : ℝ) ^ j

def existence_of_A_with_combined_property : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) (σ : ℕ → ℕ → atom_collection), bad_set_complement x →
    (∀ m, 2 ≤ X m) → Proj x X A → (∀ k m, power_sum_product_bound (A m) (conjugate_clm (σ k m) (x m)) = power_sum_product_bound (A m) (x m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        ratio_height_bound_roth_type_height_bounds X (fun k m => conjugate_clm (σ k m) (x m)) i r φ j m (conjugate_clm (σ i m) (x m))

def ratio_bound_step : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), bad_set_complement x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : atom_collection → Fin (t0 + 1), ∀ σ τ : atom_collection,
      power_sum_product_bound (A m) (conjugate_clm σ (x m)) = power_sum_product_bound (A m) (x m) → power_sum_product_bound (A m) (conjugate_clm τ (x m)) = power_sum_product_bound (A m) (x m) → cl σ = cl τ →
        ∀ l, weighted_sum_sieve_parameters_and_approximation (σ (x m l) / τ (x m l)) ≤ (X m : ℝ) ^ j

def bounded_cardinality : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), bad_set_complement x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (weight_lattice_closure (x m) (power_sum_product_bound (A m) (x m)) ((X m : ℝ) ^ j)).ncard ≤ μ

def axiom_ring_hom_implies_specialization : Prop := galois_root_adjoin → hilbert_irreducibility_degree3
def axiom_specialization_implies_height : Prop := good_pair_condition_algebraic_independence_heights_3 → hilbert_irreducibility_degree3 → asymptotic_height_bound
def theorem_hypotheses_variant_a : Prop := symmetry_condition → asymptotic_height_bound → asymptotic_height_bound_integral
def prop_multi_hypothesis_chain_six : Prop := symmetry_condition → etale_lifting → galois_sum_bound_prop → p_adic_quotient_completion → separation_implies_finiteness → int_2x2_matrix → asymptotic_height_bound_integral → slice_height_bound → existence_of_A_with_combined_property
def theorem_hypotheses_variant_c : Prop := symmetry_condition → uniform_bounded_choice → completion_graph_closure → existence_of_A_with_combined_property → ratio_bound_step
def theorem_hypotheses_variant_d : Prop := symmetry_condition → etale_lifting → p_adic_quotient_completion → limit_height_properties → ratio_bound_step → bounded_cardinality

def good_state_structure {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop := ∀ j : ℕ, ∀ᶠ m in hyp, (degree_plus_two x m : ℝ) ^ j < mackey_prime_characteristic (x m)

def prime_ideal_approximation {n : ℕ} (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∃ μ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    field_structure_def (x m) μ (mackey_prime_characteristic (x m) / (degree_plus_two x m : ℝ) ^ j) (ε * mackey_prime_characteristic (x m)) (ε * mackey_prime_characteristic (x m))

def weighted_finsupp_sum_def : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), bad_set_complement x → good_state_structure x → prime_ideal_approximation x
def grid_pair : Prop := relative_Roth_type_statement → ∀ (n : ℕ) (x : ℕ → Fin n → algebraic_closure_Q_galois_stabilizer_arithmetic), bad_set_complement x → good_state_structure x → prime_ideal_approximation x → False
def growth_approximation_route : Prop := completion_graph_closure → p_adic_quotient_completion → int_2x2_matrix → main_quantitative_result → discriminant_log_bound_local_ring_discriminant → bounded_cardinality → weighted_finsupp_sum_def
def approximation_contradiction_route : Prop := symmetry_condition → etale_lifting → completion_graph_closure → p_adic_quotient_completion → limit_height_properties → lie_adjoint_and_bilinear_forms → grid_pair

theorem conclusion_from_routes (m1 : exp_half_product) (matrix_divisibility_implies_subspace_preservation : ring_hom_commutes) (four_element_fin_vector : small_height_null_vector) (e1 : weighted_finsupp_sum_def) (e2 : grid_pair) (h : relative_Roth_type_statement) (n : ℕ) : main_theorem_statement_general n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h0
    by_contra hc
    have hb : bad_set_complement x := m1 n x ih hx h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, mackey_prime_characteristic (x m) ≤ (degree_plus_two x m : ℝ) ^ j
    · exact four_element_fin_vector n x hb (matrix_divisibility_implies_subspace_preservation n x hb hs)
    · have hl : good_state_structure x := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h n x hb hl (e1 n x hb hl)

def eventual_rank_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ℕ → ι → algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ m, injective_family_def (x m)) →
    ∀ᶠ m in hyp, submodule_rank_roth_type_height_bounds (relation_module (x m)) ≤ submodule_rank_roth_type_height_bounds (eventually_zero_module x) + specialized_dimension ℚ (succ_from_bound x)

def iterated_tower_bounds : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (t : κ → ℂ) (f : MvPolynomial (ι ⊕ κ) ℤ),
    AlgebraicIndependent ℚ t → MvPolynomial.aeval (Sum.elim x t) f ≠ 0 →
      ∃ (z : ι ⊕ κ → algebraic_closure_Q_galois_stabilizer_arithmetic) (r : ℕ), 0 < r ∧ (∀ k, z (Sum.inr k) ^ r = 1) ∧ MvPolynomial.aeval z f ≠ 0 ∧
        ∀ G : MvPolynomial (ι ⊕ κ) ℤ, MvPolynomial.aeval (Sum.elim x t) G = 0 → MvPolynomial.aeval z G = 0

def approximation_hypotheses_valuation_definitions : Prop :=
  ∀ (E ι κ : Type) [Field E] [CharZero E] [Fintype ι] [Fintype κ] (x : ι → E) (T : κ → E), injective_family_def x →
    AlgebraicIndependent ℚ T → ∃ k : ℕ, ∀ (a : ι → ℤ) (c : κ → ℤ),
      extended_model a x * extended_model c (fun i => T i + (k : E)) = 1 → c = 0

def eventual_rank_lower_bound : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ℕ → ι → ℂ) (T : ℕ → κ → ℂ), (∀ m, injective_family_def (x m)) →
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      submodule_rank_roth_type_height_bounds (relation_module (x m)) + Fintype.card κ ≤ submodule_rank_roth_type_height_bounds (eventually_zero_module x) + specialized_dimension ℚ (Sum.elim (succ_from_bound x) (succ_from_bound T))

def ideal_witness_finite_set_property : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), complex_analytic_structure p → ∃ S : Finset (Fin n → ℤ),
    (∀ a ∈ S, ∃ x ∈ param_growth p, product_powers a x ≠ 1) ∧ ∀ q, complex_analytic_structure q → p ≤ q → codimension_irreducible_component_dimension_3 q < codimension_irreducible_component_dimension_3 p →
      ∃ a ∈ S, ∀ x ∈ param_growth q, product_powers a x = 1

def prop_a_symmetry_to_eventual_rank_bound : Prop := symmetry_condition → etale_lifting → galois_sum_bound_prop → (∀ n, main_theorem_statement_general n) → eventual_rank_bound
def prop_b_perturbation_to_analytic_bound : Prop := galois_sum_bound_prop → galois_root_adjoin → iterated_tower_bounds
def prop_c_symmetry_to_coefficient_vanishing : Prop := symmetry_condition → approximation_hypotheses_valuation_definitions
def prop_d_full_chain_to_rank_lower_bound : Prop := symmetry_condition → etale_lifting → galois_sum_bound_prop → iterated_tower_bounds → approximation_hypotheses_valuation_definitions → eventual_rank_bound → eventual_rank_lower_bound
def finite_witness_route : Prop := symmetry_condition → etale_lifting → galois_sum_bound_prop → eventual_rank_lower_bound → ideal_witness_finite_set_property
def prop_f_finite_basis_existence : Prop := symmetry_condition → (relative_Roth_type_statement → ideal_witness_finite_set_property) → s_cofinal_finite_cover
def finite_basis_implies_minimal_chain_finiteness : Prop := s_cofinal_finite_cover → minimal_prime_finite
def combined_hypothesis_for_finiteness : Prop := symmetry_condition → etale_lifting → (relative_Roth_type_statement → ideal_witness_finite_set_property) → s_finiteness_of_unit_exponents
def prop_via : Prop := lie_adjoint_and_bilinear_forms → s_unit_eq_implies_main ∧ s_alt_implies_main

theorem main_composite_bound (box_power : symmetry_condition) (box_scalar_multiple : etale_lifting) (card_le_two_pow_threshold : uniform_bounded_choice) (complex_expression_le_bound : galois_sum_bound_prop) (bound_le_two_pow_threshold : completion_graph_closure) (poly_struct_invariance : polynomial_structure_invariance) (p_adic_quotient_comp : p_adic_quotient_completion) (ext : field_extension_lift_root_data)
    (res : implication_chain_one_roth_type_height_bounds) (embed_single_coord : implication_chain_two_roth_type_height_bounds) (wz : implication_chain_three_roth_type_height_bounds) (m1 : intermediate_implication_1) (rho_inv_mul_eq_one : intermediate_implication_2) (implication_chain_14 : intermediate_implication_3) (c1 : zero_sum_existence) (c2 : lemma_chain_one)
    (matrix_divisibility_implies_subspace_preservation : lemma_chain_two) (four_element_fin_vector : lemma_chain_three) (h_pigeonhole : ideal_geometry_conjectures.multivariate_system_framework.pigeonhole_analytic_degeneration) (p1 : theorem_chain_1_roth_type_height_bounds) (p2 : symmetry_implies_galois_height_bound) (main_composite_result_height_bounds : theorem_chain_3_roth_type_height_bounds) (primrec2_pair_fst : galois_bound_implies_prime_bound)
    (primrec2_const_second : galois_bound_implies_decomposition) (hecke_Hv_satisfies_condition : main_theorem_implication_roth_type_height_bounds) (prime_bound : axiom_extension_to_specialization) (r1 : good_pair_condition_algebraic_independence_heights_3) (r2 : galois_root_adjoin) (real_inequality_convexity : axiom_ring_hom_implies_specialization) (zmod4_eval_ring_hom : axiom_specialization_implies_height) (h_height_bound_32 : theorem_hypotheses_variant_a)
    (etale_lifting_2 : slice_height_bound) (invariant_poly_extension : prop_multi_hypothesis_chain_six) (valuation_growth_bound : theorem_hypotheses_variant_c) (jacobian_wronskian_descent : theorem_hypotheses_variant_d) (e1 : growth_approximation_route) (e2 : approximation_contradiction_route) (var_index_eq : prop_a_symmetry_to_eventual_rank_bound) (t2 : prop_b_perturbation_to_analytic_bound)
    (bound_on_bind_one_pow_height_bound_parameters : prop_c_symmetry_to_coefficient_vanishing) (unit_ball_embedding : prop_d_full_chain_to_rank_lower_bound) (one_le_I1 : finite_witness_route) (cofinal_cover_imp : prop_f_finite_basis_existence) (opt : finite_basis_implies_minimal_chain_finiteness) (h_combined_finiteness : combined_hypothesis_for_finiteness) (rel : prop_via) :
    s_finiteness_of_unit_exponents ∧ s_cofinal_finite_cover ∧ minimal_prime_finite ∧ s_unit_eq_implies_main ∧ s_alt_implies_main := by
  have h_mul_le_10 := embed_single_coord complex_expression_le_bound (res box_power complex_expression_le_bound ext)
  have sep_implies_finite := wz box_power box_scalar_multiple complex_expression_le_bound ext h_mul_le_10
  have hM2 := rho_inv_mul_eq_one box_power box_scalar_multiple complex_expression_le_bound p_adic_quotient_comp
  have hM3 := implication_chain_14 box_power box_scalar_multiple complex_expression_le_bound
  have hP2 := p2 box_power
  have h_theta_3 := main_composite_result_height_bounds box_power bound_le_two_pow_threshold hP2
  have hypothesis_ref := hecke_Hv_satisfies_condition box_power bound_le_two_pow_threshold p_adic_quotient_comp (p1 box_power box_scalar_multiple bound_le_two_pow_threshold poly_struct_invariance) hP2 (primrec2_pair_fst h_theta_3) (primrec2_const_second h_theta_3)
  have h_r_le_8d := jacobian_wronskian_descent box_power box_scalar_multiple p_adic_quotient_comp hM3 (valuation_growth_bound box_power card_le_two_pow_threshold bound_le_two_pow_threshold (invariant_poly_extension box_power box_scalar_multiple complex_expression_le_bound p_adic_quotient_comp sep_implies_finite hM2 (h_height_bound_32 box_power (zmod4_eval_ring_hom r1 (real_inequality_convexity r2))) etale_lifting_2))
  have hO : relative_Roth_type_statement → ideal_witness_finite_set_property := fun h => one_le_I1 box_power box_scalar_multiple complex_expression_le_bound (unit_ball_embedding box_power box_scalar_multiple complex_expression_le_bound (t2 complex_expression_le_bound r2) (bound_on_bind_one_pow_height_bound_parameters box_power) (var_index_eq box_power box_scalar_multiple complex_expression_le_bound
    (conclusion_from_routes (m1 box_power box_scalar_multiple) (matrix_divisibility_implies_subspace_preservation box_power bound_le_two_pow_threshold poly_struct_invariance p_adic_quotient_comp c1 (c2 box_power box_scalar_multiple complex_expression_le_bound h_mul_le_10) h_pigeonhole) (four_element_fin_vector box_power box_scalar_multiple complex_expression_le_bound p_adic_quotient_comp sep_implies_finite)
      (e1 bound_le_two_pow_threshold p_adic_quotient_comp hM2 hypothesis_ref (prime_bound box_power) h_r_le_8d) (e2 box_power box_scalar_multiple bound_le_two_pow_threshold p_adic_quotient_comp hM3 hP2) h)))
  exact ⟨h_combined_finiteness box_power box_scalar_multiple hO, cofinal_cover_imp box_power hO, opt (cofinal_cover_imp box_power hO), rel hP2⟩

end

end roth_type_height_bounds
