import Mathlib
import Proofs.transcendence_submodules
import Proofs.weierstrass_derivative_bounds
import Proofs.weierstrass_curve_points
import Proofs.elliptic_curve_frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace weierstrass_height_lattice

open Filter NumberField IsDedekindDomain abc_analytic_foundation elliptic_torsion_conjecture
open ideal_geometry_conjectures.Z (hyp)
open roth_type_height_bounds (specialized_dimension succ_from_bound germ_transcendence_degree_roth_type_height_bounds bound_sum_involving_T6 mackey_prime_characteristic)

noncomputable section

variable (E : period_pair_data)

def is_real_vector : Subring ℂ where
  carrier := {α | ∀ w ∈ E.L.lattice, α * w ∈ E.L.lattice}
  mul_mem' := fun {a b} ha hb w hw => by rw [mul_assoc]; exact ha _ (hb w hw)
  one_mem' := fun w hw => by rwa [one_mul]
  add_mem' := fun {a b} ha hb w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' := fun w _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha w hw => by rw [neg_mul]; exact neg_mem (ha w hw)

def lattice_submodule : Submodule (is_real_vector E) ℂ where
  carrier := E.L.lattice
  add_mem' := fun ha hb => add_mem ha hb
  zero_mem' := zero_mem E.L.lattice
  smul_mem' := fun c _ hx => c.2 _ hx

abbrev spectral_decomposition_core : Type := ℂ ⧸ lattice_submodule E

variable {E}

open Classical in
def real_part (P : spectral_decomposition_core E) : ℂ := if P = 0 then 0 else shifted_weierstrass_p_weierstrass_height_lattice E (Quotient.out P)
open Classical in
def imag_part (P : spectral_decomposition_core E) : ℂ := if P = 0 then 0 else half_derivative_weierstrass_p E (Quotient.out P)
def co {ι : Type} (P : ι → spectral_decomposition_core E) : ι ⊕ ι → ℂ := Sum.elim (fun i => real_part (P i)) fun i => imag_part (P i)
def bounded_finite_sum {ι : Type} [Fintype ι] (a : ι → is_real_vector E) (P : ι → spectral_decomposition_core E) : spectral_decomposition_core E := ∑ i, a i • P i
def family_weighted_sums {ι κ : Type} [Fintype ι] (b : κ → ι → is_real_vector E) (P : ι → spectral_decomposition_core E) : κ → spectral_decomposition_core E := fun l => bounded_finite_sum (b l) P
def both_parts_in_set (F : Set ℂ) (Q : spectral_decomposition_core E) : Prop := real_part Q ∈ F ∧ imag_part Q ∈ F
def polynomial_data_structure (Q : spectral_decomposition_core E) : Prop := IsAlgebraic ℚ (real_part Q) ∧ IsAlgebraic ℚ (imag_part Q)
def relation_module {ι : Type} [Fintype ι] (P : ι → spectral_decomposition_core E) : Submodule (is_real_vector E) (ι → is_real_vector E) :=
  Submodule.span (is_real_vector E) {a | bounded_finite_sum a P = 0}
def membership_relation_module (F : Set ℂ) {ι : Type} [Fintype ι] (P : ι → spectral_decomposition_core E) : Submodule (is_real_vector E) (ι → is_real_vector E) :=
  Submodule.span (is_real_vector E) {a | both_parts_in_set F (bounded_finite_sum a P)}
def algebraic_relation_module {ι : Type} [Fintype ι] (P : ι → spectral_decomposition_core E) : Submodule (is_real_vector E) (ι → is_real_vector E) :=
  Submodule.span (is_real_vector E) {a | polynomial_data_structure (bounded_finite_sum a P)}
def eventually_zero_module {ι : Type} [Fintype ι] (P : ℕ → ι → spectral_decomposition_core E) : Submodule (is_real_vector E) (ι → is_real_vector E) :=
  Submodule.span (is_real_vector E) {a | ∀ᶠ m in hyp, bounded_finite_sum a (P m) = 0}
def eventually_algebraic_module {ι : Type} [Fintype ι] (P : ℕ → ι → spectral_decomposition_core E) : Submodule (is_real_vector E) (ι → is_real_vector E) :=
  Submodule.span (is_real_vector E) {a | ∀ᶠ m in hyp, polynomial_data_structure (bounded_finite_sum a (P m))}
abbrev finrank_submodule_x {ι : Type} (L : Submodule (is_real_vector E) (ι → is_real_vector E)) : ℕ := Module.finrank (is_real_vector E) L
def extension_of_scalars_roth_type_height_bounds (C : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) {ι : Type} (L : Submodule (is_real_vector E) (ι → is_real_vector E)) :
    Submodule C (ι → ℂ) :=
  Submodule.span C ((fun (a : ι → is_real_vector E) (i : ι) => (a i : ℂ)) '' (L : Set (ι → is_real_vector E)))
def poly_bound_inductive {ι : Type} (a : ι → is_real_vector E) (S : ℝ) : Prop := ∀ i, ‖(a i : ℂ)‖ ≤ S
def nondegenerate_pairing {ι : Type} [Fintype ι] (P : ι → spectral_decomposition_core E) (S : ℝ) : Prop :=
  ∀ e : ι → is_real_vector E, poly_bound_inductive e S → (∀ a ∈ relation_module P, a ⬝ᵥ e = 0) → e = 0
def degree_of_polynomial_sequence_over_rationals {ι : Type} (P : ℕ → ι → spectral_decomposition_core E) : ℕ := specialized_dimension ℚ (succ_from_bound fun m => co (P m))
def sigma_ratio (δ : ℂ → ℂ) (P : spectral_decomposition_core E) : ℂ := δ (real_part P) / imag_part P
def hermitian_norm (P : spectral_decomposition_core E) : ℝ := Real.sqrt (limUnder atTop fun k : ℕ => weighted_sum_sieve_parameters_and_approximation (real_part ((2 ^ k : ℕ) • P)) / 4 ^ k)
def total_height {ι : Type} [Fintype ι] (P : ι → spectral_decomposition_core E) : ℝ := ∑ i, hermitian_norm (P i)

def sum_index_type (E : period_pair_data) {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ i, IsAlgebraic ℚ (κ i)) ∧ E.l ∈ Set.range κ ∧ ∃ (ρ : is_real_vector E) (A B : Polynomial ℂ), ρ ≠ 0 ∧ IsCoprime A B ∧
    (ρ : ℂ) ∈ Set.range κ ∧ (∀ i, A.coeff i ∈ Set.range κ ∧ B.coeff i ∈ Set.range κ) ∧
    (∀ α : is_real_vector E, ∃ u v : ℤ, α = u + v * ρ ∧ ((ρ : ℂ).im = 0 → v = 0)) ∧ ∀ P : spectral_decomposition_core E, P ≠ 0 →
      (ρ • P = 0 ↔ B.eval (real_part P) = 0) ∧ (ρ • P ≠ 0 → real_part (ρ • P) * B.eval (real_part P) = A.eval (real_part P) ∧
        ρ * imag_part (ρ • P) * B.eval (real_part P) ^ 2 =
          imag_part P * (Polynomial.derivative A * B - A * Polynomial.derivative B).eval (real_part P))

abbrev germ_at_zero {s : ℕ} (κ : Fin s → ℂ) : Type := ℂ ≃ₐ[IntermediateField.adjoin ℚ (Set.range κ)] ℂ

open Classical in
def H_det_one (σ : ℂ → ℂ) (P : spectral_decomposition_core E) : spectral_decomposition_core E :=
  if h : ∃ Q : spectral_decomposition_core E, (Q = 0 ↔ P = 0) ∧ real_part Q = σ (real_part P) ∧ imag_part Q = σ (imag_part P) then h.choose else 0
def apply_endo_to_family {ι : Type} (σ : ℂ → ℂ) (P : ι → spectral_decomposition_core E) : ι → spectral_decomposition_core E := fun i => H_det_one σ (P i)
def galois_orbit_count_from_complex_points_and_polynomials {s : ℕ} (κ : Fin s → ℂ) {ι : Type} (P : ι → spectral_decomposition_core E) : ℕ := bound_sum_involving_T6 (Sum.elim κ (co P))

variable (E)

open Classical in
def elliptic_curve_axioms : Prop :=
  (∀ z : ℂ, z ∉ E.L.lattice → real_part (Submodule.Quotient.mk z : spectral_decomposition_core E) = shifted_weierstrass_p_weierstrass_height_lattice E z ∧
    imag_part (Submodule.Quotient.mk z : spectral_decomposition_core E) = half_derivative_weierstrass_p E z) ∧
  (∀ P : spectral_decomposition_core E, imag_part P ^ 2 = real_part P * (real_part P - 1) * (real_part P - E.l) ∧ (imag_part P = 0 ↔ (2 : ℕ) • P = 0) ∧
    real_part (-P) = real_part P ∧ imag_part (-P) = -imag_part P) ∧
  (∀ P Q : spectral_decomposition_core E, P ≠ 0 → Q ≠ 0 → real_part P = real_part Q → imag_part P = imag_part Q → P = Q) ∧
  (∀ x y : ℂ, y ^ 2 = x * (x - 1) * (x - E.l) → ∃ P : spectral_decomposition_core E, P ≠ 0 ∧ real_part P = x ∧ imag_part P = y) ∧
  (∃ e : spectral_decomposition_core E ≃+ (augmented_label E.l).toAffine.Point, ∀ P, witt_index_inr_inr_inr_inl (e P) = real_part P ∧ elliptic_torsion_conjecture.F.point_y_coordinate (e P) = imag_part P) ∧
  (∀ r : ℕ, 0 < r → {P : spectral_decomposition_core E | r • P = 0}.Finite ∧ {P : spectral_decomposition_core E | r • P = 0}.ncard = r ^ 2 ∧
    ∀ P : spectral_decomposition_core E, r • P = 0 → polynomial_data_structure P)

def product_manifold_block_decomposition : Prop :=
  Module.Finite ℤ (is_real_vector E) ∧ IsNoetherianRing (is_real_vector E) ∧
  (∀ α : is_real_vector E, IsAlgebraic ℚ (α : ℂ) ∧ (α ≠ 0 → 1 ≤ ‖(α : ℂ)‖) ∧ ∃ (β : is_real_vector E) (N : ℕ),
    (β : ℂ) = starRingEnd ℂ α ∧ β * α = N) ∧ (∀ S : ℝ, {α : is_real_vector E | ‖(α : ℂ)‖ ≤ S}.Finite) ∧
  (∃ c : ℝ, ∀ u v : ℤ, |(u : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖ ∧ |(v : ℝ)| ≤ c * ‖u * E.L.ω₁ + v * E.L.ω₂‖) ∧
  ∃ c : ℝ, ∀ (n Q : ℕ) (a : Fin n → is_real_vector E) (ring_int_embedding : Fin n), 1 ≤ Q → a ring_int_embedding ≠ 0 → poly_bound_inductive a ‖(a ring_int_embedding : ℂ)‖ →
    ∃ (u : ℕ) (b : Fin n → is_real_vector E), b ring_int_embedding ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ poly_bound_inductive b (c * (Q : ℝ) ^ (2 * n)) ∧
      poly_bound_inductive (a ring_int_embedding • b - (u : is_real_vector E) • a) (c * ‖(a ring_int_embedding : ℂ)‖ / Q)

def exists_good_field : Prop := ∃ (s : ℕ) (κ : Fin s → ℂ), sum_index_type E κ

def structural_axioms : Prop :=
  (∀ (ι : Type) [Fintype ι] (u v : ι → ℂ), (∀ G : MvPolynomial ι ℤ,
    MvPolynomial.aeval u G = 0 ↔ MvPolynomial.aeval v G = 0) → ∃ σ : ℂ ≃+* ℂ, ∀ i, σ (u i) = v i) ∧
  (∀ (C A F : Type) [Field C] [CommRing A] [Field F] [CharZero C] [Algebra C A] [Algebra C F]
    [Algebra A F] [IsScalarTower C A F], Function.Injective (algebraMap A F) → ∀ D : Derivation C A F,
      ∃ D' : Derivation C F F, ∀ a, D' (algebraMap A F a) = D a) ∧
  ∃ θ : ideal_geometry_conjectures.Z.germ_abbrev ℂ ≃+* ℂ, ∀ c : ℂ, IsAlgebraic ℚ c → θ (ideal_geometry_conjectures.Z.complex_germ_coe c) = c

def galois_height_theory {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ σ : ℂ →+* ℂ, (∀ i, σ (κ i) = κ i) → ∀ (P Q : spectral_decomposition_core E) (α : is_real_vector E), (H_det_one σ P = 0 ↔ P = 0) ∧
    real_part (H_det_one σ P) = σ (real_part P) ∧ imag_part (H_det_one σ P) = σ (imag_part P) ∧ H_det_one σ (P + Q) = H_det_one σ P + H_det_one σ Q ∧
    H_det_one σ (α • P) = α • H_det_one σ P) ∧
  (∀ (σ τ : germ_at_zero κ) (P : spectral_decomposition_core E), H_det_one (σ * τ : germ_at_zero κ) P = H_det_one σ (H_det_one τ P) ∧ H_det_one (1 : germ_at_zero κ) P = P) ∧
  (∀ F : Subfield ℂ, (∀ i, κ i ∈ F) → ∀ (P Q : spectral_decomposition_core E) (α : is_real_vector E), both_parts_in_set F (0 : spectral_decomposition_core E) ∧ (both_parts_in_set F P →
    both_parts_in_set F (α • P) ∧ (both_parts_in_set F Q → both_parts_in_set F (P + Q))) ∧ (α ≠ 0 → both_parts_in_set F (α • P) →
      IsAlgebraic F (real_part P) ∧ IsAlgebraic F (imag_part P))) ∧
  (∀ (ι : Type) [Fintype ι], (∀ (P : ι → spectral_decomposition_core E) (a : ι → is_real_vector E), (a ∈ relation_module P ↔ bounded_finite_sum a P = 0) ∧
      (a ∈ algebraic_relation_module P ↔ polynomial_data_structure (bounded_finite_sum a P)) ∧ ∀ C : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic ℂ, a ∈ membership_relation_module C P ↔ both_parts_in_set C (bounded_finite_sum a P)) ∧
    ∀ P : ℕ → ι → spectral_decomposition_core E, (∀ a, a ∈ eventually_zero_module P ↔ ∀ᶠ m in hyp, bounded_finite_sum a (P m) = 0) ∧
      (∀ a, a ∈ eventually_algebraic_module P ↔ ∀ᶠ m in hyp, polynomial_data_structure (bounded_finite_sum a (P m))) ∧ (∀ᶠ m in hyp, eventually_zero_module P ≤ relation_module (P m)) ∧
      ∀ᶠ m in hyp, eventually_algebraic_module P ≤ algebraic_relation_module (P m)) ∧
  ∀ (ι : Type) [Fintype ι] (P : ι → spectral_decomposition_core E), (∀ i, polynomial_data_structure (P i)) →
    (Set.range fun σ : germ_at_zero κ => apply_endo_to_family σ P).Finite ∧ 1 ≤ galois_orbit_count_from_complex_points_and_polynomials κ P ∧
    (Set.range fun σ : germ_at_zero κ => apply_endo_to_family σ P).ncard * bound_sum_involving_T6 κ = galois_orbit_count_from_complex_points_and_polynomials κ P ∧
    ∀ σ : germ_at_zero κ, relation_module (apply_endo_to_family σ P) = relation_module P ∧ galois_orbit_count_from_complex_points_and_polynomials κ (apply_endo_to_family σ P) = galois_orbit_count_from_complex_points_and_polynomials κ P ∧ ∀ i, polynomial_data_structure (apply_endo_to_family σ P i)

def finite_dominating_set {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (S : ℕ) (a : ι → is_real_vector E) (P P' : ι → spectral_decomposition_core E), 2 ≤ S → poly_bound_inductive a S →
    (∀ i, P i = 0 ↔ P' i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 G (S ^ c) →
      (MvPolynomial.aeval (Sum.elim κ (co P)) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co P')) G = 0)) →
    (bounded_finite_sum a P = 0 ↔ bounded_finite_sum a P' = 0) ∧ ∃ X Y Z : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ,
      elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 X (S ^ c) ∧ elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 Y (S ^ c) ∧ elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 Z (S ^ c) ∧ ∀ U ∈ ({P, P'} : Set (ι → spectral_decomposition_core E)),
        MvPolynomial.aeval (Sum.elim κ (co U)) Z ≠ 0 ∧
        real_part (bounded_finite_sum a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) X ∧
        imag_part (bounded_finite_sum a U) * MvPolynomial.aeval (Sum.elim κ (co U)) Z = MvPolynomial.aeval (Sum.elim κ (co U)) Y

def conjecture_germ_ring_homomorphism : Prop :=
  ∃ (θ : ideal_geometry_conjectures.Z.germ_abbrev ℂ ≃+* ℂ) (hat : (ℕ → spectral_decomposition_core E) →ₗ[is_real_vector E] spectral_decomposition_core E),
    (∀ c : ℂ, IsAlgebraic ℚ c → θ (ideal_geometry_conjectures.Z.complex_germ_coe c) = c) ∧ ∀ Q : ℕ → spectral_decomposition_core E,
      (hat Q = 0 ↔ ∀ᶠ m in hyp, Q m = 0) ∧ real_part (hat Q) = θ (Germ.ofFun fun m => real_part (Q m)) ∧
        imag_part (hat Q) = θ (Germ.ofFun fun m => imag_part (Q m))

def conjecture_derivation_axioms : Prop :=
  ∀ (C : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (δ δ' : Derivation C ℂ ℂ) (P Q : spectral_decomposition_core E) (α : is_real_vector E),
    sigma_ratio δ (P + Q) = sigma_ratio δ P + sigma_ratio δ Q ∧ sigma_ratio δ (α • P) = α * sigma_ratio δ P ∧ δ (real_part P) = sigma_ratio δ P * imag_part P ∧
      sigma_ratio (⁅δ, δ'⁆ : Derivation C ℂ ℂ) P = δ (sigma_ratio δ' P) - δ' (sigma_ratio δ P)

def conjecture_derivation_span_condition : Prop :=
  ∀ (C : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (δ : Derivation C ℂ ℂ) (P : spectral_decomposition_core E), δ (real_part P) ≠ 0 →
    (∀ Q : spectral_decomposition_core E, both_parts_in_set (IntermediateField.adjoin C {real_part P, imag_part P}) Q → ∃ α : is_real_vector E, sigma_ratio δ Q = α * sigma_ratio δ P) ∧
    ∀ w ∈ IntermediateField.adjoin C {real_part P, imag_part P}, ∀ c ∈ C, δ w = c * sigma_ratio δ P → c = 0

def number_theoretic_transfer {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ (∀ P Q : spectral_decomposition_core E, polynomial_data_structure P → polynomial_data_structure Q → hermitian_norm (P + Q) ≤ hermitian_norm P + hermitian_norm Q ∧
    (∀ k : ℤ, hermitian_norm (k • P) = |(k : ℝ)| * hermitian_norm P) ∧ (∀ α : is_real_vector E, hermitian_norm (α • P) ≤ c * ‖(α : ℂ)‖ * hermitian_norm P) ∧
    |hermitian_norm P ^ 2 - weighted_sum_sieve_parameters_and_approximation (real_part P)| ≤ c ∧ weighted_sum_sieve_parameters_and_approximation (imag_part P) ≤ 2 * weighted_sum_sieve_parameters_and_approximation (real_part P) + c ∧ ∀ σ : germ_at_zero κ, hermitian_norm (H_det_one σ P) = hermitian_norm P) ∧
    ∀ (n Q : ℕ) (y : Fin n → spectral_decomposition_core E) (a : Fin n → is_real_vector E), (∀ i, polynomial_data_structure (y i)) → 1 ≤ Q → a ≠ 0 → bounded_finite_sum a y = 0 →
      ∃ b : Fin n → is_real_vector E, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ poly_bound_inductive b (c * (Q : ℝ) ^ (2 * n)) ∧
        hermitian_norm (bounded_finite_sum b y) ≤ c * total_height y / Q

def conjecture_torsion_bound {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℕ, ∀ (P : spectral_decomposition_core E) (d : ℕ), polynomial_data_structure P → galois_orbit_count_from_complex_points_and_polynomials κ ![P] ≤ d → hermitian_norm P * ((d : ℝ) + 1) ^ c ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k ≤ (d + 1) ^ c ∧ k • P = 0

def torus_shift_covering : Prop :=
  ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (φ : F →+* ℂ)
    (l x y x' y' t : F) (Q Q' : spectral_decomposition_core E), φ l = E.l → v 2 = 1 → v l = 1 → v (1 - l) = 1 → Q ≠ 0 → Q' ≠ 0 →
    Q ≠ Q' → φ x = real_part Q → φ y = imag_part Q → φ x' = real_part Q' → φ y' = imag_part Q' → φ t = real_part (Q' - Q) →
    ((v x ≤ 1 ∧ v (x' - x) < 1 ∧ v (y' - y) < 1) ∨ (1 < v x ∧ 1 < v x')) → 1 < v t

def etale_lifting : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule (is_real_vector E) (ι → is_real_vector E)),
    finrank_submodule_x (B ⊔ L) + finrank_submodule_x (B ⊓ L) = finrank_submodule_x B + finrank_submodule_x L ∧
    (∃ b : Fin (finrank_submodule_x B) → ι → is_real_vector E, LinearIndependent (is_real_vector E) b ∧ (∀ l, b l ∈ B) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ a ∈ B, r • a ∈ Submodule.span (is_real_vector E) (Set.range b)) ∧
    (∃ J : Finset ι, J.card + finrank_submodule_x B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ finrank_submodule_x B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → is_real_vector E, r • a ∈ B) ∧
    ((∀ a ∈ L, ∃ q : is_real_vector E, q ≠ 0 ∧ q • a ∈ B) → finrank_submodule_x L ≤ finrank_submodule_x B) ∧
    (∀ C : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic ℂ, Module.finrank C (extension_of_scalars_roth_type_height_bounds C B) = finrank_submodule_x B) ∧
    ∀ (τ : Type) [Fintype τ] (a : τ → ι → is_real_vector E),
      (∀ v ∈ L, ∃ q : is_real_vector E, q ≠ 0 ∧ q • v ∈ Submodule.span (is_real_vector E) (Set.range a)) →
      ∃ T : Finset τ, finrank_submodule_x (B ⊔ L) ≤ T.card + finrank_submodule_x B ∧ ∀ (C : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) (lam : τ → C),
        (∑ l ∈ T, lam l • fun i => (a l i : ℂ)) ∈ extension_of_scalars_roth_type_height_bounds C B → ∀ l ∈ T, lam l = 0) ∧
  (∀ (k n : ℕ) (L : Submodule (is_real_vector E) (Fin k × Fin n → is_real_vector E)), ∃ trace_ball : Fin k → Submodule (is_real_vector E) (Fin n → is_real_vector E),
    finrank_submodule_x L = ∑ i, finrank_submodule_x (trace_ball i) ∧ ∀ i a, a ∈ trace_ball i ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
  ∀ (n : ℕ) (L : Submodule (is_real_vector E) (Fin n → is_real_vector E)) (S : ℝ), 1 ≤ S →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ poly_bound_inductive b S) →
    (∃ b : Fin n → Fin n → is_real_vector E, (∀ l, b l ∈ L ∧ poly_bound_inductive (b l) S) ∧
      ∀ v ∈ L, ∃ q : is_real_vector E, q ≠ 0 ∧ q • v ∈ Submodule.span (is_real_vector E) (Set.range b)) ∧
    (finrank_submodule_x L < n → ∃ e : Fin n → is_real_vector E, e ≠ 0 ∧ poly_bound_inductive e (S ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

structure Base {s : ℕ} (κ : Fin s → ℂ) : Prop where
  sum_lo_sq_times : sum_index_type E κ
  q0 : elliptic_curve_axioms E
  field_extension_valuation_closure : product_manifold_block_decomposition E
  aut : structural_axioms
  act : galois_height_theory E κ
  con : finite_dominating_set E κ
  hat : conjecture_germ_ring_homomorphism E
  om : conjecture_derivation_axioms E
  ht : number_theoretic_transfer E κ
  box_scalar_multiple : etale_lifting E

def conjecture_derivations_characterize_span : Prop :=
  ∀ (C : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) [IsAlgClosed C] (ι : Type) [Fintype ι] (P : ι → spectral_decomposition_core E) (γ : ι → C) (w : ℂ),
    (∀ δ : Derivation C ℂ ℂ, δ w = ∑ i, (γ i : ℂ) * sigma_ratio δ (P i)) → (fun i => (γ i : ℂ)) ∈ extension_of_scalars_roth_type_height_bounds C (membership_relation_module C P)

def conjecture_transcendence_degree_bound : Prop :=
  ∀ (C : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) [IsAlgClosed C] (ι L Z : Type) [Fintype ι] [Fintype L] [Fintype Z]
    (Δ : Set (Derivation C ℂ ℂ)) (P : ι → spectral_decomposition_core E) (c : L → ι → C) (w : L → ℂ) (D : Z → Derivation C ℂ ℂ)
    (index_reindexing_map : Z → ι), (∀ f : ℂ, (∀ δ ∈ Δ, δ f = 0) → f ∈ C) →
    (∀ lam : L → C, (∑ l, lam l • fun i => (c l i : ℂ)) ∈ extension_of_scalars_roth_type_height_bounds C (membership_relation_module C P) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, (c l i : ℂ) * sigma_ratio δ (P i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (real_part (P (index_reindexing_map k'))) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ specialized_dimension C (Sum.elim (co P) w)

def conjecture_eventual_rank_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → spectral_decomposition_core E),
    ∀ᶠ m in hyp, finrank_submodule_x (algebraic_relation_module (P m)) + specialized_dimension algebraic_closure_Q_galois_stabilizer_arithmetic (co (P m)) ≤ finrank_submodule_x (eventually_algebraic_module P) + germ_transcendence_degree_roth_type_height_bounds algebraic_closure_Q_galois_stabilizer_arithmetic fun m => co (P m)

def main_theorem_statement_general (n : ℕ) : Prop :=
  ∀ P : ℕ → Fin n → spectral_decomposition_core E, (∀ m i, polynomial_data_structure (P m i)) → eventually_zero_module P = ⊥ → ∀ᶠ m in hyp, finrank_submodule_x (relation_module (P m)) ≤ degree_of_polynomial_sequence_over_rationals P

variable {E}

def bad_set_complement {n : ℕ} (P : ℕ → Fin n → spectral_decomposition_core E) : Prop :=
  0 < n ∧ (∀ m i, polynomial_data_structure (P m i)) ∧ eventually_zero_module P = ⊥ ∧ ∀ (k : ℕ) (b : Fin k → Fin n → is_real_vector E), k < n →
    LinearIndependent (is_real_vector E) b → ∀ᶠ m in hyp, degree_of_polynomial_sequence_over_rationals P + k <
      degree_of_polynomial_sequence_over_rationals (fun m => family_weighted_sums b (P m)) + finrank_submodule_x (Submodule.span (is_real_vector E) (Set.range b) ⊔ relation_module (P m))

def degree_plus_two {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → spectral_decomposition_core E) (m : ℕ) : ℕ := galois_orbit_count_from_complex_points_and_polynomials κ (P m) + 2

def transcendence_measure_condition {n : ℕ} (P η : Fin n → spectral_decomposition_core E) : Prop :=
  finrank_submodule_x (algebraic_relation_module η) < n ∧ finrank_submodule_x (algebraic_relation_module η ⊔ relation_module P) ≤ finrank_submodule_x (algebraic_relation_module η) + specialized_dimension algebraic_closure_Q_galois_stabilizer_arithmetic (co η) ∧ ∀ b ∈ algebraic_relation_module η, bounded_finite_sum b η = bounded_finite_sum b P

def cell_complex_analytic_continuation {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → spectral_decomposition_core E) : Prop :=
  ∃ (σ : ℕ → germ_at_zero κ) (η : ℕ → Fin n → spectral_decomposition_core E),
    (∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (co (P m)) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (co (η m)) G = 0) ∧ ∀ᶠ m in hyp, transcendence_measure_condition (apply_endo_to_family (σ m) (P m)) (η m)

def analytic_degeneracy_condition {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (a : Fin c → Fin k → ℂ) (p : Fin k → ℂ) : Prop :=
  ∃ (d : ℂ → Fin c × Fin e → ℂ) (ζ : ℂ → Fin k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ t in nhds (0 : ℂ), ζ t = p) ∧
    (∀ᶠ t in nhds (0 : ℂ), ζ t ∈ Z ∧ ∀ l, ∑ j, a l j * ζ t j = ∑ r, β r * d t (l, r)) ∧
    ∀ u u' : Fin c × Fin e, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval ![d t u, d t u'] H = 0

def locally_analytic_description {k : ℕ} (Z : Set (Fin k → ℂ)) : Prop :=
  ∀ p : Fin k → ℂ, ∃ (N : ℕ) (F : Fin N → (Fin k → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (F i) p) ∧
    ∀ᶠ ζ in nhds p, ζ ∈ Z → (∀ i, F i ζ = 0) ∧ ∀ᶠ ζ' in nhds ζ, (∀ i, F i ζ' = 0) → ζ' ∈ Z

def pauler_main_bound : Prop :=
  ∀ (k c e : ℕ) (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ ε : ℝ), locally_analytic_description Z → 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ,
    1 ≤ T → ∀ (a : Fin c → Fin k → ℂ) (symmetric_positive_definite_imaginary : Finset (Fin k → ℂ)),
      (∀ ζ ∈ symmetric_positive_definite_imaginary, ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ ∃ d : Fin c × Fin e → ℤ, (∀ u, |(d u : ℝ)| ≤ T) ∧
        ∀ l, ∑ j, a l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)) →
      c0 * T ^ ε < (symmetric_positive_definite_imaginary.card : ℝ) → ∃ p ∈ symmetric_positive_definite_imaginary, analytic_degeneracy_condition Z β a p

variable (E)

def nonlattice_polynomial_zero_set {n : ℕ} (ValuationDivisibilityCondition : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) : Set (Fin n → ℂ) :=
  {ζ | (∀ i, ζ i ∉ E.L.lattice) ∧ ∀ G ∈ ValuationDivisibilityCondition,
    MvPolynomial.aeval (Sum.elim (fun i => shifted_weierstrass_p_weierstrass_height_lattice E (ζ i)) fun i => half_derivative_weierstrass_p E (ζ i)) G = 0}

def exp_half_product : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E), (∀ k < n, main_theorem_statement_general E k) → (∀ m i, polynomial_data_structure (P m i)) → eventually_zero_module P = ⊥ →
    (∀ᶠ m in hyp, degree_of_polynomial_sequence_over_rationals P < finrank_submodule_x (relation_module (P m))) → bad_set_complement P

def int_2x2_matrix {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  (∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E), bad_set_complement P → (∀ σ : ℕ → germ_at_zero κ, bad_set_complement fun m => apply_endo_to_family (σ m) (P m)) ∧
    ∀ S : ℝ, ∀ᶠ m in hyp, nondegenerate_pairing (P m) S) ∧
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P P' : ℕ → ι → spectral_decomposition_core E) (b : τ → ι → is_real_vector E),
    (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ P' m i = 0) → (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp,
      MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔ MvPolynomial.aeval (Sum.elim κ (co (P' m))) G = 0) →
      degree_of_polynomial_sequence_over_rationals (fun m => family_weighted_sums b (P m)) = degree_of_polynomial_sequence_over_rationals (fun m => family_weighted_sums b (P' m)) ∧ degree_of_polynomial_sequence_over_rationals P = degree_of_polynomial_sequence_over_rationals P' ∧
        degree_of_polynomial_sequence_over_rationals (fun m => family_weighted_sums b (P m)) ≤ degree_of_polynomial_sequence_over_rationals P

def zero_sum_existence : Prop := ∀ (n : ℕ) (ValuationDivisibilityCondition : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)), locally_analytic_description (nonlattice_polynomial_zero_set E ValuationDivisibilityCondition)

def main_rank_bound : Prop :=
  ∀ (n c : ℕ) (ValuationDivisibilityCondition : Finset (MvPolynomial (Fin n ⊕ Fin n) ℚ)) (a : Fin c → Fin n → is_real_vector E) (p : Fin n → ℂ),
    analytic_degeneracy_condition (nonlattice_polynomial_zero_set E ValuationDivisibilityCondition) ![E.L.ω₁, E.L.ω₂] (fun l j => (a l j : ℂ)) p →
    (∀ i, polynomial_data_structure (Submodule.Quotient.mk (p i) : spectral_decomposition_core E)) →
    (∀ v ∈ relation_module fun i => (Submodule.Quotient.mk (p i) : spectral_decomposition_core E),
      ∃ q : is_real_vector E, q ≠ 0 ∧ q • v ∈ Submodule.span (is_real_vector E) (Set.range a)) →
      ∃ η : Fin n → spectral_decomposition_core E, (∀ G ∈ ValuationDivisibilityCondition, MvPolynomial.aeval (co η) G = 0) ∧
        transcendence_measure_condition (fun i => (Submodule.Quotient.mk (p i) : spectral_decomposition_core E)) η

def ring_hom_commutes {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E), bad_set_complement P → (∃ j : ℕ, ∀ᶠ m in hyp, total_height (P m) ≤ (degree_plus_two κ P m : ℝ) ^ j) → cell_complex_analytic_continuation κ P
def small_height_null_vector {s : ℕ} (κ : Fin s → ℂ) : Prop := ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E), bad_set_complement P → cell_complex_analytic_continuation κ P → False

variable {E}

def chain_and_tails_property {s n : ℕ} (κ : Fin s → ℂ) (u : Fin n → spectral_decomposition_core E) (θ : ℝ) : Prop :=
  ∀ σ : germ_at_zero κ, apply_endo_to_family σ u ≠ u → ∃ b : Fin n → is_real_vector E, bounded_finite_sum b (apply_endo_to_family σ u - u) ≠ 0 ∧ hermitian_norm (bounded_finite_sum b (apply_endo_to_family σ u - u)) ≤ θ

def stabilizer_of_fixed_point {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → spectral_decomposition_core E) (Y : ℝ) : Set (germ_at_zero κ) :=
  {σ | (∀ τ : germ_at_zero κ, apply_endo_to_family σ (apply_endo_to_family τ u) = apply_endo_to_family τ u) ∧ ∀ τ τ' : germ_at_zero κ,
    (∀ k, hermitian_norm (H_det_one τ (P k) - H_det_one τ' (P k)) ≤ Y) → apply_endo_to_family σ (apply_endo_to_family τ P - apply_endo_to_family τ' P) = apply_endo_to_family τ P - apply_endo_to_family τ' P}

def weight_lattice_closure {s n : ℕ} (κ : Fin s → ℂ) (P u : Fin n → spectral_decomposition_core E) (Y : ℝ) : Set (Fin n → spectral_decomposition_core E) :=
  (fun σ : germ_at_zero κ => apply_endo_to_family σ P) '' stabilizer_of_fixed_point κ P u Y

def field_structure_def {s n : ℕ} (κ : Fin s → ℂ) (P : Fin n → spectral_decomposition_core E) (B : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* ℂ), (∀ i, Sum.elim κ (co P) i ∈ Set.range φ) ∧
    Module.finrank ℚ K = galois_orbit_count_from_complex_points_and_polynomials κ P ∧ normalized_log_discriminant_elliptic_torsion_conjecture K ≤ B

def Proj {n : ℕ} (P : ℕ → Fin n → spectral_decomposition_core E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → is_real_vector E) : Prop :=
  ∃ ring_int_embedding : ℕ, ∀ᶠ m in hyp, (∀ l, poly_bound_inductive (A m l) ((X m : ℝ) ^ ring_int_embedding)) ∧
    ∃ q : is_real_vector E, q ≠ 0 ∧ ∀ a ∈ relation_module (P m), ∑ l, a l • A m l = q • a

variable (E)

def poly_q {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (n Q : ℕ) (u : Fin n → spectral_decomposition_core E), (∀ i, polynomial_data_structure (u i)) → 1 ≤ Q →
    nondegenerate_pairing u ((c * (Q : ℝ) ^ (2 * n)) ^ n) → chain_and_tails_property κ u (c * total_height u / Q)

def matrix_bound_from_data {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∃ (c : ℝ) (theta_nonvanishing_bound : ℕ), 0 < theta_nonvanishing_bound ∧ ∀ (product_finite_type : Type) [Field product_finite_type] [NumberField product_finite_type] [IsGalois ℚ product_finite_type] (φ : product_finite_type →+* ℂ)
    (F : IntermediateField ℚ product_finite_type) (n μ : ℕ) (u : Fin n → spectral_decomposition_core E) (θ : ℝ) (H : Subgroup (product_finite_type ≃ₐ[ℚ] product_finite_type))
    (k : Fin s → F) (z : Fin n ⊕ Fin n → F), (∀ i, φ (k i) = κ i) → (∀ i, φ (z i) = co u i) → chain_and_tails_property κ u θ →
    F.fixingSubgroup ≤ H → (∀ σ ∈ H, ∀ i, σ (k i : product_finite_type) = k i) →
    ((fun (σ : product_finite_type ≃ₐ[ℚ] product_finite_type) i => σ (z i : product_finite_type)) '' (H : Set (product_finite_type ≃ₐ[ℚ] product_finite_type))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, (theta_nonvanishing_bound : 𝓞 F) ∉ v.asIdeal ∧ ∃ w : HeightOneSpectrum (𝓞 product_finite_type), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (product_finite_type ≃ₐ[ℚ] product_finite_type) w.asIdeal ∧ ∃ i, σ (z i : product_finite_type) ≠ z i) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (μ : ℝ) ^ 2 * (θ ^ 2 + c)

def main_quantitative_result {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ n μ : ℕ, ∃ c : ℕ, ∀ (P : Fin n → spectral_decomposition_core E) (A : Fin n → Fin n → is_real_vector E) (Y h_lift_indep lift_component : ℝ), (∀ i, polynomial_data_structure (P i)) →
    0 ≤ Y → chain_and_tails_property κ P h_lift_indep → (∀ τ : germ_at_zero κ, chain_and_tails_property κ (apply_endo_to_family τ (family_weighted_sums A P)) lift_component) → (weight_lattice_closure κ P (family_weighted_sums A P) Y).ncard ≤ μ →
      field_structure_def κ P (((galois_orbit_count_from_complex_points_and_polynomials κ P : ℝ) + 2) ^ c * (Y ^ 2 + lift_component ^ 2 + 1) + c * h_lift_indep ^ 2)

def discriminant_log_bound_local_ring_discriminant : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → ∃ A : ℕ → Fin n → Fin n → is_real_vector E,
    Proj P X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, nondegenerate_pairing (family_weighted_sums (A m) (P m)) ((X m : ℝ) ^ j)

def exists_algebraic_independence_preservation : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G G' : MvPolynomial ι ℤ, elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 G (X m ^ j) →
      elliptic_torsion_conjecture.G.low_rank_decomposition_circuit_complexity_encoding_3 G' (X m ^ j) → (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G / MvPolynomial.aeval (η m) G') →
        weighted_sum_sieve_parameters_and_approximation (MvPolynomial.aeval (y m) G / MvPolynomial.aeval (y m) G') ≤ (X m : ℝ) ^ j')

def asymptotic_height_bound_integral {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → spectral_decomposition_core E) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m i, polynomial_data_structure (P m i)) →
    ∃ η : ℕ → ι → spectral_decomposition_core E, (∀ᶠ m in hyp, ∀ i, P m i = 0 ↔ η m i = 0) ∧
      (∀ G : MvPolynomial (Fin s ⊕ (ι ⊕ ι)) ℤ, ∀ᶠ m in hyp, MvPolynomial.aeval (Sum.elim κ (co (P m))) G = 0 ↔
        MvPolynomial.aeval (Sum.elim κ (co (η m))) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → is_real_vector E, poly_bound_inductive a ((X m : ℝ) ^ j) →
        (bounded_finite_sum a (P m) = 0 → bounded_finite_sum a (η m) = 0) ∧ (polynomial_data_structure (bounded_finite_sum a (η m)) → hermitian_norm (bounded_finite_sum a (P m)) ≤ (X m : ℝ) ^ j')

def existence_of_A_with_combined_property {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → is_real_vector E) (σ : ℕ → ℕ → germ_at_zero κ), bad_set_complement P →
    (∀ m, 2 ≤ X m) → Proj P X A → (∀ k m, family_weighted_sums (A m) (apply_endo_to_family (σ k m) (P m)) = family_weighted_sums (A m) (P m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ (r j : ℕ) (φ : Fin n → Fin i → Fin n → is_real_vector E), 0 < r ∧ ∀ᶠ m in hyp, ∀ l,
        hermitian_norm (r • H_det_one (σ i m) (P m l) - ∑ k : Fin i, bounded_finite_sum (φ l k) (apply_endo_to_family (σ k m) (P m))) ≤ (X m : ℝ) ^ j

def ratio_bound_step {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → is_real_vector E), bad_set_complement P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : germ_at_zero κ → Fin (t0 + 1), ∀ σ τ : germ_at_zero κ,
      family_weighted_sums (A m) (apply_endo_to_family σ (P m)) = family_weighted_sums (A m) (P m) → family_weighted_sums (A m) (apply_endo_to_family τ (P m)) = family_weighted_sums (A m) (P m) →
        cl σ = cl τ → ∀ l, hermitian_norm (H_det_one σ (P m l) - H_det_one τ (P m l)) ≤ (X m : ℝ) ^ j

def exists_torsion_bound {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E) (H : ℕ → Subgroup (germ_at_zero κ)), bad_set_complement P →
    (∀ m, ∀ σ ∈ H m, ∀ τ ∈ H m, apply_endo_to_family τ (apply_endo_to_family σ (P m) - P m) = apply_endo_to_family σ (P m) - P m) →
      ∃ r : ℕ, 0 < r ∧ ∀ᶠ m in hyp, ∀ σ ∈ H m, r • (apply_endo_to_family σ (P m) - P m) = 0

def bounded_cardinality {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → is_real_vector E), bad_set_complement P → (∀ m, 2 ≤ X m) →
    Proj P X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (weight_lattice_closure κ (P m) (family_weighted_sums (A m) (P m)) ((X m : ℝ) ^ j)).ncard ≤ μ

variable {E}

def good_state_structure {s n : ℕ} (κ : Fin s → ℂ) (P : ℕ → Fin n → spectral_decomposition_core E) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (degree_plus_two κ P m : ℝ) ^ j < total_height (P m)

def bounded_by_m {n : ℕ} (P : ℕ → Fin n → spectral_decomposition_core E) (presentation_data_pade_approximation_main : ℕ → ℝ) (a : Fin n → is_real_vector E) : Prop :=
  ∃ C : ℝ, ∀ᶠ m in hyp, hermitian_norm (bounded_finite_sum a (P m)) ^ 2 ≤ C * presentation_data_pade_approximation_main m

def derivative_height_bound_weierstrass_height_lattice {n : ℕ} (P : ℕ → Fin n → spectral_decomposition_core E) (presentation_data_pade_approximation_main : ℕ → ℝ) : Prop :=
  ∀ (σ : Type) [Fintype σ] (b : Option σ → Fin n → is_real_vector E) (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    AlgebraicIndependent ℚ (succ_from_bound fun m (i : σ) => real_part (bounded_finite_sum (b (some i)) (P m))) →
    (∀ᶠ m in hyp, MvPolynomial.aeval (fun i => real_part (bounded_finite_sum (b i) (P m))) F = 0 ∧ imag_part (bounded_finite_sum (b none) (P m)) *
      MvPolynomial.aeval (fun i => real_part (bounded_finite_sum (b i) (P m))) (MvPolynomial.pderiv none F) ≠ 0) →
      ∃ C : ℝ, ∀ᶠ m in hyp, ∀ i, weighted_sum_sieve_parameters_and_approximation (implicit_derivative_ratio_weierstrass_height_lattice F (fun i => real_part (bounded_finite_sum (b i) (P m))) (fun i => imag_part (bounded_finite_sum (b i) (P m))) i) ≤
        ε * mackey_prime_characteristic (fun i => real_part (bounded_finite_sum (b i) (P m))) + C * presentation_data_pade_approximation_main m

variable (E)

def weighted_finsupp_sum_def {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E), bad_set_complement P → good_state_structure κ P →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, field_structure_def κ (P m) (ε * total_height (P m) ^ 2)

def tau_le_W {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  auxiliary_derivative_bound_property → ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E), good_state_structure κ P →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, field_structure_def κ (P m) (ε * total_height (P m) ^ 2)) → ∃ presentation_data_pade_approximation_main : ℕ → ℝ, (∀ m, 1 ≤ presentation_data_pade_approximation_main m) ∧
      derivative_height_bound_weierstrass_height_lattice P presentation_data_pade_approximation_main ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, presentation_data_pade_approximation_main m ≤ ε * total_height (P m) ^ 2

def trivial_type_class : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ℕ → ι → ℂ) (u : ℕ → ℂ), (∀ m i, IsAlgebraic ℚ (g m i)) →
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (succ_from_bound g))) (Germ.ofFun u : ideal_geometry_conjectures.Z.germ_abbrev ℂ) →
      ∃ C : ℝ, ∀ᶠ m in hyp, weighted_sum_sieve_parameters_and_approximation (u m) ≤ C * (1 + mackey_prime_characteristic (g m))

def derivative_nonvanishing_implies_dependence : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (F : MvPolynomial (Option σ) ℤ) (U : Option σ → spectral_decomposition_core E)
    (b : τ → Option σ → is_real_vector E), MvPolynomial.aeval (fun i => real_part (U i)) F = 0 →
    imag_part (U none) * MvPolynomial.aeval (fun i => real_part (U i)) (MvPolynomial.pderiv none F) ≠ 0 →
    (∀ a : Option σ → is_real_vector E, IsAlgebraic (IntermediateField.adjoin ℚ
        (Set.range (implicit_derivative_ratio_weierstrass_height_lattice F (fun i => real_part (U i)) fun i => imag_part (U i)))) (real_part (bounded_finite_sum a U)) →
      ∃ q : is_real_vector E, q ≠ 0 ∧ q • a ∈ Submodule.span (is_real_vector E) (Set.range b)) →
      ¬ AlgebraicIndependent ℚ fun k => real_part (bounded_finite_sum (b k) U)

def matrix_determinant_diophantine_approximation : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E) (presentation_data_pade_approximation_main : ℕ → ℝ), (∀ m i, polynomial_data_structure (P m i)) → (∀ m, 1 ≤ presentation_data_pade_approximation_main m) → derivative_height_bound_weierstrass_height_lattice P presentation_data_pade_approximation_main →
    ∀ (τ : Type) [Fintype τ] (c : τ → Fin n → is_real_vector E), (∀ k, bounded_by_m P presentation_data_pade_approximation_main (c k)) →
      AlgebraicIndependent ℚ (succ_from_bound fun m k => real_part (bounded_finite_sum (c k) (P m))) → ∀ (r : ℕ) (z : Fin r → Fin n → is_real_vector E),
        (∀ lam : Fin r → is_real_vector E, bounded_by_m P presentation_data_pade_approximation_main (∑ l, lam l • z l) → lam = 0) →
          AlgebraicIndependent ℚ (succ_from_bound fun m k => real_part (bounded_finite_sum (Sum.elim c z k) (P m)))

def grid_pair : Prop :=
  ∀ (n : ℕ) (P : ℕ → Fin n → spectral_decomposition_core E) (presentation_data_pade_approximation_main : ℕ → ℝ), bad_set_complement P → (∀ m, 1 ≤ presentation_data_pade_approximation_main m) → derivative_height_bound_weierstrass_height_lattice P presentation_data_pade_approximation_main →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in hyp, presentation_data_pade_approximation_main m ≤ ε * total_height (P m) ^ 2) → False

theorem conclusion_from_routes {s : ℕ} {κ : Fin s → ℂ} (m1 : exp_half_product E) (matrix_divisibility_implies_subspace_preservation : ring_hom_commutes E κ) (four_element_fin_vector : small_height_null_vector E κ) (e1 : weighted_finsupp_sum_def E κ)
    (period_matrix_col0 : tau_le_W E κ) (e2 : grid_pair E) (h : auxiliary_derivative_bound_property) (n : ℕ) : main_theorem_statement_general E n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP h0
    by_contra hc
    have hb : bad_set_complement P := m1 n P ih hP h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, total_height (P m) ≤ (degree_plus_two κ P m : ℝ) ^ j
    · exact four_element_fin_vector n P hb (matrix_divisibility_implies_subspace_preservation n P hb hs)
    · have hl : good_state_structure κ P := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      obtain ⟨presentation_data_pade_approximation_main, h1, h2, h3⟩ := period_matrix_col0 h n P hl (e1 n P hb hl)
      exact e2 n P presentation_data_pade_approximation_main hb h1 h2 h3

def eventual_rank_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : ℕ → ι → spectral_decomposition_core E), (∀ m i, polynomial_data_structure (P m i)) →
    ∀ᶠ m in hyp, finrank_submodule_x (relation_module (P m)) ≤ finrank_submodule_x (eventually_zero_module P) + degree_of_polynomial_sequence_over_rationals P

def iterated_tower_bounds {s : ℕ} (κ : Fin s → ℂ) : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → spectral_decomposition_core E) (U : τ → spectral_decomposition_core E) (S : ℝ),
    AlgebraicIndependent ℚ (fun k => real_part (U k)) → ∃ (P' : ι ⊕ τ → spectral_decomposition_core E) (r : ℕ), 0 < r ∧ (∀ i, polynomial_data_structure (P' i)) ∧
      (∀ k, r • P' (Sum.inr k) = 0) ∧
      (∀ a : ι ⊕ τ → is_real_vector E, poly_bound_inductive a S → (bounded_finite_sum a (Sum.elim P U) = 0 ↔ bounded_finite_sum a P' = 0)) ∧
      (∀ i, P' i = 0 ↔ Sum.elim P U i = 0) ∧ ∀ G : MvPolynomial (Fin s ⊕ ((ι ⊕ τ) ⊕ (ι ⊕ τ))) ℤ,
        MvPolynomial.aeval (Sum.elim κ (co (Sum.elim P U))) G = 0 → MvPolynomial.aeval (Sum.elim κ (co P')) G = 0

def approximation_hypotheses_valuation_definitions : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ι → spectral_decomposition_core E) (t : τ → ℂ), AlgebraicIndependent ℚ t →
    ∃ k : ℕ, ∀ U : τ → spectral_decomposition_core E, (∀ i, real_part (U i) = t i + k) → ∀ (a : ι → is_real_vector E) (c : τ → is_real_vector E),
      bounded_finite_sum a P + bounded_finite_sum c U = 0 → c = 0

def eventual_rank_lower_bound : Prop :=
  ∀ (ι τ : Type) [Fintype ι] [Fintype τ] (P : ℕ → ι → spectral_decomposition_core E) (t : ℕ → τ → ℂ),
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (t m)) → ∀ᶠ m in hyp,
      finrank_submodule_x (relation_module (P m)) + Fintype.card τ ≤ finrank_submodule_x (eventually_zero_module P) + specialized_dimension ℚ (Sum.elim (succ_from_bound fun m => co (P m)) (succ_from_bound t))

def ideal_dimension_formula : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n q → ∀ P : Fin n → spectral_decomposition_core E, (∀ i, P i ≠ 0) →
    Fin.append (fun i => real_part (P i)) (fun i => imag_part (P i)) ∈ complex_affine_variety q →
    (∀ F : MvPolynomial (Fin (n + n)) algebraic_closure_Q_galois_stabilizer_arithmetic,
      MvPolynomial.aeval (Fin.append (fun i => real_part (P i)) fun i => imag_part (P i)) F = 0 →
        MvPolynomial.map (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) F ∈ q) → span_dimension E (complex_affine_variety q) = finrank_submodule_x (relation_module P)

def ideal_witness_finite_set_property : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    ∃ S : Finset (MvPolynomial (Fin (n + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub E n q → p ≤ q → codimension_irreducible_component_dimension_3 E n q < codimension_irreducible_component_dimension_3 E n p → ∃ F ∈ S, F ∈ q

structure proof_dependency_graph : Prop where
  q0 : ∀ E, elliptic_curve_axioms E
  field_extension_valuation_closure : ∀ E, product_manifold_block_decomposition E
  aut : structural_axioms
  ex : algebraic_number_realization
  sq_2 : ∀ E, elliptic_curve_axioms E → product_manifold_block_decomposition E → exists_good_field E
  act : ∀ E {s} (κ : Fin s → ℂ), sum_index_type E κ → elliptic_curve_axioms E → product_manifold_block_decomposition E → structural_axioms → galois_height_theory E κ
  con : ∀ E {s} (κ : Fin s → ℂ), sum_index_type E κ → elliptic_curve_axioms E → product_manifold_block_decomposition E → finite_dominating_set E κ
  hat : ∀ E {s} (κ : Fin s → ℂ), sum_index_type E κ → elliptic_curve_axioms E → structural_axioms → finite_dominating_set E κ → conjecture_germ_ring_homomorphism E
  om : ∀ E {s} (κ : Fin s → ℂ), sum_index_type E κ → elliptic_curve_axioms E → conjecture_derivation_axioms E
  ht : ∀ E {s} (κ : Fin s → ℂ), sum_index_type E κ → elliptic_curve_axioms E → product_manifold_block_decomposition E → galois_height_theory E κ → number_theoretic_transfer E κ
  box_scalar_multiple : ∀ E, product_manifold_block_decomposition E → etale_lifting E
  span_condition : ∀ E, elliptic_curve_axioms E → conjecture_derivation_span_condition E
  red : ∀ E, elliptic_curve_axioms E → torus_shift_covering E
  h_main_bound_5 : pauler_main_bound
  alg_indep_preserved : exists_algebraic_independence_preservation
  kronecker_delta_index : trivial_type_class
  c1 : ∀ E, zero_sum_existence E
  conjecture_torsion_bound_via_field_extension : ∀ E {s} (κ : Fin s → ℂ), Base E κ → conjecture_torsion_bound E κ
  res : ∀ E {s} (κ : Fin s → ℂ), Base E κ → conjecture_derivation_span_condition E → conjecture_derivations_characterize_span E
  embed_single_coord : ∀ E {s} (κ : Fin s → ℂ), Base E κ → conjecture_derivations_characterize_span E → conjecture_transcendence_degree_bound E
  wz : ∀ E {s} (κ : Fin s → ℂ), Base E κ → conjecture_transcendence_degree_bound E → conjecture_eventual_rank_bound E
  m1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → exp_half_product E
  rho_inv_mul_eq_one : ∀ E {s} (κ : Fin s → ℂ), Base E κ → int_2x2_matrix E κ
  c2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → conjecture_transcendence_degree_bound E → main_rank_bound E
  matrix_divisibility_implies_subspace_preservation : ∀ E {s} (κ : Fin s → ℂ), Base E κ → conjecture_torsion_bound E κ → pauler_main_bound → zero_sum_existence E → main_rank_bound E → ring_hom_commutes E κ
  four_element_fin_vector : ∀ E {s} (κ : Fin s → ℂ), Base E κ → int_2x2_matrix E κ → conjecture_eventual_rank_bound E → small_height_null_vector E κ
  p1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → poly_q E κ
  main_composite_result_height_bounds : ∀ E {s} (κ : Fin s → ℂ), Base E κ → torus_shift_covering E → matrix_bound_from_data E κ
  hecke_Hv_satisfies_condition : ∀ E {s} (κ : Fin s → ℂ), Base E κ → transcendence_degree_and_diophantine_approximation.intermediate_field_degree_bound_transcendence_degree_and_diophantine_approximation → matrix_bound_from_data E κ → main_quantitative_result E κ
  field_degree_bound : transcendence_degree_and_diophantine_approximation.intermediate_field_degree_bound_transcendence_degree_and_diophantine_approximation
  prime_bound : ∀ E {s} (κ : Fin s → ℂ), Base E κ → discriminant_log_bound_local_ring_discriminant E
  h_height_bound_32 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → exists_algebraic_independence_preservation → asymptotic_height_bound_integral E κ
  invariant_poly_extension : ∀ E {s} (κ : Fin s → ℂ), Base E κ → int_2x2_matrix E κ → conjecture_eventual_rank_bound E → asymptotic_height_bound_integral E κ → existence_of_A_with_combined_property E κ
  valuation_growth_bound : ∀ E {s} (κ : Fin s → ℂ), Base E κ → existence_of_A_with_combined_property E κ → ratio_bound_step E κ
  fin : ∀ E {s} (κ : Fin s → ℂ), Base E κ → conjecture_derivations_characterize_span E → exists_torsion_bound E κ
  jacobian_wronskian_descent : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ratio_bound_step E κ → exists_torsion_bound E κ → bounded_cardinality E κ
  e1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → int_2x2_matrix E κ → poly_q E κ → main_quantitative_result E κ → discriminant_log_bound_local_ring_discriminant E → bounded_cardinality E κ → weighted_finsupp_sum_def E κ
  period_matrix_col0 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → tau_le_W E κ
  deriv_implies_dependence : ∀ E {s} (κ : Fin s → ℂ), Base E κ → conjecture_derivations_characterize_span E → derivative_nonvanishing_implies_dependence E
  period_matrix_col1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → trivial_type_class → derivative_nonvanishing_implies_dependence E → matrix_determinant_diophantine_approximation E
  e2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → matrix_determinant_diophantine_approximation E → grid_pair E
  var_index_eq : ∀ E {s} (κ : Fin s → ℂ), Base E κ → (∀ n, main_theorem_statement_general E n) → eventual_rank_bound E
  t2 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → iterated_tower_bounds E κ
  bound_on_bind_one_pow_height_bound_parameters : ∀ E {s} (κ : Fin s → ℂ), Base E κ → approximation_hypotheses_valuation_definitions E
  unit_ball_embedding : ∀ E {s} (κ : Fin s → ℂ), Base E κ → iterated_tower_bounds E κ → approximation_hypotheses_valuation_definitions E → eventual_rank_bound E → eventual_rank_lower_bound E
  g1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → torus_shift_covering E → iterated_tower_bounds E κ → ideal_dimension_formula E
  one_le_I1 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → ideal_dimension_formula E → eventual_rank_lower_bound E → ideal_witness_finite_set_property E
  cofinal_cover_imp : (auxiliary_derivative_bound_property → ∀ E, ideal_witness_finite_set_property E) → s_cofinal_finite_cover
  opt : s_cofinal_finite_cover → minimal_prime_finite

theorem main_composite_bound (l : proof_dependency_graph) : s_cofinal_finite_cover ∧ minimal_prime_finite ∧ algebraic_number_realization := by
  have hO : auxiliary_derivative_bound_property → ∀ E, ideal_witness_finite_set_property E := fun h E => by
    obtain ⟨s, κ, hk⟩ := l.sq_2 E (l.q0 E) (l.field_extension_valuation_closure E)
    have ha := l.act E κ hk (l.q0 E) (l.field_extension_valuation_closure E) l.aut
    have hc := l.con E κ hk (l.q0 E) (l.field_extension_valuation_closure E)
    have b : Base E κ := ⟨hk, l.q0 E, l.field_extension_valuation_closure E, l.aut, ha, hc, l.hat E κ hk (l.q0 E) l.aut hc,
      l.om E κ hk (l.q0 E), l.ht E κ hk (l.q0 E) (l.field_extension_valuation_closure E) ha, l.box_scalar_multiple E (l.field_extension_valuation_closure E)⟩
    have hres := l.res E κ b (l.span_condition E (l.q0 E))
    have hax := l.embed_single_coord E κ b hres
    have hwz := l.wz E κ b hax
    have exponential_inverse_for_level_two := l.rho_inv_mul_eq_one E κ b
    have h_main_bound_3 := l.red E (l.q0 E)
    have h_degree_eq := l.jacobian_wronskian_descent E κ b (l.valuation_growth_bound E κ b (l.invariant_poly_extension E κ b exponential_inverse_for_level_two hwz (l.h_height_bound_32 E κ b l.alg_indep_preserved))) (l.fin E κ b hres)
    exact l.one_le_I1 E κ b (l.g1 E κ b h_main_bound_3 (l.t2 E κ b)) (l.unit_ball_embedding E κ b (l.t2 E κ b) (l.bound_on_bind_one_pow_height_bound_parameters E κ b) (l.var_index_eq E κ b
      (conclusion_from_routes E (l.m1 E κ b) (l.matrix_divisibility_implies_subspace_preservation E κ b (l.conjecture_torsion_bound_via_field_extension E κ b) l.h_main_bound_5 (l.c1 E) (l.c2 E κ b hax))
        (l.four_element_fin_vector E κ b exponential_inverse_for_level_two hwz) (l.e1 E κ b exponential_inverse_for_level_two (l.p1 E κ b) (l.hecke_Hv_satisfies_condition E κ b l.field_degree_bound (l.main_composite_result_height_bounds E κ b h_main_bound_3))
          (l.prime_bound E κ b) h_degree_eq) (l.period_matrix_col0 E κ b) (l.e2 E κ b (l.period_matrix_col1 E κ b l.kronecker_delta_index (l.deriv_implies_dependence E κ b hres))) h)))
  exact ⟨l.cofinal_cover_imp hO, l.opt (l.cofinal_cover_imp hO), l.ex⟩

end

end weierstrass_height_lattice
