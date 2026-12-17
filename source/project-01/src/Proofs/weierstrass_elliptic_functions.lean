import Mathlib
import Proofs.weierstrass_period_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.Z

open elliptic_torsion_conjecture.weierstrass_period_bounds

noncomputable section

def injectivity_on_nonlattice : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def addition_formula_wp : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice → a + b ∉ L.lattice →
    PeriodPair.weierstrassP L a ≠ PeriodPair.weierstrassP L b →
      PeriodPair.weierstrassP L (a + b) =
        ((PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) /
            (PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b)) ^ 2 / 4 -
          PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b

def surjectivity_onto_weierstrass_curve : Prop :=
  ∀ (L : PeriodPair) (x y : ℂ), y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x ∧ PeriodPair.derivWeierstrassP L z = y

section section_name_37

variable {l : ℂ} (Λ : lattice_relation_data l)

def base_ideal : Ideal hermitian_complex_structure :=
  Ideal.span (Set.range fun i : Fin 4 => x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.fourier_coefficient i))

def extended_ideal_taylor_shift_ideal_variety (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) : Ideal hermitian_complex_structure :=
  base_ideal Λ ⊔ Ideal.span {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n ∧ b = Λ.iterated_shift_composition κ (rename_low_vars F)}

def nonlattice_tuple (z : Fin 4 → ℂ) : Prop := ∀ i, z i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice

def variety_of_ideal (p : Ideal hermitian_complex_structure) : Set (Fin 4 → ℂ) :=
  {z | nonlattice_tuple Λ z ∧ ∀ b ∈ p, MvPolynomial.aeval (Λ.teichmuller_product z) b = 0}

theorem det_divisible_add (v w : Fin 4 → ℂ) : Λ.adjugate_times_eval (v + w) = Λ.adjugate_times_eval v + Λ.adjugate_times_eval w := by
  simp [lattice_relation_data.adjugate_times_eval, add_smul, Finset.sum_add_distrib]

theorem row_det_smul_homogeneity (c : ℂ) (v : Fin 4 → ℂ) : Λ.adjugate_times_eval (c • v) = c • Λ.adjugate_times_eval v := by
  simp [lattice_relation_data.adjugate_times_eval, Finset.smul_sum, smul_smul]

theorem map_preserves_zero_taylor_shift_ideal_variety : Λ.adjugate_times_eval 0 = 0 := by
  simp [lattice_relation_data.adjugate_times_eval]

def Stab (p : Ideal hermitian_complex_structure) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ b ∈ p, Λ.adjugate_times_eval v b ∈ p}
  add_mem' := by
    intro v w ratio_le_sum_cross hw b hb
    show Λ.adjugate_times_eval (v + w) b ∈ p
    rw [det_divisible_add, Derivation.add_apply]
    exact p.add_mem (ratio_le_sum_cross b hb) (hw b hb)
  zero_mem' := by
    intro b _
    rw [map_preserves_zero_taylor_shift_ideal_variety]
    simp
  smul_mem' := by
    intro c v ratio_le_sum_cross b hb
    show Λ.adjugate_times_eval (c • v) b ∈ p
    rw [row_det_smul_homogeneity, Derivation.smul_apply]
    exact Submodule.smul_of_tower_mem p c (ratio_le_sum_cross b hb)

end section_name_37

def recurrence_seq (J : Finset (Fin 4)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v ratio_le_sum_cross i hi
    simp [ratio_le_sum_cross i hi]

def proj {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (recurrence_seq J).subtype ∘ₗ Submodule.projectionOnto (recurrence_seq J) V h

section section_scope_14

variable {l : ℂ} (Λ : lattice_relation_data l)

def sig {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V) : ℕ :=
  Module.finrank ℂ (Λ.period_range_submodule.map (proj h))

def lattice_meet_coordinate (J : Finset (Fin 4)) : AddSubgroup (Fin 4 → ℂ) :=
  Λ.relation_module ⊓ (recurrence_seq J).toAddSubgroup

end section_scope_14

def iterated_derivation_apply_taylor_shift_ideal_variety {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (μ : Fin n →₀ ℕ) : B → B :=
  (List.finRange n).foldr (fun j g => (⇑(δ j))^[μ j] ∘ g) id

def taylor_coefficient_map {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : MvPowerSeries (Fin n) ℂ :=
  fun μ => (∏ j, ((μ j).factorial : ℂ))⁻¹ * α (iterated_derivation_apply_taylor_shift_ideal_variety δ μ b)

def nonconstant_ideal (n : ℕ) : Ideal (MvPowerSeries (Fin n) ℂ) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ℂ))

def wt (σ T' : ℕ) {n : ℕ} : Fin n → ℕ := fun j => if (j : ℕ) < σ then 1 else T'

section section_name_16

variable {l : ℂ} (Λ : lattice_relation_data l)

def taylor_series_from_vectors {n : ℕ} (u : Fin n → Fin 4 → ℂ) (w : Fin 4 → ℂ) : hermitian_complex_structure → MvPowerSeries (Fin n) ℂ :=
  taylor_coefficient_map (fun j => Λ.adjugate_times_eval (u j)) (MvPolynomial.aeval (Λ.teichmuller_product w)).toRingHom

def field_data (p : Ideal hermitian_complex_structure) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Prop :=
  p1 ∈ recurrence_seq J ∧ ∀ i ∈ J, (∀ γ ∈ Γ, 2 * (p1 i + γ i) ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) ∧
    ∀ c : ℂ, a2_2 i - MvPolynomial.C c ∈ p →
      2 * p1 i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice ∧ Λ.shifted_weierstrass_p_weierstrass_height_lattice i (p1 i) ≠ c ∧ Λ.shifted_weierstrass_p_weierstrass_height_lattice i (2 * p1 i) ≠ c

def good_sequence_properties (p : Ideal hermitian_complex_structure) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 z : Fin 4 → ℂ) :
    Prop :=
  z ∈ variety_of_ideal Λ p ∧ nonlattice_tuple Λ (z - p1) ∧
    ∀ γ ∈ Γ, nonlattice_tuple Λ (z + γ) ∧ ∀ i ∈ J, Λ.shifted_weierstrass_p_weierstrass_height_lattice i (p1 i + γ i) ≠ Λ.shifted_weierstrass_p_weierstrass_height_lattice i (z i - p1 i)

def ideal_from_taylor_shifts (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) (p : Ideal hermitian_complex_structure) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ)
    (γ : Fin 4 → ℂ) : Ideal (MvPowerSeries (Fin m) ℂ) :=
  Ideal.span {f | ∃ (z : Fin 4 → ℂ) (b : hermitian_complex_structure), good_sequence_properties Λ p J Γ p1 z ∧ b ∈ extended_ideal_taylor_shift_ideal_variety Λ F n ∧
    f = taylor_series_from_vectors Λ u (z + γ) b}

end section_name_16

abbrev eighteen_var_poly_ring : Type := MvPolynomial (Fin 8 ⊕ Fin 8) ℂ

def variable_inl (i : Fin 4) : eighteen_var_poly_ring := MvPolynomial.X (Sum.inl (Fin.castAdd 4 i))
def seq_j_invariant_toM (i : Fin 4) : eighteen_var_poly_ring := MvPolynomial.X (Sum.inl (Fin.natAdd 4 i))
def variable_inr (i : Fin 4) : eighteen_var_poly_ring := MvPolynomial.X (Sum.inr (Fin.castAdd 4 i))
def coefficient_inl (i : Fin 4) : eighteen_var_poly_ring := MvPolynomial.X (Sum.inr (Fin.natAdd 4 i))

def upper_to_real_block (J : Finset (Fin 4)) : Set (Fin 8) :=
  {k | ∃ i ∈ J, k = Fin.castAdd 4 i ∨ k = Fin.natAdd 4 i}

def discriminant_like_polynomial_taylor_shift_ideal_variety (l : ℂ) (i : Fin 4) : eighteen_var_poly_ring :=
  (seq_j_invariant_toM i - coefficient_inl i) ^ 2 - (MvPolynomial.C (a_le_t_minus_invR_times_J_t_eq_one l) + variable_inl i + variable_inr i) * (variable_inl i - variable_inr i) ^ 2

def spec (a : Fin 8 → ℂ) : eighteen_var_poly_ring →ₐ[ℂ] hermitian_complex_structure :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k => MvPolynomial.C (a k))

section section_start_4

variable {l : ℂ} (Λ : lattice_relation_data l)

def coordinate_derivation_taylor_shift_ideal_variety (i : Fin 4) : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring :=
  (2 * coefficient_inl i) • MvPolynomial.pderiv (Sum.inr (Fin.castAdd 4 i)) +
    (Polynomial.aeval (variable_inr i) (Polynomial.derivative (Λ.fourier_coefficient i))) •
      MvPolynomial.pderiv (Sum.inr (Fin.natAdd 4 i))

def weighted_derivation_taylor_shift_ideal_variety (v : Fin 4 → ℂ) : Derivation ℂ eighteen_var_poly_ring eighteen_var_poly_ring := ∑ i, v i • coordinate_derivation_taylor_shift_ideal_variety Λ i

def iterated_derivation_composition_taylor_shift_ideal_variety (κ : Fin 2 → ℕ) : eighteen_var_poly_ring → eighteen_var_poly_ring :=
  (⇑(weighted_derivation_taylor_shift_ideal_variety Λ Λ.period_matrix_col0))^[κ 0] ∘ (⇑(weighted_derivation_taylor_shift_ideal_variety Λ Λ.period_matrix_col1))^[κ 1]

def automorphic_data_axioms (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ) : eighteen_var_poly_ring :=
  ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
    ∏ i : Fin 4, if i ∈ J then (variable_inl i - variable_inr i) ^ (2 * D - 2 * m i) * discriminant_like_polynomial_taylor_shift_ideal_variety l i ^ m i
      else variable_inr i ^ m i

def target_set_definition (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal hermitian_complex_structure) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Set hermitian_complex_structure :=
  {b | ∃ (κ : Fin 2 → ℕ) (z : Fin 4 → ℂ), κ 0 + κ 1 ≤ n ∧ good_sequence_properties Λ p J Γ p1 z ∧
    b = spec (Λ.teichmuller_product (z - p1)) (iterated_derivation_composition_taylor_shift_ideal_variety Λ κ (automorphic_data_axioms l J D F))}

end section_start_4

def ideal_chain_property : Prop :=
  ∀ (I : ℕ → Ideal hermitian_complex_structure) (q : Ideal hermitian_complex_structure), q.IsPrime → (∀ r < 9, I r ≤ I (r + 1)) → I 9 ≤ q →
    ∃ r < 9, ∃ p : Ideal hermitian_complex_structure, p.IsPrime ∧ I (r + 1) ≤ p ∧ p ≤ q ∧
      ∃ e : hermitian_complex_structure, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I r

def approximable_class_algebra_closure : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (z : Fin 4 → ℂ), nonlattice_tuple Λ z →
    ∀ b ∈ base_ideal Λ, MvPolynomial.aeval (Λ.teichmuller_product z) b = 0

def directional_derivative_formula_taylor_shift_ideal_variety : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (z v : Fin 4 → ℂ) (t : ℂ) (b : hermitian_complex_structure), nonlattice_tuple Λ (z + t • v) →
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.teichmuller_product (z + s • v)) b)
      (MvPolynomial.aeval (Λ.teichmuller_product (z + t • v)) (Λ.adjugate_times_eval v b)) t

def stability_closure : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (p : Ideal hermitian_complex_structure) (z v : Fin 4 → ℂ), z ∈ variety_of_ideal Λ p → v ∈ Stab Λ p →
    nonlattice_tuple Λ (z + v) → z + v ∈ variety_of_ideal Λ p

def nontrivial_stabilizer : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (p : Ideal hermitian_complex_structure) (F : MvPolynomial (Fin 4) ℂ), F ≠ 0 → rename_low_vars F ∈ p →
    (variety_of_ideal Λ p).Nonempty → Stab Λ p ≠ ⊤

def separability_assumption : Prop :=
  injectivity_on_nonlattice → ∀ (l : ℂ) (Λ : lattice_relation_data l) (i : Fin 4), (Λ.fourier_coefficient i).Separable

def stabilizer_vanishing : Prop :=
  injectivity_on_nonlattice → ∀ (l : ℂ) (Λ : lattice_relation_data l) (p : Ideal hermitian_complex_structure), p.IsPrime → base_ideal Λ ≤ p →
    ∀ (i : Fin 4) (c : ℂ), a2_2 i - MvPolynomial.C c ∈ p → ∀ v ∈ Stab Λ p, v i = 0

def flattening_exists : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) (δ : Fin n → Derivation ℂ B B),
    (∀ i j b, δ i (δ j b) = δ j (δ i b)) → ∀ α : B →+* ℂ,
      ∃ Φ : B →+* MvPowerSeries (Fin n) ℂ, ∀ b, Φ b = taylor_coefficient_map δ α b

def basis_support_degree_bound : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal hermitian_complex_structure)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ), (∀ i, F.degreeOf i < D) →
      ∀ b ∈ target_set_definition Λ F D n p J Γ p1,
        b ∈ MvPolynomial.supported ℂ (upper_to_real_block J) ∧ b.totalDegree ≤ 12 * D

def ideal_span_identity : Prop :=
  addition_formula_wp → ∀ (l : ℂ) (Λ : lattice_relation_data l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal hermitian_complex_structure)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ), (∀ i, F.degreeOf i < D) → (∀ j, u j ∈ recurrence_seq J) →
      (∀ γ ∈ Γ, γ ∈ recurrence_seq J) → field_data Λ p J Γ p1 →
        ∀ γ ∈ Γ, Ideal.span (taylor_series_from_vectors Λ u (p1 + γ) '' target_set_definition Λ F D n p J Γ p1) =
          ideal_from_taylor_shifts Λ F n p J Γ p1 u γ

def exists_good_shift_taylor_shift_ideal_variety : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (p : Ideal hermitian_complex_structure), p.IsPrime →
    ∀ (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)), ∃ p1 : Fin 4 → ℂ, field_data Λ p J Γ p1

def weighted_order_lower_bound : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (F : MvPolynomial (Fin 4) ℂ) (T' r : ℕ) (p : Ideal hermitian_complex_structure)
    (J : Finset (Fin 4)) (h : IsCompl (recurrence_seq J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    extended_ideal_taylor_shift_ideal_variety Λ F ((r + 1) * T') ≤ p → (∀ j : Fin m, (j : ℕ) < sig Λ h → u j ∈ Λ.period_range_submodule.map (proj h)) →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.relation_module, proj h la = γ) →
      ∀ γ ∈ Γ, ∀ f ∈ ideal_from_taylor_shifts Λ F (r * T') p J Γ p1 u γ,
        (T' : ℕ∞) ≤ f.weightedOrder (wt (sig Λ h) T')

def ideal_power_comparison : Prop :=
  surjectivity_onto_weierstrass_curve → injectivity_on_nonlattice → ∀ (l : ℂ) (Λ : lattice_relation_data l) (F : MvPolynomial (Fin 4) ℂ) (n c : ℕ) (p : Ideal hermitian_complex_structure)
    (e : hermitian_complex_structure) (J : Finset (Fin 4)) (h : IsCompl (recurrence_seq J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    p.IsPrime → base_ideal Λ ≤ p → extended_ideal_taylor_shift_ideal_variety Λ F n ≤ p → e ∉ p → Ideal.span {e} * p ^ c ≤ extended_ideal_taylor_shift_ideal_variety Λ F n →
    (variety_of_ideal Λ p).Nonempty → m = J.card → (∀ j, u j ∈ recurrence_seq J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.relation_module, proj h la = γ) → field_data Λ p J Γ p1 →
      ∀ γ ∈ Γ, ∀ k : ℕ, nonconstant_ideal m ^ (4 * c) ≤ ideal_from_taylor_shifts Λ F n p J Γ p1 u γ ⊔ nonconstant_ideal m ^ k

def cardinality_degree_inequality : Prop :=
  injectivity_on_nonlattice → ∀ (l : ℂ) (Λ : lattice_relation_data l) (D T' c σ : ℕ) (J : Finset (Fin 4)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) (L : Set hermitian_complex_structure),
    1 ≤ T' → m = J.card → σ ≤ m → (∀ j, u j ∈ recurrence_seq J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, γ ∈ recurrence_seq J) → (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ lattice_meet_coordinate Λ J → γ = γ') →
    p1 ∈ recurrence_seq J → (∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) →
    (∀ b ∈ L, b ∈ MvPolynomial.supported ℂ (upper_to_real_block J) ∧ b.totalDegree ≤ 12 * D) →
    (∀ γ ∈ Γ, (∀ f ∈ Ideal.span (taylor_series_from_vectors Λ u (p1 + γ) '' L),
        (T' : ℕ∞) ≤ f.weightedOrder (wt σ T')) ∧
      ∀ k : ℕ, nonconstant_ideal m ^ (4 * c) ≤ Ideal.span (taylor_series_from_vectors Λ u (p1 + γ) '' L) ⊔ nonconstant_ideal m ^ k) →
      Γ.card * T' ^ σ ≤ (144 * D) ^ m

def primitive_element : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (D : ℕ) (V : Submodule ℂ (Fin 4 → ℂ)), V ≠ ⊤ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) →
    (∀ (J : Finset (Fin 4)) (h : IsCompl (recurrence_seq J) V) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.relation_module, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ lattice_meet_coordinate Λ J → γ = γ') →
        Γ.card * ((144 * D) ^ 2 + 1) ^ sig Λ h ≤ (144 * D) ^ J.card) →
      Λ.N ≤ (144 * D) ^ 6


theorem half_lattice_property {l : ℂ} (Λ : lattice_relation_data l) : nonlattice_tuple Λ (fun i => Λ.half_periods i / 2) := by
  intro i
  fin_cases i <;>
    simp [lattice_relation_data.half_periods, lattice_relation_data.main_existence_theorem_homogeneous_approximation_4, PeriodPair.ω₁_div_two_notMem_lattice,
      PeriodPair.ω₂_div_two_notMem_lattice]

theorem ideal_monotone_in_n {l : ℂ} (Λ : lattice_relation_data l) (F : MvPolynomial (Fin 4) ℂ) {n n' : ℕ} (hn : n ≤ n') :
    extended_ideal_taylor_shift_ideal_variety Λ F n ≤ extended_ideal_taylor_shift_ideal_variety Λ F n' := by
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro b ⟨κ, hκ, rfl⟩
  exact ⟨κ, hκ.trans hn, rfl⟩

def main_theorem_conjunction_taylor_shift_ideal_variety : Prop :=
  ideal_chain_property → approximable_class_algebra_closure → nontrivial_stabilizer → basis_support_degree_bound → ideal_span_identity → exists_good_shift_taylor_shift_ideal_variety → weighted_order_lower_bound → ideal_power_comparison → cardinality_degree_inequality → primitive_element → injectivity_on_nonlattice → addition_formula_wp → surjectivity_onto_weierstrass_curve → main_conjecture_unfolded

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.Z
