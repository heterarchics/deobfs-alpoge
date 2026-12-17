import Proofs.divisor_class_pigeonhole

namespace matrix_quadratic_forms

open Matrix galois_stabilizer_spec NumberField CategoryTheory AlgebraicGeometry

abbrev modular_ring_type : Type := ∀ N : ℕ+, ZMod N

abbrev frobenius_energy_measure (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure polarization_condition_matrix_quadratic_forms_2 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def trace_pairing_representative (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : integer_centralizer_subring j →+ ℤ, ∃ b : integer_centralizer_subring j, ∀ a : integer_centralizer_subring j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def intertwining_matrix (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def galois_theta_compatibility (r r' : Matrix κ κ modular_ring_type) (a a' : Matrix κ κ ℤ) : Prop := r' * a.map (↑) = a'.map (↑) * r

def modular_polarization_relation (r : Matrix κ κ modular_ring_type) (c : modular_ring_type) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def compatible_polarization_data_matrix_quadratic_forms_2 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ modular_ring_type) (χ : G →* modular_ring_type) (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧ modular_polarization_relation (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → modular_polarization_relation (ρ s) (χ s) E E

end

def cyclotomic_character_action {K : intermediate_field_Q_galois_stabilizer_arithmetic} (χ : stabilizer_of_intermediate_field K →* modular_ring_type) : Prop :=
  ∀ (s : stabilizer_of_intermediate_field K) (N : ℕ+) (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure abelian_variety_multiplicative_structure {K : intermediate_field_Q_galois_stabilizer_arithmetic} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (g : ℕ) where
  adjoin_subalgebra : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, adjoin_subalgebra)
  exp : (Fin g → ℂ) →+ tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  period : Matrix (Fin g) (frobenius_energy_measure g) ℂ
  complex : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ
  torsion : (frobenius_energy_measure g → ℚ) →+ main_structure_unitary_approximation_setup A
  law : stabilizer_of_intermediate_field K →* Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) modular_ring_type
  dim_eq : dim A = g
  schematization_data_2 : schematization_data parameter exp
  period_complex : complex_intertwiner period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : frobenius_energy_measure g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, tree_truncation_data.map A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  frobenius_action : ∀ (s : stabilizer_of_intermediate_field K) (N : ℕ+) (m m' : frobenius_energy_measure g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def motive_exists_character_and_torsion_finiteness : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K], (∃ χ : stabilizer_of_intermediate_field K →* modular_ring_type, cyclotomic_character_action χ) ∧
  ∀ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ), Nonempty (abelian_variety_multiplicative_structure A e (dim A)) ∧ ∀ g (F : abelian_variety_multiplicative_structure A e g) (N : ℕ+),
    ∃ Z : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ s : stabilizer_of_intermediate_field K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2 : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A B : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (g : ℕ) (F : abelian_variety_multiplicative_structure A e g)
  (F' : abelian_variety_multiplicative_structure B e g) (a : Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ), intertwining_matrix F.complex F'.complex a →
    (∀ s, ∃ a', intertwining_matrix F.complex F'.complex a' ∧ galois_theta_compatibility (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, galois_theta_compatibility (F.law s) (F'.law s) a a) → ∃ (f : A.X ≅ B.X) (φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B),
        (∀ P, (φ P).hom = P.hom ≫ f.hom) ∧ ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def motive_character_law_compatibility : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (g : ℕ) (F : abelian_variety_multiplicative_structure A e g) χ,
  cyclotomic_character_action χ → ∀ E k, polarization_condition_matrix_quadratic_forms_2 F.complex E k → compatible_polarization_data_matrix_quadratic_forms_2 F.complex F.law χ E

def bounded_quadratic_form_existence : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (integer_centralizer_subring j)) (E : G → Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t →
  Fintype.card G ≤ t → trace_pairing_representative j t.factorial → (∀ s, polarization_condition_matrix_quadratic_forms_2 j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : integer_centralizer_subring j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → integer_centralizer_subring j),
    polarization_condition_matrix_quadratic_forms_2 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def bounded_integral_motive_existence : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ modular_ring_type) (χ : G →* modular_ring_type) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → trace_pairing_representative j t.factorial → polarization_condition_matrix_quadratic_forms_2 j E t.factorial → compatible_polarization_data_matrix_quadratic_forms_2 j ρ χ E →
  (∀ s a, intertwining_matrix j j a → ∃ a', intertwining_matrix j j a' ∧ galois_theta_compatibility (ρ s) (ρ s) a a') →
  ∃ E', polarization_condition_matrix_quadratic_forms_2 j E' (H t).factorial ∧ ∀ s, modular_polarization_relation (ρ s) (χ s) E' E'

def bounded_character_group_finiteness : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (G : Type) [Monoid G]
  [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
  ∃ S : Finset (stabilizer_of_intermediate_field K →* G), S.card ≤ B n ∧ ∀ ρ : stabilizer_of_intermediate_field K →* G,
    (∃ Z : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ s : stabilizer_of_intermediate_field K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
    (∀ (w : rule_entry K) (E : padic_data w) (s : stabilizer_of_intermediate_field K), n < E.p → p_adic_power_condition E.e 1 s.1 → ρ s = 1) → ρ ∈ S

end matrix_quadratic_forms
