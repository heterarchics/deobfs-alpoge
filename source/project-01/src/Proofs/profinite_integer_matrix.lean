import Proofs.complex_torus_lattice
import Proofs.iterated_power_tower
import Proofs.matrix_quadratic_bounds_2
import Proofs.lie_algebra_growth_bounds

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open Matrix
open matrix_quadratic_form_bounds (valuation_ring_structure real_matrix fin_g_coproduct symm_implies cast_to_complex is_Galois_equivariant_pair weight_data)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)
open approximation_growth_bounds (growth_param_conditions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def modular_family_torsion : Subring (∀ N : ℕ+, ZMod N) := ⨅ (N : ℕ+) (N' : ℕ+) (h : (N : ℕ) ∣ N'),
  RingHom.eqLocus ((ZMod.castHom h (ZMod N)).comp (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N'))
    (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
def power_sum_product_bound (k R X : ℕ) : ℕ := (X + 2) ^ approximation_growth_bounds.E k R

section
variable {ι κ : Type}
abbrev integer_matrix_cocycle (R : Type) [Ring R] (a : Matrix κ ι ℤ) : Matrix κ ι R := a.map (Int.cast : ℤ → R)
def decode_index (n : ℕ+) (u : Matrix κ ι modular_family_torsion) : Matrix κ ι (ZMod n) := u.map fun x => x.1 n
variable {R : Type} [Ring R]
theorem int_matrix_cast_add (a b : Matrix κ ι ℤ) : integer_matrix_cocycle R (a + b) = integer_matrix_cocycle R a + integer_matrix_cocycle R b := by ext; simp
theorem int_matrix_cast_neg (a : Matrix κ ι ℤ) : integer_matrix_cocycle R (-a) = -integer_matrix_cocycle R a := by ext; simp
theorem int_matrix_cast_mul {μ : Type} [Fintype ι] (a : Matrix κ ι ℤ) (b : Matrix ι μ ℤ) : integer_matrix_cocycle R (a * b) = integer_matrix_cocycle R a * integer_matrix_cocycle R b := by
  ext; simp [mul_apply]
end

structure graded_system (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] where
  j : Matrix ι ι ℝ
  ρ : Γ →* Matrix ι ι modular_family_torsion

variable {Γ Γ' ι κ : Type} [Group Γ] [Group Γ'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (L : graded_system Γ ι) (L' : graded_system Γ κ)

def graded_system.G_sum : graded_system Γ (ι ⊕ κ) := ⟨fromBlocks L.j 0 0 L'.j, ⟨⟨fun s => fromBlocks (L.ρ s) 0 0 (L'.ρ s), by
  simp only [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩⟩
def graded_system.pow (μ : Type) [Fintype μ] [DecidableEq μ] : graded_system Γ (ι × μ) := ⟨blockDiagonal fun _ => L.j,
  ⟨⟨fun s => blockDiagonal fun _ => L.ρ s, by simp only [map_one]; exact blockDiagonal_one⟩, fun s t => by
    simp only [map_mul]; exact blockDiagonal_mul _ _⟩⟩
def graded_system.reindex_T (r : Γ' →* Γ) : graded_system Γ' ι := ⟨L.j, L.ρ.comp r⟩
def graded_system.d_minus (c : Γ →* Γ) : graded_system Γ ι := ⟨-L.j, L.ρ.comp c⟩
def graded_system.orthogonal_rep_trivial (j : Matrix ι ι ℝ) : graded_system Unit ι := ⟨j, 1⟩

def Hom (Δ : Subgroup Γ) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {a | integer_matrix_cocycle ℝ a * L.j = L'.j * integer_matrix_cocycle ℝ a ∧ ∀ s ∈ Δ, integer_matrix_cocycle modular_family_torsion a * L.ρ s = L'.ρ s * integer_matrix_cocycle modular_family_torsion a}
  zero_mem' := by simp [integer_matrix_cocycle]
  add_mem' h k := ⟨by rw [int_matrix_cast_add, Matrix.add_mul, Matrix.mul_add, h.1, k.1], fun s m => by
    rw [int_matrix_cast_add, Matrix.add_mul, Matrix.mul_add, h.2 s m, k.2 s m]⟩
  neg_mem' h := ⟨by rw [int_matrix_cast_neg, Matrix.neg_mul, Matrix.mul_neg, h.1], fun s m => by
    rw [int_matrix_cast_neg, Matrix.neg_mul, Matrix.mul_neg, h.2 s m]⟩

def vanishing_degree_property (a : Matrix κ ι ℤ) (δ : ℕ) : Prop := 0 < δ ∧ ∃ a' : Matrix ι κ ℤ, a' * a = δ • 1
def isometry_condition_complex_torus_lattice : Prop := Fintype.card ι = Fintype.card κ ∧ ∃ T ∈ Hom L L' ⊤, ∃ δ, vanishing_degree_property T δ
def structure_involution_properties (χ : Γ → modular_family_torsion) (L : graded_system Γ ι) (E : Matrix ι ι ℤ) : Prop :=
  L.j * L.j = -1 ∧ is_polarization_pair L.j E ∧ ∀ s, (L.ρ s)ᵀ * integer_matrix_cocycle modular_family_torsion E * L.ρ s = χ s • integer_matrix_cocycle modular_family_torsion E
def hermitian_complex_structure (χ : Γ → modular_family_torsion) (L : graded_system Γ ι) : Prop := ∃ E, structure_involution_properties χ L E
def compatible_tau_lie : Prop := ∀ s, ∀ a ∈ Hom L L' ⊥, ∃ a' ∈ Hom L L' ⊥, L'.ρ s * integer_matrix_cocycle modular_family_torsion a = integer_matrix_cocycle modular_family_torsion a' * L.ρ s
def Proj (U : AddSubgroup (Matrix ι ι ℤ)) (N : ℕ) : Prop := 0 < N ∧ ∀ x, ∃ y ∈ U, ∀ z ∈ U, ((N • x - y) * z).trace = 0
def normalization_structure (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ L₁ : graded_system Γ ι, isometry_condition_complex_torus_lattice L₁ L → ∃ N ≤ X, Proj (Hom L₁ L₁ Δ) N
def auxiliary_data_transcendence_bounded_freeness (Q : Matrix ι ι ℝ) (U : AddSubgroup (Matrix ι ι ℤ)) : Prop :=
  ∀ a ∈ U, ∃ (m : ℕ) (b : _), 0 < m ∧ b ∈ U ∧ Q * integer_matrix_cocycle ℝ b = m • ((integer_matrix_cocycle ℝ a)ᵀ * Q)
def truncation_cone_approximation (U : AddSubgroup (Matrix κ ι ℤ)) : Prop := ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U
def Stab (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : Prop := ∀ s, ∀ p ∈ H, decode_index n (L.ρ s) *ᵥ p ∈ H
def peirce_condition (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (x : Matrix ι ι ℤ) : Prop := ∀ m : ι → ℤ,
  (fun i => (m i : ZMod n)) ∈ H → ∃ m' : ι → ℤ, (fun i => (m' i : ZMod n)) ∈ H ∧ x *ᵥ m = (n : ℕ) • m'
def bounded_lift_condition (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, 0 < N ∧ N ≤ X ∧ ∀ x, peirce_condition n H x →
  ∃ y ∈ Hom L L Δ, peirce_condition n H y ∧ ∀ z ∈ Hom L L Δ, ((N • x - y) * z).trace = 0

def conjugate_ring_condition (Δ : Subgroup Γ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (R : Subring (Matrix ι ι ℤ)), Order X R ∧ truncation_cone_approximation R.toAddSubgroup ∧
  ∀ a, a ∈ R ↔ γ.1 * a * γ⁻¹.1 ∈ Hom L L Δ
def full_hypotheses (j : Matrix ι ι ℝ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (j₁ : Matrix ι ι ℝ) (E : Matrix ι ι ℤ),
  integer_matrix_cocycle ℝ γ.1 * j₁ = j * integer_matrix_cocycle ℝ γ.1 ∧ is_polarization_pair j₁ E ∧ theta_structure_torus_fourier_theta_series X (rational_lie_subalgebra_of_real_matrix j₁, E)
def structure_sigma_decomposition_and_lattice (Δ : Subgroup Γ) (X : ℕ) : Prop := (∃ a ∈ Hom L L' Δ, ∃ δ, vanishing_degree_property a δ) → ∃ a ∈ Hom L L' Δ, ∃ δ ≤ X, vanishing_degree_property a δ
def uniform_intertwining_mod_n (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ (n : ℕ+) (φ : Matrix κ ι (ZMod n)),
  (∀ s, φ * decode_index n (L.ρ s) = decode_index n (L'.ρ s) * φ) → ∃ a ∈ Hom L L' ⊤, integer_matrix_cocycle (ZMod n) a = N • φ
def Sub (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, ∃ u ∈ Hom L L ⊤, 0 < N ∧ N ≤ X ∧ (∀ p, integer_matrix_cocycle (ZMod n) u *ᵥ p ∈ H) ∧
  ∀ p ∈ H, ∃ q, integer_matrix_cocycle (ZMod n) u *ᵥ q = N • p
def condition_P (X : ℕ) : Prop := ∀ n H, Stab L n H → (n : ℕ).Prime → X < n → ∃ u ∈ Hom L L ⊤,
  (∀ p, integer_matrix_cocycle (ZMod n) u *ᵥ p ∈ H) ∧ ∀ p ∈ H, integer_matrix_cocycle (ZMod n) u *ᵥ p = p
def structure_dominance_transitive_closure (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Matrix ι ι (ZMod n),
  (∀ u ∈ Hom L L ⊤, φ * integer_matrix_cocycle (ZMod n) u = integer_matrix_cocycle (ZMod n) u * φ) → ∃ l : List Γ, N • φ = (l.map fun s => decode_index n (L.ρ s)).sum
def complex_analytic_structure (c : Γ →* Γ) (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ p : ι → ZMod n,
  (∀ s, decode_index n (L.ρ (c s)) *ᵥ p = decode_index n (L.ρ s) *ᵥ p) → N • p = 0

def lie_algebra_slice_axioms_bundle (k : field_structure_def) : Subgroup (RingAut ℂ) := fixingSubgroup (RingAut ℂ) (k : Set ℂ)
def reduction_compatibility_complex_torus_lattice {h : ℕ} (σ : ℂ ≃+* ℂ) (τ : valuation_ring_structure h) (u : real_matrix h modular_family_torsion) : Prop :=
  ∃ u', is_Galois_equivariant_pair σ τ τ u' ∧ ∀ N : ℕ+, decode_index N u = integer_matrix_cocycle (ZMod N) (u' N)
def nested_sum_type_x (k : field_structure_def) (L : graded_system (lie_algebra_slice_axioms_bundle k) ι) : Prop := ∃ (h : ℕ) (τ : valuation_ring_structure h) (E : Matrix ι ι ℚ) (φ : Fin 8 → Matrix ι (fin_g_coproduct h) ℤ),
  h = 4 * Fintype.card ι ∧ τ ∈ symm_implies h ∧ Eᵀ = -E ∧ ∑ i, (integer_matrix_cocycle ℚ (φ i))ᵀ * E * integer_matrix_cocycle ℚ (φ i) = J (Fin h) ℚ ∧
    (∀ i, integer_matrix_cocycle ℝ (φ i) * -cast_to_complex τ = L.j * integer_matrix_cocycle ℝ (φ i)) ∧
    ∀ σ : lie_algebra_slice_axioms_bundle k, ∃ u, reduction_compatibility_complex_torus_lattice σ.1 τ u ∧ ∀ i, integer_matrix_cocycle modular_family_torsion (φ i) * u = L.ρ σ * integer_matrix_cocycle modular_family_torsion (φ i)
def circuit_element {h : ℕ} (j : Matrix ι ι ℝ) (τ : valuation_ring_structure h) : Prop := ∃ (a : Matrix (fin_g_coproduct h) ι ℤ) (b : Matrix ι (fin_g_coproduct h) ℤ),
  b * a = 1 ∧ integer_matrix_cocycle ℝ a * j = -cast_to_complex τ * integer_matrix_cocycle ℝ a ∧ integer_matrix_cocycle ℝ b * -cast_to_complex τ = j * integer_matrix_cocycle ℝ b
def Over {h : ℕ} (k : field_structure_def) (τ : valuation_ring_structure h) : Prop := τ ∈ symm_implies h ∧
  ∀ σ, matrix_quadratic_form_bounds.matrix_bound_from_data.stabilizer_of_fixed_point k σ → ∃ (τ' : valuation_ring_structure h) (u : _) (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative h), is_Galois_equivariant_pair σ τ τ' u ∧ matrix_quadratic_form_bounds.H_det_one γ.1 τ' = τ
def Core {h : ℕ} (τ : valuation_ring_structure h) (X : ℕ) : Prop := matrix_quadratic_form_bounds.hermite_reduction_conditions (1 / matrix_quadratic_form_bounds.N.subgroup_map h) τ ∧ bilinear_form_shift_operator.choice_admissibility (matrix_quadratic_form_bounds.matrix_bound_from_data.succ_from_bound (matrix_quadratic_form_bounds.minimal_sub_object τ)) X
def star_compatible_homomorphism {k : field_structure_def} (c : lie_algebra_slice_axioms_bundle k →* lie_algebra_slice_axioms_bundle k) : Prop := ∀ σ z, (c σ).1 z = starRingEnd ℂ (σ.1 (starRingEnd ℂ z))
def Sc (h R : ℕ) : Prop := growth_param_conditions R ∧ ∀ h' ≤ h, approximation_growth_bounds.sum_lo_sq_times (approximation_growth_bounds.tag_of h') ≤ R ∧ matrix_quadratic_form_bounds.N.subgroup_map h' ≤ R ∧ 4 * h' ≤ R

structure good_basis_data (k : field_structure_def) (r : lie_algebra_slice_axioms_bundle k →* Γ) (χ : Γ → modular_family_torsion) (L : graded_system Γ ι) : Prop where
  map_aeval_2 : hermitian_complex_structure χ L
  nilpotent_ideal_membership : compatible_tau_lie L L
  restricted_product_implies_bounded_finite_field : nested_sum_type_x k (L.reindex_T r)
structure full_data_structure_complex_torus_lattice {k : field_structure_def} (r : lie_algebra_slice_axioms_bundle k →* Γ) (c : lie_algebra_slice_axioms_bundle k →* lie_algebra_slice_axioms_bundle k) (X : ℕ) : Prop where
  ord : ∀ Δ, conjugate_ring_condition L Δ X
  main_theorem_assembly_3 : full_hypotheses L.j X
  iso : ∀ Δ, structure_sigma_decomposition_and_lattice L L' Δ X
  main_result_four_hypotheses : uniform_intertwining_mod_n L L' X
  sub : Sub L X
  from_2 : condition_P L X
  mapped_sub : structure_dominance_transitive_closure L X
  tor : complex_analytic_structure (L.reindex_T r) c X

def One (P : ∀ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι], graded_system Γ ι → Prop) : Prop :=
  ∀ (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] (L : graded_system Γ ι), P L
def paired_orthogonality (P : ∀ {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    graded_system Γ ι → graded_system Γ κ → Prop) : Prop :=
  ∀ (Γ ι κ : Type) [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : graded_system Γ ι) (L' : graded_system Γ κ), P L L'

end complex_torus_lattice
