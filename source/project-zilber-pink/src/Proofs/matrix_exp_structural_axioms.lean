import Proofs.orbit_map_structural_axioms

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic NormedSpace

def matrix_exp_properties : Prop := (∀ (n : ℕ) (A : sq_matrix n ℝ), (∀ (c : ℝ) v, A *ᵥ v = c • v → exp A *ᵥ v = Real.exp c • v) ∧
    (∀ S : Submodule ℝ (vec_2 n ℝ), (∀ v ∈ S, A *ᵥ v ∈ S) → ∀ v ∈ S, exp A *ᵥ v ∈ S) ∧ exp A * exp (-A) = 1) ∧
  ∀ D : data_bundle_almost_complex_lattice_automorphic, Continuous (fun Z => exp (ad D.L ℝ Z)) ∧
    ∀ Z, ad D.L ℝ Z ^ 3 = 0 → (exp (ad D.L ℝ Z)).map ofReal = D.e2 (unit_conjugate Z)
def LT : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (S : Submodule ℝ (vec_2 D.n ℝ)), (∀ y ∈ D.X, ∀ v, ∃ s ∈ S, commutator_x D ℝ y (v - s) = 0) →
  (∀ y ∈ D.X, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y) ∧
  ∀ p : vec_2 D.n ℝ → Prop, (∀ x ∈ D.X, ∀ Z ∈ S, p x → p (exp (ad D.L ℝ Z) *ᵥ x)) → ∀ x ∈ D.X, ∀ y ∈ D.X, p x → p y
def main_implication_analytic_structural_axioms : Prop := arc_relation_property → structural_axioms → spectral_data_statement → matrix_exp_properties → LT
def uniform_positivity_on_compact : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ K ⊆ D.X, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ D.real_quadratic_operator x *ᵥ v
def image_density_property : Prop := ∀ (n r : ℕ) (V : ℕ → nat_le_mul_class n) (S : ℕ → vec_2 n ℝ) (O : ℕ → Set (vec_2 n ℝ)), Monotone V → V 0 = ⊥ →
  (∀ i < r, S i ∈ real_span_lie (V (i + 1)) ∧ S i ∉ real_span_lie (V i) ∧ O i ∈ 𝓝 (S i)) →
  ∃ (m : ℕ) (N : Fin m → vec_2 n ℤ) (k : Fin m → ℕ) (c : Fin m → vec_2 n ℝ →ₗ[ℝ] ℝ), LinearIndependent ℤ N ∧
    (∀ j, k j < r ∧ cast_vec_int_to_rat (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • int_to_rat_coe (cast_vec_int_to_rat (N j)) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
      ∀ v ∈ real_span_lie (V (k j)), c j v = 0) ∧ ∀ v ∈ real_span_lie (V r), v = ∑ j, c j v • int_to_rat_coe (cast_vec_int_to_rat (N j))

end almost_complex_lattice_automorphic.N
