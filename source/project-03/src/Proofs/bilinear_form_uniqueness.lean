import Proofs.ring_aut_extension
import Proofs.theta_function_lattice_4
import Proofs.theta_nonzero_density

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ kz_exponential_property.tree_truncation_data B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}
namespace polarization_lattice_span

open ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions
variable {τ : RingAut ℂ} {a a' a'' b b' : V (Fin g)} {n : ℕ}

theorem mem_implies_exists_l : a ∈ polarization_lattice g ↔ ∃ l, energy_vector l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' energy_vector fun _ _ => embed_additive_theta_exponential_symmetry _ _).range.closure_eq a :)

noncomputable def prod_basis_fun_def (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem generator_in_span_polarization_lattice_span (i) : prod_basis_fun_def g i ∈ polarization_lattice g := by
  rcases i with i | i
  · exact mem_implies_exists_l.2 ⟨(Pi.single i 1, 0), by rw [embedding_first_component]; ext j <;> simp [prod_basis_fun_def]⟩
  · exact mem_implies_exists_l.2 ⟨(0, Pi.single i 1), by rw [embedding_second_component]; ext j <;> simp [prod_basis_fun_def]⟩

theorem span_le_subgroup {G : AddSubgroup (V (Fin g))} (h : ∀ i, prod_basis_fun_def g i ∈ G) : polarization_lattice g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := mem_implies_exists_l.1 ha
  rw [← (prod_basis_fun_def g).sum_repr (energy_vector l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [prod_basis_fun_def, energy_vector, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [prod_basis_fun_def, energy_vector, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem equivariance_iff_linear_map_condition (hσ : ∀ z ∈ M, σ (e z) = e z) :
    decision_tree_structure j σ a a' ↔ kz_exponential_property.tree_truncation_data.map B _ (ring_aut_fixes_composite_map hσ) (j a) = j a' :=
  ⟨fun k => kz_exponential_property.tree_truncation_data.ext k, fun k => congrArg kz_exponential_property.tree_truncation_data.additive_spec_hom_left_component k⟩

variable (j) in
def Int (A : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n

noncomputable def scaled_symmetric_bilinear_form (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * sym a b) (fun _ _ _ => by rw [sym_add_left_theta_exponential_symmetry, mul_add])
    (fun _ _ _ => by rw [sym_smul_left_theta_exponential_symmetry, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [sym_add_right_theta_exponential_symmetry, mul_add])
    fun _ _ _ => by rw [sym_smul_right_theta_exponential_symmetry, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem bilinear_form_uniqueness {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • prod_basis_fun_def g i) (m • prod_basis_fun_def g i') = A' (m • prod_basis_fun_def g i) (m • prod_basis_fun_def g i')) : A = A' :=
  LinearMap.ext_basis (prod_basis_fun_def g) (prod_basis_fun_def g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end polarization_lattice_span

end group_action_lifting.T
