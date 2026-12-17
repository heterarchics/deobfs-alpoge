import Proofs.ring_aut_extension
import Proofs.theta_function_lattice_4
import Proofs.theta_nonzero_density

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ axiom_bundle.valuation_ring_structure B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}
namespace polarization_lattice_span

open ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions
variable {τ : RingAut ℂ} {a a' a'' b b' : V (Fin g)} {n : ℕ}

theorem mem_implies_exists_l : a ∈ fiber_structure g ↔ ∃ l, lattice_span l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' lattice_span fun _ _ => isogeny_addition_formula _ _).range.closure_eq a :)

noncomputable def prod_basis_fun_def (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem generator_in_span_polarization_lattice_span (i) : prod_basis_fun_def g i ∈ fiber_structure g := by
  rcases i with i | i
  · exact mem_implies_exists_l.2 ⟨(Pi.single i 1, 0), by rw [embedding_first_component]; ext j <;> simp [prod_basis_fun_def]⟩
  · exact mem_implies_exists_l.2 ⟨(0, Pi.single i 1), by rw [embedding_second_component]; ext j <;> simp [prod_basis_fun_def]⟩

theorem span_le_subgroup {G : AddSubgroup (V (Fin g))} (h : ∀ i, prod_basis_fun_def g i ∈ G) : fiber_structure g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := mem_implies_exists_l.1 ha
  rw [← (prod_basis_fun_def g).sum_repr (lattice_span l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [prod_basis_fun_def, lattice_span, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [prod_basis_fun_def, lattice_span, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem equivariance_iff_linear_map_condition (hσ : ∀ z ∈ M, σ (e z) = e z) :
    decision_tree_structure j σ a a' ↔ axiom_bundle.valuation_ring_structure.map B _ (ring_aut_fixes_composite_map hσ) (j a) = j a' :=
  ⟨fun k => axiom_bundle.valuation_ring_structure.ext k, fun k => congrArg axiom_bundle.valuation_ring_structure.additive_spec_hom_left_component k⟩

variable (j) in
def Int (A : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n

noncomputable def pointwise_subset_of_family_eq (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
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
