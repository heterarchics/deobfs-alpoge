import Proofs.integral_lattice_valuation
import Proofs.gauss_sum_quadratic_forms
import Proofs.theta_function_lattice_4
import Proofs.standard_etale_chart
import Proofs.complex_exp_symmetry_2

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K vanishing_ideal_cone_geometry Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ kz_exponential_property.tree_truncation_data B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}

theorem mem_lattice_iff_exists_index {x : V (Fin g)} : x ∈ polarization_lattice g ↔ ∃ l, x = energy_vector l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [energy_vector]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [energy_vector]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [energy_vector]⟩

def lattice_to_real_span_hom (g : ℕ) : pair_of_rational_vectors (Fin g) →+ V (Fin g) := AddMonoidHom.mk' replace_form fun a b => by ext <;> simp [replace_form]

theorem scalar_mul_lattice_membership_equiv {n : ℕ} {a : pair_of_rational_vectors (Fin g)} : n • replace_form a ∈ polarization_lattice g ↔ n • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ := by
  rw [integral_lattice_valuation.integral_iff_image_in_lattice, ← mem_lattice_iff_exists_index]
  exact iff_of_eq (congrArg _ (map_nsmul (lattice_to_real_span_hom g) n a).symm)

theorem lattice_membership_iff_rational_lattice {a : pair_of_rational_vectors (Fin g)} : replace_form a ∈ polarization_lattice g ↔ a ∈ integer_lattice_vanishing_ideal_cone_geometry _ := by simpa using scalar_mul_lattice_membership_equiv (n := 1)

theorem torsion_free_lattice_embedding {n : ℕ} (hn : n ≠ 0) {x : V (Fin g)} (h : n • x ∈ polarization_lattice g) : ∃ a, replace_form a = x := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_index.1 h
  exact integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem real_linear_map_descends_to_rational {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l ∈ polarization_lattice g, U l ∈ polarization_lattice g) :
    ∃ U' : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g), (∀ a, replace_form (U' a) = U (replace_form a)) ∧ ∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry _, U' l ∈ integer_lattice_vanishing_ideal_cone_geometry _ := by
  choose f hf using fun a : pair_of_rational_vectors (Fin g) => show ∃ b, lattice_to_real_span_hom g b = U (lattice_to_real_span_hom g a) by
    obtain ⟨m, m0, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    exact torsion_free_lattice_embedding m0 (map_nsmul U m _ ▸ h _ (scalar_mul_lattice_membership_equiv.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => integral_lattice_valuation.injective_integral_lattice_valuation (show lattice_to_real_span_hom g _ = lattice_to_real_span_hom g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => lattice_membership_iff_rational_lattice.1 ?_⟩
  exact (congrArg (· ∈ polarization_lattice g) (hf l)).mpr (h _ (lattice_membership_iff_rational_lattice.2 hl))

open integral_lattice_valuation in
theorem weight_invariant_under_lattice_map (h : symmetric_positive_definite_imaginary Ω) {n : ℕ} (hn : n ≠ 0) {U : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ → U a - a ∈ integer_lattice_vanishing_ideal_cone_geometry _) {a : pair_of_rational_vectors (Fin g)} (ha : n • a ∈ integer_lattice_vanishing_ideal_cone_geometry _) :
    gaussian_lattice_product Ω (replace_form (U a)) = gaussian_lattice_product Ω (replace_form a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := integral_pair_integer_invariant ha hμ
  have := (linear_form_preservation h one_ne_zero).affine_transform ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + alternating_dot_product a ((2 * n) • l) = 2 * (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [alternating_dot_product, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), approximation_hypotheses_valuation_definitions.ex_zero, one_mul]

end group_action_lifting.T
