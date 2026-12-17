import Proofs.homogeneous_vanishing_chain
import Proofs.closed_set_polynomial_char

namespace abelian_variety_computability

namespace liouville_zero_set_property

open CategoryTheory AlgebraicGeometry MvPolynomial proper_integral_group_scheme

variable {K : setup_hypotheses_bundle} {A : proper_integral_group_scheme K} {r : ℕ}

theorem existence_of_closed_set_for_vanishing (c : A.chart_data_matrix_quadratic_forms (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ) (hq : q.IsHomogeneous m) :
    ∃ Z : Set A.X.left, IsClosed Z ∧ ∀ P y, c.unit_ratio_condition P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0) := by
  classical
  let V : A.X.left.Opens := ⨆ j, A.X.left.basicOpen (c.eval_chart_hom j q)
  refine ⟨(V : Set A.X.left)ᶜ, V.isOpen.isClosed_compl, ?_⟩
  rintro P y ⟨j₀, h₀, h_u0_le_u, hy⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of hypothesis_bundle_discriminant_height_main)) := inferInstanceAs (Nonempty (PrimeSpectrum hypothesis_bundle_discriminant_height_main))
  have hsub : Subsingleton (Spec (.of hypothesis_bundle_discriminant_height_main)) := inferInstanceAs (Subsingleton (PrimeSpectrum hypothesis_bundle_discriminant_height_main))
  have htop : ∀ W : A.X.left.Opens, ⊤ ≤ P.left ⁻¹ᵁ W ↔ P.left x₀ ∈ W := fun W =>
    ⟨fun H => H (Set.mem_univ x₀), fun H x _ => Subsingleton.elim x₀ x ▸ H⟩
  have hrange : Set.range P.left ⊆ (V : Set A.X.left)ᶜ ↔ P.left x₀ ∉ V :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have complex_sign_to_zmod2 : ∀ j (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j),
      aeval y q = y j ^ m * gen_element_of_index_schanuel_main_existence P.left _ (c.eval_chart_hom j q) := by
    intro j h
    have hyw : y = fun i => y j * gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j i) := funext fun i => by
      rw [hy i, hy j, c.ratio_mul hypothesis_bundle_discriminant_height_main P.left j j₀ i h h₀, _root_.mul_assoc]
    rw [c.eval_chart_hom_factorization P h]
    conv_lhs => rw [hyw]
    rw [aeval_def, homogeneous_eval_and_closed_set_polynomials.eval2_homogeneous_scaling_kahler_differential_scheme_theory _ hq]
  rw [hrange]
  simp only [V, TopologicalSpace.Opens.mem_iSup, not_exists]
  constructor
  · intro H
    have hn := H j₀
    rw [← htop, basic_open_unit_criterion h₀, isUnit_iff_ne_zero, not_not] at hn
    rw [complex_sign_to_zmod2 j₀ h₀, hn, mul_zero]
  · intro H j hj
    have hdj : ⊤ ≤ P.left ⁻¹ᵁ c.domain j := (htop _).2 (A.X.left.basicOpen_le _ hj)
    have hu := (basic_open_unit_criterion hdj _).1 ((htop _).2 hj)
    have h_rxj_in_o : y j ≠ 0 := by
      rw [hy j]
      exact mul_ne_zero h_u0_le_u.ne_zero ((c.domain_containment_iff_unit_ratio h₀ j).1 hdj).ne_zero
    rw [complex_sign_to_zmod2 j hdj] at H
    exact hu.ne_zero ((mul_eq_zero.1 H).resolve_left (pow_ne_zero _ h_rxj_in_o))

end liouville_zero_set_property

end abelian_variety_computability
