module
public import Proofs.valuation_subring_cover
public import Proofs.height_bound_auxiliary

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties
def explicit_growth_function_kahler_differential_scheme_theory : ℕ → ℕ := algebraic_independence_bounding.iterated_99_composition height_bound_counting_lift.bound_function_1
end bounded_height_framework.V.extended_scheme_height_properties

noncomputable section
namespace bounded_height_framework.V.extended_scheme_height_properties
open NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def ratio_map {k : Type} [Field k] (V : projective_scheme_data k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.function_field_adjoin := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.single_entry_row i / V.single_entry_row b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

def tensor_independence_condition {k K : Type} [Field k] [Field K] [Algebra k K] (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → tensor_exterior_power k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => kaehler_differential_wedge k n t : tensor_exterior_power k K n m)
  is_proportional_family k n m ω ∧ ∀ i c (q : PrimeSpectrum (Y.adjoin_subalgebra c)), is_expressible_over_set k n m (Y.stalk_image_subring c q) (ω i)

def height_bound_property_kahler_differential_scheme_theory (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : projective_scheme_data k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (Y : auxiliary_polynomial_system_height_bound_transcendence k V.function_field_adjoin) (f : Fin (n + 1) → V.function_field_adjoin),
    let w := ratio_map V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + Y.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, bounded_dependence_with_constant g t (w o)) →
      (∀ j, bounded_rational_expression g w (Y.x j)) → (∀ i, bounded_rational_expression g w (f i)) → tensor_independence_condition Y m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.is_common_zero_point x → x b ≠ 0 →
        (has_small_degree_annihilator (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def lift_preserves_height_bound_kahler_differential_scheme_theory : Prop := property_v_rational_descent → property_v_derivations_basis_kahler_differential_scheme_theory_2 → property_v_evaluation_determinant → property_v_pair_membership →
  ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → Field.field_nonvanishing_polynomial G → height_bound_from_witness G → height_bound_counting_lift.counting_bound_zero_growth G →
    height_bound_property_kahler_differential_scheme_theory G'
def height_bound_implies_main_kahler_differential_scheme_theory : Prop := ∀ G, height_bound_property_kahler_differential_scheme_theory G → property_v_subring_extension

def computable_height_bound_kahler_differential_scheme_theory : Prop := Computable explicit_growth_function_kahler_differential_scheme_theory ∧ height_bound_property_kahler_differential_scheme_theory explicit_growth_function_kahler_differential_scheme_theory

end bounded_height_framework.V.extended_scheme_height_properties
