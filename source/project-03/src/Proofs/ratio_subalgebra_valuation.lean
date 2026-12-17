module
public import Proofs.graded_reduction_smoothness
public import Proofs.diaphragm_descent_data

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable (B : Type) {K ι : Type} [CommRing B] [Field K] [Algebra B K]

def normalized_weyl_element (y : ι → K) : Subalgebra B K :=
  Algebra.adjoin B (Set.range fun p : ι × ι => y p.1 / y p.2)

theorem ratio_in_subalgebra (y : ι → K) (a c : ι) : y a / y c ∈ normalized_weyl_element B y :=
  Algebra.subset_adjoin ⟨(a, c), rfl⟩

theorem localized_subalgebra_le_ratio (y : ι → K) (c : ι) : adjoin_subalgebra B y c ≤ normalized_weyl_element B y :=
  Algebra.adjoin_mono (by rintro _ ⟨a, rfl⟩; exact ⟨(a, c), rfl⟩)

def ratio_is_unit {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (normalized_weyl_element B y)ˣ where
  val := ⟨y a / y o, ratio_in_subalgebra B y a o⟩
  inv := ⟨y o / y a, ratio_in_subalgebra B y o a⟩
  val_inv := Subtype.ext (by simp [div_mul_div_cancel₀ (hy o), hy a])
  inv_val := Subtype.ext (by simp [div_mul_div_cancel₀ (hy a), hy o])

def gen_algebra_inclusion_hom (y : ι → K) (c : ι) : adjoin_subalgebra B y c →ₐ[B] normalized_weyl_element B y :=
  Subalgebra.inclusion (localized_subalgebra_le_ratio B y c)

def graded_component_map_valuation_ring_division_transfer (y : ι → K) (o : ι) (m : ℕ) : span_power B y m →ₗ[B] normalized_weyl_element B y where
  toFun s := ⟨s / y o ^ m, localized_subalgebra_le_ratio B y o (graded_elem_div_pow_mem_localization s.2 o)⟩
  map_add' _ _ := Subtype.ext (add_div _ _ _)
  map_smul' _ _ := Subtype.ext (smul_div_assoc _ _ _)

abbrev kernel_eval_hom (y : ι → K) : Ideal (MvPolynomial ι B) := RingHom.ker (aeval (R := B) y)

variable (T : Type) [CommRing T] [Algebra B T]

def tensor_right_unit {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) : (T ⊗[B] normalized_weyl_element B y)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := B) (A := T) (B := normalized_weyl_element B y)).toMonoidHom
    (ratio_is_unit B hy o a)

abbrev mapped_ideal_mv_poly (y : ι → K) : Ideal (MvPolynomial ι T) :=
  (kernel_eval_hom B y).map (MvPolynomial.map (algebraMap B T))

def linear_map_tensor_base_change {M : Type} [AddCommGroup M] [Module B M] (l : M →ₗ[B] B) : T ⊗[B] M →ₗ[T] T :=
  (AlgebraTensorModule.rid B T T).toLinearMap ∘ₗ l.baseChange T

def nonzero_divisor_tensor_condition (y : ι → K) : Prop :=
  ∀ a c, (1 : T) ⊗ₜ[B] (⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩ : adjoin_subalgebra B y c) ∈
    nonZeroDivisors (T ⊗[B] adjoin_subalgebra B y c)

def tensor_map_injective_valuation_ring_division_transfer (y : ι → K) : Prop :=
  ∀ c, Function.Injective (Algebra.TensorProduct.map (AlgHom.id T T) (gen_algebra_inclusion_hom B y c))

def injective_range_unit_power_condition {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  ∀ m, n ≤ m → Function.Injective ((graded_component_map_valuation_ring_division_transfer B y o m).baseChange T) ∧
    ∀ z : T ⊗[B] normalized_weyl_element B y, (∀ c, (((tensor_right_unit B T hy o c)⁻¹ : (T ⊗[B] normalized_weyl_element B y)ˣ) :
      T ⊗[B] normalized_weyl_element B y) ^ m * z ∈ ratio_subalgebra_descent_data_frobenius_lifting T (tensor_right_unit B T hy o) c) ↔
        z ∈ LinearMap.range ((graded_component_map_valuation_ring_division_transfer B y o m).baseChange T)

def degree_preservation_with_transcendental [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (n : ℕ) : Prop :=
  Function.Injective (algebraMap T (T ⊗[B] normalized_weyl_element B y)) ∧ tensor_map_injective_valuation_ring_division_transfer B T y ∧
    ideal_vanishing_condition (mapped_ideal_mv_poly B T y) (tensor_right_unit B T hy o) ∧
    (∀ q m, n ≤ m → quotient_degree_condition (mapped_ideal_mv_poly B T y) q m) ∧ injective_range_unit_power_condition B T hy o n

def first_entry_indicator {A : Type} [CommRing A] {g : ℕ} (u : A) (i : Fin g) : A :=
  if (i : ℕ) = 0 then 1 else u

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
