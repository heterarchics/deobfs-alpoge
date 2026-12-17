module
public import Proofs.tensor_product_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open scoped TensorProduct

namespace property_q_combining_derivations

section Fractions

variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

def derivation_quotient_rule_derivation_extension_to_fraction_ring (δ : Derivation k A A) (a s : A) : FractionRing A :=
  (algebraMap A (FractionRing A) (δ a) * algebraMap A (FractionRing A) s -
      algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (δ s)) /
    algebraMap A (FractionRing A) s ^ 2

omit [IsDomain A] in
theorem algebraMap_ne_zero_of_ne_zero {s : A} (hs : s ≠ 0) : algebraMap A (FractionRing A) s ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hs

theorem quotient_derivation_well_defined (δ : Derivation k A A) {a s b t : A} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : a * t = b * s) : derivation_quotient_rule_derivation_extension_to_fraction_ring δ a s = derivation_quotient_rule_derivation_extension_to_fraction_ring δ b t := by
  have h2 := congrArg δ h
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  have h1 := congrArg (algebraMap A (FractionRing A)) h
  have h2' := congrArg (algebraMap A (FractionRing A)) h2
  simp only [map_mul, map_add] at h1 h2'
  unfold derivation_quotient_rule_derivation_extension_to_fraction_ring
  rw [div_eq_div_iff (pow_ne_zero 2 (algebraMap_ne_zero_of_ne_zero hs)) (pow_ne_zero 2 (algebraMap_ne_zero_of_ne_zero ht))]
  linear_combination (algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) t) * h2' -
    (algebraMap A (FractionRing A) t * algebraMap A (FractionRing A) (δ s) +
      algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) (δ t)) * h1

def embedding_difference_extension (δ : Derivation k A A) (z : FractionRing A) : FractionRing A :=
  derivation_quotient_rule_derivation_extension_to_fraction_ring δ (IsLocalization.sec (nonZeroDivisors A) z).1 (IsLocalization.sec (nonZeroDivisors A) z).2

theorem quotient_derivation_on_fraction (δ : Derivation k A A) {a s : A} (hs : s ≠ 0) :
    embedding_difference_extension δ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s) = derivation_quotient_rule_derivation_extension_to_fraction_ring δ a s := by
  unfold embedding_difference_extension
  set p := IsLocalization.sec (nonZeroDivisors A)
    (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s)
  have hp : algebraMap A (FractionRing A) p.1 / algebraMap A (FractionRing A) p.2 =
      algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s := by
    rw [← IsFractionRing.mk'_eq_div, IsLocalization.mk'_sec]
  have hp2 : (p.2 : A) ≠ 0 := nonZeroDivisors.coe_ne_zero p.2
  rw [div_eq_div_iff (algebraMap_ne_zero_of_ne_zero hp2) (algebraMap_ne_zero_of_ne_zero hs)] at hp
  apply quotient_derivation_well_defined δ hp2 hs
  apply IsFractionRing.injective A (FractionRing A)
  simpa only [map_mul] using hp

theorem lift_extends_phi (δ : Derivation k A A) (a : A) :
    embedding_difference_extension δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) := by
  have h := quotient_derivation_on_fraction δ (a := a) one_ne_zero
  rw [map_one, div_one] at h
  rw [h]
  simp [derivation_quotient_rule_derivation_extension_to_fraction_ring]

theorem quotient_derivation_add (δ : Derivation k A A) (x y : FractionRing A) :
    embedding_difference_extension δ (x + y) = embedding_difference_extension δ x + embedding_difference_extension δ y := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := algebraMap_ne_zero_of_ne_zero hs
  have ht' := algebraMap_ne_zero_of_ne_zero ht
  have hsum : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s +
      algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t =
      algebraMap A (FractionRing A) (a * t + b * s) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  rw [hsum, quotient_derivation_on_fraction δ (mul_ne_zero hs ht), quotient_derivation_on_fraction δ hs, quotient_derivation_on_fraction δ ht]
  unfold derivation_quotient_rule_derivation_extension_to_fraction_ring
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem quotient_derivation_mul (δ : Derivation k A A) (x y : FractionRing A) :
    embedding_difference_extension δ (x * y) = x * embedding_difference_extension δ y + y * embedding_difference_extension δ x := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := algebraMap_ne_zero_of_ne_zero hs
  have ht' := algebraMap_ne_zero_of_ne_zero ht
  have H_product_rule : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s *
      (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t) =
      algebraMap A (FractionRing A) (a * b) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_mul, map_mul]
    field_simp
  rw [H_product_rule, quotient_derivation_on_fraction δ (mul_ne_zero hs ht), quotient_derivation_on_fraction δ hs, quotient_derivation_on_fraction δ ht]
  unfold derivation_quotient_rule_derivation_extension_to_fraction_ring
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem quotient_derivation_smul (δ : Derivation k A A) (c : k) (x : FractionRing A) :
    embedding_difference_extension δ (c • x) = c • embedding_difference_extension δ x := by
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k A (FractionRing A), quotient_derivation_mul,
    lift_extends_phi, Derivation.map_algebraMap, map_zero, mul_zero, add_zero]

def derivation_extend_to_fraction_ring (δ : Derivation k A A) : Derivation k (FractionRing A) (FractionRing A) :=
  Derivation.mk' { toFun := embedding_difference_extension δ, map_add' := quotient_derivation_add δ, map_smul' := quotient_derivation_smul δ }
    fun x y => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using quotient_derivation_mul δ x y

theorem extended_derivation_on_algebraMap (δ : Derivation k A A) (a : A) :
    derivation_extend_to_fraction_ring δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) :=
  lift_extends_phi δ a

end Fractions

section Tensor

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def dual_tensor_lift (D₁ : Derivation k L L) (D₂ : Derivation k K K) : L ⊗[k] K →ₗ[k] L ⊗[k] K :=
  TensorProduct.map (D₁ : L →ₗ[k] L) LinearMap.id + TensorProduct.map LinearMap.id (D₂ : K →ₗ[k] K)

theorem dual_tensor_lift_tmul (D₁ : Derivation k L L) (D₂ : Derivation k K K) (x : L) (y : K) :
    dual_tensor_lift D₁ D₂ (x ⊗ₜ y) = D₁ x ⊗ₜ y + x ⊗ₜ D₂ y := by
  simp [dual_tensor_lift]

theorem tensor_derivation_leibniz (D₁ : Derivation k L L) (D₂ : Derivation k K K) (u v : L ⊗[k] K) :
    dual_tensor_lift D₁ D₂ (u * v) = u * dual_tensor_lift D₁ D₂ v + v * dual_tensor_lift D₁ D₂ u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ sum_problem_instance_parameters h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, dual_tensor_lift_tmul, Derivation.leibniz, smul_eq_mul,
        mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      rw [mul_comm y' y, mul_comm x' x]
      abel

def tensor_product_derivation (D₁ : Derivation k L L) (D₂ : Derivation k K K) : Derivation k (L ⊗[k] K) (L ⊗[k] K) :=
  Derivation.mk' (dual_tensor_lift D₁ D₂) fun u v => by
    simpa only [smul_eq_mul] using tensor_derivation_leibniz D₁ D₂ u v

end Tensor

end property_q_combining_derivations

open property_q_combining_derivations in
theorem property_q_combining_derivations_result : property_q_combining_derivations := by
  intro k K L _ _ _ _ _ _ D₁ D₂
  refine ⟨derivation_extend_to_fraction_ring (tensor_product_derivation D₁ D₂), fun c => ?_, fun f => ?_⟩
  · rw [extended_derivation_on_algebraMap]
    simp [tensor_product_derivation, dual_tensor_lift_tmul]
  · rw [extended_derivation_on_algebraMap]
    simp [tensor_product_derivation, dual_tensor_lift_tmul]

end bounded_height_framework.valuation_transcendence_main
