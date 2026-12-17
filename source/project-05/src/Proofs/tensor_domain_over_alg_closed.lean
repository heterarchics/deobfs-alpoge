module
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.tensor_product_transcendence_degree
open TensorProduct Module

private theorem nonzero_element_survives_alg_closed_map_tensor_product_transcendence_degree {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, left_kernel_of_one_minus_eps⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J left_kernel_of_one_minus_eps => h J left_kernel_of_one_minus_eps)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  have hq : Ideal.Quotient.mk J a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  simpa using (map_ne_zero ψ).2 hq

private theorem tensor_product_domain_right_finite_type {E A B : Type} [Field E] [IsAlgClosed E] [CommRing A]
    [IsDomain A] [Algebra E A] [Algebra.FiniteType E A] [CommRing B] [IsDomain B] [Algebra E B]
    {x y : A ⊗[E] B} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  classical
  by_contra! hxy
  obtain ⟨hx, hy⟩ := hxy
  set b := Basis.ofVectorSpace E B
  set c := Algebra.TensorProduct.basis A b
  obtain ⟨i, hi⟩ : ∃ i, c.repr x i ≠ 0 := by
    by_contra! h0
    exact hx (c.repr.injective (by ext k; simp [h0]))
  obtain ⟨j, hj⟩ : ∃ j, c.repr y j ≠ 0 := by
    by_contra! h0
    exact hy (c.repr.injective (by ext k; simp [h0]))
  obtain ⟨φ, hφ⟩ := nonzero_element_survives_alg_closed_map_tensor_product_transcendence_degree (E := E) (mul_ne_zero hi hj)
  let ev : A ⊗[E] B →ₐ[E] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId E B).comp φ) (AlgHom.id E B) fun _ _ => Commute.all _ _
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ z k, b.repr (ev z) k = φ (c.repr z k) := by
    intro z k
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      simp [ev, c, Algebra.TensorProduct.basis_repr_tmul, Algebra.ofId_apply, ← Algebra.smul_def]
    | add p q hp hq => simp [hp, hq]
  rw [map_mul] at hφ
  have hx' : ev x ≠ 0 := fun h0 => left_ne_zero_of_mul hφ (by rw [← homogeneous_form_eval_diophantine_approximation_main_2, h0]; simp)
  have hy' : ev y ≠ 0 := fun h0 => right_ne_zero_of_mul hφ (by rw [← homogeneous_form_eval_diophantine_approximation_main_2, h0]; simp)
  exact mul_ne_zero hx' hy' (by rw [← map_mul, h, map_zero])

private theorem tensor_product_domain_left_finite_type {E A B : Type} [Field E] [IsAlgClosed E] [CommRing A]
    [IsDomain A] [Algebra E A] [CommRing B] [IsDomain B] [Algebra E B] [Algebra.FiniteType E B]
    {x y : A ⊗[E] B} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  let e := Algebra.TensorProduct.comm E A B
  have h' : e x * e y = 0 := by rw [← map_mul, h, map_zero]
  rcases tensor_product_domain_right_finite_type h' with h0 | h0
  · exact Or.inl (e.injective (h0.trans (map_zero e).symm))
  · exact Or.inr (e.injective (h0.trans (map_zero e).symm))

theorem tensor_product_of_domains_is_domain {E A B : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A] [Algebra E A]
    [CommRing B] [IsDomain B] [Algebra E B] : IsDomain (A ⊗[E] B) := by
  have : Nontrivial (A ⊗[E] B) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain E A B
    (algebraMap E A).injective (algebraMap E B).injective
  have : NoZeroDivisors (A ⊗[E] B) := by
    refine ⟨fun {x y} h => ?_⟩
    obtain ⟨C₁, hC₁, hx⟩ := exists_fg_and_mem_baseChange (A := A) x
    obtain ⟨C₂, hC₂, hy⟩ := exists_fg_and_mem_baseChange (A := A) y
    have hmono : ∀ {D : Subalgebra E B}, D ≤ C₁ ⊔ C₂ → D.baseChange A ≤ (C₁ ⊔ C₂).baseChange A := by
      rintro D hD _ ⟨w, rfl⟩
      refine ⟨Algebra.TensorProduct.map (AlgHom.id A A) (Subalgebra.inclusion hD) w, ?_⟩
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a d => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
    obtain ⟨x', rfl⟩ := hmono le_sup_left hx
    obtain ⟨y', rfl⟩ := hmono le_sup_right hy
    have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id A A) (C₁ ⊔ C₂).val) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := A) (C₁ ⊔ C₂).val.toLinearMap Subtype.val_injective
    haveI : Algebra.FiniteType E (C₁ ⊔ C₂ : Subalgebra E B) :=
      (Subalgebra.fg_iff_finiteType _).1 (hC₁.sup hC₂)
    have h' : x' * y' = 0 := hinj (by rw [map_mul, map_zero]; exact h)
    rcases tensor_product_domain_left_finite_type h' with h0 | h0
    · exact Or.inl (by rw [h0, map_zero])
    · exact Or.inr (by rw [h0, map_zero])
  exact NoZeroDivisors.to_isDomain _

end valuation_height_bounds_4.derivation_height_main.tensor_product_transcendence_degree
