module

public import Proofs.artin_schreier_lifting

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

variable {p : ℕ} {V K : Type} [CommRing V] [CommRing K] {first : V →+* K} {second : V → K}
  {ε : K}

private theorem equiv_symm_first_component (hbij : Function.Bijective fun v => (first v, second v)) (x : K × K) :
    first ((Equiv.ofBijective _ hbij).symm x) = x.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem equiv_symm_second_component (hbij : Function.Bijective fun v => (first v, second v))
    (x : K × K) : second ((Equiv.ofBijective _ hbij).symm x) = x.2 :=
  congrArg Prod.snd ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem pair_injective_descent_data_frobenius_lifting (hbij : Function.Bijective fun v => (first v, second v))
    {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
  hbij.1 (Prod.ext h₁ h₂)

private noncomputable def ring_hom_from_pairing (hV : p_derivative_structure p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : p_derivative_structure p π ε δ) : B →+* V where
  toFun b := (Equiv.ofBijective _ hbij).symm (π b, δ b)
  map_one' := pair_injective_descent_data_frobenius_lifting hbij (by simp [equiv_symm_first_component])
    (by rw [equiv_symm_second_component hbij, hV.sub_map_one, hδ.sub_map_one])
  map_mul' a b := pair_injective_descent_data_frobenius_lifting hbij (by simp [equiv_symm_first_component])
    (by simp only [equiv_symm_second_component, hV.map_mul, hδ.map_mul, equiv_symm_first_component])
  map_zero' := pair_injective_descent_data_frobenius_lifting hbij (by simp [equiv_symm_first_component])
    (by rw [equiv_symm_second_component hbij, hV.witt_map_zero, hδ.witt_map_zero])
  map_add' a b := pair_injective_descent_data_frobenius_lifting hbij (by simp [equiv_symm_first_component])
    (by simp only [equiv_symm_second_component, hV.map_add, hδ.map_add, equiv_symm_first_component, map_add])

private theorem ring_hom_first_component (hV : p_derivative_structure p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : p_derivative_structure p π ε δ) (b : B) :
    first (ring_hom_from_pairing hV hbij π δ hδ b) = π b :=
  equiv_symm_first_component hbij _

private theorem ring_hom_second_component (hV : p_derivative_structure p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : p_derivative_structure p π ε δ) (b : B) :
    second (ring_hom_from_pairing hV hbij π δ hδ b) = δ b :=
  equiv_symm_second_component hbij _

private theorem kernel_is_nilpotent [Fact p.Prime] (hV : p_derivative_structure p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) : IsNilpotent (RingHom.ker first) := by
  refine ⟨2, le_bot_iff.1 ?_⟩
  rw [sq, Ideal.mul_le]
  intro v boolean_component_weight w hw
  rw [RingHom.mem_ker] at boolean_component_weight hw
  refine (Submodule.mem_bot _).2 (pair_injective_descent_data_frobenius_lifting hbij ?_ ?_)
  · rw [map_mul, boolean_component_weight, zero_mul, map_zero]
  · rw [hV.map_mul, boolean_component_weight, hw, zero_pow (Fact.out : p.Prime).ne_zero, hV.witt_map_zero]
    ring

theorem implication_b_to_lifting_holds : main_property_imply_lifting := by
  intro mv_poly_bounded p _ B A K _ _ _ _ _ _ π ε δ hδ
  obtain ⟨V, _, first, second, hV, hbij⟩ := mv_poly_bounded p K ε
  let := (ring_hom_from_pairing hV hbij _ δ hδ).toAlgebra
  let := (π.comp (algebraMap B A)).toAlgebra
  let f : A →ₐ[B] K := { π with commutes' := fun _ => rfl }
  let g : V →ₐ[B] K := { first with commutes' := ring_hom_first_component hV hbij _ δ hδ }
  have hg : Function.Surjective g := fun k =>
    ⟨(Equiv.ofBijective _ hbij).symm (k, 0), equiv_symm_first_component hbij _⟩
  let L := Algebra.FormallySmooth.liftOfSurjective f g hg (kernel_is_nilpotent hV hbij)
  have hL : first.comp (L : A →+* V) = π :=
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply f g hg _)
  exact ⟨fun a => second (L a), hL ▸ hV.comp (L : A →+* V), fun b =>
    (congrArg second (L.commutes b)).trans (ring_hom_second_component hV hbij _ δ hδ b)⟩

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
