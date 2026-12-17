import Mathlib

namespace ideal_sheaf_smooth_resolution

variable {k S T : Type*} [CommRing k] [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem derivation_respects_kernel_eq (f : S →ₐ[k] T) (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom)
    {s s' : S} (h : f s = f s') : f (D s) = f (D s') := by
  have existence_of_differentiable_determinant_function : s - s' ∈ RingHom.ker f.toRingHom := by
    simp [RingHom.mem_ker, h]
  have hD' := hD _ existence_of_differentiable_determinant_function
  rw [RingHom.mem_ker, map_sub D s s'] at hD'
  have h2 : f (D s) - f (D s') = 0 := by
    rw [← map_sub f (D s) (D s')]
    exact hD'
  exact eq_of_sub_eq_zero h2

noncomputable def derivation_descend (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S) : T → T :=
  fun t => f (D (Function.surjInv hf t))

theorem derivation_descend_apply (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) (s : S) :
    derivation_descend f hf D (f s) = f (D s) := by
  have h : f (Function.surjInv hf (f s)) = f s := Function.surjInv_eq hf (f s)
  have h2 := derivation_respects_kernel_eq f D hD h
  exact h2

theorem derivation_descend_additive (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    ∀ t t' : T, derivation_descend f hf D (t + t')
      = derivation_descend f hf D t + derivation_descend f hf D t' := by
  intro t t'
  obtain ⟨a, rfl⟩ := hf t
  obtain ⟨b, rfl⟩ := hf t'
  rw [← map_add f a b]
  simp only [derivation_descend_apply f hf D hD]
  rw [map_add D a b, map_add f (D a) (D b)]

theorem derivation_descend_smul (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    ∀ (c : k) (t : T), derivation_descend f hf D (c • t) = c • derivation_descend f hf D t := by
  intro c t
  obtain ⟨a, rfl⟩ := hf t
  have h1 : f (c • a) = c • f a := map_smul f c a
  have h2 : D (c • a) = c • D a := by
    simp
  have h3 : f (c • D a) = c • f (D a) := map_smul f c (D a)
  rw [← h1]
  simp only [derivation_descend_apply f hf D hD]
  rw [h2]
  exact h3

noncomputable def derivation_descend_linear_map (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) : T →ₗ[k] T where
  toFun := derivation_descend f hf D
  map_add' := derivation_descend_additive f hf D hD
  map_smul' := derivation_descend_smul f hf D hD

theorem derivation_descend_maps_one_to_zero (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    derivation_descend f hf D 1 = 0 := by
  have h : (1 : T) = f 1 := (map_one f).symm
  rw [h]
  rw [derivation_descend_apply f hf D hD, D.map_one_eq_zero, map_zero]

theorem derivation_descend_levibniz (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    ∀ a b : T, derivation_descend f hf D (a * b)
      = a • derivation_descend f hf D b + b • derivation_descend f hf D a := by
  intro a b
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  rw [← map_mul f x y]
  simp only [derivation_descend_apply f hf D hD]
  rw [D.leibniz]
  simp [smul_eq_mul]

noncomputable def derivation_pushforward (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) :
    Derivation k T T where
  toLinearMap := derivation_descend_linear_map f hf D hD
  map_one_eq_zero' := derivation_descend_maps_one_to_zero f hf D hD
  leibniz' := derivation_descend_levibniz f hf D hD

@[simp]
theorem derivation_pushforward_apply (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) (s : S) :
    derivation_pushforward f hf D hD (f s) = f (D s) :=
  derivation_descend_apply f hf D hD s

theorem derivation_pushforward_unique (f : S →ₐ[k] T) (hf : Function.Surjective f)
    (D : Derivation k S S)
    (hD : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom)
    (E : Derivation k T T) (hE : ∀ s : S, E (f s) = f (D s)) :
    E = derivation_pushforward f hf D hD := by
  ext t
  obtain ⟨x, rfl⟩ := hf t
  rw [hE x, derivation_pushforward_apply]

theorem derivation_image_ideal_bound (f : S →ₐ[k] T) (hf : Function.Surjective f) (J : Ideal S) :
    Ideal.map f.toRingHom
        (Ideal.span {x : S | ∃ D : Derivation k S S,
          (∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom) ∧
            ∃ g ∈ J, x = D g})
      ≤ Ideal.span {y : T | ∃ D' : Derivation k T T,
          ∃ g' ∈ Ideal.map f.toRingHom J, y = D' g'} := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro y ⟨x, ⟨D, hD, g, hg, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨derivation_pushforward f hf D hD, f.toRingHom g,
    Ideal.mem_map_of_mem _ hg, ?_⟩
  simp

end ideal_sheaf_smooth_resolution
