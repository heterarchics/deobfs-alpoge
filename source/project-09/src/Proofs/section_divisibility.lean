import Proofs.ideal_sheaf_pullback
import Proofs.subalgebra_saturation

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

def divisibility_condition_on_sections (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] {n : ℕ} (am : Fin n → A) (l : Fin n) (W : X'.Opens)
    (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) : Prop :=
  (section_map_from_spec_open π ι W hW).hom (am l) ∈ nonZeroDivisors Γ(X', W) ∧
    ∀ m, (section_map_from_spec_open π ι W hW).hom (am l) ∣ (section_map_from_spec_open π ι W hW).hom (am m)

theorem divisibility_from_principal_ideal {π : X' ⟶ X} {J : X.IdealSheafData} {A : Type} [CommRing A]
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ} {am : Fin n → A}
    (left_kernel_of_one_minus_eps : ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J ι = Ideal.span (Set.range am)) (W₀ : X'.affineOpens)
    (h_min_model : W₀.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) (f : Γ(X', W₀)) (hf : f ∈ nonZeroDivisors Γ(X', W₀))
    (fiber_product_construction : (J.comap π).ideal W₀ = Ideal.span {f}) (l : Fin n) (v : Γ(X', W₀))
    (boolean_component_weight : (section_map_from_spec_open π ι W₀.1 h_min_model).hom (am l) = v * f) :
    divisibility_condition_on_sections π ι am l (X'.basicOpen v) ((X'.basicOpen_le v).trans h_min_model) := by
  set lattice_height_bound := section_map_from_spec_open π ι W₀.1 h_min_model with hθ₀
  have hres := section_map_naturality π ι (X'.basicOpen_le v) h_min_model
  set res := X'.presheaf.map (homOfLE (X'.basicOpen_le v)).op with h_res_def
  have hθ : ∀ a : A, (section_map_from_spec_open π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans h_min_model)).hom a =
      res.hom (lattice_height_bound.hom a) := by
    intro a
    rw [hres]
    rfl
  have hu : IsUnit (res.hom v) := X'.toRingedSpace.isUnit_res_basicOpen v
  have h_orthogonal_2 : res.hom f ∈ nonZeroDivisors Γ(X', X'.basicOpen v) := by
    have := W₀.2.isLocalization_basicOpen v
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers v) Γ(X', X'.basicOpen v) hf
  have h_hom_factorization : ∀ m, ∃ s : Γ(X', W₀), lattice_height_bound.hom (am m) = s * f := by
    intro m
    have hmem : lattice_height_bound.hom (am m) ∈ (J.comap π).ideal W₀ := by
      rw [comap_ideal_on_affine_open J π ι W₀ h_min_model, left_kernel_of_one_minus_eps]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
    rw [fiber_product_construction, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  have hl : (section_map_from_spec_open π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans h_min_model)).hom (am l) =
      res.hom v * res.hom f := by
    rw [hθ, boolean_component_weight, map_mul]
  refine ⟨?_, fun m => ?_⟩
  · rw [hl]
    exact mul_mem hu.mem_nonZeroDivisors h_orthogonal_2
  · rw [hl, hu.mul_left_dvd]
    obtain ⟨s, hs⟩ := h_hom_factorization m
    rw [hθ, hs, map_mul]
    exact dvd_mul_left _ _

theorem existence_of_nonvanishing_divisor_index {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    {A : Type} [CommRing A] {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ}
    {am : Fin n → A} (left_kernel_of_one_minus_eps : ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J ι = Ideal.span (Set.range am)) {x' : X'}
    (hx : x' ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    ∃ (l : Fin n) (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      x' ∈ W ∧ divisibility_condition_on_sections π ι am l W hW ∧ am l ≠ 0 := by
  obtain ⟨W₀, f, h_local_generator, h_min_model, hf, fiber_product_construction⟩ := invertible_sheaf_local_generator hπ.1 hx
  set lattice_height_bound := section_map_from_spec_open π ι W₀.1 h_min_model with hθ₀
  have h_mem_iff_mul_eq_zero : ∀ m, lattice_height_bound.hom (am m) ∈ (J.comap π).ideal W₀ := by
    intro m
    rw [comap_ideal_on_affine_open J π ι W₀ h_min_model, left_kernel_of_one_minus_eps]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
  have h_hom_factorization : ∀ m, ∃ s : Γ(X', W₀), lattice_height_bound.hom (am m) = s * f := by
    intro m
    have hmem := h_mem_iff_mul_eq_zero m
    rw [fiber_product_construction, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  choose s hs using h_hom_factorization
  have hfI : f ∈ (J.comap π).ideal W₀ := by
    rw [fiber_product_construction]
    exact Ideal.mem_span_singleton_self f
  rw [comap_ideal_on_affine_open J π ι W₀ h_min_model, left_kernel_of_one_minus_eps, Ideal.map_span, ← Set.range_comp,
    Ideal.mem_span_range_iff_exists_fun] at hfI
  obtain ⟨r, hr⟩ := hfI
  have hsum : (∑ m, r m * s m) * f = 1 * f := by
    rw [one_mul, Finset.sum_mul]
    conv_rhs => rw [← hr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.comp_apply, mul_assoc]
    exact congrArg (r m * ·) (hs m).symm
  have house_one_le_one_house_function_and_theta_polynomials : ∑ m, r m * s m = 1 :=
    (mem_nonZeroDivisors_iff_right.mp hf) _ (by rw [sub_mul, hsum, sub_self]) |> sub_eq_zero.mp
  have h_deformation : Ideal.span (Set.range s) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← house_one_le_one_house_function_and_theta_polynomials]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  have hcov := iSup_basicOpen_of_span_eq_top W₀.1 (Set.range s) h_deformation
  rw [← hcov] at h_local_generator
  simp only [TopologicalSpace.Opens.mem_iSup, Set.mem_range] at h_local_generator
  obtain ⟨_, ⟨l, rfl⟩, hxl⟩ := h_local_generator
  have hN := divisibility_from_principal_ideal left_kernel_of_one_minus_eps W₀ h_min_model f hf fiber_product_construction l (s l) (hs l)
  refine ⟨l, X'.basicOpen (s l), W₀.2.basicOpen (s l), _, hxl, hN, fun h0 => ?_⟩
  have k_nonneg := hN.1
  rw [h0, map_zero] at k_nonneg
  have hsub : Subsingleton Γ(X', X'.basicOpen (s l)) := by
    refine ⟨fun a b => ?_⟩
    have ha := (mem_nonZeroDivisors_iff_right.mp k_nonneg) a (mul_zero a)
    have hb := (mem_nonZeroDivisors_iff_right.mp k_nonneg) b (mul_zero b)
    rw [ha, hb]
  have eval_sum_result : (1 : Γ(X', X'.basicOpen (s l))) = 0 := Subsingleton.elim _ _
  have := congrArg (X'.presheaf.germ (X'.basicOpen (s l)) x' hxl).hom eval_sum_result
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting
