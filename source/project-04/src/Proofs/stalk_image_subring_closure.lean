import Proofs.smooth_jet_coupling

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : presentation_data_descent_data_frobenius_lifting k K} {b : Fin (Y.M + 1)}
  {q : PrimeSpectrum (Y.invert_coordinate b)}

theorem subring_closed_under_addition {u w : K} (hu : u ∈ Y.germ_image_set b q) (hw : w ∈ Y.germ_image_set b q) :
    u + w ∈ Y.germ_image_set b q :=
  (localization_subring_at_prime Y b q).add_mem hu hw

theorem subring_closed_under_multiplication {u w : K} (hu : u ∈ Y.germ_image_set b q) (hw : w ∈ Y.germ_image_set b q) :
    u * w ∈ Y.germ_image_set b q :=
  (localization_subring_at_prime Y b q).mul_mem hu hw

theorem subring_contains_one : (1 : K) ∈ Y.germ_image_set b q :=
  (localization_subring_at_prime Y b q).one_mem

theorem subring_contains_zero : (0 : K) ∈ Y.germ_image_set b q :=
  (localization_subring_at_prime Y b q).zero_mem

theorem subring_closed_under_finite_sum {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.germ_image_set b q) :
    ∑ i ∈ s, f i ∈ Y.germ_image_set b q :=
  (localization_subring_at_prime Y b q).sum_mem hf

theorem subring_closed_under_finite_product {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.germ_image_set b q) :
    ∏ i ∈ s, f i ∈ Y.germ_image_set b q :=
  (localization_subring_at_prime Y b q).prod_mem hf

theorem subring_closed_under_natural_power {u : K} (hu : u ∈ Y.germ_image_set b q) (m : ℕ) : u ^ m ∈ Y.germ_image_set b q :=
  (localization_subring_at_prime Y b q).pow_mem hu m

open Classical in
def extend_ring_hom_to_complex_witt_vector_dual_submodule (ψ : localization_subring_at_prime Y b q →+* ℂ) (w : K) : ℂ :=
  if h : w ∈ Y.germ_image_set b q then ψ ⟨w, h⟩ else 0

variable (ψ : localization_subring_at_prime Y b q →+* ℂ)

theorem extend_ring_hom_agrees_on_subring {w : K} (h : w ∈ Y.germ_image_set b q) : extend_ring_hom_to_complex_witt_vector_dual_submodule ψ w = ψ ⟨w, h⟩ := by
  classical
  simp only [extend_ring_hom_to_complex_witt_vector_dual_submodule]
  exact dite_eq_left h

theorem ring_hom_preserves_addition_witt_vector_dual_submodule {u w : K} (hu : u ∈ Y.germ_image_set b q) (hw : w ∈ Y.germ_image_set b q) :
    extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (u + w) = extend_ring_hom_to_complex_witt_vector_dual_submodule ψ u + extend_ring_hom_to_complex_witt_vector_dual_submodule ψ w := by
  rw [extend_ring_hom_agrees_on_subring ψ (subring_closed_under_addition hu hw), extend_ring_hom_agrees_on_subring ψ hu, extend_ring_hom_agrees_on_subring ψ hw, ← map_add]
  rfl

theorem ring_hom_preserves_multiplication_witt_vector_dual_submodule {u w : K} (hu : u ∈ Y.germ_image_set b q) (hw : w ∈ Y.germ_image_set b q) :
    extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (u * w) = extend_ring_hom_to_complex_witt_vector_dual_submodule ψ u * extend_ring_hom_to_complex_witt_vector_dual_submodule ψ w := by
  rw [extend_ring_hom_agrees_on_subring ψ (subring_closed_under_multiplication hu hw), extend_ring_hom_agrees_on_subring ψ hu, extend_ring_hom_agrees_on_subring ψ hw, ← map_mul]
  rfl

theorem ring_hom_preserves_one_witt_vector_dual_submodule : extend_ring_hom_to_complex_witt_vector_dual_submodule ψ 1 = 1 := by
  rw [extend_ring_hom_agrees_on_subring ψ subring_contains_one, ← map_one ψ]
  rfl

theorem ring_hom_preserves_zero_witt_vector_dual_submodule : extend_ring_hom_to_complex_witt_vector_dual_submodule ψ 0 = 0 := by
  rw [extend_ring_hom_agrees_on_subring ψ subring_contains_zero, ← map_zero ψ]
  rfl

theorem ring_hom_preserves_finset_sum_witt_vector_dual_submodule {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.germ_image_set b q) :
    extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (∑ i ∈ s, f i) = ∑ i ∈ s, extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ring_hom_preserves_zero_witt_vector_dual_submodule ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.germ_image_set b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      ring_hom_preserves_addition_witt_vector_dual_submodule ψ (hf j (Finset.mem_insert_self j s)) (subring_closed_under_finite_sum s hs), ih hs]

theorem ring_hom_preserves_finset_prod {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.germ_image_set b q) :
    extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (∏ i ∈ s, f i) = ∏ i ∈ s, extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ring_hom_preserves_one_witt_vector_dual_submodule ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.germ_image_set b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ (hf j (Finset.mem_insert_self j s)) (subring_closed_under_finite_product s hs), ih hs]

theorem ring_hom_preserves_nat_pow {u : K} (hu : u ∈ Y.germ_image_set b q) (m : ℕ) :
    extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (u ^ m) = extend_ring_hom_to_complex_witt_vector_dual_submodule ψ u ^ m := by
  rw [extend_ring_hom_agrees_on_subring ψ (subring_closed_under_natural_power hu m), extend_ring_hom_agrees_on_subring ψ hu, ← map_pow]
  rfl

theorem ring_hom_agrees_with_algebra_hom [Algebra k ℂ] {φ : Y.invert_coordinate b →ₐ[k] ℂ}
    (hψ : ∀ w : Y.invert_coordinate b, ψ ⟨w, ring_element_in_localization Y b q w.2⟩ = φ w) (w : Y.invert_coordinate b) :
    extend_ring_hom_to_complex_witt_vector_dual_submodule ψ w = φ w := by
  rw [extend_ring_hom_agrees_on_subring ψ (ring_element_in_localization Y b q w.2), hψ]

def derivation_pair_is_linear_map (y : K) : derivation_with_scalar_type k K →ₗ[K] K where
  toFun w := apply_derivation_with_scalar w y
  map_add' u w := by
    simp only [apply_derivation_with_scalar, Prod.fst_add, Prod.snd_add, Derivation.add_apply]
    ring
  map_smul' c w := by
    simp only [apply_derivation_with_scalar, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem derivation_pair_linear_map_apply (y : K) (w : derivation_with_scalar_type k K) : derivation_pair_is_linear_map y w = apply_derivation_with_scalar w y := rfl

theorem derivation_pair_membership_char {J : Submodule (Y.invert_coordinate b) K} {w : derivation_with_scalar_type k K} :
    w ∈ derivation_stabilizing_submodule Y b J ↔ (∀ a ∈ Y.invert_coordinate b, w.1 a ∈ Y.invert_coordinate b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.invert_coordinate b :=
  Iff.rfl

theorem dual_module_membership_char {N : Submodule (Y.invert_coordinate b) (derivation_with_scalar_type k K)}
    {ω : Module.Dual K (derivation_with_scalar_type k K)} : ω ∈ dual_annihilator_submodule Y b N ↔ ∀ w ∈ N, ω w ∈ Y.invert_coordinate b :=
  Iff.rfl

theorem derivation_pair_coordinate_membership {J : Submodule (Y.invert_coordinate b) K} {w : derivation_with_scalar_type k K}
    (hw : w ∈ derivation_stabilizing_submodule Y b J) (l : Fin (Y.M + 1)) : apply_derivation_with_scalar w (Y.x l) / Y.x b ∈ Y.invert_coordinate b := by
  obtain ⟨h1, -, h3⟩ := derivation_pair_membership_char.mp hw
  have hb := Y.x_ne b
  have key : apply_derivation_with_scalar w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [Derivation.leibniz_div]
    simp only [apply_derivation_with_scalar, smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact add_mem (h1 _ (div_x_b_mem_fractional_ideal Y b l)) (mul_mem (div_x_b_mem_fractional_ideal Y b l) h3)

theorem span_element_as_finite_linear_combination {s : ℕ} {f : Fin s → K} {u : K}
    (hu : u ∈ Submodule.span (Y.invert_coordinate b) (Set.range f)) :
    ∃ r : Fin s → Y.invert_coordinate b, u = ∑ j, (r j : K) * f j := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.invert_coordinate b)).mp hu
  exact ⟨r, by rw [← hr]; rfl⟩

theorem ring_hom_vanishes_on_span {s : ℕ} {f : Fin s → K} (hf : ∀ j, f j ∈ Y.invert_coordinate b)
    (h0 : ∀ j, extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (f j) = 0) {u : K} (hu : u ∈ Submodule.span (Y.invert_coordinate b) (Set.range f)) :
    extend_ring_hom_to_complex_witt_vector_dual_submodule ψ u = 0 := by
  obtain ⟨r, rfl⟩ := span_element_as_finite_linear_combination hu
  have hm : ∀ j, (r j : K) ∈ Y.germ_image_set b q := fun j => ring_element_in_localization Y b q (r j).2
  have hf' : ∀ j, f j ∈ Y.germ_image_set b q := fun j => ring_element_in_localization Y b q (hf j)
  rw [ring_hom_preserves_finset_sum_witt_vector_dual_submodule ψ _ fun j _ => subring_closed_under_multiplication (hm j) (hf' j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ (hm j) (hf' j), h0 j, mul_zero]

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
