import Proofs.gl_modular_reduction
import Proofs.archimedean_height_extension
import Proofs.countable_field_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.analytic_matrix_implicit_function
open E (vector_field_and_frame_conditions)
open scoped IntermediateField
variable {F L : vector_field_and_frame_conditions} {σ τ : ℂ ≃+* ℂ} {z θ : ℂ}

theorem fixed_by_all_equiv_implies_in_field [FiniteDimensional ℚ F] (h : ∀ σ : ℂ ≃+* ℂ, is_vanishing_on_set F σ (.refl ℂ) → σ z = z) : z ∈ F := by
  have : NumberField F := ⟨⟩
  have c : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have a : IsAlgebraic F z := (matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main F.toSubfield c).2.1 z
    ((Set.countable_singleton z).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := NumberField.of_module_finite F F⟮z⟯
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.finrank_adjoin_simple_eq_one_iff.1 (by
    rw [← AlgHom.card F F⟮z⟯ ℂ]
    refine Fintype.card_eq_one_iff.2 ⟨F⟮z⟯.val, fun φ => IntermediateField.adjoin_algHom_ext F ?_⟩
    rintro _ rfl
    obtain ⟨s, hs⟩ := lie_adjugation_intertwining.contraction_like_map.ring_hom_extension_exists F⟮_⟯.val.toRingHom φ.toRingHom
    exact (hs _).symm.trans (h s fun x m => (hs (algebraMap F _ ⟨x, m⟩)).trans (φ.commutes _))) : z ∈ (⊥ : IntermediateField F ℂ))
  exact y.2
theorem semilinear_sup (a : is_vanishing_on_set L σ τ) (b : is_vanishing_on_set F σ τ) : is_vanishing_on_set (L ⊔ F) σ τ :=
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun x =>
    (map_ratCast σ x).trans (map_ratCast τ x).symm) a b
theorem equiv_preserves_join (a : ∀ z ∈ L, σ z ∈ L) (b : ∀ z ∈ F, σ z ∈ F) : ∀ z ∈ L ⊔ F, σ z ∈ L ⊔ F :=
  sup_le (c := (L ⊔ F).comap σ.toRingHom.toRatAlgHom) (fun z m => (le_sup_left : L ≤ _) (a z m))
    fun z m => (le_sup_right : F ≤ _) (b z m)
theorem equiv_on_join_with_skew_element (c : Lie.matrix_entrywise_bounded_analytic L) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : θ ∈ L) (theta_nonvanishing_teichmuller_lift_congruence : θ ≠ 0) (st : star θ = -θ)
    (component_x : is_vanishing_on_set F σ (.refl ℂ)) (k : σ θ = θ) : is_vanishing_on_set L σ (.refl ℂ) := fun z hz => by
  have map_to_V : star z ∈ L := (c.2.2 starRingAut z hz).1
  have h1 : σ (z + star z) = z + star z := component_x _ (r _ (add_mem hz map_to_V) (by rw [star_add, star_star, add_comm]))
  have h2 : σ ((z - star z) * θ) = (z - star z) * θ := component_x _ (r _ (mul_mem (sub_mem hz map_to_V) m) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' theta_nonvanishing_teichmuller_lift_congruence, map_sub] at h2
  rw [map_add] at h1
  show σ z = z
  linear_combination (h1 + h2) / 2
theorem hermitian_element_in_field (c : Lie.matrix_entrywise_bounded_analytic L) (t : structure_morphism_data F) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : z ∈ L ⊔ F) (e : star z = z) : z ∈ F := by
  have := t.1
  obtain ⟨a, ha, a0⟩ := c.2.1
  have m' := sub_mem ha (c.2.2 starRingAut a ha).1
  change a - star a ∈ L at m'
  have st : star (a - star a) = -(a - star a) := by rw [star_sub, star_star, neg_sub]
  have theta_nonvanishing_teichmuller_lift_congruence : a - star a ≠ 0 := fun h => a0 (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h).symm)
  refine fixed_by_all_equiv_implies_in_field fun σ component_x => ?_
  have k : σ (_ * _) = _ * _ := component_x _ (r _ (mul_mem m' m') (by rw [star_mul', st, neg_mul_neg]))
  rw [map_mul] at k
  rcases mul_self_eq_mul_self_iff.1 k with k | k
  · exact semilinear_sup (equiv_on_join_with_skew_element c r m' theta_nonvanishing_teichmuller_lift_congruence st component_x k) component_x z m
  have tau_sigma_membership : is_vanishing_on_set F (σ.trans starRingAut) (.refl ℂ) := fun x hx => (congrArg star (component_x x hx)).trans (t.2 x hx σ).2
  have : star (σ z) = z := semilinear_sup (equiv_on_join_with_skew_element c r m' theta_nonvanishing_teichmuller_lift_congruence st tau_sigma_membership ((congrArg star k).trans (by rw [star_neg, st, neg_neg]))) tau_sigma_membership z m
  exact (star_star _).symm.trans ((congrArg star this).trans e)
theorem lie_algebra_of_join (c : Lie.matrix_entrywise_bounded_analytic L) (t : structure_morphism_data F) : Lie.matrix_entrywise_bounded_analytic (L ⊔ F) :=
  have := c.1
  have := t.1
  ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m =>
    ⟨equiv_preserves_join (fun z m => (c.2.2 σ z m).1) (fun z m => (t.2 z m σ).1) z m,
      semilinear_sup (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2)
        (fun z m => (congrArg σ (t.2 z m σ).2).trans (t.2 _ (t.2 z m σ).1 σ).2.symm) z m⟩⟩

end almost_complex_lattice_automorphic.weight_decomposition_proximity.analytic_matrix_implicit_function
