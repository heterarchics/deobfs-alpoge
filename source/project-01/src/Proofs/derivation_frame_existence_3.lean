import Proofs.jacobian_valuation_model

set_option autoImplicit false
namespace derivation_frame_existence
open MvPolynomial
theorem implies_derivation_frame_existence : subst_operational_identities → integral_model_coefficient_characterization := by
  intro pointwise_subset_of_family_eq n d e L _ O F hF hd
  have hom : ∀ F₀ : MvPolynomial (Fin n) O, map O.subtype F₀ = F → F₀.IsHomogeneous d := fun F₀ h α hα =>
    hF (d := α) (by rw [← h, coeff_map]; exact fun z => hα (Subtype.ext z))
  have family_restrict_to_inl : ∀ (F₀ : MvPolynomial (Fin n) O) l, O.valuation (val (map O.subtype F₀) (e.φ l)) = 1 ↔ IsUnit (val F₀ (e.φ l)) := fun F₀ l => by
    rw [((pointwise_subset_of_family_eq n O F₀).2.2.2.2.2.1 L O.subtype).2.2.2.1]
    exact (O.valuation_eq_one_iff _).symm
  constructor
  · rintro ⟨F₀, rfl, sum_is_type_fn⟩
    obtain ⟨-, -, -, h4, h5⟩ := (pointwise_subset_of_family_eq n O F₀).2.2.2.2.2.1 _ (IsLocalRing.residue O)
    have d0 : (d : IsLocalRing.ResidueField O) ≠ 0 := by
      rw [← map_natCast (IsLocalRing.residue O)]
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 ((O.valuation_eq_one_iff _).2 ((congrArg O.valuation (map_natCast O.subtype d)).trans hd))
    obtain ⟨l, hl⟩ := e.ne _ _ d0 ((hom F₀ rfl).map _) (h5 sum_is_type_fn)
    rw [h4] at hl
    exact ⟨fun α => by rw [coeff_map]; exact (F₀.coeff α).2, l, (family_restrict_to_inl F₀ l).2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hl)⟩
  · rintro ⟨hc, l, hl⟩
    obtain ⟨F₀, rfl⟩ : F ∈ Set.range (map O.subtype) := mem_range_map_iff_coeffs_subset.2 fun c h => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 h)
      exact ⟨⟨_, hc α⟩, rfl⟩
    refine ⟨F₀, rfl, fun k _ φ x _ h => _root_.funext fun i => ?_⟩
    have := congrArg (eval₂ φ x) (e.cert O F₀ (hom F₀ rfl) l i)
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_sum, Finset.sum_eq_zero fun j _ => by rw [eval₂_mul, h j, mul_zero]] at this
    exact IsNilpotent.eq_zero ⟨e.N, (mul_eq_zero.1 this).resolve_left (((family_restrict_to_inl F₀ l).1 hl).map φ).ne_zero⟩
end derivation_frame_existence
