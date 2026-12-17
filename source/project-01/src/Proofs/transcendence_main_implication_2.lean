import Proofs.matrix_gramian_commutator
set_option autoImplicit false

namespace derivation_frame_existence.spectral_sl2_analytic
open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

theorem main_implication_14 : matrix_embedding_properties_fock_space_operator_algebra_3 → coefficient_height_control → gramian_properties → nilpotent_commutator_lower_bound → representation_curvature_bound → inner_product_continuity → existence_of_compatible_bound := by
  intro family_restrict_to_inl _ gp primrec_composition_preserves_relation hs hc n d r θ h
  obtain ⟨c, c0, hN⟩ := primrec_composition_preserves_relation r
  have inj := (family_restrict_to_inl r).1.1
  refine ⟨c, c0, fun F ξ hF hξ => (map_eq_zero_iff to_int_finsupp inj).trans (h.ker F ξ hF hξ), hc n d r θ h, ?_⟩
  intro p Φ ξ η t₀ h_char_coeff_range_2 sum_is_type_fn char_coeff_range tuple_l_a_P_Q_R pos
  have pos' : 0 < gram_determinant_derivation_frame_existence fun a => to_int_finsupp (θ (Φ t₀) (ξ a t₀)) := pos
  obtain ⟨y, on, sp, dt⟩ := (gp _ p fun a => to_int_finsupp (θ (Φ t₀) (ξ a t₀))).2.2.2.2.2 pos'
  have le : Submodule.span ℂ (Set.range fun a => to_int_finsupp (θ (Φ t₀) (ξ a t₀))) ≤
      (homogeneousSubmodule (Fin n) ℂ d).map (to_int_finsupp ∘ₗ θ (Φ t₀)) := Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact ⟨ξ a t₀, (char_coeff_range a).2.self_of_nhds, rfl⟩)
  have ex : ∀ a, ∃ ζ, to_int_finsupp (θ (Φ t₀) ζ) = y a := fun a => by
    obtain ⟨ζ, -, e⟩ := le (sp.le (Submodule.subset_span ⟨a, rfl⟩))
    exact ⟨ζ, e⟩
  choose ζ hζ using ex
  obtain rfl : (fun a => to_int_finsupp (θ (Φ t₀) (ζ a))) = y := _root_.funext hζ
  have key := fun κ => hs n d r θ h p Φ ξ η t₀ (fun a => θ (Φ t₀) (ζ a)) κ h_char_coeff_range_2 sum_is_type_fn char_coeff_range tuple_l_a_P_Q_R pos' (fun a => ⟨on.1 a, ζ a, rfl⟩) dt
  refine ⟨key 0 (Finset.sum_nonneg fun a _ => sq_nonneg _), fun m => key _ (hN (θ (Φ t₀) η) p _ ?_ on (sp.ge m))⟩
  obtain ⟨ω, hω, e⟩ := le m
  have e' : θ (Φ t₀) ω = θ (Φ t₀) η := inj e
  rw [← e']
  exact h.nil _ ω ⟨h_char_coeff_range_2.2.self_of_nhds, sum_is_type_fn⟩ hω

end derivation_frame_existence.spectral_sl2_analytic
