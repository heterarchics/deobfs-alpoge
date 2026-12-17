module
public import Proofs.span_dual_characterization
public import Proofs.derivation_separability
public import Proofs.poly_denominator_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open derivation_coefficient_map main_implications_chain

theorem derivation_surjectivity_main_theorem : main_implications_chain := by
  intro hCK h_intro_var_11 h_nonneg_product_9 k _ _ r ι ρ hρ ω G hSp h_span_ideal hΛ E K _ _ _ _ _ _ _ o ξ h hξ F hF hd
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, weight_bound_2⟩ := hCK k r ι ρ hρ ω hSp h_span_ideal E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have coroot_commutes_with_other_e : ∀ t, (∃ D, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ∧ derivation_to_coefficient_map ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, is_homogeneous_2⟩ := hilbert_nullstellensatz_step (K := K) e
  have norm_lam_lt : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ∧ derivation_to_coefficient_map ω o ξ D = t :=
    fun t ht => (coroot_commutes_with_other_e t).2 ((is_homogeneous_2 t).1 ht)
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ D' : Derivation E C C, D' = 0
  · have h_forall_b_y : ∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := aeval_zero_implies_algebraic (C := C)
        (derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish (K := C) (x := ⟨f, hf⟩) fun D' => by rw [cubic_diophantine_bound_for_helper_fn D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← coroot_commutes_with_other_e t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, h_forall_b_y D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at cubic_diophantine_bound_for_helper_fn
    obtain ⟨D', hD'⟩ := cubic_diophantine_bound_for_helper_fn
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, weight_bound_2 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, frame_derivative_formula⟩ := derivation_extension_and_kernel_structure.exists_place_over_prime (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← frame_derivative_formula]
      exact hf v
    have h_radius_bound_4 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ v = 0 := by
      intro v i
      have h_weight_cond_2 : determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (is_homogeneous_2 _).2 ((coroot_commutes_with_other_e _).1 ⟨_, h_weight_cond_2, rfl⟩) i
    obtain ⟨n, o', y, hn, hy, hrel⟩ := h_intro_var_11 k r ι ρ hρ ω G h_span_ideal E C K o ξ h hξ hmax p lam h_radius_bound_4
    obtain ⟨F', hF', hd'⟩ := intermediate_field_finite_dimensional_transfer ξ hξ y F hF hd
    refine (h_nonneg_product_9 k r ι ρ hρ ω hΛ E C o' y hy p lam ⟨D', hD'⟩
      (fun _ hw => derivation_zero_under_separability (w' := fun D i => ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' y D) hN' norm_lam_lt hn hrel hSp h hξ hw)
      (fun _ hs => derivation_zero_under_condition (w' := fun D i => ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' y D) hN' norm_lam_lt hn hrel hSp
        h_span_ideal h hξ hs) F' hF' hd').elim

end valuation_height_bounds_3.derivation_height_main
