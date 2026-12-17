import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace module_main

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem span_range_f_is_top {X : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (X.M + 1)} {n : ℕ} {z : Fin n → K}
    (hgen : ∀ w ∈ X.local_deriv_bound b, KaehlerDifferential.D L K w ∈
      Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))) :
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
  set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation L K, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, s, ha, hs, -, rfl⟩ := elements_are_fractions X b w
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
  exact N.add_mem (N.smul_mem _ (N.smul_mem _ (hgen s hs))) (N.smul_mem _ (hgen a ha))

end module_main

theorem module_main : transcendence_basis_implies_chart_point_condition := by
  intro hdiff hgen L K _ _ _ _ X n b q z pred_trace hmax h_deformation
  obtain ⟨τ, hτ⟩ := pred_trace
  obtain ⟨h_diff_result, h_dual_deriv_2⟩ := (hdiff L K n).1 τ hτ.1
  have hli : LinearIndependent K (fun i => KaehlerDifferential.D L K (τ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h := congrArg (h_diff_result a).liftKaehlerDifferential hc
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, h_dual_deriv_2] using h
  obtain ⟨h_finite_2⟩ : Nonempty (Module.Basis (Fin n) K Ω[K⁄L]) :=
    ⟨Module.Basis.mk hli ((hdiff L K n).2.1 τ hτ).1.ge⟩
  have hc : ∀ w ∈ X.local_deriv_bound b, ∃ c : Fin n → K, (∀ i, c i ∈ X.stalk_image_subring b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i) :=
    fun w hw => hgen L K X n b q z hmax h_deformation w (element_in_localization_at_prime q hw)
  have htop := module_main.span_range_f_is_top (b := b) (z := z) fun w hw => by
    obtain ⟨c, -, h⟩ := hc w hw
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have kaehler_indep : LinearIndependent K (fun i => KaehlerDifferential.D L K (z i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
      (Module.finrank_eq_card_basis h_finite_2).symm
  obtain ⟨fin2_to_int_embedding, hbz⟩ : ∃ fin2_to_int_embedding : Module.Basis (Fin n) K Ω[K⁄L],
      ∀ i, fin2_to_int_embedding i = KaehlerDifferential.D L K (z i) :=
    ⟨Module.Basis.mk kaehler_indep htop.ge, fun i => Module.Basis.mk_apply kaehler_indep htop.ge i⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Derivation L K K,
      ∀ a w, D a w = fin2_to_int_embedding.coord a (KaehlerDifferential.D L K w) :=
    ⟨fun a => (fin2_to_int_embedding.coord a).compDer (KaehlerDifferential.D L K), fun _ _ => rfl⟩
  have hDz : ∀ a i, D a (z i) = if a = i then 1 else 0 := by
    intro a i
    rw [hD, ← hbz, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have h_deg : ∀ w ∈ X.local_deriv_bound b, ∀ i, D i w ∈ X.stalk_image_subring b q := by
    intro w hw i
    obtain ⟨c, preservation, h⟩ := hc w hw
    rw [hD, h, map_sum]
    simp_rw [map_smul, ← hD, hDz]
    simpa using preservation i
  refine ⟨D, ⟨hDz, fun w => ?_⟩, ?_⟩
  · refine (fin2_to_int_embedding.sum_repr (KaehlerDifferential.D L K w)).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [hbz, hD, Module.Basis.coord_apply]
  · rintro p hpq i w ⟨s, hs, theta_series_eq⟩
    have hs0 := not_in_span_implies_nonzero hs
    have key : D i w = (s : K)⁻¹ * (D i ((s : K) * w) - w * D i (s : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hw : w ∈ center_subring p := ⟨s, hs, theta_series_eq⟩
    rw [key]
    exact mem_iff_exists_s.1 ((center_subring p).mul_mem (inverse_outside_prime_in_localization hs) ((center_subring p).sub_mem
      (localization_antitone_in_prime hpq (h_deg _ theta_series_eq i))
      ((center_subring p).mul_mem hw (localization_antitone_in_prime hpq (h_deg _ s.2 i)))))

end bounded_height_framework.height_valuation_transfer
