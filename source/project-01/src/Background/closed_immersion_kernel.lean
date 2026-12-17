import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_comap_map
import Background.comap_iso_ideal_sheaf
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace filtration_descends_along_closed_immersion

private theorem kernel_of_composition {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Scheme.Hom.ker (f ≫ g) = Scheme.Hom.ker ((Scheme.Hom.ker f).subschemeι ≫ g) :=
  (ker_compose_eq f g).trans (pushforward_ideal_unfold g f.ker)

theorem comp {Y H X : Scheme.{u}} (σ : Y ⟶ H) [IsClosedImmersion σ]
    (ρ : H ⟶ X) [IsClosedImmersion ρ]
    {s : blowup_sequence Y} {t : blowup_sequence H} {u : blowup_sequence X}
    (aeval_cone_gen_resultant : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.blowup_sequence_term i))
    (h_nu_in_lattice : ∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsNoetherian (u.blowup_sequence_term i))
    (hst : filtration_descends_along_closed_immersion σ s t) (htu : filtration_descends_along_closed_immersion ρ t u) :
    filtration_descends_along_closed_immersion (σ ≫ ρ) s u := by
  obtain ⟨l_ne_one, a, h_witness_100, ha0, hasq, hac, hak⟩ := hst
  obtain ⟨path_extension_with_constraints, b, h_prop_11, corollary_Q, h_corollary_q, hbc, h_dim_bound⟩ := htu
  refine ⟨l_ne_one.trans path_extension_with_constraints, fun i hi => a i hi ≫ b i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have is_match_at : i ≤ t.length := by omega
    have := h_witness_100 i hi
    have := h_prop_11 i is_match_at
    show IsClosedImmersion (a i hi ≫ b i is_match_at)
    infer_instance
  · show (a 0 (Nat.zero_le _) ≫ b 0 (Nat.zero_le _)) ≫ u.isoZero.hom
      = s.isoZero.hom ≫ (σ ≫ ρ)
    rw [Category.assoc, corollary_Q, ← Category.assoc, ha0, Category.assoc]
  · intro i hi
    have is_match_at : i < t.length := by omega
    show (a (i + 1) hi ≫ b (i + 1) is_match_at) ≫ u.blowup_sequence_step i
      = s.blowup_sequence_step i ≫ (a i hi.le ≫ b i is_match_at.le)
    rw [Category.assoc, h_corollary_q i is_match_at, ← Category.assoc, hasq i hi, Category.assoc]
  · intro i hi
    have is_match_at : i < t.length := by omega
    have := h_witness_100 i hi.le
    have := h_prop_11 i is_match_at.le
    show u.center i = pushforward_ideal (a i hi.le ≫ b i is_match_at.le) (s.center i)
    rw [hbc i is_match_at, hac i hi, pushforward_ideal_composition]
  · intro i hi
    have is_match_at : i < t.length := by omega
    have hiu : i < u.length := by omega
    have := h_prop_11 i is_match_at.le
    have := h_prop_11 (i + 1) is_match_at
    have := h_witness_100 i hi.le
    have := h_witness_100 (i + 1) hi
    have := aeval_cone_gen_resultant (i + 1) is_match_at
    have := h_nu_in_lattice (i + 1) hiu
    have existence_of_differentiable_determinant_function : Scheme.Hom.ker (b (i + 1) is_match_at)
        = ideal_sheaf_data_ker_of_morphism (u.blowup_sequence_step i)
            (Scheme.Hom.ker ((t.center i).subschemeι ≫ b i is_match_at.le))
            (Scheme.Hom.ker (b i is_match_at.le)) := by
      rw [h_dim_bound i is_match_at, hbc i is_match_at, pushforward_ideal_unfold]
    have key := fiber_ideal_ker_compat (b i is_match_at.le) (t.center i)
      (Scheme.Hom.ker (a i hi.le)) (t.blowup_sequence_step i) (u.blowup_sequence_step i) (b (i + 1) is_match_at)
      (h_corollary_q i is_match_at) existence_of_differentiable_determinant_function
    have hL : Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) is_match_at)
        = Scheme.Hom.ker ((ideal_sheaf_data_ker_of_morphism (t.blowup_sequence_step i) (t.center i)
            (Scheme.Hom.ker (a i hi.le))).subschemeι ≫ b (i + 1) is_match_at) := by
      rw [kernel_of_composition, hak i hi]
    have hD : Scheme.Hom.ker (a i hi.le ≫ b i is_match_at.le)
        = Scheme.Hom.ker ((Scheme.Hom.ker (a i hi.le)).subschemeι ≫ b i is_match_at.le) :=
      kernel_of_composition _ _
    have hC : u.center i = Scheme.Hom.ker ((t.center i).subschemeι ≫ b i is_match_at.le) := by
      rw [hbc i is_match_at, pushforward_ideal_unfold]
    show Scheme.Hom.ker (a (i + 1) hi ≫ b (i + 1) is_match_at)
      = ideal_sheaf_data_ker_of_morphism (u.blowup_sequence_step i) (u.center i)
          (Scheme.Hom.ker (a i hi.le ≫ b i is_match_at.le))
    rw [hL, key, hC, hD]

theorem closed_immersion_relation_left_equiv {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : blowup_sequence S} {t : blowup_sequence X}
    (hs : s.filtration_isomorphic s') (h : filtration_descends_along_closed_immersion j s t) :
    filtration_descends_along_closed_immersion j s' t := by
  obtain ⟨hlen, e, h0, h_len, hce⟩ := hs
  have hpb : morphism_respects_complexes (𝟙 S) s' s := by
    refine ⟨hlen.symm, fun i hi => (e i (by omega)).inv, ?_, ?_, ?_⟩
    · show (e 0 (Nat.zero_le _)).inv ≫ s.isoZero.hom = s'.isoZero.hom ≫ 𝟙 S
      rw [Category.comp_id, ← h0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · intro i hi
      have hi' : i < s.length := by omega
      have hsq : (e (i + 1) hi').inv ≫ s.blowup_sequence_step i
          = s'.blowup_sequence_step i ≫ (e i hi'.le).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, h_len i hi', Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      show IsPullback ((e (i + 1) hi').inv) (s'.blowup_sequence_step i) (s.blowup_sequence_step i)
        ((e i hi'.le).inv)
      exact IsPullback.of_horiz_isIso ⟨hsq⟩
    · intro i hi
      have hi' : i < s.length := by omega
      have h1 : pushforward_ideal (e i hi'.le).hom ((s'.center i).comap (e i hi'.le).hom)
          = pushforward_ideal (e i hi'.le).hom (s.center i) := by rw [hce i hi']
      rw [comap_iso_roundtrip_ideal_sheaf_smooth_resolution_2] at h1
      have h2 : inv (e i hi'.le).hom = (e i hi'.le).inv :=
        IsIso.inv_eq_of_hom_inv_id (Iso.hom_inv_id (e i hi'.le))
      show s'.center i = (s.center i).comap ((e i hi'.le).inv)
      rw [h1, eq_comap_inv_iso, h2]
  exact filtration_descends_along_closed_immersion.admissible_composed_with_iso (𝟙 S) j j (Category.id_comp j).symm hpb h

theorem closed_immersion_relation_both_equiv {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {s s' : blowup_sequence S} {t t' : blowup_sequence X}
    (hs : s.filtration_isomorphic s') (ht : t.filtration_isomorphic t') (h : filtration_descends_along_closed_immersion j s t) :
    filtration_descends_along_closed_immersion j s' t' :=
  filtration_descends_along_closed_immersion.lift_equiv_trans j (closed_immersion_relation_left_equiv j hs h) ht

end filtration_descends_along_closed_immersion

end ideal_sheaf_smooth_resolution
