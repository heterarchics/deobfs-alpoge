import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.affine_open_ideal_sheaf
import Background.smooth_subscheme_covering
import Background.ideal_sheaf_localization_4
import Background.stalk_krull_dimension
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.krull_dim_local_bound
import Background.ideal_sheaf_cover_invariants
import Background.pullback_torsion_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

namespace krull_dim_boundary_bound

theorem krull_dim_bound_by_stalk (X : Scheme.{u}) (x : ↥X) (n : ℕ)
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x))
    (hfin : topologicalKrullDim ↥X ≠ ⊤) : n < scheme_dim X := by
  have hn' : ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := hn
  have hle : ((n : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X :=
    le_trans hn' (stalk_dim_le_scheme_dim X x)
  rw [scheme_dim_unfold]
  by_cases hb : topologicalKrullDim ↥X = ⊥
  · rw [hb] at hle
    exact absurd (le_bot_iff.mp hle) WithBot.coe_ne_bot
  · obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [← he] at hle hfin ⊢
    have coroot_commutes_with_other_e : e ≠ ⊤ := by
      intro hcon
      apply hfin
      rw [hcon]
      simp
    lift e to ℕ using coroot_commutes_with_other_e with m
    rw [withbot_enat_to_nat_coe_eq]
    have hmm : ((m : ℕ∞)).toNat = m := by simp
    rw [hmm]
    have hnm : n ≤ m := by exact_mod_cast hle
    omega

theorem boundary_index_card_lt_dim : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ maximal_irreducible_components T.boundary J → J.card < scheme_dim T.scheme := by
  classical
  intro T hT J C hC
  have hC' : IsIrreducible C ∧ C ⊆ (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) ∧
      ∀ C' : Set ↥T.scheme, IsIrreducible C' → C ⊆ C' →
        C' ⊆ (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) → C' = C :=
    (ideal_sheaf_data_membership_iff_maximal_irreducible T.boundary J C).mp hC
  obtain ⟨hirr, hsub, -⟩ := hC'
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have in_ideal_support : x ∈ (sup_ideal_from_list T.boundary J).support := hsub hxC
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [mem_support_iff_stalk_ne_top]
    intro htop
    rw [mem_support_iff_stalk_ne_top] at in_ideal_support
    have hle : T.boundary.get j ≤ sup_ideal_from_list T.boundary J := by
      rw [sup_ideal_from_list_unfold]
      exact le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) => T.boundary.get i) j hj
    have h1 := stalk_ideal_monotone hle x
    rw [htop] at h1
    exact in_ideal_support (top_le_iff.mp h1)
  obtain ⟨-, h_regular_embedding_2⟩ := (tale_covering_condition_iff T.stratum_inclusion T.boundary).mp hT.tale_covering_3
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := (h_regular_embedding_2 x).elim_2
  obtain ⟨V, bounded_analytic, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := bounded_analytic
  have hex : ∀ j : Fin T.boundary.length, j ∈ J → ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    have kernel_nonzero : a (j : ℕ) ≠ none := by
      intro hj'
      have htop := hnone (j : ℕ) j.isLt hj'
      have hx' := hxj j hj
      rw [List.get_eq_getElem] at hx'
      exact Scheme.IdealSheafData.comap_top_not_mem_support _ htop hxU hx'
    exact Option.ne_none_iff_exists'.mp kernel_nonzero
  choose F h_f_property_4 using hex
  have g_injective_2 : Function.Injective
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2) := by
    intro p q h
    have h1 : a (q.1 : ℕ) = some (F p.1 p.2) := by
      rw [h_f_property_4 q.1 q.2]
      exact congrArg Option.some h.symm
    have h2 := hinj (p.1 : ℕ) p.1.isLt (q.1 : ℕ) q.1.isLt (F p.1 p.2) (h_f_property_4 p.1 p.2) h1
    exact Subtype.ext (Fin.val_injective h2)
  have hcard : (J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)).card = J.card := by
    rw [Finset.card_image_of_injective _ g_injective_2, Finset.card_attach]
  have hmem : ∀ t ∈ J.attach.image
      (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2),
      (c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image t ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    intro t ht
    obtain ⟨p, -, existence_special_eigenvector⟩ := Finset.mem_image.mp ht
    have hat : a (p.1 : ℕ) = some t := by
      rw [h_f_property_4 p.1 p.2]
      exact congrArg Option.some existence_special_eigenvector
    have hU' := hsome (p.1 : ℕ) p.1.isLt t hat
    have hV' := section_restriction_compat hVU c _ {t} hU'
    have hx' := hxj p.1 p.2
    rw [List.get_eq_getElem] at hx'
    exact cochain_element_in_prime_ideal_via_support hV
      (c.restrict_embedding_to_smaller_subalgebra hVU) t _ hV' x hxV hx'
  have h_card_sum_2 := card_bound_by_krull_dim_via_prime_ideal hV (c.restrict_embedding_to_smaller_subalgebra hVU) x hxV
    (J.attach.image (fun p : {j : Fin T.boundary.length // j ∈ J} => F p.1 p.2)) hmem
  have hfin : topologicalKrullDim ↥T.scheme ≠ ⊤ := ne_of_lt hT.scheme_krull_dim_lt_top
  have hlt := krull_dim_bound_by_stalk T.scheme x _ h_card_sum_2 hfin
  rwa [hcard] at hlt

theorem nonempty_boundary_card_lt_dim (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (J : Finset (Fin T.boundary.length)) (left_kernel_of_one_minus_eps : (maximal_irreducible_components T.boundary J).Nonempty) :
    J.card < scheme_dim T.scheme := by
  obtain ⟨C, hC⟩ := left_kernel_of_one_minus_eps
  exact boundary_index_card_lt_dim T hT J C hC

end krull_dim_boundary_bound

end ideal_sheaf_smooth_resolution
