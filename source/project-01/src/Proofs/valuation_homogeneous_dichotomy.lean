import Proofs.valuation_dichotomy_height
import Proofs.valuation_subring_ratio_cover

set_option autoImplicit false
namespace derivation_frame_existence
open MvPolynomial

theorem implication_chain_derivation_frame_existence_2 : main_frame_existence_theorem → is_regular_at_valuation_homogeneous_polynomials_3 → homogeneous_valuation_dichotomy := by
  intro fb m_theorem n d N s e k K _ _ _ _ x g F hd hx _ hF hs hm
  have : CharZero k := (algebraMap k ℂ).charZero
  have key := valuation_subring_ratio_cover.valuation_subring_membership_criterion_valuation_subring_ratio_cover e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb n d k K F _ hd hF hs (valuation_subring_ratio_cover.ratio_set_finite e x fun l => aeval x (g l))
    fun T hT O hO image_subset_2 => hm O hO ((key O).1 ⟨T, hT, image_subset_2⟩)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Or.inl ⟨h, fun α => valuation_subring_ratio_cover.empty_adjoin_is_algebraic _ _ (h3 α)⟩
  refine Or.inr ⟨p, m, τ, fun i => f * one_2 τ i, hp, (m_theorem k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, reduction_coordinate_height_dichotomy⟩ := h4 O hO
  obtain ⟨t, c, z, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩ := (m_theorem k K p m τ (f * one_2 τ i)).2 O _ ρ hO h5 (reduction_coordinate_height_dichotomy i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(z_sub_x_ne_zero a e i).1, fun hb => (z_sub_x_ne_zero a e i).2 ((key O).2 hb)⟩, h_sub_ne_zero⟩

end derivation_frame_existence
