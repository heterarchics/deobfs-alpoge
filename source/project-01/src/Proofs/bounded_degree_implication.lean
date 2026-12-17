import Proofs.equiv_polynomial_axioms
import Proofs.nullstellensatz_jacobian

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ideal_saturation_main_theorems.E

theorem implication_chain_auxiliary_to_bounded_degree : auxiliary_data_spectral_sl2_analytic → environment_bundle → bounded_degree_equiv_alg_closed := by
  intro o _ N d k J _ _ _ _ G _ n a b e hN hS
  have on : ∀ x, valuation_ring_structure G x → is_pull_family (gen G) (RingHom.id k) x := fun x hx => ((o.gen N k J G).1 k (RingHom.id k) x).1.2 hx
  constructor
  · rintro ⟨γ, hγ, h⟩
    refine ⟨γ, field_extension_ideal_transfer.lift_2 o.gen o.ideal_char_result hS hN hγ fun x x0 hx => ⟨(h x ⟨x0, hx⟩).1, fun ι κ μ l l' S S' => ?_⟩⟩
    refine (differentiability_determinant.eval_relator_determinant_formula (RingHom.id k) x γ (G ∘ ι) κ μ l l' S S').trans (sub_eq_zero.2 ?_)
    exact (h x ⟨x0, hx⟩).2 (fun i m => eval₂ (RingHom.id k) x (extended_jacobian_entry (G ∘ ι) κ (μ i) (X m)))
      (fun i j => field_extension_ideal_transfer.theta_eq_zero_on_span o.gen o.cramer o.ideal_char_result hS hN (on x ⟨x0, hx⟩) ι κ (μ i) j) l l' S S'
  · rintro ⟨γ, h⟩
    exact ⟨γ, h.1, fun x hx => ⟨((o.ideal_char_result N n a b e k J G γ hS hN h.1).1 h k _ x (on x hx)).1,
      fun w hw => field_extension_ideal_transfer.boltzmann_factor o.gen h (on x hx) w hw⟩⟩

end ideal_saturation_main_theorems.E
