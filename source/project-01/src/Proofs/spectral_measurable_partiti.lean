import Proofs.local_analytic_factorization
import Proofs.analytic_parametrization

open MvPolynomial

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem composite_implication_spectral_sl2_analytic : full_hypothesis_bundle_spectral_sl2_analytic → analytic_homogeneity_condition → measurable_partition_of_unity := fun o pa σ J J' _ p U G G' P embed_real_vector ⟨b⟩ => by
  have pa := pa σ J J' p U G G' P embed_real_vector
  obtain ⟨d, A, h1, h2⟩ := iterate_growth_properties.from_avg (n := σ.r * σ.n) G' U (fun β q => eval q.1 ((P q.2).h β)) b (fun β x t ht => (pa t ht x β).1.continuousAt)
    (fun β x t ht a ha h => (((pa t ht x β).2.1 a ha).1).trans_ne (mul_ne_zero (pow_ne_zero _ ha) h))
    (fun t ht x hx a ha => (((o.trace_product_vanishing_contraction _ _ (G' t) x).2.2.2.2 _ (embed_real_vector.top.form t ht) hx).2 a ha).1) fun t ht x hx => by
      obtain ⟨Ω, D, O, l, L, Q, g, a, b, c, e⟩ := o.valuation_shifted_count _ _ _ _ _ _ J' U G' embed_real_vector.top t ht x hx
      obtain ⟨β, hβ⟩ := ((embed_real_vector.patch t ht).matrix_factorization_consequence ℂ (RingHom.id ℂ) x ((o.trace_product_vanishing_contraction _ _ (G' t) x).1.2 hx)).1
      exact ⟨⟨Ω, D, O, l, L, Q, β, g, c⟩, a, b, e, hβ⟩
  exact ⟨fun i => (d i).Q, fun i => (d i).β, A, fun i => ⟨(h1 i).1, ⟨_, _, _, _, _, (d i).subring_of_pairs, (d i).sub, (h1 i).2.1⟩, (h1 i).2.2⟩, h2⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
