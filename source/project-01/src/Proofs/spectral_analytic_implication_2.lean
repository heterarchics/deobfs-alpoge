import Proofs.local_analytic_factorization
import Proofs.local_chart_transition
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology derivation_frame_existence
open Matrix hiding vec
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem main_implication_chain_spectral_sl2_analytic_5 : full_hypothesis_bundle_spectral_sl2_analytic → analytic_homogeneity_condition → nonvanishing_trace_condition := by
  intro o pa σ J J' _ _ D ok p U G G' P embed_real_vector s O hs Φ sub hΦ mv
  refine local_trivialization_transition.F_b_relation (Z := fun t => D.Z (G' t)) hs hΦ mv (fun t => D.e (G' t) (P t)) (fun a b h => ?_) fun x hx => ?_
  · have a0 : a ≠ 0 := by
      rintro rfl
      simp [inner_product_def] at h
    have index_three : b ≠ 0 := by
      rintro rfl
      simp [inner_product_def] at h
    exact (((o.trace_product_vanishing_contraction σ.N J (G s) a).2.2.2.1 a0).2.2 b index_three).2.2 h
  · obtain ⟨⟨β, hβ⟩, on⟩ := (embed_real_vector.patch s (sub hs)).matrix_factorization_consequence ℂ (RingHom.id ℂ) x ((o.trace_product_vanishing_contraction _ _ (G' s) x).1.2 hx)
    have hβ' : eval x ((P s).h β) ≠ 0 := hβ
    obtain ⟨a1, -, a2⟩ := pa σ J J' p U G G' P embed_real_vector s (sub hs) x β
    refine ⟨fun i q => (P q.2).scaled_y0 (RingHom.id ℂ) β q.1 i, fun i => ⟨((a2 hβ').1 i).continuousAt, ?_⟩, ?_⟩
    · exact ((o.trace_product_vanishing_contraction σ.N J (G s) _).2.2.2.1 ((o.trace_product_vanishing_contraction _ _ (G s) _).1.1 ((on β hβ).1 i)).1).2.1
    · filter_upwards [a1.continuousAt.eventually_ne hβ'] with q hq m c z i e
      have h := ((ok (G' q.2) (o.zeta_theta_valuation_subring _ _ _ _ _ _ _ U G' embed_real_vector.top q.2 (sub m))).2.2 (G q.2) (P q.2)
        (embed_real_vector.patch q.2 (sub m))).2.1 q.1 c β z i hq e
      rwa [one_mulVec] at h

end ideal_saturation_main_theorems.spectral_sl2_analytic
