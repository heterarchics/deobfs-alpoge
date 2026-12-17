import Proofs.gauge_data_framework
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.E

theorem dvr_uniformizer_order.vanishing_lifting (o : structure_gauge_data) {N c : ℕ} {k J : Type} [Field k] [IsAlgClosed k] [Fintype J] {G : J → exponential_map_posdef N k} (s : strong_effective_nullstellensatz_c c G) (f : exponential_map_posdef N k) :
    f ∈ saturation_2 (gen G) ↔ ∀ x, valuation_ring_structure G x → eval x f = 0 :=
  ⟨fun m x p => (((o.sat N k _).2.2.2.1 k (RingHom.id k) x).1.2 (((o.gen N k J G).1 k _ x).1.2 p)).2 f m,
    fun h => o.radical N c k J G s f k (RingHom.id k) fun x p => h x (((o.gen N k J G).1 k _ x).1.1 p)⟩

theorem main_result_185 : structure_gauge_data → prime_generation_criterion := by
  intro o N d k J _ _ _ _ G _ c s
  simp only [prime_ideal_property, ← dvr_uniformizer_order.vanishing_lifting o s]
  refine ⟨fun p _ => ⟨by_contra fun n => p.ne_top ((Ideal.eq_top_iff_one _).2 ((dvr_uniformizer_order.vanishing_lifting o s 1).2 fun x q => (n ⟨x, q⟩).elim)), fun a b _ _ => p.mem_or_mem⟩,
    fun h => ⟨fun t => (h 0).1.elim fun x q => one_ne_zero ((map_one (eval x)).symm.trans ((dvr_uniformizer_order.vanishing_lifting o s 1).1 (t.ge trivial) x q)),
      fun {a b} => (h _).2 a b (le_max_left _ _) (le_max_right _ _)⟩⟩
end ideal_saturation_main_theorems.C
