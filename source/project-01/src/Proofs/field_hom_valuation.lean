import Proofs.transcendence_witness
import Proofs.ring_hom_evaluation_commute

set_option autoImplicit false
namespace transcendence_main_conjectures.height_polynomial_embedding
open Filter derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.ring_hom_commutes

theorem up_composition_law {K L : Type} [Field K] [Field L] (φ : K →+* L) {E b m p c : ℕ} (τ : Fin p → K) (u : Fin c → Fin p → K) (f : K) :
    continuity_law_structure E b m (φ ∘ τ) (fun j => φ ∘ u j) (φ f) ↔ continuity_law_structure E b m τ u f := by
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have ring_int_embedding : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), to_matrix (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ to_matrix u v ≠ 0 := fun u v => by rw [wronskian_2x2, z]
  have e : ∀ (u : Fin p → K) (v : Fin p → Fin p → K) k,
      sigma_tendsto_at_top (to_matrix (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f) (φ ∘ τ) (φ ∘ u) 1 k = φ (sigma_tendsto_at_top (to_matrix u v ^ m / f) τ u 1 k) := fun u v k => by
    rw [wronskian_2x2, ← map_pow, ← map_div₀, ← sc_iterate_predicate, map_one]
  constructor
  · rintro ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, h1, h2, h3, v', h4, h5⟩
    choose v ratio_le_sum_cross using fun j a i => implies_surjectivity φ (u := u j i) ((h4 j).2 i) a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := funext fun j => funext fun a => funext (ratio_le_sum_cross j a)
    exact ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, (fderiv_re_eq_mul_re φ).1 h1, z.1 h2, fun a => z.1 (h3 a), v, fun j => ⟨(ring_int_embedding _ _).1 (h4 j).1, fun i => (exists_root_extending_independent_tuple φ).1 ((h4 j).2 i)⟩,
      (val_compatibility φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).1 h5⟩
  · rintro ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, h1, h2, h3, v, h4, h5⟩
    exact ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, (fderiv_re_eq_mul_re φ).2 h1, z.2 h2, fun a => z.2 (h3 a), fun j a i => φ (v j a i),
      fun j => ⟨(ring_int_embedding _ _).2 (h4 j).1, fun i => (exists_root_extending_independent_tuple φ).2 ((h4 j).2 i)⟩,
      (val_compatibility φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).2 h5⟩

theorem grw_implies (grw : transcendence_main_conjectures.valuation_extension_and_approximation) : transcendence_main_conjectures.resolution_negation_characterization_transcendence_main_conjectures := by
  intro E Ω _ _ L _ _ φ e
  refine ⟨?_, fun top n => ?_⟩
  · rintro b n ⟨m, p, c, τ', u', f', l, q, h⟩ g
    obtain ⟨f, rfl⟩ := surjective_onto_L φ (y := pre e n) q
    choose τ hτ using fun i => surjective_onto_L φ (y := pre e n) (h i).1
    choose u hu using fun j i => surjective_onto_L φ (y := pre e n) ((h i).2 j)
    obtain rfl : φ ∘ τ = τ' := funext hτ
    obtain rfl : (fun j => φ ∘ u j) = u' := funext fun j => funext (hu j)
    exact g b m p c τ u f ((up_composition_law φ τ u f).1 l)
  · have ex : ∃ b m p c, ∃ (τ : Fin p → Ω) (u : Fin c → Fin p → Ω) (f : Ω), continuity_law_structure (E b) b m τ u f :=
      by_contra fun x => n fun b m p c τ u f l => x ⟨b, m, p, c, τ, u, f, l⟩
    obtain ⟨b, m, p, c, τ, u, f, l⟩ := ex
    have q : ∀ t : Ω, ∀ᶠ n in atTop, scaled_val_at_bound n (pre (φ ∘ e) n) (φ t) := fun t =>
      (((grw Ω Unit (fun _ => 0) t).2 e).1 (top.ge IntermediateField.mem_top)).mono fun n h => (isomorphic_extension_criterion φ (y := pre e n)).2 h
    refine ⟨b, ?_⟩
    filter_upwards [q f, eventually_all.2 fun i => q (τ i), eventually_all.2 fun i => eventually_all.2 fun j => q (u j i)] with n field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity
    exact ⟨m, p, c, φ ∘ τ, fun j => φ ∘ u j, φ f, (up_composition_law φ τ u f).2 l, field_extension_valuation_closure, fun i => ⟨existence_of_t_and_pi i, ev_negation_identity i⟩⟩

end transcendence_main_conjectures.height_polynomial_embedding
