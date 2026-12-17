import Proofs.arithmetical_definability
import Proofs.prime_spectrum_constructible
set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.prime_spectrum_constructible_topology
open MvPolynomial PrimeSpectrum Topology Set
def pad_prefix {α : Type} [Zero α] {m : ℕ} (y : Fin m → α) (i : ℕ) : α := if h : i < m then y ⟨i, h⟩ else 0
theorem eval2Hom_comp_ev {K : Type} [Field K] {m : ℕ} (e : ℕ → K) (y : Fin m → K) :
    (eval₂Hom (ev e) y).comp (ev (interleave_sequences_arithmetical_definability (fun i => C (X i)) (pad_prefix X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) = ev (interleave_sequences_arithmetical_definability e (pad_prefix y)) := by
  rw [ev_comp_ring_hom]
  refine congrArg ev (_root_.funext fun n => ?_)
  simp only [Function.comp_apply, interleave_sequences_arithmetical_definability, pad_prefix]
  split_ifs
  · rw [eval₂Hom_C, ev_X_eq]
  · rw [eval₂Hom_X']
  · rw [map_zero]
theorem congruence_bound (φ : tangent_space_structure) : ∀ n, ∃ s, IsConstructible s ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K), φ.truncation_cone_approximation K n e ↔ scaled_y0 (ev e) ∈ s := by
  induction φ with
  | add => exact fun _ => ⟨_, ergodic_avg_zero (X 0 + X 1 - X 2), fun K _ _ e => show e 0 + e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_add, ev_X_eq, ev_X_eq, ev_X_eq, sub_eq_zero]⟩
  | mul => exact fun _ => ⟨_, ergodic_avg_zero (X 0 * X 1 - X 2), fun K _ _ e => show e 0 * e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_mul, ev_X_eq, ev_X_eq, ev_X_eq, sub_eq_zero]⟩
  | one => exact fun _ => ⟨_, ergodic_avg_zero (X 0 - 1), fun K _ _ e => show e 0 = 1 ↔ ev e _ = 0 by rw [map_sub, map_one, ev_X_eq, sub_eq_zero]⟩
  | not φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    exact ⟨sᶜ, hs.compl, fun K _ _ e => not_congr (h K e)⟩
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨s', hs', h'⟩ := ih' n
    exact ⟨s ∩ s', hs.inter hs', fun K _ _ e => and_congr (h K e) (h' K e)⟩
  | ex φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨T, rfl⟩ := constructible_set_characterization_prime_spectrum_constructible_topology_3 hs
    obtain ⟨m, hm⟩ := eval_zero_implies_coefficient_zero T
    refine ⟨_, image_under_C_preserves_constructible (comap_preserves_constructible_prime_spectrum_constructible_topology (ev (interleave_sequences_arithmetical_definability (fun i => C (X i)) (pad_prefix X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) hs), fun K _ _ e => ⟨fun ⟨e', h'⟩ => ?_, ?_⟩⟩
    · refine ⟨scaled_y0 (eval₂Hom (ev e) fun i : Fin m => e' i), ?_, ?_⟩
      · rw [mem_preimage, comap_kernel_eq_kernel_comp, eval2Hom_comp_ev]
        refine hm K _ _ (fun i hi => ?_) ((h K _).1 h')
        have : i / 2 < m := (Nat.div_le_self i 2).trans_lt hi
        simp only [interleave_sequences_arithmetical_definability, pad_prefix, this, dite_true]
      · rw [comap_kernel_eq_kernel_comp]
        exact congrArg scaled_y0 (RingHom.ext fun r => eval₂Hom_C _ _ r)
    · rintro ⟨q, ⟨t, ht, h1, h2⟩, hq⟩
      obtain ⟨y, parameter_y_at_least_one, y2⟩ := lead_from_matrix (ev e) q hq h2
      exact ⟨pad_prefix y, (h K _).2 ⟨t, ht, fun p hp => (RingHom.congr_fun (eval2Hom_comp_ev e y) p).symm.trans (parameter_y_at_least_one _ (h1 p hp)), fun z => y2 ((RingHom.congr_fun (eval2Hom_comp_ev e y) _).trans z)⟩⟩
  | all φ ih =>
    intro n
    choose s hs h using ih
    exact ⟨_, IsConstructible.biInter (finite_Iio n.unpair.2) fun i _ => hs (Nat.pair n.unpair.1 i), fun K _ _ e =>
      (forall₂_congr fun i _ => h _ K e).trans mem_iInter₂.symm⟩
  | multi_poly_index_map f r _ _ φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih (f n)
    refine ⟨_, comap_preserves_constructible_prime_spectrum_constructible_topology (ev fun i => X (r n i)) hs, fun K _ _ e => (h K _).trans ?_⟩
    rw [mem_preimage, comap_kernel_eq_kernel_comp, ev_comp_ring_hom, show (ev e ∘ fun i => X (r n i)) = fun i => e (r n i) from _root_.funext fun i => ev_X_eq e _]

theorem root_of_unity_map : arithmetical_definability.algebraic_witness_property := fun φ n => by
  obtain ⟨s, hs, h⟩ := congruence_bound φ n
  obtain ⟨T, rfl⟩ := constructible_set_characterization_prime_spectrum_constructible_topology_3 hs
  exact ⟨T, h⟩
end arithmetical_definability.prime_spectrum_constructible_topology
