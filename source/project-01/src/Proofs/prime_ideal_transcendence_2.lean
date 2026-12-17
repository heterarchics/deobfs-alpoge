import Proofs.effective_nullstellensatz_induction
import Proofs.prime_ideal_valuation
set_option autoImplicit false

open MvPolynomial
namespace ideal_saturation_main_theorems.F
theorem valuation_evaluation_lemmas.probability_x {N n : ℕ} {K : Type} [Field K] {I : Ideal (exponential_map_posdef N K)} (h : good_ideal_structure_2.good_ideal_structure n I) (s : saturation_2 I = I) : I.IsPrime ∧ ∀ l, X l ∉ I := by
  obtain ⟨P, p, m, z⟩ := h.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (exponential_map_posdef N K) from RingHom.ext map_id, Ideal.map_id] at m
  obtain rfl : P = I := (Ideal.ext m).trans s
  exact ⟨p, fun l u => X_ne_zero l (z _ u (isHomogeneous_X K l))⟩
theorem base_hypotheses_imply_transcendence_transfer : base_hypotheses_structure → transcendence_height_bounds := by
  intro o N n K _ _ O π I _ _ sum_is_type_fn st _ h_sum_identity g proper_subgroup_existence k _ φ x x0 hx
  choose e f hf h using proper_subgroup_existence.2
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin N) (Fin N) O, γ.map O.subtype = g.val := ⟨fun i j => ⟨_, proper_subgroup_existence.1 i j⟩, rfl⟩
  obtain ⟨-, m, -, s, -⟩ := o.move N K I g
  have _i := (valuation_evaluation_lemmas.probability_x (((o.f_is_additive N n K I).2 sum_is_type_fn).1 g) (s.trans (congrArg (move g) st))).1
  have c : ∀ p, map O.subtype (derivation_frame_existence.subst γ p) = derivation_frame_existence.subst g.val (map O.subtype p) := fun p => by rw [← hγ]; exact ((o.subst N O p).2.2.2.2.2.1 K O.subtype).1 γ
  refine valuation_evaluation_lemmas.from_avg (J := I.comap (map O.subtype)) γ e f hf (fun p => by rw [Ideal.mem_comap, Ideal.mem_comap, c, m]) (fun i l => ?_)
    (fun l u => (valuation_evaluation_lemmas.probability_x sum_is_type_fn st).2 l (by rwa [Ideal.mem_comap, map_X] at u)) φ x0 hx (h_sum_identity k φ _)
  have q := (m _).2 (h i l)
  have u : derivation_frame_existence.subst g.val (∑ j, C ((g⁻¹).val i j) * X j) = X i := by
    rw [show (∑ j, C ((g⁻¹).val i j) * X j : exponential_map_posdef N K) = derivation_frame_existence.subst (g⁻¹).val (X i) by rw [derivation_frame_existence.subst, aeval_X], (o.subst N K _).2.1, Units.inv_mul, (o.subst N K _).1]
  rw [derivation_frame_existence.subst, map_sub, map_mul, map_pow, show aeval _ (∑ j, C ((g⁻¹).val i j) * X j) = X i from u] at q
  rw [Ideal.mem_comap, map_sub, map_mul, map_pow, c, c, map_X, map_X]
  exact q
end ideal_saturation_main_theorems.F
