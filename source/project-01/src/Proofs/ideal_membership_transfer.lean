import Proofs.diophantine_implication_chains
set_option autoImplicit false

namespace ideal_saturation_main_theorems.D
open MvPolynomial IsLocalRing
theorem non_splitting_chain.on {N : ℕ} {A B k : Type} [CommRing A] [CommRing B] [Field k] (ψ : A →+* B) (J : Ideal (exponential_map_posdef N A)) (φ : B →+* k) (x : Fin N → k) : is_pull_family (J.map (map ψ)) φ x ↔ is_pull_family J (φ.comp ψ) x :=
  and_congr_right fun _ => (Ideal.map_le_iff_le_comap (f := map ψ) (I := J) (K := RingHom.ker (eval₂Hom φ x))).trans (forall₂_congr fun f _ => Eq.congr_left (eval₂_map ψ x φ f))
theorem seven_hypothesis_implication_chain_main_implication_chain_4 : base_hypotheses_bundle → homogeneous_span_and_approximation → span_implies_generating_set_property → ideal_generation_from_finite_set_main_implication_chain_4_2 → radical_ideal_recovery → existence_of_bezout_certificate → uniform_degree_bound_existence := by
  rintro o coeff_map_sum ⟨c, -, hc⟩ fourier_coefficient cut ge N d
  replace hc := hc (N + d)
  generalize c (N + d) = D at hc
  have lifted_derivation : d ≤ D := (Nat.le_add_left d N).trans hc.1
  refine ⟨D, fun n a b K _ _ I m => ⟨((o.f_is_additive N n K I).1 d a b m).2.2 _ lifted_derivation, fun O ⟨g, sum_is_type_fn⟩ => ⟨g, ?_⟩⟩⟩
  have m' : entropy_axioms_full n d a b (move g I) := (o.gl_action_preserves_val N n a b K I g).2 d m
  obtain ⟨G, e⟩ := (coeff_map_sum N D K O (move g I)).1
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ (move g I).comap (map O.subtype) ∧ f.IsHomogeneous D} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  obtain ⟨rk, on⟩ := hc.2 N n d a b K O _ le_rfl m' sum_is_type_fn _ G e
  obtain ⟨box_power, -, box_scalar_multiple, -⟩ := (o.gen N O _ G).2.2.2 _ (residue O)
  have st := cut N n d a b K O _ m' sum_is_type_fn _ D G g1 (fourier_coefficient N n _ _ _ (span_2 (residue O) G) (((o.f_is_additive N n O _).2 sum_is_type_fn).2.1 _ (residue O)) (fun j => Ideal.mem_map_of_mem _ (g1 j).1) ((box_scalar_multiple _).1 rk)
    fun k _ φ x h => (non_splitting_chain.on _ _ φ x).2 (on k φ x ((non_splitting_chain.on _ _ φ x).1 (box_power ▸ h)))).2
  refine ⟨fun f => ?_, sum_is_type_fn.integral, ge N n D a b K O _ (((o.f_is_additive N n K _).1 d a b m').2.2 _ lifted_derivation) sum_is_type_fn _ G (fun j => (g1 j).2) rk st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm
end ideal_saturation_main_theorems.D
