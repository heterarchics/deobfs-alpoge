import Proofs.etale_extension_existence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open Subring (inclusion closure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y y' : vec_2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : sq_matrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : transcendental_witness p} {H : frobenius_lift_framework.graded_structure s.N l}
variable {R Q : Type} [CommRing R] [CommRing Q] (δ : W.quaternion_structure v M R)
theorem iterated_power_tower_bounded_height_finiteness (r : W.valuation_subring_data_valuation_subring_equivalence v.V M δ.j (δ.S.map Ψ.toRingHom)) (fx : ∀ a ∈ W.S δ.j, Ψ a = a) {x₀ : R →+* v.V}
    (h : ∀ a : δ.S, W.set_indicator_representation y (Ψ a) (x₀ (δ.lam a))) : ∃ δ' : W.quaternion_structure v M R, δ.theta_function_properties_trace_identities_and_valuation_bounds δ' (.id R) ∧
      ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.set_indicator_representation y (Ψ a) (x (δ.lam a))) → δ'.shift_le_x x y := by
  have e : (δ.lam.comp (embed_single_slice δ.S Ψ.toRingHom).symm.toRingHom).comp (inclusion r.le) = δ.φ := RingHom.ext fun a =>
    congrArg δ.lam (Subtype.ext (Ψ.injective ((subring_equiv_map_symm_apply (f := Ψ.toRingHom) _).trans (fx a a.2).symm)))
  have q : ∀ (x : R →+* v.V) y, (∀ a : δ.S, W.set_indicator_representation y (Ψ a) (x (δ.lam a))) →
      W.triplet_structure y ((orbit_embedding v x).comp (δ.lam.comp (embed_single_slice δ.S Ψ.toRingHom).symm.toRingHom)) := fun x y h a => by
    rw [← subring_equiv_map_symm_apply a]; exact h _
  exact ⟨⟨δ.j, _, r, δ.distance_bound_for_approximants_probabilistic_independence_bounds, _, δ.g, e.symm ▸ δ.to_onnf_abbrev, e.symm ▸ δ.iso, x₀, y, q _ _ h⟩, ⟨rfl, rfl, fun a => DFunLike.congr_fun e a⟩, q⟩
theorem algebraic_from_algebra_map (μ : S →+* R) {b : S} {c : algebraic_closure_Q_in_C} (e : b.1 = algebraMap _ _ c) : IsAlgebraic ℤ (μ b) :=
  ((isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (e.symm ▸ ((isAlgebraic_algHom_iff (algebraMap algebraic_closure_Q_in_C ℂ).toIntAlgHom
    (algebraMap algebraic_closure_Q_in_C ℂ).injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (is_algebraic_over_q c))).algHom (algebraMap algebraic_closure_Q_in_C W.F).toIntAlgHom :
      IsAlgebraic ℤ b.1)).algHom μ.toIntAlgHom
theorem norm_monotone_divisibility {n : ℕ} {t : Fin n → R} (g : fast_growing_structure p t) : ¬ (p : R) ∣ 1 := fun h =>
  ((Ideal.Quotient.isDomain_iff_prime _).1 g.2.2).ne_top (Ideal.span_singleton_eq_top.2 (isUnit_of_dvd_one h))
variable (A : W.main_axioms_valuation_subring_equivalence H N)
include A
theorem ring_hom_agrees_on_algebraic_element {ε : S →+* ℂ} (h : W.triplet_structure y ε) {b : S} {c : algebraic_closure_Q_in_C} (e : b.1 = algebraMap _ _ c) : ε b = c := (h b).is_lift_unique (e ▸ A.equiv_algebraMap h.lift_zero_mem c)
variable (P : W.valuation_subring_properties N v) (main_result_wrapper_etale_ring_hom : valuation_extension_algebraic_uniqueness)
include P main_result_wrapper_etale_ring_hom
theorem sig (exists_compl_x : p_adic_completion_uniqueness) (x : R →+* v.V) : ∃ σ, direct_sum_decomposition v.V σ ∧ ∀ (b : δ.S) (c : algebraic_closure_Q_in_C), b.1 = algebraMap _ _ c → (x (δ.lam b) : ℂ) = σ c := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨⟨R', _, ι, cp⟩, q⟩ := exists_compl_x p _ R _ P.pr.1 δ.to_onnf_abbrev
  obtain ⟨x₁, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x₀ P.pr.2.2.1).exists
  obtain ⟨x₂, rfl⟩ := ((q R' ι cp).2.2.2.2.1 v.V x P.pr.2.2.1).exists
  obtain ⟨σ, c, e⟩ := (main_result_wrapper_etale_ring_hom p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.to_onnf_abbrev (x₁.comp ι)).2 R' ι x₁ x₂ cp
  exact ⟨σ, c, fun b c f => (e _ (algebraic_from_algebra_map (ι.comp δ.lam) f)).trans (congrArg σ (ring_hom_agrees_on_algebraic_element A h f))⟩
variable (pt : embedding_existence_property)
include pt
theorem up (η : R →+* Q) (g : fast_growing_structure p (η.comp δ.φ ∘ (W.P δ.j).t)) (r : Q) (n : ¬ (p : Q) ∣ r) :
    ∃ (x : Q →+* v.V) (y : _), δ.shift_le_x (x.comp η) y ∧ IsUnit (x r) ∧ ∀ a, IsAlgebraic ℚ (x a : ℂ) := by
  obtain ⟨x₀, y, h⟩ := δ.pt
  obtain ⟨x, a, b, c⟩ := (main_result_wrapper_etale_ring_hom p v.V _ R _ P.pr.1 v.lt P.pr.2.2.1 δ.to_onnf_abbrev x₀).1 Q η r g n
  obtain ⟨y, e⟩ := ((pt D C s K W l H N A δ.j).2.2 _ _ _ ((orbit_embedding v (x.comp η)).comp δ.lam) δ.left_right_mul).1 fun b c' f =>
    (congrArg Subtype.val (c _ (algebraic_from_algebra_map δ.lam f))).trans (ring_hom_agrees_on_algebraic_element A h f)
  exact ⟨x, y, e, a, b⟩
omit A P in
theorem perfect_closure_implies_specialized_data_property (exists_compl_x : p_adic_completion_uniqueness) : specialized_data_property := fun D C s K W l H N A p _ v P M R _ δ => by
  obtain ⟨x₀, y₀, h₀⟩ := δ.pt
  have L := δ.left_right_mul.cocycle_ray_open.1
  have q := pt D C s K W l H N A δ.j
  refine ⟨⟨⟨δ.j, _, valuation_datum_for_subring_Sj A P, ((Nat.Prime.coprime_iff_not_dvd P.pr.1).2 fun h => P.pr.2.1 (h.mul_right N)).symm, δ.φ, δ.g, δ.to_onnf_abbrev, δ.iso,
    x₀, y₀, h₀.lift_zmod_equidistribution_approximation δ.left_right_mul.le⟩, ⟨rfl, rfl, fun _ => rfl⟩, rfl, fun _ _ => Iff.rfl⟩, fun x => ?_, fun σ z z' u h k => ?_,
    fun Q _ η g r n => let ⟨x, y, a, b, _⟩ := up δ A P main_result_wrapper_etale_ring_hom pt η g r n; ⟨x, y, a, b⟩⟩
  · obtain ⟨σ, h, e⟩ := sig δ A P main_result_wrapper_etale_ring_hom exists_compl_x x
    obtain ⟨y', u, k, c⟩ := modular_triple_existence A (valuation_condition_from_valuation_data A P h) h₀.lift_zero_mem
    refine ⟨?_, fun y f => ⟨A.prod_pow_units (ε := x.comp δ.φ) f, ?_⟩⟩
    · rintro rfl
      exact (q.2.2 _ _ _ _ δ.left_right_mul).1 fun b c' f => (e b c' f).trans (((δ.left_right_mul.lift_commute_and_matrix_identity σ).2 (.inr h) b b.2 _ _ _ _ k c
        (f ▸ A.equiv_algebraMap h₀.lift_zero_mem c')).is_lift_unique (f ▸ A.equiv_algebraMap (C.wf _ _ _ _ k).2.1 c'))
    obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (valuation_condition_from_valuation_data A P h) k
    have r := mapped_structure_preservation A P δ.left_right_mul h k t
    have fx : ∀ a ∈ W.S δ.j, Ψ a = a := ring_hom_agreement_on_S_j A (valuation_condition_from_valuation_data A P h) t
    obtain ⟨y₁, g⟩ := (q.2.2 _ _ _ ((orbit_embedding v x).comp (δ.lam.comp (embed_single_slice δ.S Ψ.toRingHom).symm.toRingHom)) r).1 fun b c' f =>
      (e _ (e_is_idempotent σ.symm c') (Ψ.injective ((subring_equiv_map_symm_apply b).trans (f.trans (t.cs _ c' (σ.apply_symm_apply _).symm).symm)))).trans
        (σ.apply_symm_apply _)
    have g' : ∀ a : δ.S, W.set_indicator_representation y₁ (Ψ a) (x (δ.lam a)) := fun a => by
      have : W.set_indicator_representation y₁ (Ψ a) (x (δ.lam ((embed_single_slice δ.S Ψ.toRingHom).symm (embed_single_slice δ.S _ a)))) := g (embed_single_slice δ.S Ψ.toRingHom a)
      rwa [RingEquiv.symm_apply_apply] at this
    obtain ⟨γ, m, rfl⟩ := ((q.2.1 _).2 y y₁ f).1 fun a => fx a a.2 ▸ g' (inclusion δ.left_right_mul.le a)
    have g2 := fun a => (A.relation_equiv_under_gamma_action m f.lift_zero_mem).2 (g' a)
    obtain ⟨δ', a, b⟩ := iterated_power_tower_bounded_height_finiteness δ (Ψ := Ψ.trans (W.π (map_int_to_rat γ.1)).toRingEquiv) (by
      have := structure_preservation_under_pS A P r m
      rwa [pS, Subring.map_map] at this) (fun a n => (congrArg (W.π _) (fx a n)).trans (A.pi_fixes_S_j_elements m n)) g2
    exact ⟨δ', a, b x y g2⟩
  · obtain ⟨Ψ, t⟩ := A.act σ _ _ _ (valuation_condition_from_valuation_data A P h) k
    have c : ∀ (x x' : R →+* v.V) y y' w, δ.shift_le_x x y → (∀ r, (x' r : ℂ) = σ (x r)) → C.is_Galois_equivariant_pair σ y y' w → congruent_mod_n M (w M) (u M) →
        ∀ a : δ.S, W.set_indicator_representation y' (Ψ a) (x' (δ.lam a)) := fun x x' y y' w e f k c a =>
      (f _).symm ▸ (t.lv M L a).2 (δ.left_right_mul.cocycle_ray_open.2.1 a.2) _ _ _ _ k c (e a)
    obtain ⟨x, y, e, -, f⟩ := up δ A P main_result_wrapper_etale_ring_hom pt (.id R) δ.to_onnf_abbrev 1 (norm_monotone_divisibility δ.to_onnf_abbrev)
    obtain ⟨y', w, k', c'⟩ := C_relation_eval_divisibility k L.1 L.2 e.lift_zero_mem
    obtain ⟨δ', a, b⟩ := iterated_power_tower_bounded_height_finiteness δ (mapped_structure_preservation A P δ.left_right_mul h k t) (ring_hom_agreement_on_S_j A (valuation_condition_from_valuation_data A P h) t) (c x ((σ.toRingHom.comp (orbit_embedding v x)).codRestrict v.V
      fun r => (h _ (f r)).2 (x r).2) y y' w e (fun _ => rfl) k' c')
    exact ⟨δ', a, fun x x' y y' w e f k c' => b _ _ (c x x' y y' w e f k c')⟩
end almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
