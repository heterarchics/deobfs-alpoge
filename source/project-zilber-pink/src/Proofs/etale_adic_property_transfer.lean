import Proofs.pade_approx_presentation
import Proofs.adic_completeness_fixed_point
import Proofs.adic_completion_derivation_lift
import Proofs.prime_ideal_extension
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open filtration_structure_module_map_teichmuller_2 MvPowerSeries grid_pair
open Ideal (span)

section
variable {p m : ℕ} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
theorem grid_pair.p_lifts_to_ring (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (hS : p_adic_complete_regular p S) {η : R →+* S} (h : induces_etale_map_mod_p p η) : morphism_data_spectral_diophantine_framework p η := fun B _ => el p R S B η hp hS h

theorem grid_pair.swap_sum_components {P : Ideal A} (c : IsAdicComplete P A) : IsAdicComplete (P.comap (constantCoeff (σ := Fin m))) (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) := by
  have : P.comap (constantCoeff (σ := Fin m)) = P.map C ⊔ p_adic_quotient_completion.irrelevant_ideal (Fin m) A := le_antisymm (fun f hf => by
    obtain ⟨g, e, -⟩ := p_adic_quotient_completion.c_vertex_element f
    rw [e]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)) (Ideal.mem_sup_right (sum_mem fun i _ =>
      Ideal.mul_mem_right _ _ (p_adic_quotient_completion.col_elem_in_span i)))) (sup_le (Ideal.map_le_iff_le_comap.2 fun a h => by simpa using h)
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp)))
  rw [this]
  exact p_adic_quotient_completion.adic_complete_map_sup_monomial c

theorem grid_pair.lift_eta_factorization {U V : presentation_data_pade_approximation_main p A m} {π : U.S →+* V.S} (h : parabolic_automorphism_structure U V π) : induces_etale_map_mod_p p π := by
  obtain ⟨f, f1, f2⟩ := U.etale_and_subring
  obtain ⟨g, g1, g2⟩ := V.etale_and_subring
  refine ⟨Ideal.quotientMap _ π (span_p_comap_le π), etale_of_comp_right_factor f1 ?_, rfl⟩
  convert g1
  refine Ideal.Quotient.ringHom_ext ?_
  rw [RingHom.comp_assoc, f2, g2]
  exact MvPolynomial.ringHom_ext (fun w => by simp [show π (U.j w) = V.j w from DFunLike.congr_fun h.1 w]) fun i => by simp [h.2]

theorem growth_condition_siegel_parabolic_covering.lift_uniqueness_mod_p (h : growth_condition_siegel_parabolic_covering p A) (w : A) : ∃ a b, w = a ^ p + p * b := by
  have := Ideal.Quotient.nontrivial_iff.2 h.2.2.1.ne_top
  have := (Ideal.Quotient.mk (project_onto_lie_g p A)).domain_nontrivial
  obtain ⟨a, b, e⟩ := h.2.2.2 _ (Polynomial.monic_X_pow_sub_C w h.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C h.1.pos]; exact Nat.cast_pos.2 h.1.pos)
  refine ⟨a, -b, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at e
  linear_combination -e
end

theorem property_transfer_e1_to_pade_approximation_main_2 (el : formal_etale_algebraic_uniqueness) (e1 : p_henselian_ring_conditions) : p_henselian_separation_property := fun p W _ m U hW z hz => by
  have L := p_lifts_to_ring el hW.1 U.pad U.etale_and_subring
  refine ⟨?_, fun θ hθ r h hr => ?_⟩
  · have := unique_power_series_lift L hW.2.1.2 (Ideal.mem_span_singleton_self _) (grid_pair.swap_sum_components hW.2.1.2) z
    rwa [show z.comp U.j = RingHom.id W from hz] at this
  have := (e1 p W m U hW).1
  obtain ⟨s, a, b⟩ := unit_avoidance_subset L hz hθ.1 hθ.2.1 hθ.2.2 (fun f => (p_adic_quotient_completion.c_vertex_element f).imp fun _ => And.left) (fun B _ I c => p_adic_quotient_completion.flat_relation_exists c)
    (span {(p : U.S), h}) (Ideal.subset_span (.inl rfl)) r (by rwa [Ideal.map_span, Set.image_pair, map_natCast])
  exact ⟨s, a ▸ isUnit_one, b⟩

theorem property_from_el_implies (el : formal_etale_algebraic_uniqueness) : p_henselian_dual_basis := fun p W _ m U hW => by
  have L := p_lifts_to_ring el hW.1 U.pad U.etale_and_subring
  obtain ⟨θ, ⟨h1, h2, h3⟩, -⟩ := unique_power_series_lift L U.pad.2 (Ideal.mem_span_singleton_self _) (grid_pair.swap_sum_components U.pad.2) (RingHom.id _)
  obtain ⟨d, hd⟩ := existence_of_local_system θ h1 h2 h3
  refine ⟨fun V π => lift_eta_factorization, d, hd, fun T _ u δ c => error_bound_for_injective_evaluation L hd c (D := δ.toLinearMap.toAddMonoidHom.comp u.toAddMonoidHom)
    (fun a b => (congrArg δ (u.map_mul a b)).trans (δ.leibniz _ _)) (lift_uniqueness_mod_p hW.lift_uniqueness_mod_p c (u := u.comp U.j) δ), fun τ hτ =>
    ⟨_, etale_of_quotient_map _ MvPolynomial.C hW.2.2.1 ?_ ?_ fun B _ I => twisted_discriminant L hd hτ I, rfl⟩⟩
  · exact RingHom.finiteType_algebraMap.2 inferInstance
  obtain ⟨f, f1, f2⟩ := U.etale_and_subring
  have : ((f.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C).FiniteType :=
    ((RingHom.FiniteType.of_finitePresentation f1.2).comp (.of_surjective _ Ideal.Quotient.mk_surjective)).comp
      (RingHom.finiteType_algebraMap.2 inferInstance)
  convert this using 1
  rw [f2]
  ext w
  simp

theorem shift_odd_indexed_linear_map (el : formal_etale_algebraic_uniqueness) (e1 : p_henselian_ring_conditions) : p_henselian_extension_completeness := fun p W _ m U hW => by
  have ms : ∀ {A : Type} [CommRing A] {a : A}, a ∈ project_onto_lie_g p A ↔ (p : A) ∣ a := Ideal.mem_span_singleton
  refine ⟨fun 𝒪 h i => ?_, fun V π hπ => ?_⟩
  · induction i with
    | zero => simp
    | succ i ih =>
      intro f hf
      obtain ⟨f, rfl⟩ := h f fun z a b => (dvd_pow_self _ i.succ_ne_zero).trans (hf z a b)
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih f fun z a b => ?_)
      obtain ⟨c, e⟩ := hf z a b
      rw [map_mul, map_natCast, pow_succ', mul_assoc] at e
      exact ⟨c, hW.2.1.1.1 e⟩
  have L := p_lifts_to_ring el hW.1 V.pad (lift_eta_factorization hπ)
  obtain ⟨f, hf, e⟩ := lift_eta_factorization hπ
  have sc : ∀ z : V.S →+* W, z.comp π ∈ U.poly_degree_bound_structure ↔ z ∈ V.poly_degree_bound_structure := fun z => by
    show (z.comp π).comp U.j = _ ↔ z.comp V.j = _
    rw [RingHom.comp_assoc, hπ.1]
  have key : ∀ b, ¬ (p : V.S) ∣ b → ∃ a, ¬ (p : U.S) ∣ a ∧ ∀ z ∈ U.poly_degree_bound_structure, ¬ (p : W) ∣ z a →
      ∃ z' : V.S →+* W, z'.comp π = z ∧ ¬ (p : W) ∣ z' b := fun b hb => by
    obtain ⟨a, a1, a2⟩ := W_property_under_hypotheses hf e (b := b) fun h => hb (ms.1 ((e1 p W m V hW).2.1 h))
    refine ⟨a, mt ms.2 a1, fun z hz h => ?_⟩
    have z_mul_J_mem_adjoin : ∀ w, z (U.j w) = w := DFunLike.congr_fun hz
    have := hW.2.2.1
    obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := a2 _ (Ideal.comap_isMaximal_of_surjective z (K := project_onto_lie_g p W) fun w => ⟨_, z_mul_J_mem_adjoin w⟩) (span_p_comap_le z) (mt ms.1 h)
    obtain ⟨y, hy, rfl⟩ := (e1 p W m V hW).2.2.1 Q q_bracket_bound
    obtain ⟨y', one_le_y_x, y2⟩ := L.existence_of_theta hW.2.1.2 (Ideal.mem_span_singleton_self _) z y fun r => by
      have : y (π (r - U.j (z r))) ∈ project_onto_lie_g p W := ev_negation_identity.ge (Ideal.mem_comap.2 (by rw [map_sub, z_mul_J_mem_adjoin, sub_self]; exact zero_mem _))
      rwa [map_sub, map_sub, show y (π (U.j (z r))) = z r from DFunLike.congr_fun ((sc y).2 hy) (z r)] at this
    exact ⟨y', y2, fun h => pm_identity (Ideal.mem_comap.2 (by simpa using sub_mem (ms.2 h) (one_le_y_x b)))⟩
  have G : ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ project_onto_lie_g p V.S ≤ Q' ∧ Q'.comap π = P := fun P Q hP hQ l h => h_mu_property hf e hP hQ
    ((Ideal.span_singleton_le_iff_mem _).2 l) ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast π p ▸ Ideal.mem_comap.1 (h l))) h
  refine ⟨fun 𝒪 h b hb => by_contra fun c => ?_, fun 𝒪 hV h b hb => ?_, fun hU hV => ?_, fun P Q hP hQ l h =>
    (G P Q hP hQ l h).imp fun _ k => ⟨k.1, k.2.1, k.2.2.2⟩⟩
  · obtain ⟨a, a1, a2⟩ := key b c
    refine a1 (h a fun z integer_matrix_one total_scale => by_contra fun k => ?_)
    obtain ⟨y, rfl, y2⟩ := a2 z integer_matrix_one k
    exact y2 (hb y ((sc y).1 integer_matrix_one) total_scale)
  · refine ms.1 (grid_pair.affine_set hf e hV (K := span {(p : V.S), b}) (Ideal.span_mono (Set.singleton_subset_iff.2 (.inl rfl)))
      (fun a ha => ms.2 (h a ?_)) (Ideal.subset_span (.inr rfl)))
    rintro _ integer_matrix_one ⟨z, total_scale, rfl⟩
    obtain ⟨u, v, k⟩ := Ideal.mem_span_pair.1 (Ideal.mem_comap.1 ha)
    show _ ∣ z (π a)
    rw [← k, map_add, map_mul, map_mul, map_natCast]
    exact dvd_add (dvd_mul_left _ _) ((hb z ((sc z).1 integer_matrix_one) total_scale).mul_left _)
  have n1 : ¬ (p : V.S) ∣ 1 := fun h => one_ne_zero (krull_intersection_zero V.pad.2.toIsHausdorff fun n => one_pow (M := V.S) n ▸ pow_dvd_pow_of_dvd h n)
  obtain ⟨a, a1, a2⟩ := key 1 n1
  refine ⟨fun x hx => ?_, a, a1, fun z hz h => (a2 z hz fun k => hW.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (ms.2 k) h)).imp
    fun _ => And.left⟩
  obtain ⟨M, m1, double_poly_map⟩ := Ideal.exists_le_maximal (project_onto_lie_g p V.S) ((Ideal.ne_top_iff_one _).2 (mt ms.1 n1))
  obtain ⟨Q, -, -, q_bracket_bound, pm_identity⟩ := G _ M hU m1.isPrime (Ideal.mem_span_singleton_self _) ((span_p_comap_le π).trans (Ideal.comap_mono double_poly_map))
  exact ms.1 (pm_identity.le (q_bracket_bound (ms.2 hx)))
end almost_complex_lattice_automorphic.pade_approximation_main
