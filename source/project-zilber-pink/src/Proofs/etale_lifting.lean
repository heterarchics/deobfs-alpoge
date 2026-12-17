import Proofs.pade_approx_presentation
import Proofs.etale_ring_transfer
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.slice_height_bound
open filtration_structure_module_map_teichmuller_2
open Ideal.Quotient (mk mk_surjective)

variable {p : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
theorem p_lifts_to_ring (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (h : p_adic_complete_regular p S) {η : R →+* S} (e : induces_etale_map_mod_p p η) : morphism_data_spectral_diophantine_framework p η :=
  formal_etale_from_quotient_case fun B _ c => el p R S B η hp h e _ c (Ideal.mem_span_singleton_self _)

theorem lift_eta_factorization {η : R →+* S} {q : S →+* K} (s : Function.Surjective q) (k : RingHom.ker q = project_onto_lie_g p S) {f : R ⧸ project_onto_lie_g p R →+* K} (e : f.Etale)
    (c : q.comp η = f.comp (mk _)) : induces_etale_map_mod_p p η :=
  etale_transfer_across_quotients mk_surjective mk_surjective rfl s mk_surjective (k.trans Ideal.mk_ker.symm) ⟨f, e, c.symm⟩

theorem up (el : formal_etale_algebraic_uniqueness) (ex : etale_mod_p_lifting) (hp : p.Prime) (h : p_adic_complete_regular p R) {φ : R →+* R} (l : Lift p φ) {f : R ⧸ project_onto_lie_g p R →+* K} (e : f.Etale) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : R →+* T) (q : T →+* K), compatible_lift_data p φ ψ i ∧ Function.Surjective q ∧
      RingHom.ker q = project_onto_lie_g p T ∧ q.comp i = f.comp (mk _) := by
  obtain ⟨T, _, i, q, pa, s, k, c⟩ := ex p R K f h.1 e
  obtain ⟨ψ, a, b⟩ := min_gap_nnreal hp (p_lifts_to_ring el hp pa (lift_eta_factorization s k e c)) s k pa.2 l
  exact ⟨T, _, ψ, i, q, ⟨pa, k ▸ RingHom.ker_isMaximal_of_surjective q s, a, b, lift_eta_factorization s k e c⟩, s, k, c⟩

theorem div_p_in_V (el : formal_etale_algebraic_uniqueness) (ex : etale_mod_p_lifting) : valuation_power_of_prime := by
  refine ⟨fun p R S O _ _ _ η hp pa etale_and_subring φ x Q o hq h => ?_, fun p O S _ _ φ ψ i u hp o a h => ?_⟩
  · have := o.2.1
    let := Ideal.Quotient.field (project_onto_lie_g p O)
    obtain ⟨f, e, c⟩ := id etale_and_subring
    have scalar_coefficient_map : RingHom.ker ((mk (project_onto_lie_g p O)).comp x) = (project_onto_lie_g p O).comap x := by rw [← RingHom.comap_ker, Ideal.mk_ker]
    obtain ⟨K, _, i₀, y₀, e₀, c₀, rfl⟩ := etale_lift_with_ideal_constraints e c ((mk (project_onto_lie_g p O)).comp x) Q (h.trans scalar_coefficient_map.symm) (fun _ u => scalar_coefficient_map.ge (pair_preserved_under_map x u))
      ((Ideal.span_singleton_le_iff_mem _).2 (by
        rw [← map_natCast η]; exact h.ge (pair_preserved_under_map x (Ideal.mem_span_singleton_self _))))
    obtain ⟨T, _, ψ, i, q, u, s, k, d⟩ := up el ex hp o.1 o.2.2.1 e₀
    obtain ⟨y, ⟨rfl, y2⟩, -⟩ := p_lifts_to_ring el hp pa etale_and_subring q s k u.1.2 (i.comp x) y₀ (by rw [c₀, ← RingHom.comp_assoc, ← d]; rfl)
    exact ⟨T, _, ψ, i, y, u, y2, by rw [← k, RingHom.comap_ker]⟩
  have := o.2.1
  have := a.2.1
  let := Ideal.Quotient.field (project_onto_lie_g p O)
  let := Ideal.Quotient.field (project_onto_lie_g p S)
  refine hensel_lemma_style i o.1.2.toIsPrecomplete (by rw [map_natCast]; exact a.1.2.toIsHausdorff) {u | ∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T),
    compatible_lift_data p ψ χ γ → compatible_lift_data p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u} (fun ⟨u, h⟩ => ?_) ⟨u, h⟩
  obtain ⟨f, e, c⟩ := a.2.2.2.2
  have l := p_lifts_to_ring el hp a.1 a.2.2.2.2
  obtain ⟨b, hb⟩ : mk _ u ∈ f.range := by
    by_contra n
    obtain ⟨K, _, i₀, y₀, e₁, e₂, c₀, ne⟩ := iterate_R_ge_two e n
    obtain ⟨T, _, χ, γ, q, v, s, k, d⟩ := up el ex hp a.1 a.2.2.1 e₁
    obtain ⟨γ', ⟨g1, g2⟩, -⟩ := l q s k v.1.2 (γ.comp i) (y₀.comp (mk _)) (by
      rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, c₀, RingHom.comp_assoc, c, ← RingHom.comp_assoc, ← d]; rfl)
    have w : (χ.comp γ').comp i = (γ'.comp ψ).comp i := by
      rw [RingHom.comp_assoc, g2, ← RingHom.comp_assoc, v.2.2.2.1, RingHom.comp_assoc, RingHom.comp_assoc, a.2.2.2.1,
        ← RingHom.comp_assoc, ← RingHom.comp_assoc, g2]
    exact ne ((RingHom.congr_fun d u).symm.trans ((congrArg q (h T χ γ γ' v
      ⟨v.1, v.2.1, v.2.2.1, mapped_G_satisfies_condition l v.1.2 a.2.2.1 v.2.2.1 w, lift_eta_factorization s k e₂ g1⟩ g2.symm)).trans (RingHom.congr_fun g1 u)))
  obtain ⟨b, rfl⟩ := mk_surjective b
  obtain ⟨v, boolean_component_weight⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (hb.symm.trans (RingHom.congr_fun c b)))
  refine ⟨b, ⟨v, fun T _ χ γ γ' g g' t => g.1.1.left ?_⟩, by rw [map_natCast]; exact eq_add_of_sub_eq' boolean_component_weight⟩
  have t1 := congrArg γ boolean_component_weight
  have t2 := congrArg γ' boolean_component_weight
  have sum_bounded_by_next_growth : γ (i b) = γ' (i b) := RingHom.congr_fun t b
  simp only [map_sub, map_mul, map_natCast] at t1 t2
  change (p : T) * _ = p * _
  rw [← t1, ← t2, sum_bounded_by_next_growth, h T χ γ γ' g g' t]

end almost_complex_lattice_automorphic.pade_approximation_main.slice_height_bound
