import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.vanishing_ideal_lifting
import Proofs.vanishing_morphism_equivariant_bijection
import Proofs.weighted_homogeneous_eval
import Proofs.automorphy_lattice_sigma_equiv
import Proofs.proportionality_surjectivity_factorization
import Proofs.ring_aut_equiv_embeddings

set_option linter.unusedSectionVars false
namespace lattice_reindexing_linear_maps.torsion_character_quotient_representation

open MvPolynomial galois_stabilizer_arithmetic axiom_bundle vanishing_ideal_cone_geometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : field_structure_def}

theorem quotient_endomorphism_existence (h : complex_analytic_structure e Λ f) {g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, sigma_equiv_mod_lattice f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', sigma_equiv_mod_lattice f σ z w ∧ sigma_equiv_mod_lattice f σ z' w' ∧ sigma_equiv_mod_lattice f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, ring_aut_compatibility f σ φ := by
  have ex : ∀ z, ∃ w, sigma_equiv_mod_lattice f σ z w := fun z => h.implies_alg_closed (fun n => sigma_equiv_scalar_nonzero h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have conjugate_clm : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.generic_fiber (polynomial_evaluation_scaling.matrix_content (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← conjugate_clm, hc, eval_homogeneous_scaling_vanishing_ideal_cone_geometry_2 e hp, k, mul_zero, map_zero])
      rw [conjugate_clm, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, sigma_equiv_mod_lattice f σ (z 0) (w 0) → sigma_equiv_mod_lattice f σ (z 1) (w 1) →
      sigma_equiv_mod_lattice (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine sigma_equiv_induced_homomorphism h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, ratio_le_sum_cross⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := linear_map_preserves_relation_vanishing_ideal_cone_geometry (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (sigma_equiv_lattice_coset h ratio_le_sum_cross).2
    ((sigma_equiv_lattice_coset (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) ratio_le_sum_cross b)).1 k 0 trivial)

theorem universal_quotient_representation (h : complex_analytic_structure e Λ f) {Q : Type} [AddCommGroup Q] {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (mvpoly_eq_sum_monomials_from_support : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : stabilizer_of_intermediate_field K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : stabilizer_of_intermediate_field K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      sigma_equiv_mod_lattice f σ (r a) (r a')) :
    ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (c u : _) (π : Q ⧸ L →+ main_structure_unitary_approximation_setup A), surjective_lattice_quotient_structure e A c Λ f u ∧
      (∀ a : Q, valuation_ring_structure.map A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.existence_with_galois_condition K fun σ s => by
    obtain ⟨g₀, h₀⟩ := ring_automorphism_lifting.ring_aut_equiv_embeddings e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : stabilizer_of_intermediate_field K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine quotient_endomorphism_existence h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := mvpoly_eq_sum_monomials_from_support z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := mvpoly_eq_sum_monomials_from_support w n n0 m
      obtain ⟨b', rfl⟩ := mvpoly_eq_sum_monomials_from_support w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.holds_commutation_under_algebra_map (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ main_structure_unitary_approximation_setup A := .mk' j fun a b => map_injective_on_points A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have ring_int_embedding : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (map_injective_on_points A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (ring_int_embedding a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y => map_injective_on_points A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((ring_int_embedding a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (valuation_ring_structure.map A e rfl P)
    obtain ⟨a, rfl⟩ := mvpoly_eq_sum_monomials_from_support z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, map_injective_on_points A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := ring_automorphism_lifting.extend_algebra_map e g.1
    rw [← q]
    exact (hj a').trans ((k.implies_4 s (hj a) _).2 (co g σ s a a' q.symm)).symm

end lattice_reindexing_linear_maps.torsion_character_quotient_representation
