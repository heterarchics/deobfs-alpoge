import Proofs.bounded_degree_composition
import Proofs.dvr_transcendence_basis
import Proofs.transcendence_basis_fg_2
import Proofs.finite_rank_valuation
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.span_power_intermediate_field
open GT derivation_approximation_framework.span_power_intermediate_field
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval eval)

theorem nondegenerate_locus (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (full_closure_structure_instance : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) (rel : transcendence_main_conjectures.poly_property_implication) (valuation_derivation_vanishing : transcendence_main_conjectures.bounded_degree_vanishing_implies_membership) (commutator_span : transcendence_main_conjectures.hilbert_irreducibility_degree_bound_transcendence_main_conjectures) : derivation_frame_existence.primcodable_structure.prime_ideal_containment_set fun σ C => σ ≤ C ∧ derivation_approximation_framework.for_alg_closed_char_zero fun k _ =>
    ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), derivation_approximation_framework.field_data.main_sieve_estimate σ X →
      (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → bounded_by_iterate_transcendence_lift_instances σ k W → Nonempty (W →ₐ[k] L) →
      ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
        (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b := by
  obtain ⟨r, cr, hr⟩ := rel
  obtain ⟨u, curry_pair, hu⟩ := valuation_derivation_vanishing
  have ci : Computable fun σ : ℕ => σ := Computable.id
  have cn : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  obtain ⟨ω, h_omega_3, hω⟩ : ∃ ω : ℕ → ℕ, Computable ω ∧ ∀ σ, (σ + 2) * (σ + 1) ^ 2 ≤ ω σ :=
    ⟨_, ((full_closure_structure_instance _ _).2 ((full_closure_structure_instance _ _).2 ci (cn 2)).1 ((full_closure_structure_instance _ _).2 ((full_closure_structure_instance _ _).2 ci (cn 1)).1 (cn 2)).2.2.1).2.1, fun _ => le_rfl⟩
  obtain ⟨c, cc, hc⟩ : ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, c σ = u (σ + ω σ + r σ) :=
    ⟨_, curry_pair.comp ((full_closure_structure_instance _ _).2 ((full_closure_structure_instance _ _).2 ci h_omega_3).1 cr).1, fun _ => rfl⟩
  obtain ⟨C, constant_map_preserves_degree_bound, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, σ ≤ C σ ∧ c σ ≤ C σ ∧ (c σ + 1) ^ σ ≤ C σ :=
    ⟨_, ((full_closure_structure_instance _ _).2 ((full_closure_structure_instance _ _).2 ci cc).1 ((full_closure_structure_instance _ _).2 ((full_closure_structure_instance _ _).2 cc (cn 1)).1 ci).2.2.1).1, fun _ =>
      ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), Nat.le_add_left _ _⟩⟩
  refine ⟨C, constant_map_preserves_degree_bound, fun σ => ⟨(hC σ).1, ?_⟩⟩
  rintro k _ _ _ L W _ _ _ _ N hN X ξ cut gp prod_type_decidable ⟨n, z, D, m, g, tb, half_rank, m0, h_sigma_in_tepq, g_at_base, r1, r2⟩ ⟨j₀⟩
  have hu' := hu (σ + ω σ + r σ) N (by omega) (ω σ) (by omega)
  rw [← hc] at hu'
  obtain ⟨a, a1, a2⟩ : ∃ a : Fin σ → MvPolynomial (Fin N) k, (∀ i, (a i).totalDegree ≤ σ) ∧ ∀ i, ∃ l, a l = MvPolynomial.X i :=
    ⟨fun i => if h : i.1 < N then MvPolynomial.X ⟨i, h⟩ else 0, fun i => by
      beta_reduce
      split_ifs
      · rw [MvPolynomial.totalDegree_X]; exact i.pos
      · simp, fun i => ⟨⟨i, i.2.trans_le hN⟩, dite_eq_left i.2⟩⟩
  have range_x_subset_elim_x_y := hr σ k N hN X L ξ a 1 cut gp a1 (by simp)
  have sl : derivation_approximation_framework.card_product_bound_T k ξ ≤ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ (1 : MvPolynomial (Fin N) k)) :=
    Submodule.span_mono (range_subset_iff.2 fun i => by
      obtain ⟨l, hl⟩ := a2 i
      exact ⟨l, by simp [hl]⟩)
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ derivation_approximation_framework.field_extension_finitely_generated k W) ∧ ∃ d ≠ (0 : L), ∀ g ∈ derivation_approximation_framework.quadratic_fourier_condition D (ω σ),
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ c σ ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, G_composition, pointwise_subset_of_family_eq, phi_is_nonzero, h⟩ := pull main_result_6_2 (fun O o => derivation_approximation_framework.wronskian_resultant_transcendence_invariance.valuation_ring_comap_dichotomy O o _) ξ prod_type_decidable tb half_rank
    have cd : Fintype.card ι ≤ N := by
      choose f hf using fun s => pointwise_subset_of_family_eq (Set.mem_range_self s)
      have := Fintype.card_le_of_injective f fun a b h => G_composition.tb.1.injective (by rw [← hf, ← hf, h])
      rwa [Fintype.card_fin] at this
    obtain ⟨d, d0, hd⟩ := hu' k L G_composition.fg ι y E G_composition ξ pointwise_subset_of_family_eq prod_type_decidable fun θ hθ => opt G_composition.tb θ fun s e nonarchimedean_valuation_sum_bound => by
      have ce := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_option] at ce
      obtain ⟨A, index_three, box_power, box_scalar_multiple⟩ := range_x_subset_elim_x_y s (by rw [Fintype.card_fin]; omega) _ (fun i => sl (by
        show Option.elim (e i) θ y ∈ _
        rcases e i with _ | s
        · exact hθ
        · exact Submodule.subset_span (pointwise_subset_of_family_eq ⟨s, rfl⟩))) nonarchimedean_valuation_sum_bound
      exact ⟨A, index_three, box_power.trans (Nat.le_add_left _ _), box_scalar_multiple⟩
    refine ⟨⟨nN, transcendence_basis_implies_finite_gen (K := L) tb (derivation_approximation_framework.wronskian_resultant_transcendence_invariance.finite_place_existence_bound (finite_gen_transitive _ G_composition.fg))⟩, d * φ ^ ω σ, mul_ne_zero d0 (pow_ne_zero _ phi_is_nonzero), fun g hg => ?_⟩
    obtain ⟨P, p, q⟩ := span_power_is_aeval_image ξ _ _ (hd _ (h _ g (algebraic_elements_are_base (derivation_approximation_framework.pred_intersection_iff.1 hg))))
    exact ⟨P, p, q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, d₀, d0, h0⟩ := key j₀
  have G_composition : derivation_approximation_framework.tangent_space_structure z D := ⟨fg, tb, fun a b => congrFun (congrFun half_rank a) b⟩
  have gen := commutator_span k W fg (Fin n) z D G_composition holds_commutation_under_algebra_map m m0 ⟨Fin n, inferInstance, _, z, D, G_composition, g, g_at_base, valuation_product_inverse_transfer r1 r2⟩ (ω σ) (by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)).trans (hω σ))
  obtain ⟨f1, f2⟩ := finite_rank_bound_from_polynomial_evaluation _ j₀ d0 h0
  obtain ⟨s, g₀, hs, hg, iterated_power_tower_bounded_height_finiteness⟩ := logHeight_sum_bound (derivation_approximation_framework.quadratic_fourier_condition D (ω σ)) (f2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hN).trans (hC σ).2.2)) gen
  refine ⟨_, iterated_power_tower_bounded_height_finiteness, fun j => ?_⟩
  obtain ⟨-, d, d1, h⟩ := key j
  choose P p1 p2 using h
  refine ⟨fun i => P _ (hs i), P _ hg, fun i => (p1 _ _).trans (hC σ).2.1, (p1 _ _).trans (hC σ).2.1, fun i => ?_⟩
  beta_reduce
  rw [p2, p2, mul_div_mul_left _ _ d1, map_div₀]

theorem main_transfer_theorem_bounded_covering (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (full_closure_structure_instance : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) (rel : transcendence_main_conjectures.poly_property_implication) (valuation_derivation_vanishing : transcendence_main_conjectures.bounded_degree_vanishing_implies_membership) (commutator_span : transcendence_main_conjectures.hilbert_irreducibility_degree_bound_transcendence_main_conjectures) : transcendence_main_conjectures.bounded_covering_property_transcendence_main_conjectures := by
  obtain ⟨C, constant_map_preserves_degree_bound, h⟩ := nondegenerate_locus main_result_6_2 full_closure_structure_instance rel valuation_derivation_vanishing commutator_span
  refine ⟨C, constant_map_preserves_degree_bound, fun σ => ?_⟩
  rintro k _ _ _ N hN X cut ⟨L, _, _, ξ, W, gp, le, ne, lv⟩
  obtain ⟨K, index_map_x, prod_type_decidable, ev⟩ := eval_state_grade (k := k) ξ
  have le' : W ≤ K := le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    rw [← MvPolynomial.aeval_X (R := k) ξ i, ← ev]
    exact Subtype.property _))
  have w_ij_in_sphere_radius_two : ∀ P, aeval index_map_x P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨w, iterated_power_tower_bounded_height_finiteness, hw⟩ := (h σ).2 k K W N hN X index_map_x cut w_ij_in_sphere_radius_two prod_type_decidable lv ⟨IntermediateField.inclusion le'⟩
  obtain ⟨a, b, a1, box_power, e⟩ := hw (IntermediateField.inclusion le')
  obtain ⟨n, z, D, m, g, tb, half_rank, m0, h_sigma_in_tepq, r⟩ := lv
  refine ⟨L, _, _, ξ, a, b, W, gp, a1, box_power, ?_, ne, n, z, D, m, g, tb, half_rank, m0, h_sigma_in_tepq.trans (h σ).1, r⟩
  have q := congrArg IntermediateField.lift iterated_power_tower_bounded_height_finiteness
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp] at q
  refine q.symm.trans (congrArg (fun x => adjoin k (range x)) (funext fun i => ?_))
  rw [← ev, ← ev]
  exact congrArg Subtype.val (e i)
end transcendence_main_conjectures.span_power_intermediate_field
