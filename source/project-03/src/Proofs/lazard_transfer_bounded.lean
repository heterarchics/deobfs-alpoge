module
public import Proofs.iterate_size_bounds
public import Proofs.monic_weierstrass_division
public import Proofs.fiber_local_to_global_lift
import all Proofs.lattice_map_fundamentals

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem lazard_map_commutes {R S κ : Type} [CommRing R] [CommRing S] [Fintype κ] {N n m : ℕ}
    {L : hilbert_iancu_data κ R} (hm : 0 < m) (gamma_reduced_eq : L.G.Monic) (h_cont_on_comp : coeff_one_and_degree_le m L.π) (t : hilbert_iancu_auxiliary_data κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.pair_data_map f).τ γ * (L.pair_data_map f).D ^ (∑ c, (L.pair_data_map f).wt c * γ c) ∧
    ((iterated_coeff_sum n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (iterated_coeff_sum n m (L.pair_data_map f).G (L.pair_data_map f).π (∏ c, (L.pair_data_map f).num c ^ (γ c : ℕ))).comp
        (C (L.pair_data_map f).ρ * X + C (L.pair_data_map f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, hilbert_iancu_auxiliary_data.pair_data_map, hilbert_iancu_data.pair_data_map], ?_⟩
  have hP : (∏ c, (L.pair_data_map f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, hilbert_iancu_data.pair_data_map]
  rw [hP, show (L.pair_data_map f).G = L.G.map (mapRingHom f) from rfl, show (L.pair_data_map f).π = L.π.map f from rfl,
    iterated_coeff_sum_commutes_with_ring_hom f hm gamma_reduced_eq h_cont_on_comp, Polynomial.map_comp]
  simp [hilbert_iancu_data.pair_data_map]


variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : subadditive_monotone_functional R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
include hG

theorem kernel_vanishing_condition.lazard_transfer_bounded (h : kernel_vanishing_condition ν (G^[i + 50] b) π ρ) {κ : Type} [Fintype κ] {N n m : ℕ}
    (hκ : Nat.card κ ≤ G^[i] b) (hN : N ≤ G^[i] b) (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hm₀ : 0 < m)
    {L : hilbert_iancu_data κ R} (hL : L.model_bounded ν (G^[i] b)) (gamma_reduced_eq : L.G.Monic) (h_cont_on_comp : coeff_one_and_degree_le m L.π)
    {t : hilbert_iancu_auxiliary_data κ N R} (ht : t.model_bounded ν (G^[i] b)) (H : (t.pair_data_map ρ).triple_lattice_condition (L.pair_data_map ρ) n m) :
    (t.pair_data_map π).triple_lattice_condition (L.pair_data_map π) n m := by
  have hnm : n * m ≤ G^[i + 1] b := hG.dual_scalar_mul_le hn hm
  have hcp : ν.poly_height_instance.size L.derivative_poly ≤ G^[i + 2] b := hL.size_bound_shifted_element hG
  have hcard : (Finset.univ : Finset κ).card ≤ G^[i] b := hG.fintype_card_le_iterated_growth hκ
  refine ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · exact ((h.val_tendsto_inf hG (i := i + 3) (by omega)).poly_height_instance hG (i := i + 2)).degree_le_bounded_by_family hG (ht.eqn c) (H.monic c)
  · have hE : ν.half_module.size (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.derivative_poly) *
        L.num c ^ j * C (L.D.comp L.derivative_poly) ^ (L.wt c * (n * m - j))) ≤ G^[i + 10] b := by
      refine ν.half_module.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG (i := i + 9) (hG.range_card_le_iterated_growth (hG.up (hG.iterate_succ_strict_growth hnm) (by omega))) fun j hj => ?_
      have hj : j ≤ G^[i + 1] b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hnm
      have h1 : ν.half_module.size (C (((t.χ c).coeff j).comp L.derivative_poly)) ≤ G^[i + 6] b :=
        ν.poly_height_instance.constant_poly_size_bound hG (ν.comp_size_bound hG (hG.up (ν.poly_height_instance.coeff_bound_via_house hG (ht.eqn c) j) (by omega)) hcp)
      have h2 : ν.half_module.size (L.num c ^ j) ≤ G^[i + 2] b := ν.half_module.two_pow_q_le_C hG (hG.up (hL.num c) (by omega)) hj
      have h3 : ν.half_module.size (C (L.D.comp L.derivative_poly)) ≤ G^[i + 6] b :=
        ν.poly_height_instance.constant_poly_size_bound hG (ν.comp_size_bound hG (hG.up hL.denom (by omega)) hcp)
      have hw : L.wt c * (n * m - j) ≤ G^[i + 6] b :=
        hG.up (hG.dual_scalar_mul_le (hG.up (hL.weight c) (by omega)) (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hnm)) (by omega)
      have h4 := ν.half_module.two_pow_q_le_C hG h3 hw
      have h5 := ν.half_module.dual_scalar_mul_le hG (i := i + 7) (hG.up h1 (by omega)) (hG.up h2 (by omega))
      exact ν.half_module.dual_scalar_mul_le hG (i := i + 8) (hG.up h5 (by omega)) (hG.up h4 (by omega))
    have hd := H.eqn c
    rw [← lattice_sum_expression_map] at hd
    rw [← lattice_sum_expression_map]
    exact (h.val_tendsto_inf hG (i := i + 20) (by omega)).approximation_divisibility_mv_monic hG (i := i + 10) gamma_reduced_eq (hG.up hL.eqn_poly (by omega)) hE hd
  · obtain ⟨h1, h2⟩ := lazard_map_commutes (n := n) hm₀ gamma_reduced_eq h_cont_on_comp t ρ γ
    obtain ⟨h3, h4⟩ := lazard_map_commutes (n := n) hm₀ gamma_reduced_eq h_cont_on_comp t π γ
    rw [← h3, ← h4]
    refine (h.val_tendsto_inf hG (i := i + 34) (by omega)).approximation_poly_eq hG (i := i + 32) ?_ ?_ (by rw [h1, h2]; exact H.trace γ)
    · have he : ∑ c, L.wt c * (γ c : ℕ) ≤ G^[i + 2] b :=
        hG.norm_finset_sum_le_padic_norm_bounds_and_embeddings (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          hG.dual_scalar_mul_le (hL.weight c) ((γ c).2.le.trans hN)
      have hD := ν.poly_height_instance.two_pow_q_le_C hG (hG.up hL.denom (by omega)) he
      exact hG.up (ν.poly_height_instance.dual_scalar_mul_le hG (hG.up (ht.trace γ) (by omega)) hD) (by omega)
    · have hP : ν.half_module.size (∏ c, L.num c ^ (γ c : ℕ)) ≤ G^[i + 2] b :=
        ν.half_module.valuation_prod_le_prod hG (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          ν.half_module.two_pow_q_le_C hG (hL.num c) ((γ c).2.le.trans hN)
      have hT := ν.size_of_polynomial_construction_bound hG (i := i + 2) (hG.up hn (by omega)) (hG.up hm (by omega))
        (hG.up hL.eqn_poly (by omega)) (hG.up hL.poly (by omega)) hP
      have h_linear_map_3 : ν.poly_height_instance.size (C L.ρ * X + C L.b) ≤ G^[i + 28] b :=
        hG.up (ν.poly_height_instance.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (ν.poly_height_instance.dual_scalar_mul_le hG (ν.constant_poly_size_bound hG (hG.up hL.radius (by omega))) (ν.indeterminate_size_bound hG (i := i)))
          (ν.constant_poly_size_bound hG (hG.up hL.centre (by omega)))) (by omega)
      exact ν.comp_size_bound hG hT h_linear_map_3

theorem kernel_vanishing_condition.lazard_transfer_generic (h : kernel_vanishing_condition ν (G^[i + 80] b) π ρ) {s : graph_data_with_weight_condition} (hs : s.model_bounded (G^[i] b)) {φ : Type}
    {c : covering_data_linear_recurrence_and_polynomial_bounds s φ} {u : coefficient_data s R} (hu : u.model_bounded ν (G^[i] b)) {t : table_data s φ R}
    (ht : t.model_bounded ν (G^[i] b)) (H : (t.pair_data_map ρ).validity_conditions_ring_homomorphism_compatibility c (u.pair_data_map ρ)) :
    (t.pair_data_map π).validity_conditions_ring_homomorphism_compatibility c (u.pair_data_map π) := by
  intro f η hη
  have hH := H f η hη
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ c, ν.size (t.scale f c) ≤ G^[i] b := ht.scale f
  change ((t.table f η).pair_data_map ρ).triple_lattice_condition ((u.pair_data_map ρ).build_frame (fun c => ρ (t.scale f c)) η) _ _ at hH
  change ((t.table f η).pair_data_map π).triple_lattice_condition ((u.pair_data_map π).build_frame (fun c => π (t.scale f c)) η) _ _
  rw [coefficient_data.map_scaled_eq] at hH ⊢
  exact (h.val_tendsto_inf hG (i := i + 80) le_rfl).lazard_transfer_bounded hG (i := i + 30)
    (hG.up (extended_fiber_index_card_bound hG hs.model.genus_2) (by omega)) (hG.up (hs.degree_bound_bound hG) (by omega))
    (hG.up (hs.model.degree_param_bound hG) (by omega)) (hG.up (hs.s_eta_bound hG η) (by omega)) (s.weight_positive_linear_recurrence_and_polynomial_bounds η)
    ((hu.build_frame hG hs eval2_homogeneous_scaling_compatible_embedding_lifting η).mono (hG.lift_iterate_monotone (by omega) le_rfl)) (u.core_satisfies_condition _).G_c_monic_and_degree_properties
    (u.branch_satisfies_condition η) ((ht.table f η).mono (hG.lift_iterate_monotone (by omega) le_rfl)) hH

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
