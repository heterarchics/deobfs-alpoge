import Proofs.adic_topology_derivation_transfer
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.lifting_approximation_properties
import Proofs.sieve_level_bounds
import Proofs.hensel_teichmuller_lifting
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.N
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L : ℕ} {a : partition_data e L} {A : Type} [CommRing A] {U : p_ring e}
theorem tale_main_theorem (w : loc_global_hypotheses) : X.sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) X.hensel_lift_structure := X.tale_main_theorem almost_complex_lattice_automorphic.weight_decomposition_data.hensel_lifting_step_two almost_complex_lattice_automorphic.weight_decomposition_data.hensel_lifting_step_one almost_complex_lattice_automorphic.weight_decomposition_data.matrix_factorization_step_two almost_complex_lattice_automorphic.weight_decomposition_data.teichmuller_lifting_step_two w
variable (ha : a ∈ e.𝒜 L)
include ha
omit ha
theorem main_result_adic_topology_tale_lifting (leaf_2 : loc_global_hypotheses) (el : formal_etale_algebraic_uniqueness) (quarter_min : theta_functoriality) (eps : etale_standard_property) (e1 : p_henselian_ring_conditions) (e2 : p_henselian_separation_property) (g_inverse_lipschitz : p_henselian_dual_basis) (inc : jacobson_lift_property) (existence_lift_and_compatibility_witt_vector_factorization : existence_and_uniqueness_of_lifts) (main_result_combined_congruence_adic_lifting : extension_property_of_lifts) : proposition_param_7 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  ((tale_main_theorem leaf_2).tower_le_prod ((X.sieve_bound inc).tower_le_prod ((X.sieve_bound existence_lift_and_compatibility_witt_vector_factorization).tower_le_prod (X.sieve_bound main_result_combined_congruence_adic_lifting)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, existence_lift_and_compatibility_witt_vector_factorization⟩, _, main_result_combined_congruence_adic_lifting⟩ M countable_mv_polynomial a ha => by
  classical
  have w := option_degree_weight leaf_2 e.toLoc
  obtain ⟨-, -, complex_coeq_id, -, commutator_maps_B_to_L, -, trace_zero_sl2_subalgebra, -⟩ := leaf_2.2 p e.toLoc
  obtain ⟨B, y, opaque_satisfies_relation_at_tau, b⟩ := base_three_property_automorphism_valuation_transfer (W := e.W) quarter_min w.1 ⟨a.list_to_fin_function, a.exists_compl_x⟩ a.etale_and_subring
  obtain ⟨n, ε, z, h⟩ := ring_hom_agreement_on_vanishing_elements w e1 e2 g_inverse_lipschitz B
  have matrix_right_inverse : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (project_onto_lie_g p A) A → differential_matrix_data A → ∀ c ∈ has_unit_determinant_submatrix a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (one_point_case_split_teichmuller_lift_aggregation h.1 q v).elim fun i t => ⟨_, (h.at t (c_i_nonzero ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => matrix_right_inverse _ _ x complex_coeq_id.2 domain_no_idempotents c k, fun A _ j x P q => matrix_right_inverse A j x P.2 (prime_adic_hausdorff_no_idempotents P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.is_pull_family ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (opaque_satisfies_relation_at_tau i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨poly_family, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact transfer_of_approximation_property ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((domain_no_idempotents.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.pair_element v).trans j).trans (main_result (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, matrix_of_pair_index⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι poly_family complex_coeq_id.2
      obtain ⟨i₀, t⟩ := one_point_case_split_teichmuller_lift_aggregation h.1 domain_no_idempotents v₀
      have t : ∀ c ∈ has_unit_determinant_submatrix a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (c_i_nonzero ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ has_unit_determinant_submatrix a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.lift_commute_and_matrix_identity w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.full_system_cond.phi _ a ha).1) κ.lift_p_exists commutator_maps_B_to_L.1 h (has_unit_determinant_submatrix a) (fun _ => c_i_nonzero ha y)
            (fun c k i => a.list_to_fin_function.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := inclusion_map_injective_pade_approximation_main _ (q.trans (t c m))
        refine ((is_unit_of_not_dvd_maximal w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (c_i_nonzero ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.pair_element r).symm⟩, fun r' ⟨q, q'⟩ => u _ (matrix_of_pair_index _ ⟨q, (h1.pair_element _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := ring_hom_agreement_on_vanishing_elements w e1 e2 g_inverse_lipschitz U
    obtain ⟨i, t⟩ := one_point_case_split_teichmuller_lift_aggregation h.1 (prime_adic_hausdorff_no_idempotents c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (main_result (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (c_i_nonzero ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : parabolic_automorphism_structure B U π := ⟨j, fun i => (congrArg π (opaque_satisfies_relation_at_tau i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) complex_coeq_id.2 (u.map e.ι)
    obtain ⟨r, unit_valuation_one_implies_isometry, k⟩ := up complex_coeq_id.2 el eps w e1 g_inverse_lipschitz (fun c m => (X.element_divides_prime_power _ complex_coeq_id.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (trace_zero_sl2_subalgebra c).imp fun _ => (X.max_bound_bounded_arithmetic_instances_3_2 _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using map_dvd_2 ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, h_valid_index, u'⟩ := e.full_system_cond.unit_sum M countable_mv_polynomial a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (isUnit_of_isUnit_mod_p_pow complex_coeq_id.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp unit_valuation_one_implies_isometry) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.pair_element _).trans (main_result s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ complex_coeq_id.2
    obtain ⟨z', rfl⟩ := k ζ j' (isUnit_of_isUnit_mod_p_pow complex_coeq_id.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.pair_element _).symm.trans j', h_valid_index, h2.map z'⟩
  · have ok := modulus_exponent_shifted.lift_trivial_congruence e ha l
    obtain ⟨I, rfl⟩ := (existence_lift_and_compatibility_witt_vector_factorization _ _ _ ok _ rfl _ U w κ.lift_p_exists).1 x nb.1 hu
    exact main_result_combined_congruence_adic_lifting _ _ _ ok _ rfl _ U w κ.lift_p_exists I k (property_downward ha κ e1 inc l I))
end almost_complex_lattice_automorphic.pade_approximation_main.N
