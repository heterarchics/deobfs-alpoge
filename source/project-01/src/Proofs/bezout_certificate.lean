import Proofs.diophantine_implication_chains
import Proofs.saturation_descent
import Proofs.prime_ideal_properties
import Proofs.homogeneous_division_embedding

set_option autoImplicit false
open MvPolynomial IsLocalRing

theorem ideal_saturation_main_theorems.D.bezout_certificate_from_four_hypotheses : ideal_saturation_main_theorems.D.base_hypotheses_bundle → ideal_saturation_main_theorems.D.prime_ideal_approximation_property_main_implication_chain_4 → ideal_saturation_main_theorems.D.system_compactness_condition → ideal_saturation_main_theorems.D.ideal_generation_from_finite_set_main_implication_chain_4_2 → ideal_saturation_main_theorems.D.existence_of_bezout_certificate := by
  intro o bound_card_product_function_space pr fourier_coefficient N n d a b K _ _ O I m s q G hG rk sc_from_growth
  have pointwise_subset_of_family_eq := o.sat
  by_cases nN : n + 1 ≤ N
  swap
  · refine ⟨0, 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 h => (nN ?_).elim⟩
    obtain ⟨w, i, -⟩ := s.smooth k φ x x0 h
    simpa using i.fintype_card_le_finrank
  obtain ⟨-, p0, ideal_comap_inl, E, c⟩ := bound_card_product_function_space N n d a b K O I m s
  refine holomorphic_approximation.index_type_constructor p0 (fun f h => (pointwise_subset_of_family_eq N _ _).1 (Ideal.mem_map_of_mem _ h)) (fun c l => ?_) c pointwise_subset_of_family_eq o.gen o.cramer o.ideal_char_result o.closure m
    (W.ideal_theory_prime_homogeneous.bounded_product_transfer pointwise_subset_of_family_eq m) ideal_comap_inl G hG nN sc_from_growth rk (fun k _ φ => ?_) (fun k _ φ e γ ι κ μ l l' S S' => by rw [uniform_lifting_and_separation.rel_map_commutes o.cramer]; rfl)
    fun k _ φ x x0 => ?_
  · rw [witt_vector_algebra_map, Ideal.mem_comap, map_C, (residue_eq_zero_iff c).2 ((O.valuation_lt_one_iff c).2 l), C_0]
    exact zero_mem _
  · have box_power := fun J => ((pointwise_subset_of_family_eq N O J).2.2.2.2.2.2 k φ).2.1
    obtain ⟨e, -, r, -⟩ := (o.gen N O _ G).2.2.2 k φ
    refine (fourier_coefficient N n k _ ((I.comap (map O.subtype)).map (map φ)) (span_2 φ G) ⟨fun F _ ψ => ?_, fun F _ ψ x x0 h => ?_⟩
      (fun j => Ideal.mem_map_of_mem _ (sc_from_growth.le ((pointwise_subset_of_family_eq N O _).1 (Ideal.subset_span ⟨j, rfl⟩)))) ((r _).1 rk) fun F _ ψ x h => ?_).1
    · rw [Ideal.map_map, show (map ψ).comp (map φ) = map (ψ.comp φ) from RingHom.ext (map_map φ ψ)]
      exact s.integral F _
    · have h := (box_power _ F ψ x).1.1 ⟨x0, h⟩
      rw [(box_power _ F ψ x).2 h]
      exact s.smooth F _ x x0 h.2
    · rw [e] at h
      exact (box_power _ F ψ x).1.2 (sc_from_growth ▸ ((pointwise_subset_of_family_eq N O _).2.2.2.1 F _ x).1.2 ((box_power _ F ψ x).1.1 h))
  · obtain ⟨k', _, φ', x', x1, h⟩ := pr N O k φ x x0
    refine ⟨k', _, φ'.comp (residue O), x', x1, fun z => ⟨x1, fun f hf => (eval₂_map _ _ _ _).symm.trans ?_⟩, h⟩
    exact (((pointwise_subset_of_family_eq N _ _).2.2.2.1 k' φ' x').1.2 ((((pointwise_subset_of_family_eq N O _).2.2.2.2.2.2 _ (residue O)).2.1 k' φ' x').1.2 z)).2 _ hf
