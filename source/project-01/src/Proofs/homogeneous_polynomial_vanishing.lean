import Proofs.irreducibility_framework
import Proofs.derivation_homogeneous_identity

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.derivation_homogeneous_valuation_identities
variable {E R : Type} [Field E] [Field R] [Algebra E R] {N : ℕ}

theorem homogeneous_aeval_vanishing {n d : ℕ} {J : Type} [Fintype J] (o : auxiliary_data_spectral_sl2_analytic) {G : J → exponential_map_posdef N E} {l : Fin N} {S : Fin n → Fin N} {x : Fin N → R} {D} (h : ∀ j, (G j).IsHomogeneous d)
    (P : frame_structure_ideal_saturation_main_theorems G l S x D) : (∀ j, aeval x (G j) = 0) ∧ is_pull_family (gen G) (algebraMap E R) x :=
  have z : ∀ j, aeval x (G j) = 0 := fun j => (P.build_monic_poly.2 _ d (h j)).1 fun _ => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨j, rfl⟩⟩
  ⟨z, ((o.gen N E J G).1 R _ x).1.2 ⟨P.build_monic_poly.1, z⟩⟩

theorem pair_of_fin2 [CharZero E] (fr : bounded_degree_growth_ideal_saturation_main_theorems) (fb : eventual_homogeneous_representation) {n d a b e e' : ℕ} {J : Type} [Fintype J] {G G' : J → exponential_map_posdef N E} {l l' : Fin N}
    {S S' : Fin n → Fin N} {x x' : Fin N → R} {D D' γ γ'} (a0 : 0 < a) (index_three : 0 < b) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (G' j).IsHomogeneous d)
    (P : frame_structure_ideal_saturation_main_theorems G l S x D) (P' : frame_structure_ideal_saturation_main_theorems G' l' S' x' D') (s : strong_effective_nullstellensatz_c (N - (n + 1)) G) (c : exists_good_kahler_form n a b e (gen G) γ)
    (c' : exists_good_kahler_form n a b e' (gen G') γ') (j : R) (hj : ∀ O m g, derivation_approximation_framework.tale_point_data D' O m g 1 → derivation_approximation_framework.tale_point_data D O m (g * j ^ m) 1) : ∃ k₀, ∀ t ≥ k₀, ∀ f' : exponential_map_posdef N E,
      f'.IsHomogeneous (b * t) → ∃ f : exponential_map_posdef N E, f.IsHomogeneous (b * t) ∧
        aeval x f = aeval x' f' * (j ^ a * aeval x (norm_tuple γ l S) / aeval x' (norm_tuple γ' l' S')) ^ t := by
  obtain ⟨k₀, H⟩ := fb N n d E R J G l S x D h P a b e γ a0 index_three s c
  refine ⟨k₀, fun t ht f' hf => ?_⟩
  obtain ⟨f, h1, h2⟩ := H t ht _ fun O hO => hj O _ _ ((fr N n d E R J G' l' S' x' D' h' P' a b e' γ' c').1 t f' O hf hO.2)
  refine ⟨f, h1, ?_⟩
  rw [h2]
  ring

end ideal_saturation_main_theorems.derivation_homogeneous_valuation_identities

theorem ideal_saturation_main_theorems.transcendental_fiber_finiteness : auxiliary_data_spectral_sl2_analytic → irreducibility_data → derivation_duality_property → bounded_degree_growth_ideal_saturation_main_theorems → eventual_homogeneous_representation → is_universal_admissible := by
  intro o u cc fr fb s N n d a b k E R _ _ _ _ _ _ F F' l l' S S' x x' D D' δ a0 index_three g g' P P' z
  letI : Algebra k R := ((algebraMap E R).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E R := .of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨h, sum_is_type_fn, e, γ, c⟩ := g.nice.1
  obtain ⟨h', subspace_rank_closure, e', γ', c'⟩ := g'.nice.1
  obtain ⟨term_one_x, one_le_I1⟩ := derivation_homogeneous_valuation_identities.homogeneous_aeval_vanishing o h P
  obtain ⟨total_scale, one_le_two_pow_nat⟩ := derivation_homogeneous_valuation_identities.homogeneous_aeval_vanishing o h' P'
  have n1 : aeval x (norm_tuple γ l S) ≠ 0 := (cc N n a b e d E E R _ _ _ γ l S x D h c one_le_I1 P.one (fun i => (D i).map_algebraMap) P.frame.dual).1
  have real_combined_power_bound : aeval x' (norm_tuple γ' l' S') ≠ 0 := (cc N n a b e' d E E R _ _ _ γ' l' S' x' D' h' c' one_le_two_pow_nat P'.one (fun i => (D' i).map_algebraMap) P'.frame.dual).1
  obtain ⟨j, ring_int_embedding, hj, hj'⟩ : ∃ j : R, j ≠ 0 ∧ (∀ O m g, derivation_approximation_framework.tale_point_data D' O m g 1 → derivation_approximation_framework.tale_point_data D O m (g * j ^ m) 1) ∧ ∀ O m g, derivation_approximation_framework.tale_point_data D O m g 1 → derivation_approximation_framework.tale_point_data D' O m (g * j⁻¹ ^ m) 1 := by
    obtain ⟨ring_int_embedding, hj⟩ := (u.main_result_6_2 E R P.frame.fg (Fin n) _ P'.frame.tb).2 _ D P.frame
    exact ⟨_, ring_int_embedding, fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, derivation_homogeneous_valuation_identities.valuation_le_of_comap_le O (hj D' P'.frame w) h2⟩,
      fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, derivation_homogeneous_valuation_identities.valuation_le_of_comap_le O ((eq_inv_mul_iff_mul_eq₀ ring_int_embedding).2 (hj D' P'.frame w).symm) h2⟩⟩
  obtain ⟨k₁, H₁⟩ := derivation_homogeneous_valuation_identities.pair_of_fin2 fr fb a0 index_three h h' P P' sum_is_type_fn c c' j hj
  obtain ⟨k₂, H₂⟩ := derivation_homogeneous_valuation_identities.pair_of_fin2 fr fb a0 index_three h' h P' P subspace_rank_closure c' c j⁻¹ hj'
  obtain ⟨ε, -, hε⟩ := (o.logHeight_sum_bound s N d).1
  have cf : ∀ (F : approximate_eigen_valuation s N E) β α, (logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems δ F) β).coeff α = δ ((logHeight_sum_bound d F β).coeff α) := fun F β α => by
    rw [hε, hε]
    exact derivation_homogeneous_valuation_identities.co δ F _
  obtain ⟨D₁, obtain_extra⟩ := ((o.derivation_axioms_2 k R).2.2 E).1 δ
  obtain ⟨D₂, hD, hS⟩ := derivation_homogeneous_valuation_identities.holds_operator_norm_indicator_properties obtain_extra (x ∘ S) D P.frame.dual
  have hx : (fun i => D₂ (x i)) = 0 := by
    have t : (fun i => D₂ (x i)) ∈ base_to_add_hom (gen (logHeight_sum_bound d F)) (algebraMap E R) x := ((((o.gen N E _ (logHeight_sum_bound d F)).1 R _ x).2 one_le_I1).1 _).2 fun β => by
      have := derivation_homogeneous_valuation_identities.shift_deriv hD x (logHeight_sum_bound d F β) 0 fun α => by rw [← cf, z, hε]; simp
      rw [term_one_x, map_zero, map_zero, zero_add] at this
      exact this.symm
    obtain ⟨w, c₀, -, sp, -, v⟩ := c.2 R _ x one_le_I1.1 one_le_I1.2
    rw [← sp] at t
    refine derivation_homogeneous_valuation_identities.R_zero_function w (Fin.cons l S) (fun q => n1 <| (v l fun _ => Fin.cons l S).trans
      (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, a0⟩) q))) _ t fun j => Fin.cases ?_ (fun j => hS j) j
    exact (congrArg D₂ P.one).trans D₂.map_one_eq_zero
  obtain ⟨K, hK⟩ : ∃ K, b * (k₁ + k₂ + 2) = K + 2 := ⟨b * (k₁ + k₂ + 2) - 2, by
    have := Nat.le_mul_of_pos_left (k₁ + k₂ + 2) index_three
    omega⟩
  have H₃ := H₁ (k₁ + k₂ + 2) (by omega)
  have H₄ := H₂ (k₁ + k₂ + 2) (by omega)
  rw [hK] at H₃ H₄
  rw [derivation_homogeneous_valuation_identities.inv_2] at H₄
  obtain ⟨μ, hμ⟩ := derivation_homogeneous_valuation_identities.index_type_constructor hD x x' (congrFun hx) K _ H₃ H₄ (pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ ring_int_embedding) n1) real_combined_power_bound))
  choose q hq eq using hμ
  refine o.tangent s N n d a b k E F' δ g' ⟨K + 2, q, hq, fun i m m' => (P'.build_monic_poly.2 _ _
    (((isHomogeneous_X_pow m' _).mul (hq i m)).sub ((isHomogeneous_X_pow m _).mul (hq i m')))).2 ?_, fun β m => (P'.build_monic_poly.2 _ (K + 2 + d)
      ((IsHomogeneous.sum _ _ _ fun i _ => ?_).sub ((isHomogeneous_X_pow m _).mul (derivation_homogeneous_valuation_identities.hom (cf F' β) (h' β))))).2
        (derivation_homogeneous_valuation_identities.last_active_index hD x' (h' β) (cf F' β) (total_scale β) m _ μ _ fun i => eq i m)⟩
  · simp only [map_sub, map_mul, map_pow, aeval_X, eq]
    ring
  · have := ((h' β).pderiv (i := i)).mul (hq i m)
    rwa [show d - 1 + (K + 2 + 1) = K + 2 + d by have := g'.pos; omega] at this
