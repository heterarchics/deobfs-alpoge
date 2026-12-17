import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace main_result_127

theorem hahn_series_of_power_series_order_zero_hahn_series_injective_embedding_and_square_root {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have kernel_nonzero : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists kernel_nonzero).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def polynomial_to_hahn_series_alg_hom (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem polynomial_to_hahn_series_eq_coe {k : Type} [Field k] (p : k[X]) :
    polynomial_to_hahn_series_alg_hom k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (polynomial_to_hahn_series_alg_hom k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [polynomial_to_hahn_series_alg_hom, LaurentSeries.algebraMap_apply]
    · simp [polynomial_to_hahn_series_alg_hom]
  exact DFunLike.congr_fun e p

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (polynomial_to_hahn_series_alg_hom k).comp (Polynomial.aeval (X + C a))

theorem shift_maps_X_to_a_plus_X {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, polynomial_to_hahn_series_eq_coe, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem hahn_series_eval_order_zero {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (x : K)
    (a : k) (hj : j x = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) (p : k[X])
    (hp : p.eval a ≠ 0) : (j (aeval x p)).order = 0 ∧ (j (aeval x p)).coeff 0 = p.eval a := by
  have e : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k ((aeval (X + C a) p : k[X]) : PowerSeries k) := by
    rw [← Polynomial.aeval_algHom_apply, hj, ← shift_maps_X_to_a_plus_X, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply, shift, AlgHom.comp_apply, polynomial_to_hahn_series_eq_coe]
  have h0 : PowerSeries.constantCoeff ((aeval (X + C a) p : k[X]) : PowerSeries k) =
      p.eval a := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, ← comp_eq_aeval, eval_comp]
    simp
  rw [e, ← h0]
  exact hahn_series_of_power_series_order_zero_hahn_series_injective_embedding_and_square_root _ (by rw [h0]; exact hp)

theorem tower_degree_multiplicativity_hahn_series_polynomial_embedding_and_degree {k E K' : Type} [Field k] [Field E] [Field K'] [Algebra k E] [Algebra E K']
    [Algebra k K'] [IsScalarTower k E K'] (x : E) :
    finrank k⟮algebraMap E K' x⟯ K' = finrank k⟮x⟯ E * finrank E K' := by
  let φ := IsScalarTower.toAlgHom k E K'
  have is_unit_preserved_under_ring_map : k⟮x⟯.map φ = k⟮algebraMap E K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  let i : k⟮x⟯ ≃+* k⟮algebraMap E K' x⟯ :=
    ((k⟮x⟯.equivMap φ).trans (IntermediateField.equivOfEq is_unit_preserved_under_ring_map)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K') (by ext; rfl)).symm

theorem ring_hom_commutes_with_aeval_witt_vector_pair_constructions {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : A) (p : ℤ[X]) :
    φ (aeval z p) = aeval (φ z) p :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom z p).symm

theorem cubic_x3_minus_2_degree {k : Type} [Field k] :
    ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)).natDegree = 3 := by
  have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) = X ^ 3 - C 2 := by
    simp [map_ofNat C 2]
  rw [this, natDegree_X_pow_sub_C]

theorem cyclotomic_like_degree {k : Type} [Field k] (n : ℕ) (hn : 0 < n) :
    ((frame_implies_derivative_nonvanishing n).map (Int.castRingHom k)).natDegree = n := by
  have : ((frame_implies_derivative_nonvanishing n).map (Int.castRingHom k)) = (X - C 3) ^ n + 1 := by
    simp [frame_implies_derivative_nonvanishing, map_ofNat C 3]
  rw [this]
  have hm : ((X - C (3 : k)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hm, natDegree_one]; exact hn), hm]

theorem existence_extension_with_hahn_embedding {k E : Type} [Field k] [PerfectField k] [Field E] [Algebra k E]
    (h_weighted_homog_sum : local_hahn_series_embedding_existence) (h_ws_obtained : sub_equiv_mapped_inductive) (h_subring_order_char : existence_of_special_generator) (root_extension_exists : existence_of_root_extension)
    (h_embedding_ext : embedding_extension_with_constant_term_mordell_heights_and_laurent_derivatives_3) (h_integrality_decomp : separable_cubic_degree_bound) (n : ℕ) (hn : 0 < n) (N : ℤ)
    (hN : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
      (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * frame_implies_derivative_nonvanishing n).map (Int.castRingHom κ)).Separable)
    (hk : (N : k) ≠ 0) (x y : E)
    (hxy : good_pair_transcendental_pair_hyperelliptic ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) x y)
    (a b c : k) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b ^ 2 = a ^ 3 - 2)
    (hac : c ^ 2 = aeval a (frame_implies_derivative_nonvanishing n)) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra E K') (_ : Algebra k K')
      (_ : IsScalarTower k E K') (w : K') (j : K' →ₐ[k] k⸨X⸩),
      mordell_heights_and_laurent_derivatives.is_root_of_minpoly_degree 2 (aeval x (frame_implies_derivative_nonvanishing n)) w ∧
      (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 ∧
      w ^ 2 = aeval (algebraMap E K' x) (frame_implies_derivative_nonvanishing n) ∧
      hahn_series_embedding_condition j (algebraMap E K' x) (algebraMap E K' y) a b ∧ hahn_series_embedding_condition j (algebraMap E K' x) w a c ∧
      finrank k⟮algebraMap E K' x⟯ K' = 4 ∧ transcendental_growth_condition k K' (n + 1) := by
  obtain ⟨eval_sum_result_2, hsep⟩ := hN k hk
  have h2 : (2 : k) ≠ 0 := fun h => eval_sum_result_2 (by rw [show (10 : k) = 5 * 2 by norm_num, h, mul_zero])
  set G := (X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k) with hG
  set H := (frame_implies_derivative_nonvanishing n).map (Int.castRingHom k) with hH
  have hGH : (G * H).Separable := by rw [hG, hH, ← Polynomial.map_mul]; exact hsep
  have find_spec_prop : G.natDegree = 3 := cubic_x3_minus_2_degree
  have h_property_2 : 0 < H.natDegree := by rw [hH, cyclotomic_like_degree n hn]; exact hn
  have h_remaining_21 : ∀ (A : Type) [CommRing A] [Algebra k A] (z : A),
      aeval z H = aeval z (frame_implies_derivative_nonvanishing n) := by
    intro A _ _ z; rw [hH, ← algebraMap_int_eq, aeval_map_algebraMap]
  have scaled_denominator_result : aeval x G = x ^ 3 - 2 := by
    rw [hG, ← algebraMap_int_eq, aeval_map_algebraMap]; simp [map_ofNat]
  have h_intro_var_48 : residue_field_derivations 2 (aeval x (frame_implies_derivative_nonvanishing n)) := by
    rw [← h_remaining_21]; exact (h_integrality_decomp k E E G H x y inferInstance h2 hGH find_spec_prop h_property_2 hxy).1
  obtain ⟨K', _, _, w, hw⟩ := root_extension_exists E 2 (aeval x (frame_implies_derivative_nonvanishing n)) two_pos h_intro_var_48
  letI : Algebra k K' := ((algebraMap E K').comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have norm_pos_x : 0 < G.natDegree := by rw [find_spec_prop]; norm_num
  obtain ⟨j, hj⟩ := h_weighted_homog_sum k E G x y h2 hGH.of_mul_left norm_pos_x hxy a b hb (by rw [hab, hG]; simp)
  have h_analytic_on_nhd_2 : H.eval a = c ^ 2 := by rw [← coe_aeval_eq_eval, h_remaining_21, hac]
  obtain ⟨add_order_eq_n, h_deg⟩ := hahn_series_eval_order_zero j x a hj.1 H (by rw [h_analytic_on_nhd_2]; exact pow_ne_zero 2 hc)
  rw [h_remaining_21] at add_order_eq_n h_deg
  obtain ⟨j', h_root_exists, h_33, h_last_component_43⟩ := h_embedding_ext k E K' 2 (aeval x (frame_implies_derivative_nonvanishing n)) w j c
    (by exact_mod_cast h2) hw hc add_order_eq_n (by rw [h_deg, h_analytic_on_nhd_2])
  have hfin : finrank k⟮algebraMap E K' x⟯ K' = 4 := by
    rw [tower_degree_multiplicativity_hahn_series_polynomial_embedding_and_degree, (h_ws_obtained k E G x y h2 hGH.of_mul_left norm_pos_x hxy).1, hw.2.2]
  have hfd : FiniteDimensional k⟮algebraMap E K' x⟯ K' :=
    Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have hunif : ∃ t, (j' t).order = 1 := by
    refine ⟨algebraMap E K' x - algebraMap k K' a, ?_⟩
    rw [map_sub, h_root_exists, hj.1, AlgHom.commutes, add_sub_cancel_left,
      HahnSeries.order_single one_ne_zero]
  obtain ⟨g, hg⟩ := h_subring_order_char k K' (algebraMap E K' x) j' hfd hunif
  have hwH : mordell_heights_and_laurent_derivatives.is_root_of_minpoly_degree 2 (aeval x H) w := by rw [h_remaining_21]; exact hw
  have hgn := (h_integrality_decomp k E K' G H x y inferInstance h2 hGH find_spec_prop h_property_2 hxy).2 w g hwH hg
  rw [hH, cyclotomic_like_degree n hn] at hgn
  have hy2 : (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 := by
    rw [← map_pow, hxy.2.1, scaled_denominator_result, map_sub, map_pow, map_ofNat]
  have exists_lift_with_decomposition : w ^ 2 = aeval (algebraMap E K' x) (frame_implies_derivative_nonvanishing n) := by
    rw [hw.1, ring_hom_commutes_with_aeval_witt_vector_pair_constructions]
  have h_embedding_cond : hahn_series_embedding_condition j' (algebraMap E K' x) (algebraMap E K' y) a b :=
    ⟨by rw [h_root_exists]; exact hj.1, by rw [h_root_exists]; exact hj.2.1, by rw [h_root_exists]; exact hj.2.2.1, hb⟩
  have h_embedding_condition : hahn_series_embedding_condition j' (algebraMap E K' x) w a c := ⟨by rw [h_root_exists]; exact hj.1, h_33, h_last_component_43, hc⟩
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, w, j', hw, hy2, exists_lift_with_decomposition,
    h_embedding_cond, h_embedding_condition, hfin, hgn ▸ hg⟩

end main_result_127

theorem main_result_127 : condition_4 := by
  intro hB h_subring_order_char root_extension_exists h_embedding_ext h_bound_20 h_intro_4 h_hypothesis_4 h_integrality_decomp n hn
  obtain ⟨N, valuation_bound_submodule_2, hN⟩ := h_hypothesis_4 n hn
  refine ⟨N, valuation_bound_submodule_2, ?_⟩
  intro F _ _ a b c hb hc hab hac
  obtain ⟨E, _, _, x, y, hxy⟩ := hB.transcendental_pair F ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F))
  have hNF : (N : F) ≠ 0 := by exact_mod_cast valuation_bound_submodule_2
  obtain ⟨K', _, _, _, _, w, j, hw, hy2, exists_lift_with_decomposition, h_embedding_cond, h_embedding_condition, hfin, hgen⟩ :=
    main_result_127.existence_extension_with_hahn_embedding hB.hahn_embedding_exists hB.normal h_subring_order_char root_extension_exists h_embedding_ext h_integrality_decomp n hn N hN hNF
      x y hxy a b c hb hc hab hac
  refine ⟨K', inferInstance, inferInstance, algebraMap E K' x, algebraMap E K' y, w, j, hy2, exists_lift_with_decomposition,
    h_embedding_cond, h_embedding_condition, hfin, hgen, ?_⟩
  intro v frame_derivative_formula
  have h_nilpotent_3 : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
      ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).Separable ∧
      0 < ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).natDegree := by
    intro κ _ hκ
    obtain ⟨eval_sum_result_2, hsep⟩ := hN κ hκ
    refine ⟨fun h => eval_sum_result_2 (by rw [show (10 : κ) = 5 * 2 by norm_num, h, mul_zero]), ?_, ?_⟩
    · rw [Polynomial.map_mul] at hsep; exact hsep.of_mul_left
    · rw [main_result_127.cubic_x3_minus_2_degree]; norm_num
  obtain ⟨V, κ, L, _, _, _, ρ, hx, hy, h_bound_111, h_kappa_3, h_main_bound_4, h_intro_var3⟩ :=
    h_bound_20 F E (X ^ 3 - 2) N x y v h_nilpotent_3 frame_derivative_formula hxy
  obtain ⟨eval_sum_result_2, -⟩ := hN κ h_kappa_3
  have h5 : (5 : κ) ≠ 0 := fun h => eval_sum_result_2 (by rw [show (10 : κ) = 2 * 5 by norm_num, h, mul_zero])
  have h31 : (1 : κ) ^ 2 = aeval (3 : κ) (frame_implies_derivative_nonvanishing n) := by
    rw [frame_implies_derivative_nonvanishing, map_add, map_pow, map_sub, aeval_X, map_ofNat, map_one, sub_self,
      zero_pow hn.ne', zero_add, one_pow]
  obtain ⟨L', _, _, _, _, w', ring_int_embedding, hw', -, -, -, -, -, h_ring_embedding⟩ :=
    main_result_127.existence_extension_with_hahn_embedding hB.hahn_embedding_exists hB.normal h_subring_order_char root_extension_exists h_embedding_ext h_integrality_decomp n hn N hN h_kappa_3
      (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) h_intro_var3 3 5 1 h5 one_ne_zero (by norm_num) h31
  let f : V := aeval (⟨x, hx⟩ : V) (frame_implies_derivative_nonvanishing n)
  have hf : (f : E) = aeval x (frame_implies_derivative_nonvanishing n) := main_result_127.ring_hom_commutes_with_aeval_witt_vector_pair_constructions V.subtype _ _
  have h_factorization_2 : ρ f = aeval (ρ ⟨x, hx⟩) (frame_implies_derivative_nonvanishing n) := main_result_127.ring_hom_commutes_with_aeval_witt_vector_pair_constructions ρ _ _
  exact h_intro_4 F E K' κ L L' v.1 V ρ ⟨x, hx⟩ f (n + 1) 2 w w' two_pos h_main_bound_4 (hf ▸ hw)
    (h_factorization_2 ▸ hw') h_ring_embedding

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
