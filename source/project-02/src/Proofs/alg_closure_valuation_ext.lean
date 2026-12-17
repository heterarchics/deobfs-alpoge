module
public import Proofs.algebraic_independence_approx
public import Proofs.algebraic_dependence_transfer_2
public import Proofs.fast_growing_iterate_bounds
public import Mathlib.FieldTheory.AlgebraicClosure
public import Proofs.specialization_transcendence
public import Proofs.alg_indep_valuation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.step_unconditional_bound_a
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding gluing_data_structure_derivation_height_main

variable (S : number_field_setup) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]


def algClosure_gen_intermediate_field {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {τ : Type} (u : τ → Ω) : IntermediateField S.E Ω :=
  (_root_.algebraicClosure (gen u) Ω).toSubfield.toIntermediateField fun e => by
    haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
    show algebraMap S.E Ω e ∈ _root_.algebraicClosure (gen u) Ω
    rw [mem_algebraicClosure_iff]
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algebraMap (A := Ω)).tower_top (gen u)

theorem mem_algClosure_gen_iff_isAlgebraic {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {τ : Type} (u : τ → Ω) (z : Ω) : z ∈ algClosure_gen_intermediate_field S u ↔ IsAlgebraic (gen u) z :=
  mem_algebraicClosure_iff

theorem algIndependent_adjoin_transfer {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] {τ : Type} {v : τ → Ω}
    (frame_derivative_formula : AlgebraicIndependent ℚ v) {x : Ω} (h : IsAlgebraic (IntermediateField.adjoin S.E (Set.range v)) x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  by_contra hx
  have h1 : AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := (frame_derivative_formula.option_iff_transcendental x).2 hx
  have h2 := (number_field_setup.alg_indep_over_E_iff_Q S (L := Ω) _).2 h1
  exact ((((number_field_setup.alg_indep_over_E_iff_Q S (L := Ω) v).2 frame_derivative_formula).option_iff_transcendental x).1 h2) h

theorem aeval_maps_into_valuation_subring_valuation_preservation_and_aeval_scaling {Ω : Type} [Field Ω] (K : Subfield Ω) {σ : Type} (y : σ → Ω) (hy : ∀ s, y s ∈ K)
    (p : MvPolynomial σ ℤ) : aeval y p ∈ K := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem K a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy s)

theorem ringHom_commutes_aeval {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun s => f (x s)) p :=
  (tensor_product_transcendence_degree.aeval_alg_hom_commute f.toIntAlgHom x p).symm

theorem option_equiv_left_rename_commute {σ τ : Type} (f : σ → τ) (p : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ τ (rename (Option.map f) p) = Polynomial.map (rename f : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial τ ℤ).toRingHom (optionEquivLeft ℤ σ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem slice_surjective_onto {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : hypotheses G) (all_evals_vanish : affine_linear_polynomial G) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (morphism_evaluation_at_points : S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀) (δ : S.G.pointed_stalk_hom L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) (hδ : S.good_tuple_condition_transcendence_setup g δ o b T)
    (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (witt_index_inr_inr_inr_inl : Fin (S.r + 1) → Ω) (t : Finset (Fin (S.r + 1)))
    (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness witt_index_inr_inr_inr_inl) (hxo : witt_index_inr_inr_inr_inl orthogonal_pair_l = 1)
    (h_nonvanishing_3 : def_specialization S.E ζ witt_index_inr_inr_inr_inl) (h_def_specialization_3 : def_specialization S.E witt_index_inr_inr_inr_inl ζ) (h_map_2 : t ⊆ T₀)
    (tendsto_v : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => witt_index_inr_inr_inr_inl s) fun s : t => i₀ (ζ s)))
    (hva : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => witt_index_inr_inr_inr_inl s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => witt_index_inr_inr_inr_inl s) fun s : t => i₀ (ζ s)))) (i₁ (b l)))
    (hyi : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra S.k C) (_ : Algebra S.E C) (_ : IsScalarTower S.k S.E C)
      (_ : Algebra C Ω) (_ : IsScalarTower S.E C Ω) (_ : IsScalarTower S.k C Ω) (κ : S.G.pointed_stalk_hom C)
      (unit_ball_embedding : Fin (S.r + 1) → C) (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)),
      κ.compatibility_condition_extension_data_boundedness unit_ball_embedding ∧ unit_ball_embedding orthogonal_pair_l = 1 ∧ (∀ l, bounded_univariate_poly_of_mv (G^[40] g) (R l)) ∧ (∀ l, aeval ζ (R l).leadingCoeff ≠ 0) ∧
      (∀ l, (R l).eval₂ (aeval witt_index_inr_inr_inr_inl).toRingHom (algebraMap C Ω (unit_ball_embedding l)) = 0) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E (unit_ball_embedding '' ↑(T₀ \ t))) (unit_ball_embedding l)) ∧
      δ.zero_preserving_map S.E ((S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) -
        S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.k Ω).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hZc := morphism_evaluation_at_points.1
  have h_is_hermitian := morphism_evaluation_at_points.2.1
  have h_char_eval := morphism_evaluation_at_points.2.2.1
  have hbc := hδ.1
  have b_is_homogeneous := hδ.2.1
  have place_log_norm_eq : S.r + 1 ≤ g := by obtain ⟨_, hd, -⟩ := hS; exact hd.2.2.2.1
  choose H h_alg_indep_apply h_second_component_24 h_coeff_degree_3 using morphism_evaluation_at_points.2.2.2
  let lead : Fin (S.r + 1) → MvPolynomial T₀ ℤ := fun l => (optionEquivLeft ℤ T₀ (H l)).leadingCoeff
  have h_lead_ne_zero : ∀ l, lead l ≠ 0 := fun l => by
    simp only [lead, ne_eq, Polynomial.leadingCoeff_eq_zero]
    exact fun h => h_alg_indep_apply l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
  have h_bounded_height_5 : ∀ l, bounded_height_number_field_structure g (lead l) := fun l => (h_second_component_24 l).v_bound_preserved_under_coeff_extraction _
  let ζ' : Fin (S.r + 1) → Ω := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → Ω := fun l => i₁ (b l)
  have hi₀ : Function.Injective i₀ := i₀.toRingHom.injective
  have lead_nonzero : ∀ l, aeval (fun s : T₀ => ζ' s) (lead l) ≠ 0 := fun l => by
    have h := algebraicIndependent_aeval_ne_zero h_char_eval (h_lead_ne_zero l)
    intro h0
    apply h
    apply hi₀
    rw [map_zero, ← h0]
    exact (tensor_product_transcendence_degree.aeval_alg_hom_commute (i₀.restrictScalars ℤ) _ _).symm
  let u₀ : T₀ → Ω := fun s => witt_index_inr_inr_inr_inl s
  have hxi : AlgebraicIndependent S.E u₀ := tendsto_v.comp Sum.inl Sum.inl_injective
  have alg_indep : AlgebraicIndependent ℚ u₀ := (number_field_setup.alg_indep_over_E_iff_Q S u₀).1 hxi
  have hxs : ∀ l, bounded_dependence_with_constant g u₀ (witt_index_inr_inr_inr_inl l) := fun l => by
    refine ⟨H l, h_alg_indep_apply l, h_second_component_24 l, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := h_nonvanishing_3 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) (H l)))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact h_coeff_degree_3 l)
    rw [aeval_map_algebraMap, aeval_rename, ← e witt_index_inr_inr_inr_inl] at h1
    exact h1
  let galois_orbit_finiteness_2 : IntermediateField S.E Ω := algClosure_gen_intermediate_field S u₀
  haveI h_det_ne_zero_9 : IsScalarTower S.k galois_orbit_finiteness_2 Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hxC : ∀ l, witt_index_inr_inr_inr_inl l ∈ galois_orbit_finiteness_2 := fun l => (mem_algClosure_gen_iff_isAlgebraic S u₀ _).2 (approximant_is_algebraic alg_indep (hxs l))
  let u : T₀ → galois_orbit_finiteness_2 := fun s => ⟨witt_index_inr_inr_inr_inl s, hxC s⟩
  let tt : t → Ω := fun s => ζ' s
  let w : Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω :=
    Sum.elim ζ' (Sum.elim b₁ fun l => (aeval (fun s : T₀ => ζ' s) (lead l))⁻¹)
  let y : T₀ ⊕ T → Ω := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
  have h_alg_indep_2 : AlgebraicIndependent ℚ y := (number_field_setup.alg_indep_over_E_iff_Q S y).1 hyi
  obtain ⟨h_loc_nested, eval_sum_poly, sum_x_coords, h_bounded_dependence_33⟩ := algebraic_independence_transfer_algebraic_independence_transfer_and_valuation_extension S hG hT hS Z orthogonal_pair_l ζ T₀ morphism_evaluation_at_points δ o b T hδ i₀ i₁ witt_index_inr_inr_inr_inl hxh hxo h_alg_indep_2
  let v : T₀ ⊕ t → Ω := Sum.elim (fun s => algebraMap galois_orbit_finiteness_2 Ω (u s)) tt
  have h_zmod2 : AlgebraicIndependent ℚ v := (number_field_setup.alg_indep_over_E_iff_Q S v).1 tendsto_v
  have hT₀ : Fintype.card T₀ ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T₀).trans (by simp)
  have h_continuous_4 : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T).trans (by simp)
  have htc : Fintype.card t ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ t).trans (by simp)
  have h5 : 5 * g ≤ G^[4] g := by
    have h1 := hG.thousand_le_double_iterate g
    have h2 := hG.le_iterate_self 2 g
    have := hG.entropy_subadditive (i := 2) (b := g) (x := 5) (y := g) (by omega) h2
    exact this.trans (hG.lift_iterate_monotone (by norm_num) le_rfl)
  have hσ : Fintype.card (T₀ ⊕ T) ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hτ : Fintype.card (T₀ ⊕ t) + 1 ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hvs : ∀ i, bounded_dependence_with_constant (G^[4] g) y (v i) := by
    rintro (s | s)
    · exact sum_x_coords s
    · exact h_loc_nested s
  let F : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range v)
  have hwa : ∀ j, IsAlgebraic F (w j) := by
    have hmem : ∀ l, ζ' l ∈ _root_.algebraicClosure F Ω := fun l => mem_algebraicClosure_iff.2 (hva l).1
    rintro (l | l | l)
    · exact (hva l).1
    · exact (hva l).2
    · refine mem_algebraicClosure_iff.1 (inv_mem ?_)
      exact aeval_maps_into_valuation_subring_valuation_preservation_and_aeval_scaling (_root_.algebraicClosure F Ω).toSubfield (fun s : T₀ => ζ' s) (fun s => hmem s) (lead l)
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ j, bounded_dependence_with_constant (G (G^[4] g)) v (w j) := by
    rintro (l | l | l)
    · exact dependence_transfer_under_G hT.1.2.2.1 h_alg_indep_2 hσ hτ hvs (h_loc_nested l) (algIndependent_adjoin_transfer S h_zmod2 (hwa (.inl l)))
    · exact dependence_transfer_under_G hT.1.2.2.1 h_alg_indep_2 hσ hτ hvs (eval_sum_poly l) (algIndependent_adjoin_transfer S h_zmod2 (hwa (.inr (.inl l))))
    · exact dependence_transfer_under_G hT.1.2.2.1 h_alg_indep_2 hσ hτ hvs (h_bounded_dependence_33 (lead l) (h_bounded_height_5 l) (lead_nonzero l))
        (algIndependent_adjoin_transfer S h_zmod2 (hwa (.inr (.inr l))))
  have h_card_sum : Fintype.card T₀ + Fintype.card t +
      Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) ≤ G (G^[4] g) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := hG.lower_tail_sup (G^[4] g)
    omega
  have h_forall_i_5 : ∀ z, z ∈ (algebraMap galois_orbit_finiteness_2 Ω).range ↔ IsAlgebraic (gen fun i => algebraMap galois_orbit_finiteness_2 Ω (u i)) z := by
    intro z
    constructor
    · rintro ⟨z', rfl⟩
      exact (mem_algClosure_gen_iff_isAlgebraic S u₀ _).1 z'.2
    · intro h
      exact ⟨⟨z, (mem_algClosure_gen_iff_isAlgebraic S u₀ z).2 h⟩, rfl⟩
  obtain ⟨a, ha0, h_total_degree_le_s, h_intro_var_33⟩ := all_evals_vanish (G (G^[4] g)) Ω galois_orbit_finiteness_2 T₀ t _ u tt w h_card_sum h_zmod2 h_forall_i_5 log_height_upper_bound_height_bounds_and_monotonicity
  obtain ⟨c, hcle, hc0⟩ := exists_eval_ne_zero_charZero ha0
  obtain ⟨w', submodule_span, hspec⟩ := h_intro_var_33 (G (G (G^[4] g))) c (hG.lower_tail_sup _).le (fun i => (hcle i).trans h_total_degree_le_s) hc0
  let level_weight : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω := Sum.elim tt w
  let wfinsupp_result : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω :=
    fun j => algebraMap galois_orbit_finiteness_2 Ω (Sum.elim (fun i => (c i : galois_orbit_finiteness_2)) w' j)
  have h_substitution_equiv_2 : ∀ q : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) galois_orbit_finiteness_2, aeval level_weight q = 0 → aeval wfinsupp_result q = 0 := by
    intro q hq
    exact (tensor_product_transcendence_degree.aeval_alg_hom_commute (IsScalarTower.toAlgHom galois_orbit_finiteness_2 galois_orbit_finiteness_2 Ω) _ q).trans (by rw [hspec q hq, map_zero])
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := galois_orbit_finiteness_2) level_weight wfinsupp_result h_substitution_equiv_2
  let A : Subalgebra galois_orbit_finiteness_2 Ω :=
    (aeval level_weight : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) galois_orbit_finiteness_2 →ₐ[galois_orbit_finiteness_2] Ω).range
  let el : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → A := fun j => ⟨level_weight j, X j, aeval_X level_weight j⟩
  let residue_field_alg_instance : A →ₐ[S.E] Ω := A.val.restrictScalars S.E
  let restrict_phi : A →ₐ[S.E] Ω := φ.restrictScalars S.E
  have h_lt_length_2 : Function.Injective residue_field_alg_instance := Subtype.val_injective
  letI : Algebra S.k A := ((algebraMap S.E A).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let derivative_bound_2 : Fin (S.r + 1) → A := fun l => el (.inr (.inl l))
  let matrix_dim : Fin (S.r + 1) → A := fun l => el (.inr (.inr (.inl l)))
  let unit_ball_embedding : Fin (S.r + 1) → galois_orbit_finiteness_2 := fun l => w' (.inl l)
  have h_root_unity_map : ∀ l, φ (derivative_bound_2 l) = algebraMap galois_orbit_finiteness_2 Ω (unit_ball_embedding l) := fun l => hφ _
  have h_phi_trans : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      φ (aeval e p) = aeval (fun s => φ (e s)) p := fun e p =>
    (tensor_product_transcendence_degree.aeval_alg_hom_commute (restrict_phi.restrictScalars S.k) e p).symm
  have h_mv_poly_eval : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      ((aeval e p : A) : Ω) = aeval (fun s => (e s : Ω)) p := fun e p =>
    (tensor_product_transcendence_degree.aeval_alg_hom_commute (residue_field_alg_instance.restrictScalars S.k) e p).symm
  have h_surj_prop : ∀ i, aeval derivative_bound_2 (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [h_mv_poly_eval]
    exact (tensor_product_transcendence_degree.aeval_alg_hom_commute (i₀.restrictScalars S.k) ζ (S.ρ i)).trans
      (by simp [hZc.2.2 i]))
  have h_aeval_zero_19 : ∀ i, aeval matrix_dim (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [h_mv_poly_eval]
    exact (tensor_product_transcendence_degree.aeval_alg_hom_commute (i₁.restrictScalars S.k) b (S.ρ i)).trans
      (by simp [hbc.2.2 i]))
  have h_ceil_bound_4 : ∀ i, aeval unit_ball_embedding (S.ρ i) = 0 := fun i => by
    apply (algebraMap galois_orbit_finiteness_2 Ω).injective
    rw [map_zero]
    refine (tensor_product_transcendence_degree.aeval_alg_hom_commute (IsScalarTower.toAlgHom S.k galois_orbit_finiteness_2 Ω) unit_ball_embedding (S.ρ i)).symm.trans ?_
    have e : (fun l => IsScalarTower.toAlgHom S.k galois_orbit_finiteness_2 Ω (unit_ball_embedding l)) = fun l => φ (derivative_bound_2 l) :=
      funext fun l => (h_root_unity_map l).symm
    rw [e, ← h_phi_trans, h_surj_prop i, map_zero]
  have maps_to_one : derivative_bound_2 orthogonal_pair_l = 1 := Subtype.ext (by show i₀ (ζ orthogonal_pair_l) = 1; rw [hZc.2.1, map_one])
  have unit_ball_eq_one : unit_ball_embedding orthogonal_pair_l = 1 := (algebraMap galois_orbit_finiteness_2 Ω).injective (by rw [← h_root_unity_map, maps_to_one, map_one, map_one])
  obtain ⟨κ, hκ⟩ : ∃ κ : S.G.pointed_stalk_hom galois_orbit_finiteness_2, κ.compatibility_condition_extension_data_boundedness unit_ball_embedding :=
    pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous h_ceil_bound_4 ⟨orthogonal_pair_l, hZc.1, by rw [unit_ball_eq_one]; exact one_ne_zero⟩
  have h_matrix_dim_one : matrix_dim o = 1 := Subtype.ext (by show i₁ (b o) = 1; rw [hbc.2.1, map_one])
  obtain ⟨h_bound_77, compat_extension⟩ : ∃ p : S.G.pointed_stalk_hom Ω, p.compatibility_condition_extension_data_boundedness fun l => φ (matrix_dim l) :=
    pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous (fun i => by rw [← h_phi_trans, h_aeval_zero_19 i, map_zero])
      ⟨o, hbc.1, by show φ (matrix_dim o) ≠ 0; rw [h_matrix_dim_one, map_one]; exact one_ne_zero⟩
  obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := S.nonvanishing_extension_lemma residue_field_alg_instance h_lt_length_2 restrict_phi
  have hZ' : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).compatibility_condition_extension_data_boundedness fun l => residue_field_alg_instance (derivative_bound_2 l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous _ h_is_hermitian
  have h_delta_prime_bound : (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness fun l => residue_field_alg_instance (matrix_dim l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous _ b_is_homogeneous
  have hka : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k galois_orbit_finiteness_2 Ω) κ).compatibility_condition_extension_data_boundedness fun l => restrict_phi (derivative_bound_2 l) := by
    have e : (fun l => restrict_phi (derivative_bound_2 l)) = fun l => IsScalarTower.toAlgHom S.k galois_orbit_finiteness_2 Ω (unit_ball_embedding l) := funext h_root_unity_map
    rw [e]
    exact S.G.base_change_map_ideal_hom_spec S.homogeneous _ hκ
  have h1 := J.add_mem ((left_kernel_of_one_minus_eps _ _).2 ⟨derivative_bound_2, hZ', hka⟩) ((left_kernel_of_one_minus_eps _ _).2 ⟨matrix_dim, h_delta_prime_bound, compat_extension⟩)
  obtain ⟨z₂, hz₂, h_left_kernel_5⟩ := (left_kernel_of_one_minus_eps _ _).1 h1
  let z₃ : Fin (S.r + 1) → A := fun l => algebraMap galois_orbit_finiteness_2 A ⟨witt_index_inr_inr_inr_inl l, hxC l⟩
  have h_z_power_eq : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness fun l => residue_field_alg_instance (z₃ l) := hxh
  have homogeneous_map_add : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).compatibility_condition_extension_data_boundedness fun l => restrict_phi (z₃ l) := by
    have e : (fun l => restrict_phi (z₃ l)) = witt_index_inr_inr_inr_inl := funext fun l => φ.commutes _
    rw [e]
    exact hxh
  have hsum := polynomial_identity_from_injective_map (residue_field_alg_instance.restrictScalars S.k) h_lt_length_2 (restrict_phi.restrictScalars S.k) z₂ z₃ hz₂ h_z_power_eq h_left_kernel_5 homogeneous_map_add
  have theorem_implies : ∀ (s : T₀) (hs : (s : Fin (S.r + 1)) ∈ t), unit_ball_embedding s = (c ⟨s, hs⟩ : galois_orbit_finiteness_2) := fun s hs => by
    apply (algebraMap galois_orbit_finiteness_2 Ω).injective
    rw [← h_root_unity_map]
    have e : derivative_bound_2 s = el (.inl ⟨s, hs⟩) := Subtype.ext rfl
    rw [e]
    exact hφ _
  have matrix_poly_eq_zero : ∀ l, aeval (fun o : Option T₀ => o.elim (derivative_bound_2 l) fun s : T₀ => derivative_bound_2 s) (H l) = 0 := fun l => by
    apply h_lt_length_2
    rw [map_zero]
    refine (ringHom_commutes_aeval residue_field_alg_instance.toRingHom _ _).trans ?_
    have e : (fun o : Option T₀ => residue_field_alg_instance.toRingHom (o.elim (derivative_bound_2 l) fun s : T₀ => derivative_bound_2 s)) =
        fun o => i₀.toRingHom (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e, ← ringHom_commutes_aeval, h_coeff_degree_3 l, map_zero]
  have hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (unit_ball_embedding '' ↑(T₀ \ t))) (unit_ball_embedding l) := by
    intro l
    refine polynomial_relation_implies_algebraic _ (fun s : T₀ => unit_ball_embedding s) (fun s => ?_) (unit_ball_embedding l) (H l) ?_ ?_
    · by_cases hs : (s : Fin (S.r + 1)) ∈ t
      · rw [theorem_implies s hs]
        exact natCast_mem _ _
      · exact IntermediateField.subset_adjoin _ _ ⟨s, by simp [s.2, hs], rfl⟩
    · apply (algebraMap galois_orbit_finiteness_2 Ω).injective
      rw [map_zero, ringHom_commutes_aeval]
      have e : (fun o : Option T₀ => algebraMap galois_orbit_finiteness_2 Ω (o.elim (unit_ball_embedding l) fun s : T₀ => unit_ball_embedding s)) =
          fun o => φ.toRingHom (o.elim (derivative_bound_2 l) fun s : T₀ => derivative_bound_2 s) := by
        funext o
        cases o <;> simp [h_root_unity_map]
      rw [e, ← ringHom_commutes_aeval, matrix_poly_eq_zero l, map_zero]
    · intro h0
      have frame_derivative_formula : aeval (fun s : T₀ => derivative_bound_2 s) (lead l) * el (.inr (.inr (.inr l))) = 1 := by
        apply h_lt_length_2
        rw [map_mul, map_one]
        refine Eq.trans ?_ (mul_inv_cancel₀ (lead_nonzero l))
        congr 1
        exact (ringHom_commutes_aeval residue_field_alg_instance.toRingHom _ _)
      have h2 := congrArg φ frame_derivative_formula
      rw [map_mul, map_one] at h2
      have h3 : φ (aeval (fun s : T₀ => derivative_bound_2 s) (lead l)) = 0 := by
        rw [show φ (aeval (fun s : T₀ => derivative_bound_2 s) (lead l)) = φ.toRingHom (aeval (fun s : T₀ => derivative_bound_2 s) (lead l)) from rfl,
          ringHom_commutes_aeval]
        have e : (fun s : T₀ => φ.toRingHom (derivative_bound_2 s)) = fun s : T₀ => algebraMap galois_orbit_finiteness_2 Ω (unit_ball_embedding s) :=
          funext fun s => h_root_unity_map s
        rw [e, ← ringHom_commutes_aeval, h0, map_zero]
      rw [h3, zero_mul] at h2
      exact zero_ne_one h2
  choose H' height_pos_x h_exists_hom term_skzusw using fun l => submodule_span (Sum.inl l)
  let R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ) :=
    fun l => optionEquivLeft ℤ (Fin (S.r + 1)) (rename (Option.map Subtype.val) (H' l))
  have hle : G (G (G (G^[4] g))) ≤ G^[40] g := hG.lift_iterate_monotone (i := 7) (j := 40) (by norm_num) le_rfl
  have hRb : ∀ l, bounded_univariate_poly_of_mv (G^[40] g) (R l) := fun l => by
    have hb := (h_exists_hom l).rename (Option.map Subtype.val)
    refine ⟨?_, fun k => (hb.v_bound_preserved_under_coeff_extraction k).mono hle⟩
    rw [natDegree_optionEquivLeft]
    exact ((degreeOf_le_totalDegree _ _).trans hb.1).trans hle
  have radius_bound_2 : ∀ l, aeval ζ (R l).leadingCoeff ≠ 0 := fun l => by
    have h_last_bound : (optionEquivLeft ℤ T₀ (H' l)).leadingCoeff ≠ 0 := by
      rw [ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => height_pos_x l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
    simp only [R, option_equiv_left_rename_commute]
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ Subtype.val_injective)]
    erw [aeval_rename]
    exact algebraicIndependent_aeval_ne_zero h_char_eval h_last_bound
  have hR : ∀ l, (R l).eval₂ (aeval witt_index_inr_inr_inr_inl).toRingHom (algebraMap galois_orbit_finiteness_2 Ω (unit_ball_embedding l)) = 0 := fun l => by
    simp only [R]
    rw [option_equiv_eval_const, aeval_rename]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap galois_orbit_finiteness_2 Ω (unit_ball_embedding l)) witt_index_inr_inr_inr_inl) ∘ Option.map Subtype.val =
        fun o : Option T₀ => (algebraMap galois_orbit_finiteness_2 Ω) (o.elim (w' (.inl l)) u) := by
      funext o
      cases o <;> rfl
    rw [e, ← ringHom_commutes_aeval, term_skzusw l, map_zero]
  have hδδ' : δ.zero_preserving_map S.E (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) := by
    refine (pointed_stalk_hom.base_change_iff_aeval_vanishing b_is_homogeneous (S.G.base_change_map_ideal_hom_spec S.homogeneous _ b_is_homogeneous) hbc.2.1
      (by simp [hbc.2.1])).2 fun q hq => ?_
    exact (tensor_product_transcendence_degree.aeval_alg_hom_commute i₁ b q).trans (by rw [hq, map_zero])
  have h_pair_extends := pointed_stalk_hom.eq_of_alg_hom_image residue_field_alg_instance h_lt_length_2 restrict_phi matrix_dim h_delta_prime_bound compat_extension
  refine ⟨galois_orbit_finiteness_2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h_det_ne_zero_9, κ, unit_ball_embedding,
    R, hκ, unit_ball_eq_one, hRb, radius_bound_2, hR, hka, ?_⟩
  rw [← hsum, add_sub_cancel_left]
  exact hδδ'.trans h_pair_extends

end valuation_height_bounds_3.derivation_height_main.step_unconditional_bound_a
